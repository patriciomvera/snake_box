import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s19528 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9371765736944066543656) (lf 57349) (lf 57349)) (node (lf 1071952929991475342) (lf 1098979471933440056) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 123709622493385) (lf 3219847)) (node (node (lf 13624270987) (lf 1130531059214909452) (lf 13624270987) (lf 13624270987)) (lf 105565532897460) (lf 133056612319460) (lf 3293521)) (node (node (lf 12147925125) (lf 138005084799056) (lf 12147925125) (lf 12147925125)) (lf 1026937276964864197) (lf 16040943787) (lf 7527028265980833103888)) (node (node (lf 100617059360903) (lf 135249997512726) (lf 100617059360903) (lf 100617059360903)) (lf 130856783528078) (lf 16577880243) (lf 1474612))) (node (node (node (lf 4630618117) (lf 9371846803936382615596) (lf 4630618117) (lf 4630618117)) (node (lf 64325255864341) (lf 1153049061109858372) (lf 64325255864341) (lf 64325255864341)) (lf 2056403) (lf 3162391)) (node (node (lf 13758505101) (lf 1130504671606538262) (lf 13758505101) (lf 13758505101)) (lf 4362575925) (lf 15906676933) (lf 3309929)) (node (node (lf 118209782145159) (lf 8560027915313891016712) (lf 118209782145159) (lf 118209782145159)) (lf 57730333745223) (lf 132507057823949) (lf 92369580261406)) (node (node (lf 57728185999397) (lf 11006509092) (lf 57728185999397) (lf 57728185999397)) (lf 14295916691) (lf 134705476960436) (lf 112163608428616))) (node (node (node (lf 2617319431) (lf 116560312827956) (lf 2617319431) (lf 2617319431)) (node (lf 65424767508503) (lf 1153055659521900632) (lf 65424767508503) (lf 65424767508503)) (lf 8523620447) (lf 3457325)) (node (node (lf 96217938911371) (lf 1130534359494672422) (lf 96217938911371) (lf 96217938911371)) (lf 12953575607) (lf 108203214782563847118569510) (lf 3375485)) (node (node (lf 14966579351) (lf 1153022668803866632) (lf 14966579351) (lf 14966579351)) (lf 128107668906121) (lf 132507192058031) (lf 109962437656616)) (node (node (lf 1044936279962452104) (lf 1044926379994955814) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 134704470204565) (lf 1144050111280234678) (lf 131955757547606))) (node (node (node (lf 9740205152082650513412) (lf 9372026965513663807564) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 7010591510958326464662) (lf 1585320401457348696) (lf 3178821)) (node (node (lf 9731956877) (lf 1130533261190987832) (lf 9731956877) (lf 9731956877)) (lf 175926223011896) (lf 132506789404841) (lf 98965710602256)) (node (node (lf 125905692598437) (lf 78074720927756) (lf 125905692598437) (lf 125905692598437)) (lf 59928820162629) (lf 1657386792662171728) (lf 98967723868206)) (node (node (lf 130303739125901) (lf 16509747270) (lf 130303739125901) (lf 130303739125901)) (lf 135804653084887) (lf 141304358953199) (lf 98966650126366)))) (node (node (node (node (lf 1138821) (lf 109962437656616) (lf 1138821) (lf 1138821)) (node (lf 12282405043) (lf 1153040264211398712) (lf 12282405043) (lf 12282405043)) (lf 123159866671304) (lf 3416479)) (node (node (lf 42334217707533) (lf 1130493676355878932) (lf 42334217707533) (lf 42334217707533)) (lf 516157) (lf 7047258181) (lf 3318163)) (node (node (lf 1237015) (lf 140754334449752) (lf 1237015) (lf 1237015)) (lf 1026937276964839556) (lf 7315742797) (lf 7527055287578597376016)) (node (node (lf 1035927981531660455) (lf 9076626829067826954262) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 62128917192781) (lf 7852679253) (lf 117659958689846))) (node (node (node (lf 78582687194285503361908741) (lf 9371765740242601426990) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 134702322573477) (lf 1044953867785797702) (lf 134702322573477) (lf 134702322573477)) (lf 6510321741) (lf 3408159)) (node (node (lf 112711552835717) (lf 1130538756467507222) (lf 112711552835717) (lf 112711552835717)) (lf 499757) (lf 15369543845) (lf 3408241)) (node (node (lf 963870385950048390) (lf 747672309632122888) (lf 963870385950048390) (lf 963870385950048390)) (lf 57729796874309) (lf 1080994218402152652) (lf 100066161770526)) (node (node (lf 92919941079177) (lf 8560118002699601379364) (lf 92919941079177) (lf 92919941079177)) (lf 1089988771796639890) (lf 69826975162423) (lf 1638472))) (node (node (node (lf 4764917767) (lf 116561118134336) (lf 4764917767) (lf 4764917767)) (lf 93696104730988573316399126) (lf 8523603999) (lf 3457327)) (node (node (lf 10671480967) (lf 16845930564) (lf 10671480967) (lf 10671480967)) (lf 12819292335) (lf 16577847527) (lf 3506557)) (node (node (lf 1581215) (lf 8560172030501967134728) (lf 1581215) (lf 1581215)) (lf 1044953874296242312) (lf 17114718443) (lf 1376296)) (node (node (lf 11611234443) (lf 12348604472) (lf 11611234443) (lf 11611234443)) (lf 9002984002601856041108) (lf 2089211) (lf 1835104))) (node (node (node (lf 110512261111943) (lf 16845438984) (lf 110512261111943) (lf 110512261111943)) (lf 9076653869361651826838) (lf 17248821471) (lf 3342661)) (node (node (lf 1204243) (lf 138001863278660) (lf 1204243) (lf 1204243)) (lf 140750441922744) (lf 128108474212521) (lf 112159850332176)) (node (node (lf 125906229502117) (lf 118756651761676) (lf 125906229502117) (lf 125906229502117)) (lf 121509793800333) (lf 141303419363561) (lf 116559910174766)) (node (node (lf 129753983303820) (lf 2097232) (lf 129753983303820) (lf 129753983303820)) (lf 1108007568621101266) (lf 9445881521099733975230) (lf 112160789856286)))) (node (node (node (node (lf 1204363) (lf 112161460944936) (lf 1204363) (lf 1204363)) (node (lf 16308953267) (lf 107757508804676) (lf 16308953267) (lf 16308953267)) (lf 1827037) (lf 3383707)) (node (node (lf 95117487743115) (lf 137998641971220) (lf 95117487743115) (lf 95117487743115)) (lf 11584834534455200006170) (lf 7852564549) (lf 3490145)) (node (node (lf 10256777031044682629126) (lf 76974940848136) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1646665) (lf 7584194605) (lf 8855337954478412857360)) (node (node (lf 1384489) (lf 1153049058022850582) (lf 1384489) (lf 1384489)) (lf 53331750363153) (lf 13724904574675183108148) (lf 109964048269376))) (node (node (node (lf 13221568645) (lf 9371864819434403758126) (lf 13221568645) (lf 13221568645)) (node (lf 828761849185206420) (lf 140753998102598) (lf 828761849185206420) (lf 828761849185206420)) (lf 15101305045) (lf 3309861)) (node (node (lf 25840603766799) (lf 1130537657895387172) (lf 25840603766799) (lf 25840603766799)) (lf 4362592287) (lf 7047274567) (lf 3342709)) (node (node (lf 1810573) (lf 101164197019656) (lf 1810573) (lf 1810573)) (lf 57729259970569) (lf 1080994217999302828) (lf 116558836432926)) (node (node (lf 128105521160357) (lf 11140726822) (lf 128105521160357) (lf 128105521160357)) (lf 64327403610133) (lf 140204310421687) (lf 123158993305676))) (node (node (node (lf 11208302727) (lf 139650862661696) (lf 11208302727) (lf 11208302727)) (lf 135802505339063) (lf 1827031) (lf 3359035)) (node (node (lf 1187857) (lf 16846225512) (lf 1187857) (lf 1187857)) (lf 17114325167) (lf 1908841) (lf 3408255)) (node (node (lf 1843393) (lf 140746615734280) (lf 1843393) (lf 1843393)) (lf 1486246156249423882) (lf 140203773452463) (lf 100067101294636)) (node (node (lf 1053937981860438154) (lf 130854232637496) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 48934106587159) (lf 208914994659388) (lf 2080894))) (node (node (node (lf 900799099506311300) (lf 1130522262853320712) (lf 900799099506311300) (lf 900799099506311300)) (lf 31339772813353) (lf 843877) (lf 3342663)) (node (node (lf 14161191059) (lf 138003205521478) (lf 14161191059) (lf 14161191059)) (lf 117111747322053) (lf 1049465172316979368) (lf 1179664)) (node (node (lf 30239724216359) (lf 9530114062) (lf 30239724216359) (lf 30239724216359)) (lf 1062962225558880396) (lf 140753663541484) (lf 139649654702126)) (node (node (lf 25841409253391) (lf 17181769832) (lf 25841409253391) (lf 25841409253391)) (lf 1108007568621101206) (lf 141304358904001) (lf 9371909846634584522782)))) (node (node (node (node (lf 1409359877) (lf 7379481350381815316524) (lf 1409359877) (lf 1409359877)) (node (lf 64324987412517) (lf 972885277557784644) (lf 64324987412517) (lf 64324987412517)) (lf 1827027) (lf 3326217)) (node (node (lf 112711552835723) (lf 140754333892628) (lf 112711552835723) (lf 112711552835723)) (lf 1466539) (lf 16443580645) (lf 3228003)) (node (node (lf 118209782145171) (lf 1153003977105915912) (lf 118209782145171) (lf 118209782145171)) (lf 40136939708425) (lf 7315497005) (lf 9371864802941729341456)) (node (node (lf 31338833174537) (lf 747687702794911780) (lf 31338833174537) (lf 31338833174537)) (lf 12396716465226405969936) (lf 134706416615604) (lf 123158187999296))) (node (node (node (lf 11074183301) (lf 7822320306140008218676) (lf 11074183301) (lf 11074183301)) (node (lf 1098979476296204436) (lf 140753058463824) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 1810645) (lf 3309863)) (node (node (lf 96216999387271) (lf 1130504672680280102) (lf 96216999387271) (lf 96216999387271)) (lf 8523341879) (lf 7449927719) (lf 3342711)) (node (node (lf 10551960965571011592206) (lf 118756383326216) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 57730333745161) (lf 13503521126143666995246) (lf 139648580960286)) (node (node (lf 1044936279962468516) (lf 828753596270444582) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 134704738771141) (lf 140204310192311) (lf 117661971955796))) (node (node (node (lf 747680011046158471) (lf 123158724870216) (lf 747680011046158471) (lf 747680011046158471)) (lf 135801968418967) (lf 1826975) (lf 3408193)) (node (node (lf 44531361882121) (lf 16846340214) (lf 44531361882121) (lf 44531361882121)) (lf 1441187619047702584) (lf 13282128667113555558440) (lf 3539327)) (node (node (lf 10773348927599102173188) (lf 8560262102494514708488) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 1925323) (lf 1974385) (lf 117659287601196)) (node (node (lf 11068532865973856059404) (lf 127556503011396) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 65426781003799) (lf 1720444884563640414) (lf 6715398556030482104350))) (node (node (node (lf 5033287691) (lf 1130485979237498892) (lf 5033287691) (lf 5033287691)) (lf 106115288719541) (lf 1990885) (lf 3457357)) (node (node (lf 945853788350218387) (lf 138005219033158) (lf 945853788350218387) (lf 945853788350218387)) (lf 117111478853765) (lf 16040960235) (lf 7526983229984559317008)) (node (node (lf 96218610196615) (lf 140747421122580) (lf 96218610196615) (lf 96218610196615)) (lf 16040681615) (lf 16577896691) (lf 112162266251316)) (node (node (lf 131403384971431) (lf 1107986671322316856) (lf 131403384971431) (lf 131403384971431)) (lf 53332287348809) (lf 141304291655872) (lf 7379508369780556333096))))) (node (node (node (node (node (lf 90117) (lf 7527172394363048755240) (lf 90117) (lf 90117)) (node (lf 1071961176664260750) (lf 140749837041720) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 123159866687700) (lf 3326211)) (node (node (lf 909820592747806859) (lf 1130537656284774412) (lf 909820592747806859) (lf 909820592747806859)) (lf 101717040857256) (lf 1876069) (lf 3359063)) (node (node (lf 14295408773) (lf 138005219033168) (lf 14295408773) (lf 14295408773)) (lf 954875284611965060) (lf 9224444023324234301610) (lf 6420241635954756255760)) (node (node (lf 127005875364007) (lf 17181098006) (lf 127005875364007) (lf 127005875364007)) (lf 15973728398) (lf 16309182643) (lf 139650057355316))) (node (node (node (lf 2483200005) (lf 139649520484396) (lf 2483200005) (lf 2483200005)) (node (lf 64324987297813) (lf 118753162035270) (lf 64324987297813) (lf 64324987297813)) (lf 2056395) (lf 3277079)) (node (node (lf 112711552868493) (lf 137998776188950) (lf 112711552868493) (lf 112711552868493)) (lf 4362575917) (lf 15906676901) (lf 3211631)) (node (node (lf 819742003734659206) (lf 1153011673687425032) (lf 819742003734659206) (lf 819742003734659206)) (lf 48933166964745) (lf 132507057823917) (lf 94568603549726)) (node (node (lf 57727112224777) (lf 118758262374436) (lf 57727112224777) (lf 57727112224777)) (lf 16309215443) (lf 2023543) (lf 116561655005256))) (node (node (node (lf 4764803079) (lf 109963377180726) (lf 4764803079) (lf 4764803079)) (node (lf 30239992635415) (lf 1153056759033544792) (lf 30239992635415) (lf 30239992635415)) (lf 6510338079) (lf 3506477)) (node (node (lf 10671480971) (lf 1130537658029604902) (lf 10671480971) (lf 10671480971)) (lf 12953575599) (lf 16040927463) (lf 3391869)) (node (node (lf 12819095695) (lf 882780298453483528) (lf 12819095695) (lf 12819095695)) (lf 127557845983428) (lf 17114734831) (lf 112161460944936)) (node (node (lf 1400875) (lf 972868784883367974) (lf 1400875) (lf 1400875)) (lf 9003002018649834406084) (lf 1112522164304265398) (lf 1753174))) (node (node (node (lf 9740205152083120300038) (lf 139651667968076) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 9076653869361651925158) (lf 1585320401457348688) (lf 3195205)) (node (node (lf 9731956873) (lf 1130537659237564472) (lf 9731956873) (lf 9731956873)) (lf 12953575609) (lf 128108608430249) (lf 100065222246416)) (node (node (lf 99517145063557) (lf 1153003977374351372) (lf 99517145063557) (lf 99517145063557)) (lf 44535388872717) (lf 1657386792662138960) (lf 105564793733166)) (node (node (lf 130303739076749) (lf 2097222) (lf 130303739076749) (lf 130303739076749)) (lf 122610110881943) (lf 140204310388927) (lf 100066161770526)))) (node (node (node (node (lf 1204357) (lf 9371846801737359360040) (lf 1204357) (lf 1204357)) (node (lf 12148170899) (lf 9003074058645175894072) (lf 12148170899) (lf 12148170899)) (lf 778333) (lf 3482023)) (node (node (lf 9887797121270329483274) (lf 1130494775867523092) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 499755) (lf 7047258149) (lf 3375457)) (node (node (lf 47830836371475) (lf 1130533264412213352) (lf 47830836371475) (lf 47830836371475)) (lf 1468229559387750471) (lf 7315742765) (lf 8855220860888101011472)) (node (node (lf 1035923583082487942) (lf 140747555258390) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 53331750395921) (lf 7852679221) (lf 131953610063926))) (node (node (node (lf 9463472261) (lf 9371810776238875213870) (lf 9463472261) (lf 9463472261)) (node (lf 101716973625493) (lf 140751984590918) (lf 101716973625493) (lf 101716973625493)) (lf 794717) (lf 3490079)) (node (node (lf 13758734477) (lf 16845668388) (lf 13758734477) (lf 13758734477)) (lf 1564735) (lf 1892455) (lf 3457393)) (node (node (lf 963870386419851398) (lf 747672310303211528) (lf 963870386419851398) (lf 963870386419851398)) (lf 44535120437257) (lf 1080994218402152620) (lf 105563719991326)) (node (node (lf 128104447402149) (lf 1153022670682914852) (lf 128104447402149) (lf 128104447402149)) (lf 1744981) (lf 69826975031351) (lf 139651399532616))) (node (node (node (lf 4765048839) (lf 8855401031261475225664) (lf 4765048839) (lf 4765048839)) (lf 101717107957927) (lf 15101321431) (lf 3359031)) (node (node (lf 11745222791) (lf 2056262) (lf 11745222791) (lf 11745222791)) (lf 12819292319) (lf 16040911015) (lf 3539325)) (node (node (lf 1843359) (lf 74772159971336) (lf 1843359) (lf 1843359)) (lf 127557845983368) (lf 140203773485231) (lf 139649252048936)) (node (node (lf 15772000427) (lf 12348686392) (lf 15772000427) (lf 15772000427)) (lf 9003002017000365523092) (lf 2056435) (lf 139653010145376))) (node (node (node (lf 110510650499205) (lf 1130511267736879112) (lf 110510650499205) (lf 110510650499205)) (lf 9076653868811560468630) (lf 15101305049) (lf 3162439)) (node (node (lf 1543675923) (lf 1130522266879852612) (lf 1543675923) (lf 1543675923)) (lf 11953940565911115726917) (lf 132506789159081) (lf 116557896908816)) (node (node (lf 1026915284316102788) (lf 17181016076) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 130305886822541) (lf 141303419347177) (lf 123156980039726)) (node (node (lf 1062944631225090188) (lf 129756868477016) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 999917878962176150) (lf 9445881521099197104318) (lf 9371864810638310735902)))) (node (node (node (node (lf 80273610948740) (lf 9371864816135868874792) (lf 80273610948740) (lf 80273610948740)) (node (lf 16308920467) (lf 972885277557702724) (lf 16308920467) (lf 16308920467)) (lf 1810643) (lf 3178761)) (node (node (lf 112709673787531) (lf 137998642053140) (lf 112709673787531) (lf 112709673787531)) (lf 1564851) (lf 7852564517) (lf 3514795)) (node (node (lf 10256777044238822162438) (lf 78074452492296) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 44535120453701) (lf 62129722466349) (lf 109960827043856)) (node (node (lf 31338833174565) (lf 1153051257046138902) (lf 31338833174565) (lf 31338833174565)) (lf 62128917192721) (lf 134706483601589) (lf 112163071557696))) (node (node (node (lf 10000375941) (lf 7379517383576880857140) (lf 10000375941) (lf 10000375941)) (node (lf 1098979476296319140) (lf 1044953867785797712) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 15101305037) (lf 3326245)) (node (node (lf 25840603750411) (lf 1130538757407031332) (lf 25840603750411) (lf 25840603750411)) (lf 8523358271) (lf 7047274535) (lf 3211639)) (node (node (lf 14765162636) (lf 107761266884616) (lf 14765162636) (lf 14765162636)) (lf 57730333810761) (lf 1957999) (lf 117658348077086)) (node (node (lf 128104447385737) (lf 118758396592166) (lf 128104447385737) (lf 128104447385737)) (lf 64327135043605) (lf 135805995245751) (lf 131955086458956))) (node (node (node (lf 10134610055) (lf 8855355999663247949896) (lf 10134610055) (lf 10134610055)) (lf 101717107859607) (lf 17114587351) (lf 3391803)) (node (node (lf 9346855575561) (lf 16846258284) (lf 9346855575561) (lf 9346855575561)) (lf 17114325151) (lf 13282160193960349040712) (lf 3441023)) (node (node (lf 123158188507280) (lf 972852292208951304) (lf 123158188507280) (lf 123158188507280)) (lf 1679563) (lf 16040911023) (lf 105564659515436)) (node (node (lf 1417261) (lf 17181376568) (lf 1417261) (lf 1417261)) (lf 65426915254343) (lf 208914457788476) (lf 92369580261406))) (node (node (node (lf 900812293645844612) (lf 1130531058946473992) (lf 900812293645844612) (lf 900812293645844612)) (lf 35737953558569) (lf 1594336947366314084) (lf 3244363)) (node (node (lf 12013723795) (lf 138004279394374) (lf 12013723795) (lf 12013723795)) (lf 125907840344261) (lf 1080992019110232232) (lf 139647641436176)) (node (node (lf 56628003282983) (lf 17181032462) (lf 56628003282983) (lf 56628003282983)) (lf 1062970472097464460) (lf 140753663541480) (lf 100067638165556)) (node (node (lf 11142112669538808283150) (lf 17181884534) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 1108007568553951382) (lf 141303419248833) (lf 139648580960286)))) (node (node (node (node (lf 2483101701) (lf 9371729710346070769708) (lf 2483101701) (lf 2483101701)) (node (lf 64324987412501) (lf 1044942872669454404) (lf 64324987412501) (lf 64324987412501)) (lf 1827019) (lf 3326221)) (node (node (lf 9731940485) (lf 1130493676490096662) (lf 9731940485) (lf 9731940485)) (lf 2056371) (lf 15638241477) (lf 3424615)) (node (node (lf 100615985488007) (lf 6125057697579801018376) (lf 100615985488007) (lf 100615985488007)) (lf 48933703852103) (lf 132507057873101) (lf 116557896908816)) (node (node (lf 57728185999399) (lf 8560036937906308562980) (lf 57728185999399) (lf 57728185999399)) (lf 5839167571) (lf 134706416484532) (lf 131954281152576))) (node (node (node (lf 13221666949) (lf 7896107282434980642868) (lf 13221666949) (lf 13221666949)) (node (lf 1499191) (lf 140753326932048) (lf 1499191) (lf 1499191)) (lf 1810637) (lf 3326247)) (node (node (lf 9731956871) (lf 137999849930790) (lf 9731956871) (lf 9731956871)) (lf 4228243487) (lf 7986798663) (lf 3449251)) (node (node (lf 10551960982613777399830) (lf 127552476479496) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 128107668906181) (lf 16175194347) (lf 95668786282536)) (node (node (lf 1044928033423917192) (lf 8560118003799113007142) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 119311307415701) (lf 135805189939383) (lf 131955623329876))) (node (node (node (lf 1122313) (lf 139651399532616) (lf 1122313) (lf 1122313)) (lf 105015642742935) (lf 17114587295) (lf 3506497)) (node (node (lf 10035389073414974177288) (lf 2097403) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 1441187619047702584) (lf 13282160193960348811304) (lf 86871082516496)) (node (node (lf 10773348927599370608644) (lf 1153040260990173192) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 1663115) (lf 62129856946257) (lf 131952938975276)) (node (node (lf 11068532865973856010252) (lf 17181474884) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 65426780905495) (lf 1720444884563509310) (lf 7527055295275178770462))) (node (node (node (lf 9597722763) (lf 1130494775330652172) (lf 9597722763) (lf 9597722763)) (lf 101717107974313) (lf 1925351) (lf 3539277)) (node (node (lf 12147925139) (lf 17181925446) (lf 12147925139) (lf 12147925139)) (lf 125907571875973) (lf 15906726091) (lf 8855148803294062952464)) (node (node (lf 127005338443943) (lf 747680006213517334) (lf 127005338443943) (lf 127005338443943)) (lf 15973728458) (lf 16443662547) (lf 116560312827956)) (node (node (lf 131403384938639) (lf 140749836959800) (lf 131403384938639) (lf 131403384938639)) (lf 53332287332425) (lf 1157564758318907584) (lf 7527082322370501181480))))) (node (node (node (node (node (lf 1161938600137375748) (lf 7896107275837910876200) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1071961176664227982) (lf 9002983986652628320312) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 119311374647496) (lf 3350935)) (node (node (lf 1155085) (lf 1130484879860072462) (lf 1155085) (lf 1155085)) (lf 105565532897448) (lf 7315726437) (lf 3391835)) (node (node (lf 14295670933) (lf 17181925456) (lf 14295670933) (lf 14295670933)) (lf 1026932878649892996) (lf 1941613) (lf 8855211853688846254096)) (node (node (lf 127005875298439) (lf 828744799506333718) (lf 127005875298439) (lf 127005875298439)) (lf 130856783528078) (lf 9224480056519836713138) (lf 105565330604086))) (node (node (node (lf 4630683653) (lf 98967723868206) (lf 4630683653) (lf 4630683653)) (node (lf 101716973740197) (lf 127550328799302) (lf 101716973740197) (lf 101716973740197)) (lf 1126021967398977738) (lf 3326231)) (node (node (lf 11610988677) (lf 137998776270870) (lf 11610988677) (lf 11610988677)) (lf 532541) (lf 16443547845) (lf 3285391)) (node (node (lf 963857191810515078) (lf 91268592222216) (lf 963857191810515078) (lf 963857191810515078)) (lf 57729259986953) (lf 132507057627309) (lf 95668115193886)) (node (node (lf 57728185999369) (lf 127554355527716) (lf 57728185999369) (lf 57728185999369)) (lf 14430134419) (lf 69826975260759) (lf 117661166649416))) (node (node (node (lf 4764852231) (lf 8855355995265201438784) (lf 4764852231) (lf 4764852231)) (node (lf 65424633159703) (lf 1153056760107286632) (lf 65424633159703) (lf 65424633159703)) (lf 8523604055) (lf 3522861)) (node (node (lf 11745222795) (lf 1130538757541249062) (lf 11745222795) (lf 11745222795)) (lf 12953575583) (lf 16577798375) (lf 3416479)) (node (node (lf 999903581552427150) (lf 882780299124572168) (lf 999903581552427150) (lf 999903581552427150)) (lf 118760746287240) (lf 140203907735727) (lf 116559507521576)) (node (node (lf 3154485291) (lf 1044926379995037734) (lf 3154485291) (lf 3154485291)) (lf 8117540287063797563540) (lf 1144050110474928310) (lf 139652339056726))) (node (node (node (lf 9740205152083120300036) (lf 9372026969911710318676) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 9076653869361651925142) (lf 1585320401457315920) (lf 3227973)) (node (node (lf 9731940489) (lf 1130538758749208632) (lf 9731940489) (lf 9731940489)) (lf 17248559295) (lf 132506789388489) (lf 105562780467216)) (node (node (lf 125906229469349) (lf 101164465455116) (lf 125906229469349) (lf 125906229469349)) (lf 100344827939109294114947084) (lf 132507192107241) (lf 109962840309806)) (node (node (lf 95119165653132) (lf 14496235600) (lf 95119165653132) (lf 95119165653132)) (lf 135804250415255) (lf 9445881521099734106334) (lf 7527172388865490616350)))) (node (node (node (node (lf 1138823) (lf 7822338313941447966760) (lf 1138823) (lf 1138823)) (node (lf 16308936883) (lf 9003083065844430651448) (lf 16308936883) (lf 16308936883)) (lf 778315) (lf 3514795)) (node (node (lf 9887797121270329483268) (lf 16845537300) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 516139) (lf 7852630117) (lf 3408225)) (node (node (lf 47830836371463) (lf 1130537662727225452) (lf 47830836371463) (lf 47830836371463)) (lf 1468229558448218118) (lf 7584194661) (lf 9371729694952907980816)) (node (node (lf 1035927981128999046) (lf 972859988790345750) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 62127843418129) (lf 7852564533) (lf 1490998))) (node (node (node (lf 10000343173) (lf 7527172397661583638574) (lf 10000343173) (lf 10000343173)) (node (lf 134702591025317) (lf 140753058463814) (lf 134702591025317) (lf 134702591025317)) (lf 761941) (lf 3178789)) (node (node (lf 7527046280383705464964) (lf 1130504672546062372) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 4362592311) (lf 7449944167) (lf 3482023)) (node (node (lf 253979) (lf 8560036922513145774088) (lf 253979) (lf 253979)) (lf 57730333745221) (lf 1080994218401956012) (lf 109961766567966)) (node (node (lf 128105521160359) (lf 1044925280483328036) (lf 128105521160359) (lf 128105521160359)) (lf 64327403610181) (lf 13798700558169410289718) (lf 116561923440716))) (node (node (node (lf 9597689991) (lf 117660629778496) (lf 9597689991) (lf 9597689991)) (lf 135802102669491) (lf 1843423) (lf 3424567)) (node (node (lf 11745353871) (lf 2056272) (lf 11745353871) (lf 11745353871)) (lf 17114325175) (lf 16577781927) (lf 3359103)) (node (node (lf 1581201) (lf 972852292208869384) (lf 1581201) (lf 1581201)) (lf 1044953874296242312) (lf 16040943791) (lf 95669054717996)) (node (node (lf 11745452171) (lf 118759604551736) (lf 11745452171) (lf 11745452171)) (lf 9003002018649834291348) (lf 2056427) (lf 1966192))) (node (node (node (lf 110512261111941) (lf 137997836664840) (lf 110512261111941) (lf 110512261111941)) (lf 1515577) (lf 17248821465) (lf 3211591)) (node (node (lf 10134659219) (lf 140754334285892) (lf 10134659219) (lf 10134659219)) (lf 11953940561512800755716) (lf 1080992019110461640) (lf 117657408552976)) (node (node (lf 1026919682362613892) (lf 140746884251660) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 1062970472097464516) (lf 1153054011731837160) (lf 131953073193006)) (node (node (lf 129753983254668) (lf 135254426697816) (lf 129753983254668) (lf 129753983254668)) (lf 9076798002144061571222) (lf 9408965512754617893054) (lf 116558836432926)))) (node (node (node (node (lf 1089541) (lf 117659019165736) (lf 1089541) (lf 1089541)) (node (lf 1089971177462849682) (lf 1044942872669372484) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 1810635) (lf 3211529)) (node (node (lf 11610988683) (lf 1130537656821645332) (lf 11610988683) (lf 11610988683)) (lf 1564843) (lf 6778560549) (lf 3539297)) (node (node (lf 100615985488019) (lf 6124994647185017716744) (lf 100615985488019) (lf 100615985488019)) (lf 48933166964805) (lf 7315693645) (lf 8855355968876922372112)) (node (node (lf 22542605918217) (lf 91270471270436) (lf 22542605918217) (lf 22542605918217)) (lf 12396716473473078755400) (lf 134705544077493) (lf 116561118134336))) (node (node (node (lf 11074117765) (lf 7896026217641687826484) (lf 11074117765) (lf 11074117765)) (node (lf 1098979476296319124) (lf 1108004263508508752) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1843421) (lf 3162407)) (node (node (lf 96216999387275) (lf 140754334023716) (lf 96216999387275) (lf 96216999387275)) (lf 4228309039) (lf 7986864231) (lf 3252619)) (node (node (lf 1302559) (lf 9127378952) (lf 1302559) (lf 1302559)) (lf 48933703852041) (lf 69826572574767) (lf 131951999451166)) (node (node (lf 128105521160329) (lf 127554489745446) (lf 128105521160329) (lf 128105521160329)) (lf 119311307530437) (lf 140204310323415) (lf 1671244))) (node (node (node (lf 11208351879) (lf 9371864833728054919240) (lf 11208351879) (lf 11208351879)) (lf 100617327796375) (lf 14967038111) (lf 3350935)) (node (node (lf 44531361898509) (lf 16846274670) (lf 44531361898509) (lf 44531361898509)) (lf 1581121) (lf 13282160193960349040680) (lf 3473791)) (node (node (lf 29140078370853) (lf 1044909887320621064) (lf 29140078370853) (lf 29140078370853)) (lf 15772262603) (lf 17114718383) (lf 109962706092076)) (node (node (lf 59926403915789) (lf 13153910852) (lf 59926403915789) (lf 59926403915789)) (lf 48934106488855) (lf 1711431637323710524) (lf 9371702681051725103134))) (node (node (node (lf 900812294115631238) (lf 1130537656016338952) (lf 900812294115631238) (lf 900812294115631238)) (lf 35737953542185) (lf 1892581) (lf 3342667)) (node (node (lf 14161207443) (lf 138004547862598) (lf 14161207443) (lf 14161207443)) (lf 112713432342661) (lf 1080992018976014504) (lf 6420178585559972954128)) (node (node (lf 10847144912192706764806) (lf 140747018469390) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 8707854107422429315212) (lf 140753663525096) (lf 105565196386356)) (node (node (lf 11142328850567594852366) (lf 972878680487936056) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1777753) (lf 141304291786976) (lf 94569274638376)))) (node (node (node (node (lf 4630585349) (lf 7527172396562072010796) (lf 4630585349) (lf 4630585349)) (node (lf 31339638464533) (lf 140750642348100) (lf 31339638464533) (lf 31339638464533)) (lf 2056415) (lf 3490065)) (node (node (lf 95117487743109) (lf 1130494776001740822) (lf 95117487743109) (lf 95117487743109)) (lf 2056363) (lf 15638241445) (lf 3178857)) (node (node (lf 118208171532423) (lf 90169080578056) (lf 118208171532423) (lf 118208171532423)) (lf 57729796874311) (lf 132507057873069) (lf 9371900831738748370960)) (node (node (lf 57727112241161) (lf 1153012775078117412) (lf 57727112241161) (lf 57727112241161)) (lf 14430150867) (lf 1103514964915290292) (lf 1572928))) (node (node (node (lf 13221798021) (lf 109963242962996) (lf 13221798021) (lf 13221798021)) (node (lf 31339772698647) (lf 140753863868496) (lf 31339772698647) (lf 31339772698647)) (lf 1826911) (lf 3375405)) (node (node (lf 10671497359) (lf 137999850012710) (lf 10671497359) (lf 10671497359)) (lf 8523341871) (lf 7986798631) (lf 3187075)) (node (node (lf 10551960982613777399822) (lf 17180983304) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 119310502109321) (lf 132507192090799) (lf 98967321215016)) (node (node (lf 8560118005452542083208) (lf 9002839861568947552294) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 134704738771093) (lf 1144050111280365782) (lf 1736788))) (node (node (node (lf 9740205138888510980100) (lf 8855392030659290234956) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 135802505322663) (lf 1843297) (lf 3522881)) (node (node (lf 1225023080250851340) (lf 138001057890360) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 175926223028284) (lf 13282160193960214593576) (lf 94567664025616)) (node (node (lf 99517413531813) (lf 1153049057083326472) (lf 99517413531813) (lf 99517413531813)) (lf 15772246155) (lf 62129856913489) (lf 1409068)) (node (node (lf 95119232770189) (lf 14496235590) (lf 95119232770189) (lf 95119232770189)) (lf 103367511432038939215151126) (lf 1720444884026638398) (lf 7822203200455068467230))) (node (node (node (lf 11476770955) (lf 16845471756) (lf 11476770955) (lf 11476770955)) (lf 106115288719529) (lf 1990887) (lf 3178833)) (node (node (lf 14295408787) (lf 138003205521488) (lf 14295408787) (lf 14295408787)) (lf 125908377247941) (lf 15906726059) (lf 9371657637358869921808)) (node (node (lf 100616656707719) (lf 10066903062) (lf 100616656707719) (lf 100616656707719)) (lf 14899822734) (lf 16443662515) (lf 117659824472116)) (node (node (lf 855780147877691534) (lf 1062950674377605176) (lf 855780147877691534) (lf 855780147877691534)) (lf 119311441764553) (lf 141303352131776) (lf 7379517376979811090472))))) (node (node (node (node (node (lf 1106053) (lf 8855337967672552390696) (lf 1106053) (lf 1106053)) (node (lf 3691421747) (lf 9076770962947600744504) (lf 3691421747) (lf 3691421747)) (lf 123159866687688) (lf 3375365)) (node (node (lf 42332338626571) (lf 1130485979774369812) (lf 42332338626571) (lf 42332338626571)) (lf 105565532881064) (lf 7852597349) (lf 3490139)) (node (node (lf 954862087049461892) (lf 1130538760896692312) (lf 954862087049461892) (lf 954862087049461892)) (lf 1026937276696404100) (lf 7584194667) (lf 9371720687753653223440)) (node (node (lf 819750800968704134) (lf 7969822184643240591382) (lf 819750800968704134) (lf 819750800968704134)) (lf 53331750395977) (lf 2007157) (lf 112162400469046))) (node (node (node (lf 4630814725) (lf 7822239238048180518958) (lf 4630814725) (lf 4630814725)) (node (lf 99517816152213) (lf 17180524614) (lf 99517816152213) (lf 99517816152213)) (lf 6510321749) (lf 3359007)) (node (node (lf 13758472325) (lf 1130537656955863062) (lf 13758472325) (lf 13758472325)) (lf 499765) (lf 16443547813) (lf 3309935)) (node (node (lf 963870386419851410) (lf 6789149491433807593480) (lf 963870386419851410) (lf 963870386419851410)) (lf 48933703852101) (lf 130307497500845) (lf 98966650126366)) (node (node (lf 101716168335525) (lf 17181212708) (lf 101716168335525) (lf 101716168335525)) (lf 16309182611) (lf 69826975162455) (lf 131954818023496))) (node (node (node (lf 2617434119) (lf 7896161332227578953792) (lf 2617434119) (lf 2617434119)) (lf 93696104730989123407855654) (lf 6376054815) (lf 3359023)) (node (node (lf 96217938911367) (lf 16845832248) (lf 96217938911367) (lf 96217938911367)) (lf 17114341567) (lf 15638257831) (lf 3473789)) (node (node (lf 1302673) (lf 7969876220142187741192) (lf 1302673) (lf 1302673)) (lf 127556839309448) (lf 16175194287) (lf 131952670539816)) (node (node (lf 11745468587) (lf 140748629082150) (lf 11745468587) (lf 11745468587)) (lf 9003002018649834406036) (lf 9372058511608756486326) (lf 131956428636256))) (node (node (node (lf 110510650499207) (lf 139652204838996) (lf 110510650499207) (lf 110510650499207)) (lf 9076626847213796245654) (lf 1585320401323098192) (lf 3293509)) (node (node (lf 79724123619464) (lf 138001863196740) (lf 79724123619464) (lf 79724123619464)) (lf 17248559289) (lf 132506789388457) (lf 109960827043856)) (node (node (lf 99517413499013) (lf 9395896332) (lf 99517413499013) (lf 99517413499013)) (lf 112713566560397) (lf 141303419363565) (lf 112161863598126)) (node (node (lf 129753983303844) (lf 15570108496) (lf 129753983303844) (lf 129753983303844)) (lf 135804116164759) (lf 9445881521099734106302) (lf 8855355976573503766558)))) (node (node (node (node (lf 1204359) (lf 8855355982071061905448) (lf 1204359) (lf 1204359)) (node (lf 12282388627) (lf 1153055657374416952) (lf 12282388627) (lf 12282388627)) (lf 12765570287955020955674) (lf 3547567)) (node (node (lf 9731940491) (lf 1130504671472320532) (lf 9731940491) (lf 9731940491)) (lf 417835) (lf 7315693605) (lf 3473761)) (node (node (lf 47832447049751) (lf 1130538762775740532) (lf 47832447049751) (lf 47832447049751)) (lf 12027736550504451858438) (lf 7584194637) (lf 7527172381168909221904)) (node (node (lf 1035927981531652230) (lf 140747555340310) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 62128917192777) (lf 7852433461) (lf 139650191573046))) (node (node (node (lf 11074084997) (lf 8855355985369596788782) (lf 11074084997) (lf 11074084997)) (node (lf 134702322458773) (lf 140753863868486) (lf 134702322458773) (lf 134702322458773)) (lf 761933) (lf 3195173)) (node (node (lf 1171471) (lf 137999715713060) (lf 1171471) (lf 1171471)) (lf 4362592303) (lf 7986815079) (lf 3195253)) (node (node (lf 1220749) (lf 1153012773199069192) (lf 1220749) (lf 1220749)) (lf 48933166948361) (lf 1067481769849749676) (lf 112160789856286)) (node (node (lf 101716168319113) (lf 101166210285606) (lf 101716168319113) (lf 101716168319113)) (lf 48933972254741) (lf 140204310421719) (lf 117661435084876))) (node (node (node (lf 10134560903) (lf 9371909865326282195008) (lf 10134560903) (lf 10134560903)) (lf 105015777091751) (lf 17114603743) (lf 3178809)) (node (node (lf 6420178585566483398790) (lf 16846094424) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 12819226783) (lf 1108016365787996326) (lf 3383707)) (node (node (lf 1843345) (lf 1044909887320539144) (lf 1843345) (lf 1843345)) (lf 1663051) (lf 17114718439) (lf 98967589650476)) (node (node (lf 15772016811) (lf 127555697705016) (lf 15772016811) (lf 15772016811)) (lf 1761367) (lf 208914994790492) (lf 139654083887216))) (node (node (node (lf 756683911430455428) (lf 137997836746760) (lf 756683911430455428) (lf 756683911430455428)) (lf 35737953558581) (lf 1153045214564942040) (lf 3293511)) (node (node (lf 12013707411) (lf 16844980294) (lf 12013707411) (lf 12013707411)) (lf 11953940565910847266820) (lf 1080992019110461608) (lf 131951059927056)) (node (node (lf 1368103) (lf 101164599672846) (lf 1368103) (lf 1368103)) (lf 990904631520952460) (lf 132507124990184) (lf 1425454)) (node (node (lf 1433647) (lf 17181638744) (lf 1433647) (lf 1433647)) (lf 1108004270019068054) (lf 141304358904033) (lf 117658348077086)))) (node (node (node (node (lf 872488965) (lf 139649252048936) (lf 872488965) (lf 872488965)) (node (lf 1482805) (lf 140750642266180) (lf 1482805) (lf 1482805)) (lf 2056413) (lf 3293449)) (node (node (lf 13758472331) (lf 1130538756333289492) (lf 13758472331) (lf 13758472331)) (lf 2056383) (lf 15906709733) (lf 3195235)) (node (node (lf 118208171532435) (lf 675614715594063880) (lf 118208171532435) (lf 118208171532435)) (lf 57729259987013) (lf 7315693613) (lf 112159850332176)) (node (node (lf 57727112241189) (lf 6789149506826970382372) (lf 57727112241189) (lf 57727112241189)) (lf 12396644407632368042000) (lf 134706416615636) (lf 117660629778496))) (node (node (node (lf 13221601413) (lf 105565196386356) (lf 13221601413) (lf 13221601413)) (node (lf 1098977826827436180) (lf 140751984590928) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 14832804045) (lf 3260711)) (node (node (lf 9731956875) (lf 16845684774) (lf 9731956875) (lf 9731956875)) (lf 4228309023) (lf 7449927751) (lf 3277175)) (node (node (lf 10551816850382935736334) (lf 9127460872) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 57729796874249) (lf 13503584177088541573222) (lf 1294366)) (node (node (lf 828755251310133384) (lf 17181229094) (lf 828755251310133384) (lf 828755251310133384)) (lf 117112149942421) (lf 140204310323383) (lf 139651667968076))) (node (node (node (lf 11208417415) (lf 117661166649416) (lf 11208417415) (lf 11208417415)) (lf 135801968418983) (lf 2089183) (lf 3375425)) (node (node (lf 44531361898505) (lf 16846323828) (lf 44531361898505) (lf 44531361898505)) (lf 1441187619047702584) (lf 108807456308923179341512744) (lf 3506559)) (node (node (lf 10773348923201055662084) (lf 140746615816200) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 13758980235) (lf 9372026984762366017710) (lf 112161729380396)) (node (node (lf 11068532857727317475340) (lf 118760409858116) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 65426915254295) (lf 2089087) (lf 94568603549726))) (node (node (node (lf 900812294115631236) (lf 1130484879725854732) (lf 900812294115631236) (lf 900812294115631236)) (lf 1405154423445291048) (lf 1925349) (lf 3391821)) (node (node (lf 14161436819) (lf 138005084799046) (lf 14161436819) (lf 14161436819)) (lf 125908377215173) (lf 7449976939) (lf 6715326490739862650896)) (node (node (lf 100617059377319) (lf 972858889278717972) (lf 100617059377319) (lf 100617059377319)) (lf 1062970472097415308) (lf 7986913395) (lf 109963242962996)) (node (node (lf 96218744414351) (lf 1098979471933358136) (lf 96218744414351) (lf 96218744414351)) (lf 53332287348821) (lf 141304291786944) (lf 9371729708147047514152)))) (node (node (node (node (lf 2483134469) (lf 8265042159511796252716) (lf 2483134469) (lf 2483134469)) (node (lf 64325255864357) (lf 8560262135479863541828) (lf 64325255864357) (lf 64325255864357)) (lf 1728715) (lf 3522833)) (node (node (lf 11611021453) (lf 16845553686) (lf 11611021453) (lf 11611021453)) (lf 137451705614506) (lf 16443613413) (lf 3211625)) (node (node (lf 118209782210711) (lf 6789140484234552836104) (lf 118209782210711) (lf 118209782210711)) (lf 44535120453641) (lf 130307900154029) (lf 131951059927056)) (node (node (lf 31338833158153) (lf 101166076067876) (lf 31338833158153) (lf 31338833158153)) (lf 16309199059) (lf 1103514964915290292) (lf 139650862661696))) (node (node (node (lf 1543577607) (lf 9371846808334429126708) (lf 1543577607) (lf 1543577607)) (node (lf 65424767508519) (lf 140753998102608) (lf 65424767508519) (lf 65424767508519)) (lf 6510338135) (lf 3391789)) (node (node (lf 11745239183) (lf 1130533259983028262) (lf 11745239183) (lf 11745239183)) (lf 8523341855) (lf 6912794663) (lf 3219847)) (node (node (lf 10671546511) (lf 8560117987306438590472) (lf 10671546511) (lf 10671546511)) (lf 128106595131529) (lf 16175194343) (lf 100066832859176)) (node (node (lf 1044936279962468488) (lf 1153022670817132582) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 121510330671253) (lf 1144050111280365750) (lf 139652204838996))) (node (node (node (lf 79791760605864921497911300) (lf 131955086458956) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 135801968320663) (lf 12986944728738600517712) (lf 3547567)) (node (node (lf 79724190736521) (lf 138001057972280) (lf 79724190736521) (lf 79724190736521)) (lf 175926223028280) (lf 132506789404873) (lf 95667175669776)) (node (node (lf 95119098552453) (lf 1153056753664835592) (lf 95119098552453) (lf 95119098552453)) (lf 1679437) (lf 62129722695761) (lf 139649520484396)) (node (node (lf 130303739125925) (lf 15570108486) (lf 130303739125925) (lf 130303739125925)) (lf 135804250415315) (lf 14093884494345342271550) (lf 95668115193886))) (node (node (node (lf 11476787339) (lf 1130504670935449612) (lf 11476787339) (lf 11476787339)) (lf 106115288703145) (lf 1990891) (lf 3244369)) (node (node (lf 117110136283283) (lf 138004279394384) (lf 117110136283283) (lf 117110136283283)) (lf 117111747289221) (lf 16040943819) (lf 7379454313390888255504)) (node (node (lf 127005875314855) (lf 118757322850326) (lf 127005875314855) (lf 127005875314855)) (lf 15973564558) (lf 16577880275) (lf 131953475846196)) (node (node (lf 1071961176664260774) (lf 1071957873766563896) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 123709622509769) (lf 3195139) (lf 100066832859176))))))
set_option maxRecDepth 524288 in
private def p19528 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2dee018834286d312841b44a5f8592297a5bcc217020d2d5e0cd8b568497092c14f4b7385ce054a122c35306e5044e2bb83db048a044a593c4510b3518962648b7284d300c419e826884bb12c412e44bd83362c9a089c1130b5a12f43124a8f84be2a3a59fcb3f09ad2dde20f83f296eb13340c443bf86a60dea1dbc3bf076d2d5e2598b568ce312c43384b738bc216f25b8c05704be2c125b7c49f14e92db6258830c803300640304b6b818a004a187c3d5061d2da62588b4096cf29ac58e4ab98aaa2ae235fc4f70d2f14e423986a30d7e1a5a592c04716492d9621b83c6957f110455f46b387f61ef21c1c4b50d65018e110806286ff0d4c212427786fe106c1c14063833208fc13b80628c47010c075824507b6188c5a64b4b805a01ca358c49b169518ee31d85910caa1ac2092c13f02492d8e071807096970eec5a546518d9e194414846b389ee16b403286b296c311342374b5f8af216f25aec02d00e10f36016806e87930f2420983cc96a7012c5a94b5b883e106c1f44b598056039403746bd8056039403846218d7a18825abc23d02e92d5620f83e886d300dc1b44b53897618e40314b3386a60e0257bc49b09dd1ae61228b33169a18e631c866e86d30dac182436786d20d9c21243f188a2109212ec3f10c75095e12b825d053d12f632a86b880cb1afc34b847280c712f457b400180c600040324b51803a0bba59ecb3d0a512d3e0e7829e969700ec5a54b4d897e05d25a5c33b060d12ee25d83d3061d2d262368406964f08f41108277164d06f60de87408c731a2431c4b47899217845808b4588fe155a5a1cb3f09b12d061868b3f95b61a7259ec47f0b2d2cee24883ad05dd19c630c83f18caa19c418643ef87de10641f84b398af212942404b37894a0ee456f4b35803a0182599c4bb07b60c3a598cb1d00861a8403086178d12185a134c04f00e5099e133829304d12cbe01580df160d2cb624c84f09657165c106853095d308fc0cd817515d2136a594c00702492c9e259804702e92c96075823d02ea188e08986370d4a188a53bc45107d1179622b85430bc904ae1688a76824f04ac007812684eb09d43c045a18562110c563459b86a60df2298c5a108f2166a296c53108ee14b2591c43306ed2c862178089159a14640ec86418d8e1ab43204b1f87060dec04080ce8c8b197c3224b1d896213621dbc3b708492c6e2bc8598963315e42528598962f0454079823705010946128824d053d2c561648260962703b40924b1188ea2c3e23b85568c9319240fa401f803e07540ab4b0d8af22c02585c10504692c2603d80ce960f01ec05645c58b9217e22e0c5c108fa1712582c4cd031d2c0e1618a7e8c9b1b4c35d864c960313242f085be95ff11e41d38309087203f41e34afd8b7e16f412f83ea8d5f0e7c2c2466d8cda1afc3574afb8392004a57cc5e10aad2b9e0218ae695ef08fc0ba4af5897e0c32579c04b061d2bc6104829e95df132c2404aed889a0df2575c04d15a92ba636c869c8d031a24340467d95b619f2573c30d00be19ae33586bd0c252b9619b831d10d92b8e0e381fc95c3238c10e889495bf0cf4018830695bb0cec27646c3898613ba304c6c30c121a3423045cf8856173a56dc6bd0cd52b66027807095af1bb4371810f0db515ee2e5857a8c9f122419482ec8af715ec212463589120cb426c427784ee18d435e864e95ab071c03f80ce95a7116c16985ea958f2b1c2304ad1886e0bc41b74acf8b92114c2dc85e895570abc5554acd855214642e94acb854a10ac21f8ac988c62b1e16e8ac58d221a4c32d46a9885e143c3544ac3858e17aa03bc02f094e08b40d7816c80eb01dc00380748c03013c03a430380760c0a2ffc0050c0217fa560c3e708492afe2318abd8bba2aee366868a95730b442f64ab789360c0255ac07f03ee033a559c211053d2ac621b8372955f08241314aa9827e2aa40674aad8076041a555c2a505b92aa60088124954f095414f45ed8b9217b2552c03d00252a8e1ce8424954310dc2124a9f838e079254ec62f0d3d2a6e254803d06092a6609f81230022033a317c6bf0c5d2a5e2bc85c28c6703bc14f46058c0a18ca54ac43314f52a160af80128c4f2a143134a938a66080a308c6270c221a2c2314a918b92063c26584cd0bd92a3e266818c951b03cc0914a8b81da048a544c555150f03341014a858d9e1a2a541c10301fa004a540c0cd14ff071c1014a7d886e0f1253dc35306dd29e6538846294ef172422b85550bd529d62bc859694e710cc1b746638d7e198a341c6cf0d0518fe362863e94e3294c3464a6f8e72199e0a4879e8c63199c344863094db071c1ee45e78b92179a535c6630d7e1a7a534c4f90a55299e0e381fe94cb071c293816103cd13d623a85be89e713cc23a84f48d5713242df460b8c161aaa531c6cd0d8129860e381e88c3b296c16c460d8c1a18721eec15d03c90e6e1cd83dc94bf082452ec1c7053d296e529865894b312941834a578c5a1b6635e86348dab1b6432ec2d90c1f183c32e46498bba1b5435686488c8f1b3c3234a5581da004a354c5610ba61aa4529c6c50d85294609682b105ba04f4527c657149b1b3c3134a4b8dae18ae349862a8d9b1b3c3664a4985ba0b8636686cf0cad0b7e170828905bd119e0968443056204ea232c46708161192523c35906f5) (ReplayFast.packedGroup 6 0x319620b813298c7047c598446f886611ba630c44308c62afc3458533149a2c0c057813c98bf118455dcabb0bb50e6e1fb839a80930b240244c5d88b60b4c2f44c5b8a862b4a62cc29902ba079a354c1ff040601ec3544929925208ca62bc0551609315601d83b717cd314e22e815298a3184409e45e785a215142f34c4f81f62bea56ec2d315b930e624f8c388d230074244869086ef198c3178376972700ec5c94c4d804e12541774c4b886e0d4c1f84b3d893e2cf2624c04b0959311e013849502ad2d065a0864e85db12241764c4589f217842b3855694f329e42e94c4380aa0df2620c0350946078c0b54c3f809a0df252bca5702ad29ae224813c89a7134c5358020987b293c16d4c3b899209aa25bc31f096d2f3e2248bce987313e45774c37895e136261ac16703c90186021819f00c11a9e23d852e8cdf19bc3534c338886076a618c4c7031530be1fd87128a37146c290848085b310ac16c4c2d819a2c5a27fc5cd09fe1092615c117023a004a614c3ef07e60e742044c27873a0ff41e2484f887e11044274c2186a630841b64c2588ca037430fc61f0d29308e26f8342984312945748307183f029c099428b883e106c1f641db827a189c23041d783b60a2c0eb43858d9a293415f8c0d027a14cc057838496ef11445bb838497fb05dc100420585462ff2100c205052a080260ec17704cd306e2f78c178a8a305a60ccb4303fd305e16885ea982b0b842ed4c13838a1a22608c3a501f1303e02a8186981b0afc22485dc9817114c5614c0986b6020a5a2c47d1689301e21785d2980b05e40c08282980715fc1d44c018b0203ba549c0af15252ffe22b8ac297fb07140ec45d58a3210bc2ea4acd885e2b325fdc35b016e020a5fcc18116292fde2d885b717eb148c28e848097e70acc2ed4bf1854e163c2e84beb82ba082c118409d813a2faa5f7c1c7017e1554168820297db14d42ee4beb8122004a5f4c20904692f9e250830697cb05f413042d985b22f8e52d85d28c9b19342ed4be18312153c13b4bdf899606225eec54505a207fc02a820297b70e8407c4bd9832a26d25ebc1e5094605b25eac5050ba52f4e1ce83ea848f05c412346a980aa004a1c6c38d0d512f4629280a303d12f3e15f85db1677292c09e497b846e24a614c81e6922f0a540f346c78b56176a33bc6c70cee0d9248ac1e5039614a2318c1090b460992024c17703f9011e31880470096012448a40478c6224a402389168c6300fc020804312f5124e01384930c622cea248c05314a903be077821483f701540fd43b38766124235bc0550d6d18d62598634979b00d40b54b3f89522cfa1bbc49506ed2f2e254803d06112f260e8829e967f00f418344ad895a2cfa574c03b15d12ed60d58bb4978f08ac0b64493843e124a573c49505d9124e2498158896f12dc00b80d915cd2f161aa850297870824132466b80ae2ed202ec4b70086005c06c830d0cd601725e0c4a702d92a76013831702b22a7458e4bbf84120b241324bbd805e01ca5ddc49d02d50fc61ce83f0875f009c24a83af043a19a43028158875f0ebc17744dd898613725dcc02f00e12ede01781ec976b131c24e818d031605b452f816a976712a40b64bb1895205aa5d7c45116652eb6017806e975701340384b7981be01ba1bbc02705de05641d58b78803301040ce801886e30dc420a8376975314942b74b6789122d9c01041fb83f62e9e265818e8d6f07ec35b4ba5874e160407c430f80920c3a5d1c14b0e6d2e3e0f084fd171d2e8616082e88c0f1184303868c973f08241184b9d899a062a5cdc12f04712e662b38276972f073c2404b958832107c1c04b9387820c225c8c459028914062808b8f80fa07425c6c4c3092e15942774b8b95ea19f41cb4b8986a60db25c3c2cd053d2e16027806e970712841844b57808e2d5a59fc30d0aba2cfa5c0c2410f130f5c3c44b7f8af218925acc35315a103fe07f80f88c9f121c26c40218042193a248c49105dd2cc622c82cb02892c86018849b06092c5e2a3827695ff13142784639847a18e235cc20b01f113762b484ec89b71ae44cf447189ba11c426d4afd89420912574c3c114b12b7622d814495530d5c04148af915e109254cc29904d51b3e1ad83808c732bd431c86ae8c9f0d8c32746c58832107c1be46bb811e004a35cc9a50336265235bc4cb03151ad620886a48d5b11342cd46a5882a0df234dc0ed162d1a662668afc8d2712cc5744691864a2cc2344c2a916411a1e0058afe8d0b014c54c467f80a62aa2031c04100c519e602586b88cbf126c56e4137825a04da09ec12d027904ee096813a827304b409c461f8cbe187a207c693081d19563498690800b1954002461b8caa186a30cc6550c3119be344866e8cef1ab433c44c18d761302303c6c50c0d0a4636282908ceb1b1433b464b8d9e192a339c6a50d6d180e35a86028ca71ad433f44c18d361302239c69908e5103e343840e8c0f1a1420743518cea0d42301c67306a10a4632982908053181c01440058c0600125a6c04f16b11abe0258b4c891f172c357401f891e007a2f2c5c90bc92bd60258af4958717245614ab580aa2ad22c2c5cb0b0917a62e485e88bd717242f545038b9a140a547c057151d2ae622b8ab8959f0b345674ad38b922b4a5a1c299052a098a185c4b116860c2a5bec5470ae5)) (q (ReplayFast.packedGroup 6 0x5aa665c48109c215ba5a7c5cd169d154e0fc82628a9b15342a98480823710dc17883c2822b046c08a80129547172c6654967806600d411c418d840607f4265818c922710dc55149119222244c06980d712cd36160158132983f10ec60f4d8388b60efa6c0c4eb0ae50f361e68971026513d62bc84f50b2d35fe1ce83cb078e0ff41b44d7d874a10920b1c10102c535ee15182dc9af335d45e682309aef1b141f9463188920afc52686cd0c6135d611884a7046935ce22b8543077d35c62d183f297cb0b2c5f24ca38412328a64ac105161608e41068c949adf06e40e08051031d35b62518a689a570acc16e464780a6048a320c04d00dd175621b836c887b0aa42ea8641192507d615d8a4d0c8e04f40fa843d1a5535ae163860c9ad313342df4d3d858e17c41744bc9834226d2496c2c71a79249e211808106b22f2248dc927123606844964d67894a0db26afc421082e0f1269ec5f10c192f662618d3c932b26544d28bd9127526566af819d034626526b2c11b022a2bea648c04d00a207f2114cc91053208a40f34917922e0ba26b1c4c907e5358649e89b7032a269a6afc91d032e24926aec309179600dc0f24d5b82ce34726acc4cb0aad355e26384ee9aab02540414d538a6630326a8cbf519b7336c2404d4f86a634e2525c2bf0892292c6064d4d8b9617342404d4b8aaa2ae42668cce9a9304bc0f24d47841209820efc1df053d25c6015806e92c307cc5c849139226258406c89709a8b15a413b4d4390d2231c0d288d09223244c48880d5126d350602781229a7f13842404d3d898a17b269dcad5161207a269cc45106f534de14c81e499d711446754d35899a01540c54d33809a01bc698c009019d34be1d484249a5b111c15f86c7021e292a4cec227053d24be4df892f033e2672695c5330bd5348e0528d229a53014c56a4d27898e07fa692c00b0251348e097809519b208c2690c1c1037201445824d1f83722e9e0288ba697cb046c5f24ca5994a1b2a543c1c7150d32262918c88950f0b3c5434d1d814a0792657c439195d346e22882cd0b72335a689cbdf1a25346602b8b769a2f02ac6724d158d8a0faa689cc0f04ed344622d82d319cd343e14c82369a1b0a942e84cd78a8617b2648cc91053d2a1e2a38a86999314cc66445df8b4614cc2ef4205840a0a8c31f8cd6839f073c66d4ceb99a60faa0b1c163046133a6168855103fe13346584ce799d2339c658460d8a861832664c0af166531b6149829918d9292e525813a8c6331d4318813a88b311642a38cc899af196416e4cc9819a2cca549cc0d152629aa540c555150131ce14982308ca317340e5829e826f04b45268647026e194232ec4491991192e639865c8c8702ac66b460d88ae17aa06ec0dd0c1a190a0f9c0c919d505c6325864702e209cc0f94d0b857604f2684ca530ba52dae0658b6a9a0f082c52e40c1818e0302654c9c7131e08f45014ba5841603ec07c8235174a0e842cb4c1f8202307a4b7c96f181e26ba5f0c0b1057632a2147cc0f17c1091e20a813283e7091c14781f29a0b2c240038b069a070f1c2c385d0992307746484d018a4605a40f54cff80ae062a67ec597046933ee07d8101002533e6066827699ef0a640ff4cb7886e32da67aca4f05b933ce178837099e3161c5854cef89f2079a676c299044e0792675c0c3002533a65b88a9100aa2b72673c1fb1522015c0a24ce588760912671c2cd08ae17a2670c29904650306060801299bf08cc11a803902d52a061688a8099bb041421c813303c608e266dc3590a0533661058012993729741068480848710dc1788c9b078504de0f98243026d335e21d8132995716dc6554cd588ae0efa669c41f06f5334621d836c999f07fc6668202972f082416885c90b6e16c45cb829e999b01540c64bf78a86115c1668bf70bd9332e106829e999302c409e4cc788f211d42e14cc5887204ca661c29f03961202660c057152132fe01b8308997b00440944cbb8afe120265cc051030d32de178836c996b01fc0e84c99886e3262659c1e7044b089414f4cb188b60b4c2f64caf820a04ca656c551090132ae2d88480994310dc6504c938a32324a5e2c1cb17891876156861c9953111c09e4ca7815607a2344c2a5159a1a24365828d194b183c16e4ca385960a7a650c2f11711327e0878447027532760ae8c59046d326e20f836c993304140558132980f143c603416582ca070264bc1cd009132560b28480992702240ec4c91825e08c2647c53b0a7e1202646c15d0381322e2288380991305a4643c1c703cd14f629e85410901312618e8c4885b30a9416c406186460182256c31d09592a7624a8a9c96cf0c745b3466b835619aa5f6c2bd17d92bf61a98afc873710fc1cd4c85890e30da31ac19b0c69006619c801880bb0c7c02e412580a6049263ac44918e91b1e15c86c6990711345994c81889a11ba63fc43304892b9e0138ae6988b13246224bf1885a2fc21d9c025076531f60278b128bab0aa42ea4c7188b231c25c9c4a517252ec601e8bb096430cfc5904c7b88520e242314103820604ca63cc6cb18ef183c5554c75857e176a58ac17716291b1e22286c698e7112452686cd027609042ed4c71859e03340a24c6f8882118257ecafd06dd31b610586a898d705ec2a08a66958717c45614c698bfa04aa633c09f14be) (ReplayFast.packedGroup 6 0xd843d04ba985ce37da326c56b06da126c18342498c9a09225c1c2b31949268e53885d083b7076c275845d068e0d2c6fb827f03822f2c1a98d39080520a634d85f883b737ec4d181db068e15bc5d48b828fdf1fb41fb87ee83b7139426f856b1bee268c6fd845d1a2e0c241a283f5080634e420f842308a2291c21580af0d360b9c1728149177637ac64d8ddd07e6168c41481da8fab1fdc62c87d49053110462f8bcf0fb30af415c87d883b71ce422181db056e0aec41449a39bf611744d18347069615bc20184a11a720d4c18449a389ca137c2b58dfb1bd21a6c22e8df505ce0b9459580fb025e09141848345080611445238b6b08fe120233cc9a31366277449c89ed12fe065433c4dfd85ce17e26fdc45d0d3637a408081330bf20b9c6cc4de9882237a26fcc44118bd2cae0b58b2a9a1f082c6874d2f95ae25fa687c29b041a34ba66dccd919f608d25ddc56b02920b9c1728bbb15aa343a5ddcbbb165603ec67d8b6b00fe11fc66d4b2b9b0e2cac11c4df78d3637d622e85f89997164c665452f86f6291c20f84150a5e16541e540ff841603fa353c4750d4d37ce15882dc891f164c247428f80aa0a3a117cbb1078a08bc1e14df1869a0bc417b852e9bdf002400380ce9bdb12842b74da787ee168265fc28504712e1e6d3818e96ab288c519832512a50a3e22b828f173a0b342f649bb972608ca4d4cb5506f5266e2508300932f128465f493f852608da337c66f0a6d2486313813a923f17241048b8681f304fc07c491b924224fc48f81970346246a49fc921034a066c48d491f923e06744cb4921924224fc0c9819f123524fe4dd8195127d24864d4899b03322482380c391070e1c024dac7c307ee1ef2492cded135e26d40d289249bdb37b449d819b126137b60ce8199139d313e627884c9bd7014c02a8d469a1b10ac686469b8d3637926cdccd9053d30be32a846294b7296c16f471b985e1c6a6cccd2512ce2cac24f84990add360e2928d16994b0a946528d0c9a1f2a8c6a84ce793ca24e419589d6996b35ec3ae47e98fd22b343eb447f88fe32d4551469b8a86115c34d80e1017602dc67d8dea98b30aec619469b8d3617c4629482d87220e2c41648038716200a627c3f710912f6e04f8152974b04cc009841301f12dbe22182b103b51a6e34d8de48d9f1f0c1fc87a88af308d42bc8cfc8d37360c6f686cf0d36150c658813f1b32331c5d281f28d37150c34d810504ee04fc0f9820b17b51a6e22b82d31502339c2a185f1050a09dc0ae82d30a8632c42f8845716de06ec5ec856b1a1e31642bf81f301f615e434d80f896df150c65881b50ade07cc5b7820b1b351b3e6f68d830b920b4c2a18cb1041216c42db86cf053e19440648def1be2313c67ecd7519f937c668d85c905a6360c104829f1bda1b3c06481470be209b462786430f3a1bc416f865b0caa1ed4214838b08c610fc3e14def820a32bc0ee82370b2a12026f6cd830a8632c40808167020602940f28299046e2dbc0f646cf8a86115c3674d9b81f608da6c1c5431b06366c0a38ded0de136660f9820b1b31343e0f980fb1a1d37b63da86890eb9343e2a184e70ad612042cb83591a1e140a6f5c1331bd310541bd4de787220e2c3d046cf8d9e2b726f1c5431b051b3e36781149b37366c6f14de58a8609da6f1c54308ae0efc0a385f11bc532f60068cbc9bc71d4c3b186e518261e4a6efcddf02892c3e36184c3161d298e53185d294a30a945284de1894e1662698c04d1a6201c26efcdd9053d377600786469bb7125c0dc4d1d82be34726ecc2591bb1003e008800f019d32ee65d84249bb303cc6ebc581042926de0ce89b6820710e405281029bab015c5464dd3832e255232ec2bd0cb936ce1648db29ba300e40f24dcf823e31c26e6c2a50ba50fc621c83f0994f14946534dcb88ea128c6b74a6994d213e46dc40a982be02a26e4c161037134fe2738d3e9b8f01545844dc5894614a2655c2cd08ae32ac2a485ec9b8714140f6457d8afa1662655c457090232ac2a785ec815302a40f24dc18b060e9410a4dbf82ee0b2453346d585661b526dec3a70b0925ae49e896b01b227a26ddc5cb04260a7a549ca4d0d9a2a4a6dcc4750aad3426275857499ef15e42df427d858209f41744c1d8aaa07fa2a9c1770092080414c855298330b240bb827d183a18ac36b8c75181a168c2998c18983b09f415f844914d604ec05781091b720122205caab14a219642058d08827304e40848c1d162a178467b4db985322c526dbc0351b6b12740b64db3949a1b343188299152536c624e81ec9b5f0ab416d4d4b8586352a549c2bf1525352e0e38d4a993f0adc64f4d4b9a9615545334bb3807a2eca6d5c4990b312f0601a8bc09a4b00d4019823095130b3c5444cad8a9632b2056cdab1a4a02b26d6c2c305d136ae0068007015936a622482bf027529ae15f8a6a9b4f137c1a34cd58aaa33526d2c5471665368e22d80cd1b430d4c2aa83809b3f073404b8aa89b3b127424c82389a2b114468a4d9b8a8a33e206ac97312d603544f44d9981f630426cbc533015e08026cac3fd073a29f61788a7c9b2717e446d452b893e14aa6c8c4cd0b85363e06081448dab1b542ee45538bc2154a6c6c1cd1811362e65781051af12cee60682bf08922cea665c56b09ce073c6654d89834624c26c3c2311aea))) (q (q (ReplayFast.packedGroup 6 0x26ce1a98aa0936308b45e0492f809e2d2a491c92f0332064c49146d984761b6435749a9897e2bca38ac2b3088a305438c471388821c4c5f9471193521c441c3871493530e441c588528e031104380470f871e0e4c3874997852a0ba24bbc43502650836106854d18d9259e152851117c635ea49cc54f08ae0dea494c05518611a9e69a86a692430af46fc480392ce0cc419289d480c3006c03047f1818a3632109c2131b791f5615f8c608c4b11441be438588920e12089c04b0225173e2158a788a0731e456644fd88822af4230430788a226a2180c2a90ba101fe22e869b0bf2053403f4189898a140a0b5c49b060d05962208443087e1fc203fc80308ba054c4d8853b0a7e151c2b485670312200c03f869b08ba05941a98c1f19a2345c180810507720bf45b98239192a05aa180cb270805059617383f508ba05941048301020a2c2c6ba84fc860310241a38bcb137608c20b2c53302ca10ac2e741658a660b941808bdf031e05940068481154632340e84301924a06fc21583008b9f1894230868b0d9a173c37943018fa6110c230868b0d9a303418087d48fef02c462c46258882110c37e43c98162342a180c0b10fed062e22883ea83132484180807f12ee26c42b385470a7e265c1738c8d05ca345c1e4818b0312015c10482651a2a2dfc31286cf12522c2c5518b3f03ba24e24cdcb9319c1248603f8d4488ff2484231430180fe1a6c22e8301136217e42a385690ace0b9421c8105195e1404551899b08fe0d4c66882fd191d11fe362847e93370d3417b8c8e88ff0f1c1e28595006e0c12180c9b10ace14cc23f88030d36265c4d9842b06021cdc3e8899b057e2afa4d9c353087630841b68245167e2e6a180c30113d5265e4d8856906950dae1b58996936301fc13b499b9bce1b9c1fd83870f5926360d18195138925de4018c5288ff200c23f496793b20c644ef493587f60fe43dc49338902072c6a847e58fca1e3e4a3878f12b1249e49d8933062e24d220ac41f082a0f1a389cc2f0dad1c0655d84628dff0d4c66846f788822fca353ca8f16622dd233cc35b06f9193622082b305462b2231cc44105662b22311c465158a0b7a23fc45d16e501fe03f856908fe37dc1738c8d0d6e32341e445cf981a177437a82b50ded14be492830289fb164c240447f975201fc29d853f0a8e15a46fb82e508fe12040b286b7079324943a44229868e0bcc24041ff97960d1a0edc995044a2344434819d116d073e1598abe80ff01fc5d4845d039e1a6c2fc81db01960b0c0e381ff195e040c11481e31a4508a62b781e705fe2ed20edc45d00fe073c34d85f905ca2ea40ed856b191a14942828803195e337458485870b26014c02a8deb17ea249426785c119d60fd41fe830308ca1a3452985ce83b7073c03f8803175215bc6f482ff1a2e117434d85f91a76014c6f782e5195e08a40ed42ff883a108c1bd41db820a3674657897b161632740ee820d1aa2137c18283c90796106432641cf975201fc34d845d039e0bfc65780c5019615bc2fc82e503b614bc1a984fd05e20d1a297c6a7160e349401a81c10e25076e6578439020a076c1b483c508320e840098c1f0a5d0bfe22e807f039e200c2b78105087232bc682836b06a60dec1a3841908a2101c1e241cf8d3601fc4018ba90ad6073c1a98437048a175403d82ff05e2041431180cb19b2336c6658d8a8c4711742fc82e506f62c24228805300aa37ac5a486cf0b8219e40c88639144626344bb8a3512a6188c4e146399a5e26cc4bf89cd13ba0e4431c46798d9e2ec44f285c10d9e34bc1c88678839f117434d807f0ad617e41728ba90dfe073c0828caf1b3a1c0458385931a4a120414c8d268e270a641048cce8dff01fc4018d05195d19365a48aff185113f669c840681ff0e8407f448f841a123a0edc34d1be20be42e684fd1b3501fe03f8d83100637dc17382e5085601fc0ed869b0c9a2b5455186ff1ab60314644859719b51bfe22e8df710061a6c0ed842b05ce193420483011612033c04089391a721b3a326c45d081202bc029864d19d61b3a326c9e50dfe19341c38712900705246fb4307806e0c1a3f2c71b143e0c64514478f862e253238dc3250662284a38cc2a51a551c064b38b068df333ec66c8ba48c9b1be432687188dff0e441c587e510aa193615f8c328a07334c1f943038e02200c37f430195360c0418184a5047105ee4e58937033226c203fc1db02f61b3c22883bf02f6117434d85f902921cdc22182e503b61c6c4eb8ba9015e379c21584630d161a345268a5314d604f414482b70ba6141403f878e82f72ea44eb845d03b6102434d899b183e0d4c21d864d0ade06fc5f380550bf229ec1728149025e2c2455a817702f62a8c2df8cfd151a0fbc5dd426389c2063a03fc56f09ce13841048deb00fe03140bb826319f615e203fc47f0902249c067807f0a05275e5d481db015e1a6c55b899b0e36379c22e85f90856052439b844308c61a2c3468a4d14a629ac09e8289056e174c282856f13ae08243c74ab7983e0d4c21d864d0ade14845f38b2b025e29ea4cdc45d1752076c2048c5f156e266c49c4ab78ade2adc49c4c5f9b322c1a4ebc96909e2337c23e859692d3126424e8232927327944eb8ce7127225a41b180d90e1d2eee4bf89ed19ce27741ed87a493d727944f589d719ce) (ReplayFast.packedGroup 6 0x76e00b802103b60cfc46841db8042005c00e803d0846107402fcc3f00e5005e46585cd0042172c25482ed002d017623685c4802f21a425380170ab208d404388d308e20d7c45b85590b92236c5c5801988ba17d200bc2350042275c00e80170032234c4688c41098621f402e88d480330db44394017803221a4268802113ae133c11a801d1766021c2e4804303b60d8c24484a700be005c12f44a7846a007406c825e8913184c36c867286c708d400e88bf1182310425b887a803321a445b801d00422ecc26881db0086275c264808711b21a4c00c88c6846b0d8c434801d00422ec4282829d03d2008400e803d0846107411a837c890b0e2c42f43c187d617021dec19b16a50d8e28283630042275c1b680210952172c647856e86c70d8c02d85050042275c1e0848506da0ef2242c55b11a2130c46a43c186c6016c28284d10abe0ef61a580210952021c00e8423082e108454d8b3f100e0dcc6a189b1045a2d921ccc22d078d0d8e01089d705fe132c1b1833b095600745d980870732157c24281db09ae0ef434e439980420d8c19d88d083b7016c14e829703b6350a1b1c021167e00745d98a9b19322ec212ec3fd179508d60268b788043232c46685cd0b960bfc010849d0986120206fc0df12e10086464801d00420d841b1823512163104440423585fe23240108363078100864688235091211c417f88c9010e00740d586b704ba0084330866515b6194c256805b094e2bd41cc855f117d12b646983470abe214a244c8d105fe12241e0c423083a0df412ec01d0d6e21f445b825d003a0674434804d078112264648559010e2344258848909a5129e00e80d110d201345d643b3884610741d944718b9a37121e0c0df175901160228b6c87671adc1be436d89860bfa12ec25d11910cc62b482fe85db2bbc17f425d919a09741b08363003a097e43e8c4111a5097611a801d0e85090645b819b118d08b601c8bc6810f0c44043822d1536090412e831f063223a212ec86f062621aa120c087062208b454d886d0c76239a116c311045a2cfc11ac01d0846105c11a422d803a108c20b822d046b0dbc620836c845b08d411680870d62097a11ac22d093a0c4400e84170b920a6c21084f309e2130c1208c411b6e09742b882ed078e08d42368dfc85db021c1dc825f9196097c437831b10e1097e18f832311f90976116801d062213cc1208c410846105c1b64241803a108c20b824117620dba120c29d0a4a07a2116c22d010e193c439422d810e2b94437832511dd021e043804d03571074211837c810f0c4400e8bbc804b1e8428c8754803b232c0128869003a06ac468801d032217342e58325010e12a457785ad0aba11c2043c22d1192235c02181910b96129c12086150cc6165c1d58086847f172c2e484cd04be171a116c191064a12c40218b408457172c2e484cd0b79007645b8025003a21a2074c86f066621c200ec637003a232c192804104b9021e244833116a1007631b801d066e233200ec191047e18dc25684b3008205d411d85cb0b92232411688d7003a321446c85bf0782232a00ec489003a1a7c35086630c2e0bb45a883b300be0eac44680390456041c07485ff010e04bc43e422d8b9608b2256c637047e064400c422d845a378200cc6af13ae010446583c111ae19c400c43c1890e321446c84c911aa12b446640198952172c116859f07820ee44468019119d1abe020869d15b62db446546738c262b6c4d483cf0b81171617385c48c9f23cc18f88fe8c6f08fc0d888d0847f00940df8637047e138427187a911960c8c18f8905047a23f231dc32b11dd18de01288688b5b0c940218b68897b0ee42cb424186622cd211fc49d1a9908f62e4846d0be9044e2d588e5118a08f44544025832206a40d7802513b2193c0898a350622224c59f88930776275414d829704c217242e083cf116e231c4468b25113d044e32789d9004a0c440d781a903221e24449841d08420fcc59f8b3707560eec08988e5118a22a444b84bd121d044e14d823513aa0a5c130823f1172228446e888f11c603ac089423f93aa08fc44e88bb1116230c12083db044220d211fc23f0b5a229c44388a3090e08842bb863b0d5d16b65ab86370ce616b41ed88f7097a22422d6c23f164a20d42d6858b11291e2620e842107e60a6c14b826114f223c446e88bb114623e411e8788917b22f4475832911f922f6196833311d1193e4ec8025035e06a40c88a35062223ec4498b3f07ca0eec327489391260c7419488e6912723bc18b88e88c9f27541888b3f166e0eac465831d120627ac46f864f117a224c480823f0aee05d4110863a91f723ec51aca3514f30c8418e88fc946b23c419988ee91f70c4451a840708da23ea51ac31d119927ae243890093bf01345b149d983662342012c02503520ef2327c8bd009623ba31ac0e30d090ef645b8adb15ea232a012c1af035206cc0c886610d3a234445b88c70966193c46b84a713b2236431a88cf166e232453a848907560bbc1de8025111918d6259864f11ae173431a88c908e22ce4264855d91aa157446649d98966193c46b84d90912232459b88cf16a6232a4ebc5cd0b9612a424049d5896212cc45d42278712143c2e740ef844e03ba4e6c535157d26ee1c980b11375271615884431591270e15485110b9d26ee221842b18a1)) (q (ReplayFast.packedGroup 6 0x174072800d0379007621584410c4d003607284d100ba005c00681c1003a009467f84cb05fd009607284d100ba005c00681c1003a108c20e82970536310c013400d85fe014435e8017053a236c2e485cd003a35642b381e70a66007c00683f5082e09140ea8819103a208421782bd09fa11b440f401f8d76039200ec01d07660bfa00ec05d01ca134400b829d052e105c0bc81c1003a05dc0fd81aa803b080c05f8b5d1b0a01c2006c01d00ba005c2e5829b001a129457482310b31003600e805d01d2005c14d8233107a088401d8073001a007c02b8a54803f03a400b829b00ba08cc41e85c910b6007c20e8297084200941f6826510ae210c2d5827111c9009620e85c900e6172c2108698801b01740748017053608cc41e8221003e064403980e5052e00340128027025e1fc2013cb9d04ca061a012c19109a224bc6a1401f80e6233c00f84210846005c20e8417115e009407480270b460fa442b402780e6233c00f84210846005c20e8417115e009407280e90b9a172c45984cd0902120c1854025802e0f3c1e983d5116608fc44d401f80ba0394039801d01d2005c2e685cb083a172414d84210916007c2528ae9090208c425584cd09b20fa434f862f004a1fe441f883b02b205fc01188330b56225a012c0e50916017403980e90b96173400e801f094a120457484cd119e009401383d30615009e46e821d1121009636c88e4803f0394245805d00e6233c00e80e902de005c2e685cb083a172414d84210466007c25084810956133426c83e90d3a215c404885b107a2b6c222817f033e0c3c42183d30572081a00fc0170536017411980e9003e2384486821f1079007e02e80e5091601cc467801d01d200940cf822109622c7401d869f0d3a1a843178adb0c2e007c1878027025e21fa013c21f00c2220c453887500ae03b4009808f00e1009600b829b00ba08cc074883c803b233c074807301ca017435888c9118e06842498025003a1a44465401d891621b443a8a9d163a085c34f8663003a0eac29840258342122c2e5841d0b92108401680250d3e30dc34c88f8804b124c47b80270b96198c317801d15ce311c0ac83ab06be074c10b859f093e009447a402d83420ebc24584b1163a1a7c34e8adb061e0114446802d114901162458b1d0d3e18bc62381d30cc62b9c1af869d15b62d9c022811310f221dc016c0ed005a0dda089cb2f025e2212074ca3501c901ce072807301d2044a0dec2410e81044e02e80e50482134400b81bd00e7017400b80e509a206e41208113009e01cc01888bd0e81044e02e80e5052e0a6c130801709a206e4120841d0b92108419883ed0226205c3ff88150b56241c1998902866310742e484210781044e2e4880b052e0a6c13087fd083a10841f681131009088e2988b190789067e47b821f11b90396468805d11b617342e580e50e1e36ac198823d1a7e005c46388ab044621a4466819f0ff20c7c465433191b6017421085cb0e1e36ac20b833109360f0c46788d7119a088c4648869075a0cd441c4331802e17342e583308e1f005c2e685cb053625a4198c481098e0cc40db84f2866313841984223802e231c455821f11ad088600b8223115a22c4110888884472b8410f8223111d075600b88ab10fa075446940e581ca06ac02680e300e200b463240e58846107401580e5187e01c236cc0171166087444b46b1802e22aa02ec8db0d62017225ec5cb094a12f202ec8d1119a1ea4199805d119d03a60748337067223f235dc8cd063a232a358c8db0b920bfc2b486b086630cc427946b185ce17da357c02d15b11a4e5558a4f0cb919ce1c98ac883af07a40f3807b150905560aa81d68137026c35d4623989e1e62005c00b165115761c9862284930acc220842b0ab9081e10382488c770b0431d467184f22aba336c2bd139919861618a668ca7027c0f2464f88820cfa31dc279178518de22883f289b70b9c4d2893b033e273a0cbc2e70381064e26d819703262f22313c6090ba5185614e801703c9065e4d78197139d184e08381328bb311042ec45ff85722afa2e3ca63181917161588d7a8ac713442b145bd855e0b722d6c017053a079a2c8c2a5180d15761528ac68aa710ac15289c489af10ac15285a089a71c441c4870e88ff0b4423f42db958a0b6a25dc69b0c1912de313845e896709e469e44ad85c60a7a254cc7305d1129e04f8a6089130284657447f8a8a080a238c43b014204ca1dec27917410ec615e84fc87330acc6fc436d8d822fc21b1c68d14a62fc219fc38b08c505b60d9816c810f021c4ee42ef88960faa176c2c315c5097e1668552849f114c212424b88860adc23f4235857626ea0edc46d1439021e4f683db12fd01de127824a80bf200c493404b8552144421585d2807b279c0d089ca804313e46dc8528803b009c1774017919a008400e803d0846107400b804b067a017a025c02113ae012c26482fe80970bfc02581db0042275c04384cb046a233a025c04b002e0084254801d082e108403b83988097008425485cd0b960bb417f80210952005c56f88cf004212a44eb84c903b60074043804b067e223411682348097008400b89d70992076c00e8bb3042e021c12f804a867f005c0ed80870762235c12fc077046b232c46388b7077a2362025c8d7090e232c45b88d9009615dc25d866d0b21) (q (ReplayFast.packedGroup 6 0xacc5248bec81e703cc0944809855e2b22094c0570251201e57d8c0885ff16b40c18bf48483112415f82a105ba195c36685dd0bb612d417f86090482162c35fc58d0d7d201607e8a7c9007090438c47ff8c521b4463a8da90b46042431d47fd859a16e426a466987ea19a23fcc54909491fd6272857489ab115c26a47f18d9a0c1a05bc43b06a61144593805d084a02dc05d83a500251e2604f81328e83115461581448e2330ac4b046b9873a2c9c1a98a7d00662b42334c28b19150c1e2ee85db0a66168c18340a7812e029c009460588760d4c593805d1a72014c009804100f62bf22c3c439073a161a2f6c5b907e5161e1fe83c689ab17a42f685430bf912f60ea85fc892b0e9408b80fb0d7111de082843d88e2054a1d9c03117cd0d561aa848085f710b408942f9806e2962165c3d718e9090e0c58ceb1a2a0e8c1d285690686323c17d81f2844b161c2e985050485070e0cf81c1815e04f45e7862b0b461b5c6a98306830b104c5b0415b88aa2f4a03ec12f1ba2041a01ac45719ad00960b084e70381008e0a587c908560894104810502920eac10b8025123e328c2fc8017001a135444c82370622008c2c38035121212f41fe88ed109e125462684610cd21a343028a530602056a01ac105004a328c00682cb07ea357c17c87430fea0452012c7f1044a1d046578149020a10e40e180350b0e00941fa818500fa1e243ae843d0f2501f621c8105195e1d0401a807d05961d0c01b83b30789061621c8105195e1d0401a8209004a164c2ca807d053a052c1128149059602946b28cc301fe004c0c2826b0b6e16ec2fc89e313060f543cb40c7995e04146c581dd046100d603e82cb041208dc01a81dd1762045438883cb01fe11dc20c801303a2031c0a240258b2616542c3814b0f9210ac1128149195e00943fc83010d921954230843f0ffe1ff42dc884c8fff052c3e48441044a199a3feccb1195a14023fcc22502921d4a012c5930b2a161c657807d053a052c3e4822502920b2c10480a51aca330c07f8013030a09ac2d185b7004a21423f8c225028e05243724225829632bc08282090f92089416f8719155609b43e8876f1aea1fc45cb8bbe844b0b2c104865914a634342c38be9046e089401a807d022a1d0a3faccaf0292052c03e891f1b26328a3f8c741195e08246c58d25012a04523c4cc1f0f111d066578105041209ec0b18231002e328c03e8741022a03fa3c4c09702291d0e07f89608767161c65781490296041410483a10e8235e413687c907661e723a0c20904f6058c5f280128e2308245f4823704f62f32387c1c7041e079c5308035002509d613a87488db3057469046bb8f0209bc3ce464f8852193a06ec089038a037425546b187ae0f4c4c242418cb6195432b86cd0566110421582410c111a7e2d583988cc7143c331469d889a0efa34dc98513120f4c4c344fb893e13ec2404699854218e2324c2bd0c911a4634d8c5a8ce30284672466b924626fc4d581951281198e21781128c5f110c30e4627871618e230ec3931385185e0848d70876f0b441db46098856044a2f5c161190d167e0bc80cb040113e62b984f90ae9096e12d8aa68ab7083c6084539873e26ca15ac1dd04ad00f601e89a082e30ad40b841df802e077a02ec43b00b910c600b866a84e310c413841d585a2075226dc2c10ce1126624c8b1a803f127400f44d98a3e2f1226ac017116904de15a8136815b32f40564205855e0812268cc8f126512be24b8dca89570aa46494225802e0892252c45302da17a2249c3910726201a248c39d07fa062a245c4511b49121e0e38ca685b70b6c230444f85a20a7a03fc07f0f910fb6151820687830ffc1f743b7889e17aa1d9ca5b1a190ebe2f78c5a875b113c60d43818d4614e21bbc2a50c3a17421baca6b1b2e3032198c8290bf90c3e215846086170d140da834285ff10ac65242f5801a312a144c4430552089a138c40116c109062ee855b08c508fe13782de846714140894221876e0dd2106c5b9157107562a285ec831b063416181d514ba071c11081e702d200d41064221831a02ac110818d03c608e424f823f058607540e38d070a5213e4119423f831a0b0c0e38aa303aa341c644853d04670294354418d83aa297c1618a5d038e0f740f2816704663364062818c8467071c0f282c314c2128c551854d160601543304221838e0754161812f19da0a7a0d0c4db044206846c44221923a06944cf41d585360a7400b82311a920a6c00b8231025e0a6c00b823102020a6c00b823101f60a6c00b82330b9607546578596843f030410141d585860a6c00b8233053a108c4b4849f03aa087c6488013018a020a10fc0171a8607043fa421d987a04ea103c2b119ea0f220dec3f9072211920d5c42905621464089419f9a2a09dc0848533149505d624c8a7482df15545814061887e01820b6c5b50b5e12020acc4430791044e1528be305b903a622084270c122fc2072c1c7012a031460440418a9e1524240401b803606540208a5702e9023e3628a7680e70c741ca867d16d900ce03d8033092101862138460808b1124022405d85ea029c1b74045857e29343668a6b0bba02bc2998c82805f115c1ac8549070100b6257848709a9007e017816c801b007c0064025885611046fc84610512268a006c00d01ca134402e80170372) (ReplayFast.packedGroup 6 0x27f44ff89b909ee12e429b86a300ca162c2c48840899b066c62d80d28977066c069845d0d22054a252cd83033711740a9809501a611742fe83f50336127e4f48485872612120cdc45d0bfa317416984530b9210ec0558643033621441a98ac0882f1aec3c6416982420464009409588ba054c069845d05a602540b486bb09aa16e43c64169812a105c069855d02d2360c16f865b0caa1194209c38b0f6905a6169845d09aa16e414084530b9217f45698a0907be0f9456e8379140610941c5843b0f65025620b80d305a6117424a8a8109aa12ec2d785fd15a6010404a81690ede0abc6e186088337125420940ef833603ba20bc0d305a6117420b849f09aa16e425286bb0f09129654082d309aa16e468882810a62175c1e784a5140a26f42fe85e10812156423a8a0d062227dc50584f7097219bc4d444a5959e0a04507449f906e163c424441781a60b4c22e8417097617f45698533093e1194347860b0f2612943cd4095812a029438844a58a1e158224fc3930716211223ac2d30a3a148c0b684a50ace32c220bc49501a60b4c0558413983e20fc4b0437385661a2c325869485ff04fc121429388ea1314184834881a7034c37841eb841209aa0cdc5270a3e12020bac8350025059e2dd81438b66120208fc0ab08760d4c08e40d381a62c9c08f80d3183e11740a9849503e504761b78c5506e5034e22e8153023e1254266811d01a604bc05281f312c20a4c631845502ce0a140ae814282cf33f42bc83a307e5050e6318455046e13d46bb40f98b76133a069c11d099a11740a9811f092a115406981330bf2104c07c8101028607cc0b383f31bd213240f5819b053208dc53a8175093e15d20cdcaa31a021342080c6b5026503e6099841701f213642c28a5f02ce1d0c0f640d3823a133422e8153023e125422a810109b21a9c20481f312c2318c14a82ab181233ec21585f905fe1edc1c5897512da034c4ab834100d232e41428a031952271c51c819b10011a9e22e8153023e125408081f308ba054c22a811d18c60fbc1f58b9507461aaa352c0171339047622e81530d4e04fc22a811d0d4a04ca3a1cb3d197d047622e811f02a604fc08e41eb8aae00840f5411d82020472353c0951079133622e8153023e125422a839d0872040c0118105195e021404a8c2b002613640ad83f507fa0034212834f0e8607cc1498295055630a42d1842b1bf22014232868d0cea133402c807502ba079c282836510c5133635384cd02ba33dc11b48198156210a08fc11f0fa1047608e8117103120161c8838b10a9184e20983a50c2513661678d8e823f11740a98455023e10ec05586431b06213c6388805074a13646a78d630aad214640283a5031520164218804909f210c08b88049087312c5ac800c89b313fc26c483f823a04fc615883595f62aa208fc42b023e040c22e8153107e045c41a483f823e0e7422e815308aa31c442783f30b46056c1fa89210ec5047e215811e907b0294615463989a627a22c2c1c71a390bfe220828b107e1a2c36685dd107a176a145c6c5109d07ae0e581ea823f1e74220845d02a60acc42185f905fe047c63186390b0a09d416f86570cb61b3432a86f70bba31bc2d1853307ea0a2c69c4639823e11541d2884e85ff0bfc31c45858a6211040a1813f03e6161442885a30dee1b5c32a864f08c60e4c3d948518a6216141598d1d109a0a640e585050a522144132826d05b1214614084ae8b0b347442682990396141429185850b461bdc3688a531b9916162c28481191e13842b9458587461612427c18b07e60fd42d18398909b02940af81ec9087210c13a82df0cae196c36686550dee31bc2d183f5019a023a421c1c71a3a210c16780c101ca1d02421c11718e10ea604a83a8907b168c2998b768c7320f43bc4627854a18e217fc42b05fe189c3d642ff8c4e0bfc3c346278542189a41fc64f0f2520f6152862685ff09bc2c7837680ef0bfc03b47178e2e0e2438f483b8b1e1ef241cc6c10fe30fd43f8483583e6047440ccc2b15f62062403c45d106520165568a7a8cf703f44038a828c8b14f42b8457f89be15ca079c0f303f90ea60528012851b0e8440241d985460e4c21480890a260a3463d840d06ca19ec307864503b10a36151868d0d2a18fc30781d983b20a346bd41d98112144c0ec40f58afe03d41d44833936a100c4f7425784ae16046c843ed88920fb219fc159149a1a2c2218429067d20862f88c16903f17241a98ab908ae300c212461185a212ea28ac42b08c629c45664509888618440ac41ad835a15ca102c51304090b7622482b10cc610bc1528113194a0b7428a85090cae1b345f98c0d096a20762bb869685af172c55940ef8156190c14f80ef03d505c616b81710cad102e15280b10815131e63f8be7152906b624b8dad038e2c0c330851d035a131c66684810b9601da255c1c50955087e2e5854c841717bc30641d58a4a02ac67940fb838e0b3c2e4845b03aa1514674829f14ce160412b85c281f3071c1678c891546356c29e8203043e03ec683820b084203e240cc35b1aa9205e0558b58882b0bc42038414902b0a9c1134225844a174212fc2a9057e10ac2318abf0d161a343668a5318ea0c042e98577096a12342858696827305dc12f80af0271202e2a38660895305741ee812f09511c3e5fa870e8253))))) (q (q (q (ReplayFast.packedGroup 6 0x1a403684eb0ab610e40998a8301fa056c0e4835d0ace148c16b81e5090206a407c4117873a0b9408b8439020601c40be8d4704c2163c1338299060a059c2be851d079604bc0f4414580a2016403e814500d201b42ad818e828b014402c807d073a1f7408b81450872040c038817d04ce16e42dd83e1096d05161ce818a822f19bc3578cc480a3016403e809505ca1f7412585f100a20fd41fe811708a20e740a283f302bf168c0af844104c631d43ec85da84c71b5c315865507f620b4232415f900a11943458a4d0d9a13fa08bc07d012a1f7402c824b00a20ff40278ad90d7a057c5cc81ec80a30b94028806909d6098c208841b083a115408b87610b1e06e40ae82f7025e0f1a17bc1330b0e0ea42be8c10822f01b40348d4115162a345f58133184e0a7c17b81dd022e06e2131c39d00a213ac0368069094a062c53b8b1f1a820f8c1a18b0d0d0d01461ce810300e2013c02882630b1e0fbc2088305078a0f0c0828b1a878f2a0c0e480828497016403e80950fba11741254263809e2f4a125c2e50bea114c125835907fa098a125c02b0495098e56c88248497001c0af8a9103da376c3b4418f887219ec099405980fa20640c789110cde156c0be8058831f01f404a87dd04c60ff429484eb0495045e1ce8b7100ae0fa40c78117082211f45458599078d14a61fe835889ff0fec3928c750ee10fee0ac842b1085098e04a87dd07f6098c012830500fa11744888025001a01fc35a812f073a0b941e5857d1a8a0a7c0ee819684c7001c0af819704c606da1fdc09505ca1f7422e88250bea114c66081bf17b212ea132c00702be091a0a1c2990396050c132424b904e065a08bc455022e2bec4244247832e06dc271818e820313a40ae86ba80fb2c9c1fd809505ca1f7422e8409049613ac080807d03fe01a42ad82470b6616ec5fa81ed02c21342123c26704ca06a469b407d824204640ff855b00da2bec1ee807d048e1c42080c3fb08ba102412584eb012a17c41fa87dd020205241f28529025e07fc03484fe8a531174204891100d201b429486f903920f72294c6130c6d0f9621585a30db2104c39d410187f61174204824b09d602543ee83e503fe01a4080812f09ff0ea45f5853104260f8e13b8ba70b1e323a080c3fb08ba102404a824b09d604040ff424b87f6117420485290496156c0be812100d20162125c8250a520fec3ee824b012907fe0ff819684970f8c11e845d08120fd4172814904960d040348a8d053e077468f8276896f13fc13b424b821211742fa855d00ae06dc0ae84850856092c232868d14a62fc425b455d951a2a4414f81dd036d14a61fd87dd047a1174204891100d201b42ae852901a5214e22985b907e618ec30940d388a21ad413b86c507e6034c2dd84fe8a530f9408c86a316860d740f4880f0a5115762ae882588a209dc3628b4707e515761fd845d08120254080891087f72c9c2ae809506b20b943ee83fb0ab605f409082670b76214a1fdc55d06b21f7468a809507f600ac027807109d6023c6908bcb06850fee412842b1bce27941fd850910ab052439b48538b1e098410884d08abb0254488835905ca1f74429806900da21542ae829915f6046413282610b6616ec0d48bf503d915760f281e905ae2f2c2ae48559a2a02544888853020301a40a48a8b0201214e04a8359085617c46f389e50fa20fec15e8851957e213e29982769093377c21083e8904b0d141a5803709d20c222adc3a9025e04642ad47ed831e12ea1acc45104ee0df45ad8359109112ee0df84bb036d1f860df81b7093a137225bc825096e1f82125c24b096e1fb2424c4c915f1088e11183c6908b0fbc1d18b008e771cec284884392421ce2420cddd031520fe5bd8b84907b015402681be906f071c5eb8a60904f06fc2288b2706922f2c1ce8bd316e229da3eec2e70129092e3ee824b104d20d621587208ed324540f64761960a0fba39fc7390a121dc20c3cc0f17be061c5ba8d18896f110c25b81588e771da43b080e90ee10fee3b483fb0ec90d760e5801306ba1c4227fc4ff0aad06665018d130d0a271c65481990e7d1c8639d85090e4108b60f2880f045920be0078def020d203e0f484a303c92006006811e884310846e0829e8e87108c69c471180260ea404146bb87463704328c65109011a9e1c9838b105d1a8e08c8afb04b519e60528def122119be09081190751192e0a480948bdb0e4c1c5880e8b1f139c6e4456186720cb44a2455d98462fd229bc34300620d2a28fcd7d16d513d664783be899f323c1bd44cd8b720fba25dc49d09d9035e4f4897301ae24f20e1c3f50e6e1f4422182b1038512e61c58508894b11441218c2b018619e223aca6b19923032031ca3d1406271c51f897900c6255a0bac35306f62bf4020409982ea0264009444f8542202217fc5c9038e113a08fc11f0c85066e328816c82b707a40f6803915f5025604a86f081a7114c2f6409588ba054c04a80d30b92114c1ce8439084a040c0cd83f506b630ac0ad419b81a60b4c04a85c908a60e7421c84250206312c1ad8c2b0e82056c4b080af07fa03f409980851bce309204ac45d02a612ec0cd80d3012a346c20b4095899a034c0cd847505a612ec2988095094a15641fa85d708ba2a042a18d1b09aa344414085af0b6a1344241827709720bfc6f344b99402) (ReplayFast.packedGroup 6 0x11442ba80d717ea07844b885cb0746013c1f98d150b46160421583f5053e0aac6fc87b7071627a20b7c0ef003e02540b7856501ae06d40d9891682df05bc077801f030e078c2ba418782de025400f827d01de14fc6b7827f0aea2fd40f085cb13d2035c0c385810959061e1d185cb014a11440c383f116b60fcc1fe8ad8830f14c46f3821300d20ea20b7c01f01a903be00f849e81330604077829e80fb10a43ea405b85da301404c401f80b6025400f845d0c9603942fa84510586071c2a38d39160619843a1841f01960a7c0778a8d00fa16041f940ef8422060c387407d951a35a41f9405b803e2ae42da85af012a05bc06580af041a352c2aa81c7151217c42e482c305ce063414f80ef08422a3460081870922062c1fa848508a237a4523813302da0214274807d00b607fa0c3c095031a083455c85c90586071c22e829f180205bc0658a89151a352c2da85af0aaa1144675840907e210e4523813302da17ac27d8d7e82fb0e741118a7682cf093432840f98b92093a069c7370a121dba03fc4971b6101461a58345007b126c361402782fa20d2012c38b07261a9c42e88610fce109c15e8c32803f014400f809500fe009401e804d12e22eb4013829d03c900f604a803d0be201fc172805108a2007c59382770d8a3514299856701f2045c1fa8b9107e610ac2d180d301b70e2c06d88310fee1faa06dc4fd12420afc3ed40d388ca1a2c36685d90e7d00f6012807f012a014400f845d01a600f2013c04d05ca0b9c06f8167175a05fc1a081e503260a64013403d88ba025400f805100fe009401e838b07262c9c3d9403d85ce00f4069c5f501b6172402682e7175a059c1a08192807b0d641a0803d175a013c069882482fb0e2c408406f809a01bc0bdc1491bdd059e02682e502fe037c5d68ceb07de31140f64117969a2edc5c240f9907e345203fc09505ce014400f845d022e03e40b3807f02f60e2c0be85691a9e1ed20bfc13f020105f61738347176606820bdc17b02fa1adc6a7416782ce00620bec17b12520d1c1a5825d0079059e07c8117012a0b941738451003e17c406d817b124a2f6427784971a2e121207cc11700a2114400f845d01f2059c03f817d071620442928d4f0b5a14ec2b4853f068e08a45d983a306ce07b20bec45d00fe20d409f849104860fd43a5874501d21cf20b3c01901f3025400f85f101f20e4c3a3415f88a20d2c1a28bd915ed056e5e5899a822f02541738451003e1174593837d04ee1b14488842302b6045c2b484c30bea17841f98cff090a05ea0adc05108a20df41ad809512222c9c172801f08ba056c2fa807f1a8a0d1c1a5803707ea0ff43a088350716204c3fd80e91019056e02882770a6611441be835b012a244459382e5003e17c41ac85ed07ea119441a868f0e82182c3a380370ac60d1a080cdef0d0a34a40298af11a762c245eb405180a2117408085f5028b360c6f34051812a007c028807508a20b9c0a4883502f6015635b8055163d040600f8075003e014406d80950be213cc080849305ce2492080c01f00a2036c04a82e7029205ec41a40db8d6e0a3a028c01f00ea036c04a800d003e244402881011a8a045e1738451124a06840c386c50cde0ad41f9410188a2003408f830280a3036c04a82e7139603e40288d4513cd03e600f842b0c961c8206dc45101b6166c26940db803e13cc04a82e713ce272c0128051834a24da012c749003f0144012804d012a0b943ee845d0c96003c5758d3b1612033c228880f07ba079404080170352007c0ef80db05ae0fc40c48bf5191e03e206dc6850842063a03ec4650c3e036a012c07d00a202543ee845d0202051401283fd09d60d2a012c451004a00340be8116828b192c03e839d00a205141fe8840828b0144342807d08ba192c04a87dd020211446c185f1073a0b940ad83f307ea057a08bcc290b6616ec2684101873a0524228810107fa21040a283e8820311441ce8167022e05141f9405980b230a203ec051012a1f7422e807d1b0604020a1c3a30b7d0406172819b0d0a353c1a980ab087607ec5a385f512720dbc0df865f07dd01f603e8051012a0b943ee8101004a13ac41e8197037e005c0ee817d02fe050c16b829f17ea083c0eb41dd812a01f408084eb032e2f2c3ee81bf00a220f45c3410188ba014404a82e50fba04040cdc149031306242fa8def0b72214c6e382668313014c6948b091a760b5c40781e503be096465585f48203117403e8051012a0b943ee868504ca192c080815d036e01541234101820208f4228800f03122c2402a883d036e138c27481dd0d760a7c0c7cdd707e5062630983f30bea315c2da81bf09d20622080c18b07de315c14981bf020206da0c4c5f50ed2057435d83f31bae066a0b3c45102ce0154029883d0fc2062425d41678fda2c7c26587e080fb003402887dd08ba102403e802502ce05f4228818b083e0e8c267417d80a604fc56a8d3b04b615ac0df4167812a01f422e840900a20b943ee86850292056e012807f03161aec21084e1107a2b5203ec45d081201443ee807d022e102403e84cd0be9045e0068053027e19e406786a301021f8469c407d8d0a0fbc02ccc57037e131425d405180fa0164028811707fa01a4036828d013105162dc85f4822f014417a807c80a3016403e809505ca1f740288145022e)) (q (ReplayFast.packedGroup 6 0x1ea4023879d071210a401987cd00d61f44031873680d711442a182771a72291c057873716de0fd45ad816d09ca37b41a140638566070c03140338852011c1c583870f3a026401980a9017a01ac3d440bd802a1b7402886de80d70acc22880bd04ee0df4145853306b630ac27e806b07ea0d1401b80e68153051c3794099808e0e241c581470ddd025622186d10c521a3463a8c0d1b5229ac23085a30a660424057866880ef2b343a9403388ba1ff403b803318b5018e61984fd015e213a02dc50f1b99016615089c4808f011c2a9879c80ab31dc34a4047808e1cda028c2af00b1011e0238147002a0144215806300b6015441886891035016e381870900b61c32028c147002a011c03180951556014432c875f0f6e18fc255409580a21bca031c45d0ffa018a03bc0bd1bc9011e023876280df14545668519081a19da023c147002a011c63180af0f261b9406e875280c7051c023405b8882145202cc5190c110156326874c80a70abc6bd40518856189a023c9e9006700cc22e8330806711740a98281082e00cc22e8047015e01442fc84510a8634446588a4702da120c272856f095e128c4b78193139e27244e58c4913a100ce22e815300a211744148051006615a402a80c90186014c22e84510bf20b4c01a849919d637a452383df081205b4541849b079500ce02a80c900a6114422e803318ae30a202ac05308ba2b742fc40538d0a011e22e80511bca17e2019c281008e00cc03a852e80a311742fe4047882e0a044e5403383722ee40df4027838e0262012c1a3134d00860188308803f14d41d840158de2025400a801f058636b40128021038e009c019828300ee025400a880b004100ce16181c71912062429e81ac804f0b5c5518282804b025400f80151b5a0b0c010880b18d6071c0d38179153e321c1d48dbb17e9008604a801f002a36b40e380ef0042190c055822c804303bc04a801f002a36b416181c70152008432180ab153e005c3198b6a804309fc0e380a914ca0b0c58182ed00b6132c0d38dbb02de120200ac025012a00540a48d330041005600f8015015625aa012c021012a007c13e8015004a05246ee84910c8602ac417827f132e0f72012c0151b06008400a835308a2025400f827d08ba003434289130c9634c402c864304fe20ba010cb27002b00cc3258015004234cc13b40218c96025400f8021077a035c6ee80af08a2005460589e9071634e4675842b083e0fd41f987b70b462f3c49087da80430084019864b012a007c00a845100a237bc32080250ae6009c02a8b1f1b6a018c029866b0582011a012c01f002a0254605802480c7303c141806e804b02bc2288d39163e107c029818b09220fd401289e880430034019845d0c96025400f801508a2014403182c105d20404010863880c737bc03a8c0f0506018c0a2883500df19ac6da892480c701d40c74051802a09da010c5730ae2125c0108c28808f15cc2b88929092e137c010806317e900ce00f80ef002a360400f8de713d100862d985bb02cd006e0a183ee802b035404a801500de005406a801f012a006c010804700a200cc16086b7171a13942d68c8f02fe16cc031c21104d500ce1a583fd0065014616086b7161e2c440c38299053a072c0bf8c3b0aad011e00a801b012a007c06a8021008e11442998685092210ac01984e5191e0e8c0c583f307ea168c0a480db13d100ce1a385750a4600ca023c0d5012a2c3c0288b11068e0ff4019c17b06110086163860d093d006e06a8379003e025422e806300360ba414b82c107e2011a00dc0d5002a1adc228801f012a1174010853f006608ec0698bf50035034e16085cb0b6605fc614401b83a615d42788483093a006c6b08302803726844ab89c7144e12fc00d403381aa0054031845106f2008429f845d003e00cc5fa85cb0746109421c804680670a0c29f84510aea13c4596847900fe12744bd86ab006630a2010c0d5002a018c228809508ba2d140cb80d3004216b2069c2e302fe30a42dd82510396155a031c01f012a0b1c3068638802b0354228801f012a09f400a804d00c603ac069853f09d615d45fa83a30292003c091884101f212441f983f5035e0f9207ccad516120792069c02101a503ae026837908a20b1c2f4811705d2034c250830b07be03e40a4813115aa203a069c04d029234ea031c0d5012a00540a48d30802b035404a801f04fa07ec1bc845d002a0ba40df81b7052a0a5c16382c509520fc424e882f008e13ac5a286ab0b3a121403140478d0a065c20483a30315005606a8095003e09f40fd8015008e130c0d884e9022e05bc2758556808f0d2c1a3825d0375005606a837908a205840d880150aca139c64785ad03da0e8c0988424802b05840d884c3012a035400f827d03f606440e983cf09a613b44d0848300fe125c09781e70d0a0a6460880150856134c0694015808e04d40f9801502ae18b43108979131e03ac088416181aa025400f827d03f6114422e81bb02c2045c0cc8575191e0b8c34281df0b0230a20ccc45d168a065e22886ab0d0a30a20c7c4d30332255a0c4c5ad19660ba206bc01f01ad05be0e58cee822f0b1c3fc40d5803e03bc29f816f01aa159408b80d700ea25c41a0804f1a29045e03f891109e2045c1a08d14830f0d1c1a583fd1ab903560b780ef0a7e007c06a80951ad6) (q (ReplayFast.packedGroup 6 0x14cc59941b982921e720dbc6c70f090326625800d019212420dac3f70f7d06ce17e85d4835b14cc32441a7828e1dbc3c086f1035a0abc0d387c3087e10ac15286730f9a1a443e841b18bfa20ca0d6c2af034e1f0c0d68413159506b622e81a705aa175c2fc883308560a9455582490cb20fd436781a994a608920d3c033092a307c01981f3164d069620481a181ae27ba0cfc5ab0e01066e22082ad054a10ac16c8daf06ee1b54246865709ee1b3437b85770b521a5a0c7c5b70b62146c0c741998a8a15ca0cbc9f1136e24f20b8c43b02e1064e21d80b6831f0dc455882fd06a906263c78187830e15840994187864e0ccc19a8948830325545aa83211295012615f8a4d0d9a29ac6d480af02122ff42ef804882ff114423a417b84f208244b484ef1aae131426d4171816e11c208ec457017e368205bc45101420d4c05b811c80930b2402440bb8176004a0b7c1c917f504ee2d5878c827314d43b741378a6a171a070c0e102a21f22070c7c901c204dc09c879d0f6a2a1c39b81ef05ba0eb43e841398f6a1e743e480e1026e04ec09c8ba30ede1a4c378413982722e8c3b782a50de205bc05882b10fa21d2410585e5059a168c3c6827302e1058e2628cc709e104e60bd818102f604e41578162827317bc09c417b82de0ac40b1c42f022627a42828361109a058a0b7c5ef0fa1058e684857513b6139c18241378f92038409b87b50f3a0eb40b1875f03de0b740bf4163829e1a2437841378f92038409d813702de1e4c3b387b70dd2058c1f6875682df05ec09b816f0ea61e7c37284ab0c7a29340a5865d0e5505be09b85030ebe1b74349817e826f05bc3c987570ece1ba409b83af0e5d04de15181c50bde02c409b865700a504de09b81f5059a1e1a0b7c16f02f71d8c3a686890dbd05be2f7816f0ea61b9415481c5095618f462d820b0e560b3405881370f0905be281875c8277053c3e44133943628cc1978954822309d43ce40e18f920544099879d02221ec407086cb0c1e2aac634876a822304cc3ce814f0f6a1f341528c070d96183c555816f022204ec0bd818182961c9209dc13b0d1205fe0a5872282f705bc0bd8a810db505ee0e382a5180e1b2c307838d05be14cc6df891f04e904460a581110e5105be1588662826704cc3e5879f0f6e1f3c33182b10273052c39c41338f3a04e409987b482c7052c397413b82961b6a09cc7b30f8e053c377813902961cd209cc79b0d260b72099c50f085e0acc08940e18f8e16443cc409b995e03841008bfd0302031c04d825301fd01fe2b785b70b6201fc268413197b632ba091c3891011045e16980f315b9045601987c282030b1c09c8dac813b17241688d07038e11fc5ee80b5013a30d46cd406f8872027c0374057841209ec0b181151629002e31d84db0016015c5898d8681cf1b1c3f1406f820604cc07e806f15062bec5fd406f8176019e03380e680671ed40378033022e040461680d4820301bc0198101006601bc6e78117026a04ec0b7813102461f3c0ec8a6e824701bc019814902de045c6e7813b0262022406684290c9a193c3cd87850d1a19d428981230bfd04c621486f30882118c34a860f029204c4372416f822e00543ae413b806630b4037413182761b8a08bc14700dd044615686628203155467c406f822201bc3958101002a1b6c3448722820305bc088803300de1ce439582a508820404113873480df0444019811701f204c400a86db0e461cd4044838900dd04c60198131022f044439c8441029a005436d816d0e45044608b81110852035422184630d1a294c00a80df02f3270c3ae4111822205be0988032822f110c0b78015022e0e2c37841178a2a1d72088c45d02f6054c0bd8117088610a4088879f0f9e31ec3468a5300b5044601981790d161b346068533022105ee08b814d01aa117408b814d002a10a422184630d1a294c29680df0a1e17d451d4179888610a4019846107ea02fc0cf4117822e314c0b7c1010065045e0a680150886045c379875f02db0e2c28a4117802a0afc08b875c82cf09fc6d641618a8215fa0abc2b30fe501260bb8a990091009e00b8026828b1b04566414398ce1a94329413b855a35ea098c555022302fc13b4101817e2c5a07cc453104103be13c818c806700cc3da40eb82921cba06ec6d7060d00ce019842902220e241c5810103a60374077870b01f21b043648a4d0caa03ac0a486fa81df03740808111071610a401980ef159a24b4529870d012a052437a40ef81ba04040e98111071610a40198131125a03bc36086c9149a195407581490df904c608082bd022d03ae22182bb027a04ec23080af01d5045e22082a9159a146436087f100390406088838b01ba0402088c1170222022403741238a660d941a78c8a80df10a40374111822e03740888032822f045c06e80150e99045e01980dd022e304c08b8015085214240a48722822f0404088c5150886052436d4101802a1b7207ccacd0e0903be566870681d704241fa8d1481bf2b343ad40dd829a00ca06dc6cd149a11441c28da918ea107c30b40d78d661ea206ac38907161bba019c0330f69034e242871681930ff435c403386be00ca030c3f700c1031e14c80c681870b0457840bd8b9614e2054c2551ba9026600a87c280d7013406f406385620872023c2af05621f7a019c047070e) (ReplayFast.packedGroup 6 0x2c202dc5471a9d012e01980b70f5d006606b87968017008c00c80330856025c21f80930d1a1a54529860f0fd2002c02580df0b8a016c3ab400b8032008c04b80930d1a294c3458a4d0fd2327c05a8209042e0214164843f04f218c4005813b0f6e053406a400b8032008c04b80930d1a294c3458a4d0fd2327c05a827904121a0c21f8033042e021422e891f02020734063817b0016100c2bc85a302b633ec5fc810918fa0e6c1a480e70f4502d63c38acd0ea1025e01987330f5e1f041448758812710fc0d6402585620adc3c24019803212240128097100d009610b8085004a0062041c1cd016a0d5c0498082812f006410b8085023a006422e814d0bf5002e104800a804b02fc5934019812e085c042812b042e021422e802302a6025c0b38019020a03340128165018900961fa8437073a3654117807509e600943a440cd812e11740118153077a085c0428019183e041406487c30b82049c07f8b6b0282101c0664141886e0bc413b86c503820f2a065c95107b6257a04bc01908ba008c10b808502a60b0c0af82e7012e17d2062c6f10eba18743e64097995e025c60f84570aaa26cc1d080130d52167c0634019842e021400c812b08ba008c21d801902a60b9c10b8085018a115c1a98ab9027a207c68780f10af1031660f843b0032172410b808508a615540a08b328033008c22e8153018a00641de40c5818a006406087c2818b085c0428b270876307c1a980c50196050467d8cd90b96173400b82370a56359c2cb414188a20d4c28f413b8ebe14543db4117863e28a2079ca45145a0f6c4c8402593e2009449e40e7926a1f9206ec1b70f3d03360568a4281830f3c2e080ad08ba100c4da8a42815b04ec3e8405782c2146c3fa86448047008c10b8c2d0109008e10b8085019a085c0428171004603041e7845d028e015c0d08439195e041406e85c908b62b4c62e8add022e0bfc2a58551198e02b42e18cbb0b2606e206ec217010a31c40d080c1079e085c042802300ae17042478105195e051c16780f301ba02b40e38a7f02ba07f40f38c39046d03760a0859a80af325c02b402381ba085c0428c7101820f3c10b808502920684167810500460a1407980c71aea2d3c0fe80e7040507263e682270f6907062ca85930a9906860b880c1079e201a0b8c45d029217f208bc2990412045a0afc5c90be903ce14c80f281cf2a8c57740dd842e0334042401b80360faa060c217010a1f0c01982cf092a307c0608d9f0e81030e1fb87ac810b0374042876f034e039c0af814d034209e410482c1079e1cdc0e0868b02e2030c21586f109721ed20d0c2c104f20534104873703821a2c0d041c1949a18c45f086f282bf037449680e701ba02143b781a702bd06b63e68c7b0f69057e0a6815e81bf037c3d9415f834209e40af891f020a031c5cf815d035a1cda0d0c1c1034106b6345868d149a294c5f081c882bf05c43458a4d0e6e2f8437840e781ba05340d3876f010a06b4073868b0d820f3c21f8171034210ac23086f108261b3c1fa842b19321d74154822481cf2934366815f01ce1ce20e2c78d1a5a1f420e0c7cd07261bc20d6c1ad029a03720d6c0dd125a069c042876f035a070406981a083831a2c526815f0e6d06b606e80850ede069c0d682c7079e1cdc0af8a4d0d1605c422b8bff0bd202f46638040835b10ec39b815f149a1a2c0b88c99020a0b9c22b8353017a0dec020859505fa08e46b68b88834310fc215846282e310fc1e789b5061d057e64f81590dc504f62e4845706fd030e64c84b304f208246578105183e2c2c04b8b9f002e030c2808b8f03a211ec5af863b09b610c42b740dd834e1dbc042879d01ba117423b81310f6a01443ae40dd8e6e0f3c4da84d681af1e14696879e809711743cd875313860e4c1c4842b00961b943c986c9091219543118460816f1e1c69687b6810b02143e140a78a4215d2042c171014e053404240b187ea00cc22180dd0fa1029e042876f034e029c3b7892d0161029e05382bb01ae04f421580b6827b0fd401984430de603760e08b26816f0fd415d8443079202dc31580dd0f9d035e01980a701920aec09e842701ad02c600a803308861bc43e8875d0162353c0e281ac827b00cc15d8c33015e2c9a06bc443164e353c0578533027a2934315868b0dae1194606871d07262192053c033019200cc21d82c7014e09fc17384530bd217240198353084a0f7c0d08b271a66057a053c0330876114c2e48015088610ac1a984250746029c06b87f708c21a3452981c98dba012c38f40a788a6172421d83531afa2c9c6a7854f0a9201040ba812f014e3674026822882e3069c39b40858f8600cc0d380850f86314c0b886710b961d0c2908c8e8363109c00f41378a220aa409b40b787261422042c1a70ede072422e8085013e32bc0d8809f006610ec2388615016d02160ef81dd0f2e11743e081e108ee32bc3d78085040a1d620f0c9b50576110c3dc8427158e0a8c3ac41dd8066077423841df8e6611742fe803308e210ec46d80b683bb10ec05b86710b9229a43a141d985620a94221842b061e00741cc84fd0d1a0dcc28b8a530706162468641d78a0a19c20e9c27f1a79072e22186df0eda18743a641c9834e314a0e1c583042906e620f8437082a0f2a08dc3f502361b3a0d2c45d0349069e0d381b8837f)))) (q (q (ReplayFast.packedGroup 6 0x14e30e8752803320543c940158b92005401a84710032064c3e1401980a6005401a80a30b92018405d87bc802b014c153842b042e027c00a80990de210fc030879d0f7a029c00c87b503920e2c07d846300aa1dba00cc45b0206027c3ce845d0c8603f405f876f00320bfc6ec84d8817f0abc3398ac70f9a075436740bb88ae2d6408f4053813e10ac05d8035023a1e74029876e8177027c053879d0de21d7434487b50176368c3b740bb813e1e7434487b508560abc4b38de30f99029e629809f813e029c08e8034814f027c053801515721554330808b05fd02b6005874f0dc21dfc3178726814f02b401980a70f8502b666a809e814f24b437887cd087e028630e875c813f05243b7809f029a00543e1843f010a24b42e480a1014e08d41c9872700c2205415387310e5e173c21c86430156141422b83530441029e0a686f0814310ac3bf86ef054e03443bf873500c214240ac87f70f76034c1c8862907ea06a43d3409f829224b40a68737039605343e682350de1027621f839107f2117a04dc4e7014d025e05f848a80470534011800b0f0101fe3ba80350566018e33885050c110166215843f00c5014e63c81d71b990146215803503ae044a011c79d006a051c02880a1054210fc22e80610f7a1cdc011878d059a063c26a40518f3a01440f781470fa2090439b40518f3a1dbc0a380350fa21cdc21580531b061d7201ac14d0f3a1ed406f803503561d7201ac05917de037c221803500a2031c005876f0ef21dfc152812280a300d406f84430542072201ac0330f861ed40058781006a1d74028876e806b037c22182a1004601643c682cd013e150c5fb807f006901663e8879d00b21ed203bc8030efd01be401878a80b3031c02c800b01be00cc04b877d1a5a0a943b9806f00ee05143a7409780b207bc12080de80ef020c6d9826d015901be063805901be129c28280971b99016600580df006601dc3db87c50ee21e7c3c1850300c201643af87bf070e01bc3d5409180c21eea03bc0c701be027400580bb0f26035c3ba8061054e1e540488753013601da048c4390f26040c03787890f2203f41c3809110a102ee063800b01be00cc05d87670ef21ebc150805300c216843ab87ad07f201bc3d040bb81be002c019876f01761df42818c7900b21d645f883870f7201bc3d240bb81be1dbc063800b00a602ec3a782a5138a369c1c3877b00de1dda05dc0c701be1dbc02982a10b421d740058033017601bc36740e7854204a206fc1470e6d02ee019845d136a100c2fc853110762902058c5a101621c62048c09101750166215805881af00cc3cb408b8456022a069c0d301c1035601987ae819b0fd40c3409d85620272063c42b01c1021610b8084818b03dc0e14091812205ba060c3fd02f9023622b817481170a6412b4003811a000c04540b9857e30cc1eb8bce816f110c30e850904bd02b622080ac816b195c2e240538546014c2d080b18106195a030c36300c102b615982da813b0afc15d882a80f31b44314868d00f2118204dc519012f1b0400e8083949a1b3403cc2cb1b51008e137802280cf1b1c170823e80c7007428b807880af15345b58202804b151c69c4023821e018a00cc45b097a3172005c00b042e021402b80190592071c0a1401980ae002c10b8085038e008c22e809b00ce2f4404e80330856059409884a70a0a025c012801905b20a942e986c10d922934366865508ce11845c08c750105025e01987330e561fbc04b40678016085c042805717de026c22e85fd0016008c033811502620302033c09b08ba17f40058217010a015c0118c9900ce069204dc14d00ad025e39c869f0e51015e10b80850016008c22e805701de054a02bc02308ba054c0058217010a063413f8d4b0016085c042818d013200542e080ad05ce27ca005c00b042e0214308805680ef01dc3c9405780ae00cc0118165012e085c042875d01621cdc3da87d1159a14541c586c101361bc2058c0230162071439b40b180ae045204dc6cd149a0b24549837503f2026a04bc00b042e021430880570066008c0058559042e02140f789b50161024e05687c2810706d43e24079825a11843458a4d057e13f46fc8a6b1b5213dc25a85a507b211cc30380790c05015e011845d010611dc04180970016085c04280930a8a03e456185f10d9e106402b85930235024e041809707ea008c39b875d0fa210ac15480930d9e1f0c1128d2d14a61ffc3c640938856008c39b8437073a02d45298092816b1b44314817e8127041468140838016085c0428611012e008c39b80931369019e041843d014233ec05c80668127024c3e8409788ba025c01184770016085c04280b70a8a025c21b80f903a62b0c25985f1016a10642f38521018a131457f8a9705e204141e540c58be2066205bc45d012e008c23b80b7012e031406481c50f85031621582790412085c042844308c21a2c3468db314a61d7c6788300816f008c39b40b58a8a03e40e98ac3096617c420d85e70ada32dc0b14097801615640118217010a07bc04b8611016310ac39b816508c21f4434682bf14a613f46fc84b50eba0aa400e85d10a16123440e40978016085c0428611079e008c39b87d1012e1e743de81d90eb9025e01187370fa210ac10b80850886118434586cd149a0b0c549837503f207dc5d74093857e) (ReplayFast.packedGroup 6 0x9a04fc31d004d027618d802681330c640134097862e009a04ac315004d0246189802681130cdc01340878666009a033c45100cd02161f380f48093112402440839a9a32ea03fc327004d01f604383d507a6260203cc97d010e0f5c4f04077874e153200fc01f069a009a039c4a115bd017e1a5805480b30d1c02f8027804e05443c88027029e008c013814b00e60164373872d081614142888d170ea9016602c80231ae61e9a039c7650046335402c4063801a047c01140598f56008c38c8657004e01640a5802680b30114396405580aa1ea202bc14b0009015602a805900ae018c4a6400b88660d4c005406f8876008a033c52109e90186293806080cb01944e08195135901960d1819d1331018e02c831d12b101861798b2280b726844c68dd31255016602a805706660c6c4a74057866e0cd408b405583022d5419c83231449014e35889f880a30e741d28106809710cc5c440398536005c11840358b36008a000c00100e500ce0008396805300041ca40278002216200dc01b0a7e33aa011c00101c1007e0c480cd0e3604cc1958a1e803b10e406040199262272c06c8964802b10b44b3400b889a1092002c0010f91000e22382068003002c3c080190002007c00e8005000600540058050803f001400a842b0542000c00c8559003e00040f780330f86019c3c3838b0c9e073c389868d0b4e169452985d10d7e174a00ec05b0f85005601187c300020064001801d00b60052011c79d10aa000c0028d2d0f19005600f838b002a012c0758792803b10ac0028441003e0344231801d01321e740a48026803b1a2c366842b000600642ac8005000207bc00a86c701ba052439482bf0039000e00c8005003e0004014842b0d320e2c00187c300b60352001c01f000a008c014842b0d320e2c00c8559000200d400184590e6d000e0028003005100d621582b3088200040f787571af62e0c30487150cae16342c5850b0b4e1b3403283810bb9009e21580270eb900a601487c30066006402d800080530a9c0118005003e0184014838b07221ed43ce875d0f7a052404f87370d82020c02c40298856008c002801f0f3a1d740a48027816e1cda011c00100460066002800103de0064013802900de09bc01c819a804f0014220801f01a200d40138055003e00142208035004e0064029875b0f1605b43d981490e6a34b43e180c901b60db43dd4053806a001422080a1003d00d600c80050016007c0688099006a0e4c029877308560ae40cf4035803e034404c8019000a1e6c3c58d2d0069014e00f80d10132001422080010726014c05582a70b9e141453040538882031c231868b0d9a1b1c40a8786803300643e6803990060012014c00b00ed006600f801907261f3200cc01f000a110400c802700521d6c21580b7006900a60028441003205e2013c0530f35006600c80010592071c16b8643015607944078017007218cc02b4019800a1104005801f01a2031c06984630d1a294c00c869900c5006606380050882007c06880d308c61a3452980330f86002c3c087cd004e006401481490fd1009e00f80d101a6001422087cd0032009c42a40638efe16443bc4055829202b2028c78100ce1e3201ac1490e6900a6000879d0f6a1d7460c84290a2602243a480630c7e0552013c0010f3a01f43da402381ca151c0e382c905ae299c0c1802717ea079a00fc6f1029a001400f803500021e743e18803012e1f3200fc0230f9a200c3ce40018ede00040a4801f057a110400081a700a20a9c01487c3019201542de86570fe2092202ac4410f2a2fc441c80e8805300a400f842b0002069c1538051088201543ce85bd089e19641c88a53013d015600081a700c21ef2028c0010052007c0d3844100a210a43da40518f6a1e741c5844e805300040a386f0803f00040d382a700a200a400f8147055e10ac00a86f30b7a196c08986550a0a032465087c3013a1eaa028c001034e0a9c00a87bf17e21b2c0a4860f0b7a1e7a014c0150002069c01a80330f8610fc3db86f308520e2c2278666803f04d400a8a6e8003000439280290002007c15e814d00a21caa00fc01f00031dbc0538029010a00040118055010a053403f4055854e00d4215814d0ce214142e98a5318f202543cb4001888601540008079006a053406480a30f2d01e6153842b006a018c5298bd50ce1015602a814d0ee900061538001006a10ac0a686710a0a174c5298c79012a01e2000c03506be03440008090814f00a421582bb006a00540a6867104661e7a051c7c101ce1df203cc45d1096211c31181b0805300a439b4063888601e2014c0290edd007615384430d161a34366808314a617742ed801d0ba2169c2d286be805300a4031800b00521bc43c08159149a1a2c0de862914a60cfc3da809f8f5210ac1538bd51941018e3e180c9006500a63b786f1000a0afc014844302b218ac36b85dd0a66018c6a787c280c70f3c21589b50fed00a63b780330f86031c19f80c30fed007e00a8738800b00543e84003854e10ac05840018856018415382bb088604b45f68535026e19b400f86d10da61b5c3668a4b0b8e0e3c1eb83d507a2294c086810b01721434283855f081e174405983510c06162c30c861b000a1994239800305d613040f881730522000410d82190051005600580150f01015601a82af00c5)) (q (ReplayFast.packedGroup 6 0x18c033804f0696012c03a805d011e14ec0768b270a6e02fc1ad801302d21a1c5804001800a0074038806300de035c000867f00ae042405180230fa21cdc0df8a4a8003000401140058102018a000c071005a00a404887c3009e026c1af806300ce13e42b9809f00a215642cd8083000a0cf4019898301e600fc1ed8000800b018c033804f00b20014009402d809e026c03180670ae6010c647402980c6019c027809b09f215cc04f8051010628c4038806300ce28b4513804f01360d7c2b9809f00a206442ac8353191e00a42bd8681145e1a84016408380e213241a980828003000451f4091816e018a044c09700450126024804e8103019c5be402b868600aa03ac08b068501ce026813c80d7022c0c5406381461f4401180c700ae01ac031872b056635ec5558723090e1c92031c0c701461f4403582bf00e601c40314073996a1e72035c02300ae195c022873680cf13ac0274033819600ca003c0070746022c0748067006a05ac04e40678116039c02c84c306a6334402c8067017501a612180c080bb00740388ceb04ee2c7c0908684809f008c00b87488097022c68a401380da01a400940438b960e9c066403b809a00ec09e4031806a00c201cc0dd006300c401c8023009e008c025800d008500c600e802300ba00c4048405d813a0174040800d0936008c021c0e7019a01fc0598c8e80670cf448c898b0086263c19d899100460d7c01980d912c602b406189928067008c19e833b06be24644c58043132212c4019898e80cb02a404580d080b701fc073403d803a00e401a809d00620244011403980ea00aa00bc19101ce005c37f8b8d01a9005e00b803501ca064401c80e30062190201cc0e7002e064402f85690079005e0c880c5002e02e41a980e701b6101401c8b8d01aa01cc59f805b00ca02c201cc0c50322005c06d840501ca02e402682450dfe01ac063816b167e0be401c891b00b60a1c04480cd07be0254097893e81b7039406280b9009a064406d82450dfe01ac19d819681b7031407380b903222e3406a833d032d0356072804d14f601ac02c40b98322039435b80e6816f022c0604025804a1a12059c3a3073e1012058c0a910d226544898b3e815b0dac0528368814f01a402f40a38a86039c01140a18562055a04fc0c50045025e026824501ce159c0624089812e028404488f2812f21cc04f886c80cb028403240919756039203ac091006a01d201cc03904d200d404e4039803a00e2048c035014602440598a2c80eb03ac04b8a388073180402c4017806a005c052801d00ea017200bc035018e00740528017050e044403a80d4802f008c1dd83b5002e0a1401c80cc802f008c1dd83b50772082411b801701990276056809d014e02844ae40ad9472289c0568956814f027c04e40a381d6285c04f8a20812f025c513409d945a02244a84095850e07ac1424081810202544a8809d12ad025605880a7144d020651b895b014228aa03fc4c3017500ae03f8080804f009c015802700fb277c072404f818a013c03e83be804f009c06d8027012a251c048894c812b009c05080b71425021e422818a80ff01fc04380a280ff025404e807f1429025650d80951449028e04080a301722842040c0811432284c04f8a1e8103020451180971465020604880b314510016040800481af035c00240c181820012076caed000903ae0ed800481d3131c00240e78d3a0012072c6ad000903861e0800481bb09c40024045808a0012069cc83000903462378004818b320400240a988960012052c4010009022e1ff800480e3113400240538be60012028c46b0009013e2348004809b10cc002403b874e010200ec14f000900660688005007600642438022803300140a5800b000a00640bb814b05fe03140548ab9011615541db846d0315002e005800480330344002814f014a031c1408417003a1bc40978018806b11b4002401d803a029406384170502001423689d2803b001405280c7029e071c0a58435006a1614029804d00a2350402780ed00e225dc3218b61003a034c1a184eb0bed034e1b58bcb190d014602680350b0a062c02880d0809b071c0298035009a06bc0698a9e80a70b4460e404d800a031c052814b00a500d6002844d029e10d41e6804d0069014e20b87c3024e170402940a5814a03463218022814b071c16482d7014a008c6df8a650a990296002803b81ba029401d80d081bf2a5400240dd804602ac41b40bb809613b2019c03301750206040807b14e5036e058809d00fe250a06bc3ff16c1026622282b314922fca010cb211bda008203ec04b09b901e603e80788097125c24d804b0009009e0138a19128a029c508402781ae009c04c8a2281af252c04a89528097012c01140d59282280c05089fa80c30324011405d93b6278c04c893c8017008c06a80d706a602ac02e80610d3a1ab410f800a81af1f4401186ad015e1f3439b813916750356011844d100101de56b898280172dac00580770d39034e055802281a32a5401140cd80160012063c1510009030e2af80008183061417740338cfa00ca029c69b00a627d41ed8a0680a70f5402940bf89922ce2019c311006502ee188830c80530c440144027865e009a05cc32d004d02de195802681670ca401340b1866a009a056c325004d029e191802681470c8401340a1863e) (q (ReplayFast.packedGroup 4 0x49403c40058dba000400e801f000a1bbc02b8011056200543754021804200941d9802701bd009600080e700fe017a010c6ff19ca05ac02a8ce50dfe00dc03e401f80360d4c01081b3003d0086007802105fa125c01540218036007e03880bd0082039a00dc001001e031400282d50bed004600e86da801f007400780110033000402d803c802302943754007803a10141a9804d00e618941d18cd5011a34c40038b08801f00c402b800f00020074002800b0db61f4402280b50db9003e02b83ab003a01c42e4808b006a04ac03980191806004400780f701e200bc599864303a2178c14f4019803a022c01a80730032338c03b4019824e0214671400980e20194045804d06a62c9c6a780571afa191c0434005803a031c3724001803a1bc400080570e6d000605187d100020a946958657000a1f0c04c80930d2601243b740018002014c3ce400580c201c400e8009000a000401a806300ce028c1a5801b0c6a00942a38353003d00260028009003201ec00080350111007e000803500c6019c1a1802100bd006600e8019000200d403180cf027e01a2004c06300120e9408c806a8013013c0bb800500322dac000803500c6019c027800900da007c55281ba8033000401a806300ce029c0274005962e0012009ca6d0031001602b8001006a) (ReplayFast.packedGroup 3 0x15c00280030002004416a801b002202840118013054a37cc32b80451046005401c8866800b004416a8003003602840118013018a00143eb80150e62037400c400580460014006801c8007000c39b40058046005c3e980111a2e205c00785050e62011c17d4003804600143e18447004600441528a51000602bc06985550edd001600480c9000e0082000c0010015000e0018004803b01c408f401b800217da009c0010f990026038807306a6172403780090b7235f41d1860501c10046063879c801f02ac00940058046003c68b801d0009003e00e8005003a149c007801b018a039407385e1008200ec03983a30dda))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19528 : (runProg 6 (evenMask 217) (s19528,get4 s19528 0) p19528).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h60 h64 h76 h78 h80 h88 h94 h99 h103 h104 h124 h126
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4109 u12 12) u60 60) u76 76) u124 124)
  have u81 := (R (R (R (R Z4110 u12 12) u60 60) u76 76) u124 124)
  have u33 := (R (R (R (R Z4111 u12 12) u60 60) u76 76) u124 124)
  have u97 := (R (R (R (R Z4112 u12 12) u60 60) u76 76) u124 124)
  have u62 := (R (R (R (R (R Z5054 u12 12) u60 60) u76 76) u124 124) u126 126)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s19528 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5362,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1197 u88 88),(R Z7709 u104 104),(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z2279,Z3320⟩,⟨⟨(R u65 Z233 65),Z6080,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1462 u76 76) u124 124),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3694⟩,⟨⟨(R u78 Z502 78),(R Z6620 u104 104),(R u78 Z502 78),(R u78 Z502 78)⟩,(R Z1759 u97 97),(R u113 Z2720 113),Z4790⟩,⟨⟨Z979,(R (R Z7341 u24 24) u88 88),Z979,Z979⟩,(R (R u103 Z2027 103) u104 104),(R u113 Z2934 113),(R (R (R (R Z4988 u12 12) u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5472,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1323,(R Z7758 u64 64),Z1323,Z1323⟩,(R u109 Z2323 109),Z3422⟩,⟨⟨(R u78 Z288 78),Z6252,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u29 Z1501 29),(R u113 Z2554 113),Z3799⟩,⟨⟨Z558,Z6800,Z558,Z558⟩,Z1826,Z2772,(R (R Z4921 u12 12) u76 76)⟩,⟨⟨Z1004,(R (R (R Z7504 u24 24) u88 88) u104 104),Z1004,Z1004⟩,(R u109 Z2116 109),(R (R Z2998 u124 124) u126 126),(R (R Z5012 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5635 u60 60) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1370,(R Z7831 u64 64),Z1370,Z1370⟩,(R u45 Z2385 45),Z3531⟩,⟨⟨Z340,Z6436,Z340,Z340⟩,(R u93 Z1580 93),Z2600,Z3873⟩,⟨⟨(R u80 Z757 80),(R Z6838 u64 64),(R u80 Z757 80),(R u80 Z757 80)⟩,Z1864,Z2820,(R (R Z4942 u12 12) u76 76)⟩,⟨⟨(R Z1041 u88 88),(R Z7599 u99 99),(R Z1041 u88 88),(R Z1041 u88 88)⟩,Z2182,(R Z3048 u124 124),(R (R Z5043 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z5813,(R Z165 u12 12),(R Z165 u12 12)⟩,Z1407,(R (R Z2458 u16 16) u64 64),Z3632⟩,⟨⟨(R u80 Z381 80),Z6516,(R u80 Z381 80),(R u80 Z381 80)⟩,(R (R (R Z1632 u16 16) u24 24) u64 64),Z2661,(R (R Z4738 u12 12) u76 76)⟩,⟨⟨Z922,(R (R Z6889 u24 24) u88 88),Z922,Z922⟩,Z1936,(R (R Z2864 u24 24) u64 64),(R (R Z4966 u12 12) u76 76)⟩,⟨⟨Z1131,(R (R (R Z7658 u24 24) u88 88) u99 99),Z1131,Z1131⟩,Z2221,Z3242,(R (R Z5244 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5379 u60 60) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1281 93),(R Z7717 u64 64),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R (R Z2294 u76 76) u124 124),Z3331⟩,⟨⟨Z263,Z6180,Z263,Z263⟩,(R u29 Z1468 29),(R u49 Z2525 49),Z3756⟩,⟨⟨Z512,(R Z6652 u64 64),Z512,Z512⟩,(R Z1763 u97 97),(R u62 Z2742 62),Z4817⟩,⟨⟨(R Z984 u81 81),Z7351,(R Z984 u81 81),(R Z984 u81 81)⟩,Z2044,(R u62 Z2952 62),(R (R Z4996 u12 12) u76 76)⟩⟩,⟨⟨⟨Z61,Z5531,Z61,Z61⟩,⟨Z1342,(R Z7776 u99 99),Z1342,Z1342⟩,(R u45 Z2331 45),Z3462⟩,⟨⟨Z292,Z6288,Z292,Z292⟩,(R u62 (R u29 Z1509 29) 62),(R u113 Z2558 113),Z3827⟩,⟨⟨(R Z562 u76 76),(R Z6809 u99 99),(R Z562 u76 76),(R Z562 u76 76)⟩,Z1830,(R Z2781 u126 126),(R (R Z4925 u12 12) u76 76)⟩,⟨⟨Z1018,Z7516,Z1018,Z1018⟩,(R Z2133 u97 97),Z3017,(R (R (R (R Z5018 u12 12) u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5735 u60 60) u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1386,(R u45 Z2398 45),Z3540⟩,⟨⟨(R u103 Z344 103),(R (R Z6456 u24 24) u88 88),(R u103 Z344 103),(R u103 Z344 103)⟩,(R u93 Z1590 93),(R u113 Z2612 113),Z3878⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z6842,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,(R Z1868 u99 99),(R u103 Z2827 103),(R (R (R (R Z4949 u12 12) u60 60) u76 76) u124 124)⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z7634 u24 24) u88 88) u99 99),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2186,(R u109 (R u93 Z3147 93) 109),(R (R (R (R Z5048 u12 12) u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨Z177,(R (R Z5984 u24 24) u88 88),Z177,Z177⟩,Z1411,(R u80 Z2471 80),Z3641⟩,⟨⟨Z406,(R Z6540 u104 104),Z406,Z406⟩,(R (R Z1654 u88 88) u94 94),Z2670,(R (R Z4742 u12 12) u76 76)⟩,⟨⟨Z927,(R (R Z6975 u24 24) u88 88),Z927,Z927⟩,Z1968,Z2871,(R (R Z4972 u12 12) u76 76)⟩,⟨⟨(R (R Z1145 u88 88) u94 94),(R (R (R (R Z7666 u24 24) u64 64) u88 88) u104 104),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,(R Z2236 u99 99),Z3260,(R (R Z5282 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5387 u60 60) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1293 93),(R (R Z7733 u99 99) u104 104),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u109 Z2313 109),Z3341⟩,⟨⟨Z276,(R Z6200 u99 99),Z276,Z276⟩,(R (R u29 Z1483 29) u61 61),(R u49 Z2530 49),Z3762⟩,⟨⟨(R Z534 u12 12),(R (R Z6719 u24 24) u88 88),(R Z534 u12 12),(R Z534 u12 12)⟩,Z1818,(R u62 Z2749 62),Z4864⟩,⟨⟨Z989,(R Z7387 u64 64),Z989,Z989⟩,Z2048,(R Z2970 u60 60),(R (R Z5002 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5558,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1354 u94 94),(R (R Z7796 u64 64) u99 99),(R Z1354 u94 94),(R Z1354 u94 94)⟩,(R u109 Z2356 109),Z3495⟩,⟨⟨Z308,Z6392,Z308,Z308⟩,(R u29 Z1556 29),(R u49 Z2578 49),Z3849⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R (R Z6818 u24 24) u88 88),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,Z1834,(R Z2786 u126 126),(R (R Z4930 u12 12) u76 76)⟩,⟨⟨Z1030,(R (R (R Z7570 u24 24) u88 88) u104 104),Z1030,Z1030⟩,Z2152,Z3038,(R (R Z5024 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5751 u60 60) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1393,(R u109 (R u103 Z2419 103) 109),Z3589⟩,⟨⟨Z353,(R (R Z6472 u24 24) u88 88),Z353,Z353⟩,(R u93 Z1594 93),Z2628,Z3882⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (R Z6855 u64 64) u99 99),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,(R (R Z1894 u33 33) u39 39),Z2831,(R (R Z4954 u12 12) u76 76)⟩,⟨⟨(R Z1091 u81 81),(R (R Z7639 u24 24) u88 88),(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z2193,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R (R (R Z5055 u12 12) u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z6004,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1415,(R u49 Z2490 49),Z3651⟩,⟨⟨(R u65 Z441 65),(R Z6576 u99 99),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1749,(R Z2678 u124 124),(R (R (R (R Z4748 u12 12) u60 60) u76 76) u124 124)⟩,⟨⟨Z941,(R (R (R Z7110 u24 24) u88 88) u104 104),Z941,Z941⟩,(R Z1973 u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z4978 u12 12) u76 76)⟩,⟨⟨Z1160,(R (R (R Z7677 u24 24) u64 64) u88 88),Z1160,Z1160⟩,(R Z2240 u99 99),Z3299,Z5302⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5421,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1316,(R Z7741 u104 104),Z1316,Z1316⟩,(R u109 Z2318 109),Z3359⟩,⟨⟨Z283,(R Z6232 u64 64),Z283,Z283⟩,(R u93 Z1493 93),(R u113 Z2550 113),Z3769⟩,⟨⟨Z554,(R Z6778 u64 64),Z554,Z554⟩,Z1822,(R u62 Z2754 62),Z4875⟩,⟨⟨Z997,(R Z7492 u99 99),Z997,Z997⟩,(R Z2053 u39 39),(R (R Z2994 u124 124) u126 126),(R (R Z5007 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5610,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1359 u94 94),(R (R Z7807 u64 64) u104 104),(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u109 (R u78 Z2362 78) 109),Z3505⟩,⟨⟨Z332,Z6408,Z332,Z332⟩,(R u29 Z1566 29),(R u49 Z2588 49),Z3857⟩,⟨⟨(R Z746 u16 16),(R (R Z6822 u24 24) u88 88),(R Z746 u16 16),(R Z746 u16 16)⟩,Z1838,(R Z2810 u39 39),(R (R Z4936 u12 12) u76 76)⟩,⟨⟨(R Z1037 u88 88),(R Z7580 u104 104),(R Z1037 u88 88),(R Z1037 u88 88)⟩,Z2176,Z3044,(R (R Z5036 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z139 u99 99),(R (R Z5780 u60 60) u124 124),(R Z139 u99 99),(R Z139 u99 99)⟩,Z1402,(R u109 (R u103 Z2423 103) 109),Z3615⟩,⟨⟨Z366,(R (R Z6488 u24 24) u88 88),Z366,Z366⟩,(R (R Z1628 u24 24) u64 64),(R Z2652 u60 60),Z3886⟩,⟨⟨(R Z907 u17 17),Z6863,(R Z907 u17 17),(R Z907 u17 17)⟩,(R u109 (R u103 Z1911 103) 109),Z2840,(R (R Z4960 u12 12) u76 76)⟩,⟨⟨(R Z1119 u24 24),(R (R Z7646 u24 24) u88 88),(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z2205,(R (R Z3232 u61 61) u64 64),Z5223⟩⟩,⟨⟨⟨(R u1 Z207 1),Z6040,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1440,(R u113 Z2508 113),Z3675⟩,⟨⟨(R Z455 u77 77),(R Z6596 u99 99),(R Z455 u77 77),(R Z455 u77 77)⟩,Z1753,(R u113 Z2708 113),Z4775⟩,⟨⟨Z968,(R (R Z7271 u64 64) u104 104),Z968,Z968⟩,(R u103 Z2019 103),(R u113 Z2921 113),(R (R Z4982 u12 12) u76 76)⟩,⟨⟨Z1187,(R Z7703 u99 99),Z1187,Z1187⟩,Z2247,(R (R Z3313 u124 124) u126 126),Z5342⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5373,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1198 u88 88),(R (R Z7711 u64 64) u104 104),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R (R Z2291 u76 76) u124 124),Z3327⟩,⟨⟨(R Z244 u77 77),Z6092,(R Z244 u77 77),(R Z244 u77 77)⟩,(R (R Z1463 u76 76) u124 124),Z2522,Z3716⟩,⟨⟨(R u78 Z503 78),(R Z6624 u104 104),(R u78 Z503 78),(R u78 Z503 78)⟩,(R Z1760 u97 97),Z2731,Z4799⟩,⟨⟨Z980,(R (R (R Z7342 u24 24) u64 64) u88 88),Z980,Z980⟩,(R (R u103 (R Z2028 u99 99) 103) u104 104),(R u113 Z2939 113),(R (R Z4990 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5507 u60 60) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1327,(R (R Z7769 u99 99) u104 104),Z1327,Z1327⟩,(R u109 Z2325 109),Z3427⟩,⟨⟨Z289,(R Z6260 u99 99),Z289,Z289⟩,(R u29 Z1502 29),(R u113 Z2555 113),Z3820⟩,⟨⟨(R Z559 u76 76),(R Z6805 u64 64),(R Z559 u76 76),(R Z559 u76 76)⟩,Z1827,Z2773,(R (R Z4922 u12 12) u76 76)⟩,⟨⟨Z1005,(R (R Z7505 u24 24) u88 88),Z1005,Z1005⟩,(R u109 Z2121 109),Z2999,(R (R Z5014 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5669 u60 60) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1374,(R Z7832 u64 64),Z1374,Z1374⟩,(R u45 Z2386 45),Z3533⟩,⟨⟨(R u103 Z341 103),Z6440,(R u103 Z341 103),(R u103 Z341 103)⟩,(R u93 Z1581 93),(R u113 Z2602 113),Z3874⟩,⟨⟨(R u80 Z758 80),(R Z6839 u99 99),(R u80 Z758 80),(R u80 Z758 80)⟩,(R (R Z1865 u99 99) u104 104),(R u103 Z2821 103),(R (R Z4943 u12 12) u76 76)⟩,⟨⟨Z1042,(R Z7605 u104 104),Z1042,Z1042⟩,Z2183,(R Z3049 u124 124),(R (R (R (R Z5044 u12 12) u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z5815 u60 60) u124 124),(R Z166 u12 12),(R Z166 u12 12)⟩,Z1408,(R (R Z2459 u16 16) u64 64),Z3633⟩,⟨⟨(R u80 Z384 80),Z6524,(R u80 Z384 80),(R u80 Z384 80)⟩,(R u80 Z1638 80),Z2664,(R (R Z4739 u12 12) u76 76)⟩,⟨⟨Z923,(R Z6931 u64 64),Z923,Z923⟩,Z1937,(R (R Z2865 u24 24) u64 64),(R (R Z4968 u12 12) u76 76)⟩,⟨⟨Z1140,(R (R (R (R Z7659 u24 24) u64 64) u88 88) u99 99),Z1140,Z1140⟩,Z2222,Z3255,(R (R Z5255 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5381,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1286 93),Z7724,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u45 Z2297 45),Z3335⟩,⟨⟨(R Z271 u14 14),Z6184,(R Z271 u14 14),(R Z271 u14 14)⟩,(R u29 Z1470 29),(R u49 Z2526 49),Z3758⟩,⟨⟨Z525,Z6656,Z525,Z525⟩,(R (R Z1786 u33 33) u39 39),(R u62 Z2743 62),Z4822⟩,⟨⟨(R Z985 u81 81),(R (R Z7369 u64 64) u99 99),(R Z985 u81 81),(R Z985 u81 81)⟩,Z2045,(R u62 Z2953 62),(R (R Z4998 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5541,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1347,(R (R Z7781 u64 64) u99 99),Z1347,Z1347⟩,(R u62 (R u45 Z2332 45) 62),Z3465⟩,⟨⟨(R u78 Z293 78),(R (R Z6356 u24 24) u88 88),(R u78 Z293 78),(R u78 Z293 78)⟩,Z1553,Z2575,Z3829⟩,⟨⟨(R Z563 u76 76),(R Z6810 u104 104),(R Z563 u76 76),(R Z563 u76 76)⟩,Z1831,(R Z2782 u126 126),(R (R Z4926 u12 12) u76 76)⟩,⟨⟨Z1019,(R Z7521 u64 64),Z1019,Z1019⟩,Z2136,Z3018,(R (R Z5020 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5739,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1388,(R u109 Z2409 109),Z3572⟩,⟨⟨(R u103 Z345 103),(R (R (R Z6460 u24 24) u88 88) u99 99),(R u103 Z345 103),(R u103 Z345 103)⟩,(R u93 Z1591 93),(R u113 Z2614 113),Z3879⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R (R Z6848 u99 99) u104 104),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,(R (R Z1869 u99 99) u104 104),Z2828,(R (R Z4951 u12 12) u76 76)⟩,⟨⟨(R u93 Z1077 93),(R (R (R Z7635 u24 24) u88 88) u104 104),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2187,(R u109 (R u93 Z3150 93) 109),(R (R Z5050 u12 12) u76 76)⟩⟩,⟨⟨⟨Z180,Z5992,Z180,Z180⟩,Z1412,(R u80 Z2474 80),Z3642⟩,⟨⟨(R u1 Z408 1),Z6544,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1733 u33 33),Z2673,(R (R Z4744 u12 12) u76 76)⟩,⟨⟨(R Z932 u81 81),(R (R (R Z6981 u24 24) u64 64) u88 88),(R Z932 u81 81),(R Z932 u81 81)⟩,Z1969,Z2877,(R (R Z4974 u12 12) u76 76)⟩,⟨⟨(R Z1146 u94 94),(R (R Z7668 u24 24) u88 88),(R Z1146 u94 94),(R Z1146 u94 94)⟩,(R Z2237 u99 99),Z3261,Z5284⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5389,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u93 Z1299 93),(R Z7734 u99 99),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u109 Z2314 109),Z3351⟩,⟨⟨Z277,(R Z6204 u104 104),Z277,Z277⟩,(R u93 Z1489 93),(R u49 Z2531 49),Z3763⟩,⟨⟨(R Z536 u12 12),(R (R Z6736 u24 24) u88 88),(R Z536 u12 12),(R Z536 u12 12)⟩,Z1819,Z2750,(R (R Z4865 u60 60) u124 124)⟩,⟨⟨Z991,(R Z7391 u64 64),Z991,Z991⟩,Z2050,Z2982,(R (R Z5003 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5588,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1355 u94 94),(R Z7797 u104 104),(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R u109 Z2357 109),Z3496⟩,⟨⟨Z314,Z6396,Z314,Z314⟩,(R u29 Z1557 29),(R u49 Z2579 49),Z3852⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u94 94),(R (R Z6819 u24 24) u88 88),(R (R u78 (R Z722 u77 77) 78) u94 94),(R (R u78 (R Z722 u77 77) 78) u94 94)⟩,Z1835,Z2787,(R (R Z4931 u12 12) u76 76)⟩,⟨⟨Z1031,(R (R Z7571 u24 24) u88 88),Z1031,Z1031⟩,Z2156,Z3041,(R (R Z5025 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5757,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1394,(R u109 Z2420 109),Z3591⟩,⟨⟨Z354,(R (R Z6476 u24 24) u88 88),Z354,Z354⟩,(R u93 Z1595 93),(R Z2649 u60 60),Z3883⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R Z6856 u104 104),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,(R u109 (R u103 Z1899 103) 109),(R u103 Z2832 103),(R (R Z4955 u12 12) u76 76)⟩,⟨⟨Z1095,(R (R (R Z7642 u24 24) u64 64) u88 88),Z1095,Z1095⟩,Z2197,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z5205 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z191 u76 76),Z6008,(R Z191 u76 76),(R Z191 u76 76)⟩,Z1418,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3665⟩,⟨⟨(R u65 Z446 65),(R Z6580 u99 99),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1750,(R Z2679 u124 124),(R (R Z4750 u12 12) u76 76)⟩,⟨⟨Z943,(R (R (R Z7117 u24 24) u64 64) u88 88),Z943,Z943⟩,(R Z1974 u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z4979 u12 12) u76 76)⟩,⟨⟨(R Z1169 u24 24),(R (R (R Z7687 u24 24) u64 64) u88 88),(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R Z2241 u99 99),Z3310,(R (R Z5311 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5430,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1317,(R Z7742 u104 104),Z1317,Z1317⟩,(R u109 Z2319 109),Z3380⟩,⟨⟨(R u78 Z284 78),Z6240,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u93 Z1495 93),(R u113 Z2551 113),Z3787⟩,⟨⟨Z555,Z6793,Z555,Z555⟩,Z1823,Z2763,(R (R Z4886 u60 60) u124 124)⟩,⟨⟨Z998,Z7495,Z998,Z998⟩,(R u45 Z2084 45),(R (R Z2995 u124 124) u126 126),(R (R Z5008 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5611,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1360,(R (R Z7811 u64 64) u104 104),Z1360,Z1360⟩,(R u109 (R u78 Z2364 78) 109),Z3506⟩,⟨⟨(R u103 Z333 103),(R Z6416 u99 99),(R u103 Z333 103),(R u103 Z333 103)⟩,(R u29 Z1567 29),(R u49 Z2589 49),Z3861⟩,⟨⟨(R Z747 u16 16),(R (R Z6823 u24 24) u88 88),(R Z747 u16 16),(R Z747 u16 16)⟩,Z1858,(R u103 Z2816 103),(R (R Z4938 u12 12) u76 76)⟩,⟨⟨(R Z1038 u88 88),Z7582,(R Z1038 u88 88),(R Z1038 u88 88)⟩,Z2177,Z3045,(R (R Z5038 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,(R (R Z5787 u60 60) u124 124),Z141,Z141⟩,Z1403,(R u109 Z2424 109),Z3618⟩,⟨⟨(R Z375 u16 16),(R (R (R Z6492 u24 24) u64 64) u88 88),(R Z375 u16 16),(R Z375 u16 16)⟩,(R (R Z1629 u16 16) u64 64),(R Z2653 u60 60),(R (R Z4734 u12 12) u76 76)⟩,⟨⟨(R Z908 u17 17),(R Z6868 u64 64),(R Z908 u17 17),(R Z908 u17 17)⟩,(R u109 (R u103 Z1912 103) 109),Z2843,(R (R Z4962 u12 12) u76 76)⟩,⟨⟨(R Z1121 u24 24),(R (R (R Z7651 u24 24) u64 64) u88 88),(R Z1121 u24 24),(R Z1121 u24 24)⟩,Z2209,(R (R Z3234 u61 61) u64 64),Z5226⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6052,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1441,(R u113 Z2511 113),Z3679⟩,⟨⟨(R u78 Z491 78),(R (R Z6600 u64 64) u99 99),(R u78 Z491 78),(R u78 Z491 78)⟩,Z1754,(R u113 Z2713 113),Z4780⟩,⟨⟨Z969,(R Z7323 u99 99),Z969,Z969⟩,(R (R u103 (R Z2024 u99 99) 103) u104 104),(R u113 Z2927 113),(R (R Z4984 u12 12) u76 76)⟩,⟨⟨Z1193,(R (R Z7704 u64 64) u99 99),Z1193,Z1193⟩,Z2253,(R Z3315 u124 124),Z5343⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5376,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z1199 u88 88),Z7715,(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R (R Z2292 u76 76) u124 124),Z3328⟩,⟨⟨Z247,Z6104,Z247,Z247⟩,(R (R Z1464 u76 76) u124 124),(R u49 Z2523 49),Z3735⟩,⟨⟨(R u78 Z504 78),(R (R Z6628 u64 64) u104 104),(R u78 Z504 78),(R u78 Z504 78)⟩,(R Z1761 u97 97),Z2734,Z4809⟩,⟨⟨Z982,(R Z7344 u99 99),Z982,Z982⟩,(R u103 (R Z2029 u99 99) 103),Z2942,(R (R Z4991 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5518 u60 60) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1335,(R (R Z7770 u99 99) u104 104),Z1335,Z1335⟩,(R u109 (R Z2328 u77 77) 109),Z3430⟩,⟨⟨(R u78 Z290 78),(R Z6264 u104 104),(R u78 Z290 78),(R u78 Z290 78)⟩,(R u62 (R u29 Z1504 29) 62),(R u113 Z2556 113),Z3823⟩,⟨⟨(R Z560 u76 76),(R (R Z6806 u24 24) u88 88),(R Z560 u76 76),(R Z560 u76 76)⟩,Z1828,Z2776,(R (R Z4923 u12 12) u76 76)⟩,⟨⟨Z1009,(R (R Z7506 u24 24) u88 88),Z1009,Z1009⟩,(R u109 Z2122 109),Z3011,(R (R Z5015 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5721,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1380,(R Z7842 u64 64),Z1380,Z1380⟩,(R u45 Z2394 45),Z3534⟩,⟨⟨(R u103 Z342 103),Z6444,(R u103 Z342 103),(R u103 Z342 103)⟩,(R u93 Z1582 93),(R u113 Z2603 113),Z3875⟩,⟨⟨(R Z776 u77 77),(R Z6840 u104 104),(R Z776 u77 77),(R Z776 u77 77)⟩,(R (R Z1866 u99 99) u104 104),Z2822,(R (R Z4945 u12 12) u76 76)⟩,⟨⟨(R u29 Z1044 29),(R Z7606 u104 104),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2184,(R Z3050 u124 124),(R (R Z5046 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z167 u12 12),Z5849,(R Z167 u12 12),(R Z167 u12 12)⟩,Z1409,(R (R Z2460 u16 16) u64 64),Z3635⟩,⟨⟨(R u80 Z390 80),Z6528,(R u80 Z390 80),(R u80 Z390 80)⟩,(R u80 Z1642 80),Z2666,(R (R Z4740 u12 12) u76 76)⟩,⟨⟨Z924,(R (R Z6971 u24 24) u88 88),Z924,Z924⟩,Z1948,Z2867,(R (R Z4969 u12 12) u76 76)⟩,⟨⟨(R (R Z1142 u88 88) u94 94),(R (R (R Z7660 u24 24) u88 88) u104 104),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,Z2225,Z3258,Z5268⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5383,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1287 93),Z7727,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u45 Z2303 45),Z3337⟩,⟨⟨(R Z273 u14 14),(R (R Z6188 u24 24) u88 88),(R Z273 u14 14),(R Z273 u14 14)⟩,(R u29 Z1474 29),(R u49 Z2527 49),Z3759⟩,⟨⟨Z530,Z6680,Z530,Z530⟩,(R (R Z1788 u33 33) u39 39),(R u62 Z2745 62),Z4825⟩,⟨⟨(R Z986 u81 81),(R Z7370 u104 104),(R Z986 u81 81),(R Z986 u81 81)⟩,Z2046,(R u62 Z2964 62),(R (R (R (R Z4999 u12 12) u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5542,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1348,(R (R Z7786 u64 64) u99 99),Z1348,Z1348⟩,(R u62 (R u45 Z2335 45) 62),Z3488⟩,⟨⟨Z296,Z6360,Z296,Z296⟩,(R u29 Z1554 29),(R u49 Z2576 49),Z3830⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6812,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z1832,(R Z2784 u126 126),(R (R Z4927 u12 12) u76 76)⟩,⟨⟨Z1024,(R Z7533 u99 99),Z1024,Z1024⟩,Z2150,(R Z3023 u60 60),(R (R Z5022 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5740 u60 60) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1390,(R u109 (R u103 Z2410 103) 109),Z3575⟩,⟨⟨(R u103 Z346 103),(R (R (R Z6464 u24 24) u88 88) u104 104),(R u103 Z346 103),(R u103 Z346 103)⟩,(R u93 Z1592 93),(R u113 Z2616 113),Z3880⟩,⟨⟨(R u80 (R u78 Z817 78) 80),(R Z6849 u99 99),(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,(R Z1870 u104 104),(R u103 Z2829 103),(R (R Z4952 u12 12) u76 76)⟩,⟨⟨(R u93 Z1082 93),(R (R Z7636 u24 24) u88 88),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2188,(R u109 (R u93 Z3151 93) 109),(R (R (R (R Z5051 u12 12) u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨Z183,(R Z5996 u99 99),Z183,Z183⟩,Z1413,(R u80 Z2480 80),Z3644⟩,⟨⟨(R u65 Z434 65),(R Z6568 u64 64),(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1735 u33 33),(R Z2675 u124 124),(R (R Z4745 u12 12) u76 76)⟩,⟨⟨(R Z933 u81 81),(R (R Z7015 u64 64) u104 104),(R Z933 u81 81),(R Z933 u81 81)⟩,(R Z1971 u104 104),(R Z2888 u88 88),(R (R Z4975 u12 12) u76 76)⟩,⟨⟨(R (R Z1147 u88 88) u94 94),(R (R Z7671 u24 24) u88 88),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,Z2238,Z3263,(R (R Z5295 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5405 u60 60) u124 124),Z35,Z35⟩,⟨(R Z1304 u81 81),(R Z7735 u99 99),(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R u109 Z2315 109),Z3352⟩,⟨⟨(R u78 Z281 78),Z6224,(R u78 Z281 78),(R u78 Z281 78)⟩,(R u93 Z1490 93),(R u49 Z2532 49),Z3764⟩,⟨⟨Z550,Z6766,Z550,Z550⟩,Z1820,(R u62 Z2751 62),Z4872⟩,⟨⟨Z992,(R (R Z7489 u24 24) u88 88),Z992,Z992⟩,(R Z2051 u39 39),Z2992,(R (R Z5005 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5592,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1356 u94 94),(R Z7801 u104 104),(R Z1356 u94 94),(R Z1356 u94 94)⟩,(R u109 (R u78 Z2359 78) 109),Z3498⟩,⟨⟨Z329,(R Z6400 u64 64),Z329,Z329⟩,(R u29 Z1564 29),(R u49 Z2586 49),Z3854⟩,⟨⟨Z724,(R (R (R Z6820 u24 24) u88 88) u99 99),Z724,Z724⟩,Z1836,Z2796,(R (R Z4933 u12 12) u76 76)⟩,⟨⟨Z1035,(R (R Z7572 u24 24) u88 88),Z1035,Z1035⟩,Z2164,Z3042,(R (R (R (R Z5026 u12 12) u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5760,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1400,(R u109 Z2421 109),Z3613⟩,⟨⟨Z357,(R (R Z6480 u24 24) u88 88),Z357,Z357⟩,Z1606,(R Z2650 u60 60),Z3884⟩,⟨⟨Z894,(R Z6857 u104 104),Z894,Z894⟩,(R u109 Z1905 109),(R u103 Z2833 103),(R (R Z4956 u12 12) u76 76)⟩,⟨⟨Z1114,(R (R (R Z7643 u24 24) u88 88) u99 99),Z1114,Z1114⟩,Z2198,(R u62 (R Z3183 u61 61) 62),Z5207⟩⟩,⟨⟨⟨(R Z192 u76 76),Z6020,(R Z192 u76 76),(R Z192 u76 76)⟩,Z1424,(R u113 Z2506 113),Z3670⟩,⟨⟨(R u65 Z447 65),(R Z6584 u99 99),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1751,(R Z2680 u124 124),Z4770⟩,⟨⟨(R Z960 u17 17),(R (R Z7151 u64 64) u104 104),(R Z960 u17 17),(R Z960 u17 17)⟩,Z1975,(R (R Z2892 u88 88) u104 104),(R (R Z4980 u12 12) u76 76)⟩,⟨⟨(R Z1172 u24 24),(R Z7698 u99 99),(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z2242,(R (R Z3311 u124 124) u126 126),(R (R Z5324 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5464,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1321,(R (R Z7747 u64 64) u104 104),Z1321,Z1321⟩,(R u109 Z2320 109),Z3397⟩,⟨⟨Z285,Z6244,Z285,Z285⟩,(R u93 Z1497 93),(R u113 Z2552 113),Z3793⟩,⟨⟨Z556,(R (R Z6794 u24 24) u88 88),Z556,Z556⟩,Z1824,Z2764,Z4888⟩,⟨⟨Z999,(R Z7500 u64 64),Z999,Z999⟩,(R u109 Z2110 109),(R Z2996 u124 124),(R (R (R (R Z5009 u12 12) u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5614 u60 60) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1368,(R (R Z7816 u64 64) u104 104),Z1368,Z1368⟩,Z2382,Z3527⟩,⟨⟨(R u103 Z335 103),(R Z6420 u104 104),(R u103 Z335 103),(R u103 Z335 103)⟩,(R u29 Z1568 29),(R u49 Z2590 49),Z3866⟩,⟨⟨(R Z748 u16 16),(R (R (R Z6828 u24 24) u64 64) u88 88),(R Z748 u16 16),(R Z748 u16 16)⟩,Z1859,Z2817,(R (R Z4939 u12 12) u76 76)⟩,⟨⟨Z1039,Z7585,Z1039,Z1039⟩,Z2178,(R Z3046 u124 124),(R (R (R (R Z5039 u12 12) u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5798,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1404,Z2435,Z3619⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z6500 u99 99),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z2654 u60 60),(R (R Z4736 u12 12) u76 76)⟩,⟨⟨Z920,(R Z6873 u64 64),Z920,Z920⟩,(R u109 Z1917 109),Z2846,(R (R (R (R Z4963 u12 12) u60 60) u76 76) u124 124)⟩,⟨⟨Z1127,(R (R (R Z7653 u24 24) u88 88) u99 99),Z1127,Z1127⟩,Z2212,(R (R Z3235 u61 61) u64 64),Z5228⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z6056 u24 24) u88 88),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1444,(R u113 Z2512 113),Z3689⟩,⟨⟨(R u78 Z492 78),(R Z6604 u104 104),(R u78 Z492 78),(R u78 Z492 78)⟩,Z1755,(R u113 Z2714 113),Z4783⟩,⟨⟨Z970,(R (R (R Z7334 u24 24) u88 88) u99 99),Z970,Z970⟩,(R (R u103 (R Z2025 u99 99) 103) u104 104),(R u113 Z2928 113),(R (R Z4985 u12 12) u76 76)⟩,⟨⟨(R Z1195 u88 88),(R Z7707 u104 104),(R Z1195 u88 88),(R Z1195 u88 88)⟩,Z2270,(R (R Z3316 u124 124) u126 126),Z5353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5378,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u29 Z1255 29),Z7716,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R (R Z2293 u76 76) u124 124),Z3329⟩,⟨⟨Z251,Z6172,Z251,Z251⟩,(R (R Z1465 u76 76) u124 124),(R u49 Z2524 49),Z3739⟩,⟨⟨(R Z509 u76 76),Z6648,(R Z509 u76 76),(R Z509 u76 76)⟩,(R Z1762 u97 97),(R u62 Z2736 62),Z4812⟩,⟨⟨(R Z983 u81 81),Z7346,(R Z983 u81 81),(R Z983 u81 81)⟩,Z2041,Z2946,(R (R Z4993 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5525,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1341,(R (R (R Z7775 u64 64) u99 99) u104 104),Z1341,Z1341⟩,(R u45 Z2330 45),Z3460⟩,⟨⟨(R u78 Z291 78),Z6284,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u62 (R u29 Z1507 29) 62),(R u113 Z2557 113),Z3824⟩,⟨⟨(R Z561 u76 76),Z6807,(R Z561 u76 76),(R Z561 u76 76)⟩,Z1829,Z2779,(R (R Z4924 u12 12) u76 76)⟩,⟨⟨Z1017,(R (R (R Z7511 u24 24) u64 64) u88 88),Z1017,Z1017⟩,(R u109 Z2128 109),Z3016,(R (R Z5017 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5732,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1382,(R u45 Z2395 45),Z3536⟩,⟨⟨Z343,(R (R Z6452 u24 24) u88 88),Z343,Z343⟩,(R u93 Z1583 93),(R u113 Z2605 113),Z3877⟩,⟨⟨(R u80 (R u78 Z805 78) 80),Z6841,(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,(R (R Z1867 u99 99) u104 104),(R u103 Z2823 103),(R (R Z4948 u12 12) u76 76)⟩,⟨⟨(R u93 Z1070 93),(R (R Z7611 u64 64) u104 104),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2185,Z3051,(R (R Z5047 u12 12) u76 76)⟩⟩,⟨⟨⟨Z174,(R (R Z5851 u60 60) u124 124),Z174,Z174⟩,Z1410,(R (R Z2461 u16 16) u64 64),Z3639⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z6536 u99 99),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,(R u80 Z1651 80),Z2667,(R (R Z4741 u12 12) u76 76)⟩,⟨⟨Z926,(R (R (R Z6974 u24 24) u88 88) u104 104),Z926,Z926⟩,Z1957,Z2868,(R (R Z4970 u12 12) u76 76)⟩,⟨⟨(R (R Z1143 u88 88) u94 94),(R (R (R Z7661 u24 24) u88 88) u104 104),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,Z2231,Z3259,Z5281⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5386,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1292 93),(R Z7731 u64 64),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R (R u45 Z2312 45) u61 61),Z3339⟩,⟨⟨(R u78 Z275 78),Z6192,(R u78 Z275 78),(R u78 Z275 78)⟩,(R u29 Z1477 29),(R u49 Z2529 49),Z3761⟩,⟨⟨Z531,Z6704,Z531,Z531⟩,(R Z1789 u33 33),(R u62 Z2748 62),Z4859⟩,⟨⟨(R Z988 u81 81),(R (R Z7376 u64 64) u104 104),(R Z988 u81 81),(R Z988 u81 81)⟩,Z2047,(R u62 Z2965 62),(R (R Z5001 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5555,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1353,(R (R Z7795 u64 64) u99 99),Z1353,Z1353⟩,(R u62 (R u45 Z2337 45) 62),Z3489⟩,⟨⟨Z300,(R Z6368 u99 99),Z300,Z300⟩,(R u29 Z1555 29),(R u49 Z2577 49),Z3843⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z6817 u64 64),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,Z1833,(R Z2785 u126 126),(R (R Z4928 u12 12) u76 76)⟩,⟨⟨Z1029,(R (R Z7567 u24 24) u88 88),Z1029,Z1029⟩,Z2151,Z3037,(R (R Z5023 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5742,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1391,(R u109 Z2411 109),Z3581⟩,⟨⟨Z347,(R (R Z6468 u24 24) u88 88),Z347,Z347⟩,(R u93 Z1593 93),(R Z2626 u99 99),Z3881⟩,⟨⟨(R u80 (R u78 Z818 78) 80),(R Z6850 u99 99),(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,Z1871,(R u103 Z2830 103),(R (R Z4953 u12 12) u76 76)⟩,⟨⟨(R u93 Z1083 93),(R (R Z7637 u24 24) u88 88),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2189,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R Z5053 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z6000 u104 104),(R Z188 u76 76),(R Z188 u76 76)⟩,Z1414,(R Z2482 u104 104),Z3649⟩,⟨⟨(R u65 Z440 65),(R (R Z6572 u99 99) u104 104),(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1736 u33 33),(R Z2676 u124 124),(R (R Z4747 u12 12) u76 76)⟩,⟨⟨Z936,(R (R Z7107 u24 24) u88 88),Z936,Z936⟩,(R Z1972 u104 104),(R (R Z2889 u88 88) u104 104),(R (R (R (R Z4976 u12 12) u60 60) u76 76) u124 124)⟩,⟨⟨Z1148,(R (R (R Z7672 u24 24) u64 64) u88 88),Z1148,Z1148⟩,(R Z2239 u99 99),Z3298,(R (R Z5300 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5416 u60 60) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1307,(R (R Z7740 u64 64) u99 99),Z1307,Z1307⟩,(R u109 Z2316 109),Z3357⟩,⟨⟨(R u78 Z282 78),Z6228,(R u78 Z282 78),(R u78 Z282 78)⟩,(R u93 Z1492 93),(R u113 Z2549 113),Z3767⟩,⟨⟨Z551,(R Z6770 u99 99),Z551,Z551⟩,Z1821,(R u62 Z2752 62),(R (R Z4873 u60 60) u124 124)⟩,⟨⟨Z993,Z7490,Z993,Z993⟩,(R Z2052 u39 39),(R (R Z2993 u124 124) u126 126),(R (R Z5006 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5605 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1358 u94 94),(R (R Z7802 u64 64) u104 104),(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u109 Z2360 109),Z3503⟩,⟨⟨(R u103 Z330 103),(R (R Z6404 u24 24) u88 88),(R u103 Z330 103),(R u103 Z330 103)⟩,(R u29 Z1565 29),(R u49 Z2587 49),Z3855⟩,⟨⟨(R Z745 u16 16),(R (R (R Z6821 u24 24) u88 88) u104 104),(R Z745 u16 16),(R Z745 u16 16)⟩,Z1837,(R Z2808 u39 39),(R (R (R (R Z4934 u12 12) u60 60) u76 76) u124 124)⟩,⟨⟨(R Z1036 u88 88),(R (R (R Z7577 u24 24) u64 64) u88 88),(R Z1036 u88 88),(R Z1036 u88 88)⟩,Z2171,Z3043,(R (R Z5028 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5776 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1401,(R u109 (R u103 Z2422 103) 109),Z3614⟩,⟨⟨Z360,(R (R Z6484 u24 24) u88 88),Z360,Z360⟩,(R (R Z1627 u16 16) u24 24),Z2651,Z3885⟩,⟨⟨(R Z906 u17 17),(R (R Z6862 u64 64) u104 104),(R Z906 u17 17),(R Z906 u17 17)⟩,(R u109 Z1906 109),Z2835,(R (R Z4957 u12 12) u76 76)⟩,⟨⟨(R Z1118 u24 24),(R (R Z7645 u24 24) u88 88),(R Z1118 u24 24),(R Z1118 u24 24)⟩,Z2199,Z3211,(R (R Z5219 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z193 u76 76),Z6036,(R Z193 u76 76),(R Z193 u76 76)⟩,(R (R Z1437 u12 12) u60 60),(R u113 Z2507 113),Z3672⟩,⟨⟨(R u65 Z452 65),(R Z6592 u99 99),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1752,(R u49 Z2682 49),Z4772⟩,⟨⟨Z967,(R Z7265 u104 104),Z967,Z967⟩,(R Z1976 u104 104),(R u49 Z2895 49),(R (R Z4981 u12 12) u76 76)⟩,⟨⟨Z1186,(R Z7702 u99 99),Z1186,Z1186⟩,Z2243,(R (R Z3312 u124 124) u126 126),Z5339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5468,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1322,Z7748,Z1322,Z1322⟩,(R u109 Z2322 109),Z3399⟩,⟨⟨(R u78 Z287 78),(R (R Z6248 u24 24) u88 88),(R u78 Z287 78),(R u78 Z287 78)⟩,(R (R u93 (R Z1499 u77 77) 93) u94 94),(R u113 Z2553 113),Z3794⟩,⟨⟨Z557,Z6795,Z557,Z557⟩,Z1825,Z2770,(R (R Z4898 u60 60) u124 124)⟩,⟨⟨Z1003,(R (R Z7501 u24 24) u88 88),Z1003,Z1003⟩,(R u109 Z2115 109),(R Z2997 u126 126),(R (R Z5011 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5616,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1369,(R (R Z7817 u64 64) u104 104),Z1369,Z1369⟩,(R u45 Z2383 45),Z3528⟩,⟨⟨(R u103 Z336 103),Z6432,(R u103 Z336 103),(R u103 Z336 103)⟩,(R u29 Z1569 29),(R u49 Z2591 49),Z3868⟩,⟨⟨(R u80 Z755 80),Z6833,(R u80 Z755 80),(R u80 Z755 80)⟩,Z1860,(R u103 Z2819 103),(R (R Z4940 u12 12) u76 76)⟩,⟨⟨(R Z1040 u88 88),(R Z7587 u64 64),(R Z1040 u88 88),(R Z1040 u88 88)⟩,Z2180,(R Z3047 u124 124),(R (R Z5041 u12 12) u76 76)⟩⟩,⟨⟨⟨Z164,(R (R Z5811 u60 60) u124 124),Z164,Z164⟩,Z1406,(R Z2457 u16 16),Z3620⟩,⟨⟨Z380,(R Z6504 u104 104),Z380,Z380⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),Z2660,(R (R Z4737 u12 12) u76 76)⟩,⟨⟨Z921,(R Z6883 u64 64),Z921,Z921⟩,Z1924,Z2852,(R (R Z4965 u12 12) u76 76)⟩,⟨⟨Z1128,(R (R (R Z7654 u24 24) u88 88) u99 99),Z1128,Z1128⟩,Z2218,(R Z3237 u61 61),(R (R Z5232 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6060,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1450,(R u113 Z2515 113),Z3691⟩,⟨⟨Z495,(R Z6608 u104 104),Z495,Z495⟩,Z1756,(R u113 Z2719 113),Z4789⟩,⟨⟨Z971,(R (R Z7336 u24 24) u88 88),Z971,Z971⟩,(R (R u103 (R Z2026 u99 99) 103) u104 104),(R u113 Z2933 113),(R (R Z4987 u12 12) u76 76)⟩,⟨⟨(R Z1196 u88 88),(R Z7708 u104 104),(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z2273,Z3319,(R (R Z5360 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19528 ok19528)
