import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s32744 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260777) (lf 1107986674409717796) (lf 57349)) (node (lf 15772000427) (lf 8265006121918684200988) (lf 15772000427) (lf 15772000427)) (node (lf 128106595131529) (lf 1135007173735530548) (lf 128106595131529) (lf 128106595131529)) (node (lf 69826438324303) (lf 1130511269615927332) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 900812293645844612) (lf 1116979577060089886) (lf 140750776565830) (lf 900812293645844612)) (node (lf 101716973740197) (lf 7084369466302363254814) (lf 101716973740197) (lf 101716973740197)) (node (lf 134155184259220) (lf 1135030263614275638) (lf 134155184259220) (lf 134155184259220)) (node (lf 140204444672231) (lf 1107993270875504708) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 99516339626131) (lf 105558351306816) (lf 99516339626131) (lf 99516339626131)) (node (lf 1007667) (lf 1135017068535021608) (lf 1007667) (lf 1007667)) (node (lf 16980353229) (lf 1135043459230400588) (lf 16980353229) (lf 16980353229)) (node (lf 141304359002305) (lf 891813890416492552) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1843357) (lf 138555109081155) (lf 1843357) (lf 1843357)) (node (lf 17248559289) (lf 9150548925446248644652) (lf 17248559289) (lf 17248559289)) (node (lf 1892455) (lf 85221547048972) (lf 1892455) (lf 1892455)) (node (lf 3211569) (lf 140749837549582) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1089541) (lf 3449251) (lf 1098968476817162276) (lf 1089541)) (node (lf 90673421238057828838834188) (lf 9371864809538799108124) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928820162573) (lf 8265060178308352278580) (lf 59928820162573) (lf 59928820162573)) (node (lf 17248936169) (lf 140754334023716) (lf 17248936169) (lf 17248936169))) (node (node (lf 9887797121270128132100) (lf 918841537910636588) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9002839869819446395028) (lf 9371810767442782191646) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568553951430) (lf 1135019269168922688) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9150697582724241866934) (lf 127553751547984) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 100615985488019) (lf 109964249645128) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056347) (lf 1135030262674751528) (lf 2056347) (lf 2056347)) (node (lf 17114587351) (lf 1135043459901489238) (lf 17114587351) (lf 17114587351)) (node (lf 3162371) (lf 1153052355618258952) (lf 3162371) (lf 3162371))) (node (node (lf 99517413531813) (lf 1134993977985187868) (lf 99517413531813) (lf 99517413531813)) (node (lf 11953940561512599404548) (lf 9150395804158429397038) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1892551) (lf 101165472792590) (lf 1892551) (lf 1892551)) (node (lf 3506491) (lf 7305649324896429572116) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074117765) (lf 900805692213452828) (lf 108857020432432) (lf 11074117765)) (node (lf 11142328850567594852366) (lf 756691604051656734) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8707854107422429315212) (lf 1135043457619787828) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007157) (lf 138005219033136) (lf 2007157) (lf 2007157))) (node (node (lf 25840603750411) (lf 1116999921649516590) (lf 25840603750411) (lf 25840603750411)) (node (lf 16577405111) (lf 1116979577060179998) (lf 16577405111) (lf 16577405111)) (node (lf 778333) (lf 1144052856703139904) (lf 778333) (lf 778333)) (node (lf 141303956185273) (lf 1108013062084804712) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 172041) (lf 1008918479804039244) (lf 172041) (lf 172041)) (node (lf 16980091053) (lf 1135006073687015468) (lf 16980091053) (lf 16980091053)) (node (lf 1925349) (lf 137997836484616) (lf 1925349) (lf 1925349)) (node (lf 3326217) (lf 9076536751577721241612) (lf 3326217) (lf 3326217))) (node (node (lf 15503581353) (lf 1135001674566696988) (lf 15503581353) (lf 15503581353)) (node (lf 127008023060679) (lf 9371810776238875213870) (lf 127008023060679) (lf 127008023060679)) (node (lf 16712016073) (lf 1130493676355878932) (lf 16712016073) (lf 16712016073)) (node (lf 3211591) (lf 828752501456273430) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13355786375) (lf 774706001822973982) (lf 130854232637520) (lf 13355786375)) (node (lf 7717953587) (lf 7084333437505344225310) (lf 7717953587) (lf 7717953587)) (node (lf 1513262256791076936) (lf 9371846809433940754486) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16980549813) (lf 138005085356148) (lf 16980549813) (lf 16980549813))) (node (node (lf 783713206178758790) (lf 878307492667850806) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 136902151184565) (lf 774711500119310376) (lf 136902151184565) (lf 136902151184565)) (node (lf 2056403) (lf 9371954905720602493000) (lf 2056403) (lf 2056403)) (node (lf 9335178535360133824700) (lf 828743704423596040) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14832607389) (lf 16913031246) (lf 14832607389) (lf 14832607389)) (node (lf 17114341567) (lf 7896107278036934131756) (lf 17114341567) (lf 17114341567)) (node (lf 7315693637) (lf 1107970729612066824) (lf 7315693637) (lf 7315693637)) (node (lf 3359007) (lf 1153003977508569102) (lf 3359007) (lf 3359007))) (node (node (lf 1333091880732491784) (lf 9150395794262824747036) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 4899528713) (lf 1144009971320078382) (lf 4899528713) (lf 4899528713)) (node (lf 15906726061) (lf 137998776008726) (lf 15906726061) (lf 15906726061)) (node (lf 3359067) (lf 9076861016248450646038) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195245) (lf 8560172045895129923620) (lf 77978150488493595035746308)) (node (lf 1053937981860438154) (lf 7527172387765978988572) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1044945627757707400) (lf 7896071253637961613364) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 69826438094895) (lf 137999715794980) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 11476770955) (lf 1144001175226966046) (lf 140753058463824) (lf 11476770955)) (node (lf 103916265447589) (lf 7896026205547059920926) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 1144052856032051254) (lf 1761367) (lf 1761367)) (node (lf 136905775440055) (lf 138001997496390) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 10537312389) (lf 1008911876090257472) (lf 10537312389) (lf 10537312389)) (node (lf 1548459) (lf 9150503887250951602216) (lf 1548459) (lf 1548459)) (node (lf 6510338135) (lf 1117010363385823310) (lf 6510338135) (lf 6510338135)) (node (lf 17249067233) (lf 140749837500424) (lf 17249067233) (lf 17249067233))) (node (node (lf 303139) (lf 139654889193539) (lf 303139) (lf 303139)) (node (lf 614467) (lf 1135030262943186988) (lf 614467) (lf 614467)) (node (lf 7986864231) (lf 1062934733606715404) (lf 7986864231) (lf 7986864231)) (node (lf 3375413) (lf 140747018469390) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630585349) (lf 3359103) (lf 9076843009546522525732) (lf 4630585349)) (node (lf 130304812884133) (lf 138548934721564) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114947084) (lf 963869282075787316) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15973843176) (lf 16845832240) (lf 15973843176) (lf 15973843176))) (node (node (lf 112710479093899) (lf 1008900880973979692) (lf 112710479093899) (lf 112710479093899)) (node (lf 65424633258007) (lf 8265042151815214858270) (lf 65424633258007) (lf 65424633258007)) (node (lf 1108007568553853078) (lf 1116998268757852224) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 66528440393833) (lf 130852286480464) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 118208171532423) (lf 1008916274136809539) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362575917) (lf 7527055302971760164908) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 9372063005305799114848) (lf 1843297) (lf 1843297)) (node (lf 3293443) (lf 666609713886167052) (lf 3293443) (lf 3293443))) (node (node (lf 125905424130181) (lf 8264898035527627112476) (lf 125905424130181) (lf 125905424130181)) (node (lf 15369576645) (lf 819750794927980590) (lf 15369576645) (lf 15369576645)) (node (lf 13282128667113555558440) (lf 85221681266702) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3440961) (lf 1062930883168043028) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221798021) (lf 85767142006812) (lf 17180524592) (lf 13221798021)) (node (lf 16040583343) (lf 1134999475677626398) (lf 16040583343) (lf 16040583343)) (node (lf 61028331806735) (lf 7527136373262611120182) (lf 61028331806735) (lf 61028331806735)) (node (lf 136905641320629) (lf 138001864130628) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 9961448981879698046982) (lf 900827139937992756) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 135801968418967) (lf 9150548917749667250206) (lf 135801968418967) (lf 135801968418967)) (node (lf 778267) (lf 1135019269705793608) (lf 778267) (lf 778267)) (node (lf 1153058410315186360) (lf 1108015261108060268) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1286299) (lf 138552156905548) (lf 1286299) (lf 1286299)) (node (lf 4362592311) (lf 819749695416352812) (lf 4362592311) (lf 4362592311)) (node (lf 1990887) (lf 1130511267736879112) (lf 1990887) (lf 1990887)) (node (lf 3211535) (lf 1062950676525318156) (lf 3211535) (lf 3211535))) (node (node (lf 15503646895) (lf 7527055294175667142684) (lf 15503646895) (lf 15503646895)) (node (lf 1035937878814244998) (lf 1135017068937674798) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9150634525732254580904) (lf 138001058529300) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3342663) (lf 8560027923010472411158) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1237127) (lf 878301993499017246) (lf 140753059119208) (lf 1237127)) (node (lf 16308936883) (lf 8264925058224903012382) (lf 16308936883) (lf 16308936883)) (node (lf 1990867) (lf 9150503894947532996662) (lf 1990867) (lf 1990867)) (node (lf 69827109511283) (lf 17181925560) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 9530605704) (lf 1008906378532012067) (lf 9530605704) (lf 9530605704)) (node (lf 1116998273120780468) (lf 8264952085320225423400) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 9224371956932425629850) (lf 963882476215320652) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14093884496544365527102) (lf 828744803935240200) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10551960982613777399830) (lf 1008923977362178134) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819226783) (lf 918828887218683948) (lf 12819226783) (lf 12819226783)) (node (lf 6778560549) (lf 698139315498287116) (lf 6778560549) (lf 6778560549)) (node (lf 3490079) (lf 7305649321597894688782) (lf 3490079) (lf 3490079))) (node (node (lf 12416524425) (lf 7379517370382741323804) (lf 12416524425) (lf 12416524425)) (node (lf 44535120437257) (lf 9371909855430677545006) (lf 44535120437257) (lf 44535120437257)) (node (lf 16980484325) (lf 891797948437413910) (lf 16980484325) (lf 16980484325)) (node (lf 3318163) (lf 891802890870849572) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3244399) (lf 8560181053094384680996) (lf 1597573)) (node (lf 24741897609229) (lf 9150485866255372320796) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772262603) (lf 7527172400960118521908) (lf 15772262603) (lf 15772262603)) (node (lf 17114718439) (lf 1130533259848810532) (lf 17114718439) (lf 17114718439))) (node (node (lf 13624500363) (lf 107213658636328) (lf 9076861061328427384936) (lf 13624500363)) (node (lf 134702591025317) (lf 9371765731446508404766) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426781003847) (lf 8265042170506912530496) (lf 65426781003847) (lf 65426781003847)) (node (lf 135805995245751) (lf 1130533262130511942) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1237015) (lf 138551350550592) (lf 1237015) (lf 1237015)) (node (lf 1564843) (lf 1116985074618318888) (lf 1564843) (lf 1564843)) (node (lf 8523604055) (lf 138553498271822) (lf 8523604055) (lf 8523604055)) (node (lf 141304224751841) (lf 891787498379329544) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 29140078370853) (lf 6641539521041959993372) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663171) (lf 1144052855360962604) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 1098963530625744908) (lf 16577798375) (lf 16577798375)) (node (lf 3506485) (lf 6051207677487115059220) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630683653) (lf 3473791) (lf 1153052357497307172) (lf 4630683653)) (node (lf 1062944631225090188) (lf 1135024764311224348) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886871693) (lf 1144013269854961716) (lf 130305886871693) (lf 130305886871693)) (node (lf 1990771) (lf 138001997414448) (lf 1990771) (lf 1990771))) (node (node (lf 11611119757) (lf 1144008871808360492) (lf 11611119757) (lf 11611119757)) (node (lf 1396180759362289686) (lf 918821190637289502) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 794711) (lf 9150548936441364922432) (lf 794711) (lf 794711)) (node (lf 141303956300021) (lf 17180524571) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 963857191810515078) (lf 138551887462467) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4094009373) (lf 1135002775152082988) (lf 4094009373) (lf 4094009373)) (node (lf 140752589668572) (lf 1130480481410842632) (lf 140752589668572) (lf 140752589668572)) (node (lf 3482023) (lf 738667307924226060) (lf 3482023) (lf 3482023))) (node (node (lf 125906229436549) (lf 6641602571436743295004) (lf 125906229436549) (lf 125906229436549)) (node (lf 15369543813) (lf 1135007173332877358) (lf 15369543813) (lf 15369543813)) (node (lf 16712016103) (lf 1130534357884059662) (lf 16712016103) (lf 16712016103)) (node (lf 3547567) (lf 8560172037099036901396) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1543577607) (lf 1008892084880957468) (lf 107764488208452) (lf 1543577607)) (node (lf 35737416622125) (lf 7527046288075924013086) (lf 35737416622125) (lf 35737416622125)) (node (lf 100949364644900102929465358) (lf 9150449851752004452406) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104933028069) (lf 16845832272) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9961593105864873598982) (lf 1008905279020490804) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 9076653869361651925142) (lf 1135030262003662878) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810635) (lf 138551887511624) (lf 1810635) (lf 1810635)) (node (lf 2089211) (lf 1108016360619688046) (lf 2089211) (lf 2089211))) (node (node (lf 1286173) (lf 117660831105102) (lf 1286173) (lf 1286173)) (node (lf 4228309039) (lf 1135007173198659628) (lf 4228309039) (lf 4228309039)) (node (lf 1990851) (lf 137997836746760) (lf 1990851) (lf 1990851)) (node (lf 3375385) (lf 8707754992490189996044) (lf 3375385) (lf 3375385))) (node (node (lf 126455515512966) (lf 9150368772665060474908) (lf 126455515512966) (lf 126455515512966)) (node (lf 44535120453701) (lf 8265060175009817395246) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726059) (lf 1044920335634071572) (lf 15906726059) (lf 15906726059)) (node (lf 3359055) (lf 891813891356016662) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4899282953) (lf 900827138461597726) (lf 8560181070686570725444) (lf 4899282953)) (node (lf 1089971177462849682) (lf 6715425577628246376478) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 16309182611) (lf 1008906378532208694) (lf 16309182611) (lf 16309182611)) (node (lf 66528440148023) (lf 138001863278660) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10134659219) (lf 1116999922186387510) (lf 10134659219) (lf 10134659219)) (node (lf 516157) (lf 7379562412976084877352) (lf 516157) (lf 516157)) (node (lf 6241755165) (lf 1144026463994495052) (lf 6241755165) (lf 6241755165)) (node (lf 9445881521099734106334) (lf 738665108900970504) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12819095703) (lf 138552827994198) (lf 12819095703) (lf 12819095703)) (node (lf 1441187619047702576) (lf 1135019267826745388) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638241445) (lf 85221546786828) (lf 15638241445) (lf 15638241445)) (node (lf 3309861) (lf 8781388847497343172622) (lf 3309861) (lf 3309861))) (node (node (lf 128105521160357) (lf 8264961085922410414108) (lf 128105521160357) (lf 128105521160357)) (node (lf 7047094345) (lf 1135043457217134638) (lf 7047094345) (lf 7047094345)) (node (lf 16980484269) (lf 1071941933532561430) (lf 16980484269) (lf 16980484269)) (node (lf 3514795) (lf 1107975676205858852) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204363) (lf 3162487) (lf 9076689887159191650340) (lf 1204363)) (node (lf 59926403915789) (lf 7896125283639350624284) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 1135017069340327988) (lf 1679437) (lf 1679437)) (node (lf 140203773452463) (lf 1130537657895387172) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 42333143932933) (lf 864785690951942188) (lf 42333143932933) (lf 42333143932933)) (node (lf 134702322458773) (lf 7896071241543333707806) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804653068487) (lf 918839882334961728) (lf 135804653068487) (lf 135804653068487)) (node (lf 135805189939383) (lf 1107994370387132486) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 5838725143) (lf 918844280247222339) (lf 5838725143) (lf 5838725143)) (node (lf 1466523) (lf 9150548923247225389096) (lf 1466523) (lf 1466523)) (node (lf 8523603999) (lf 139654889193550) (lf 8523603999) (lf 8523603999)) (node (lf 17249018081) (lf 1062924286098538504) (lf 17249018081) (lf 17249018081))) (node (node (lf 88253503491431971867082756) (lf 711654508266242076) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11953940561512800755778) (lf 7527082325669036064814) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16040911047) (lf 738675560569667598) (lf 16040911047) (lf 16040911047)) (node (lf 3506487) (lf 1153003977911222292) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10000343173) (lf 878296495806578716) (lf 135252279214128) (lf 10000343173)) (node (lf 61026184060943) (lf 9371954881531346681884) (lf 61026184060943) (lf 61026184060943)) (node (lf 1062970472097464516) (lf 9371909858729212428340) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16443662547) (lf 138004279394352) (lf 16443662547) (lf 16443662547))) (node (node (lf 112711552835717) (lf 918841538044854318) (lf 112711552835717) (lf 112711552835717)) (node (lf 101717107957911) (lf 1135019266887221278) (lf 101717107957911) (lf 101717107957911)) (node (lf 794697) (lf 1135030264285364288) (lf 794697) (lf 794697)) (node (lf 136905775456441) (lf 1130533264412213352) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 7896026205551422750854) (lf 112163272900684) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12685058221) (lf 7527082324569524437036) (lf 12685058221) (lf 12685058221)) (node (lf 843811) (lf 698140414741495816) (lf 843811) (lf 843811)) (node (lf 3178761) (lf 738667310071709708) (lf 3178761) (lf 3178761))) (node (node (lf 1026919682362613892) (lf 774704903049543708) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 98531217821735768226848834) (lf 7896071250339426730030) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 128108608430249) (lf 140754333843470) (lf 128108608430249) (lf 128108608430249)) (node (lf 3260741) (lf 1044916484390387732) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4764917767) (lf 138548934631452) (lf 1071965575314260038) (lf 4764917767)) (node (lf 1369129474381430828) (lf 9150359766565317345310) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 53331750412361) (lf 7896107283534492270646) (lf 53331750412361) (lf 53331750412361)) (node (lf 136905641205941) (lf 138004548485228) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 11745222791) (lf 138550545244212) (lf 11745222791) (lf 11745222791)) (node (lf 106115288719529) (lf 1144052854421438494) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827019) (lf 1135024767264014408) (lf 1827019) (lf 1827019)) (node (lf 9445872513900345131228) (lf 140754334679156) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 85837127663780156267462668) (lf 136347495546947) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8523341871) (lf 9150449846254446313516) (lf 8523341871) (lf 8523341871)) (node (lf 7852597349) (lf 1130533257969762312) (lf 7852597349) (lf 7852597349)) (node (lf 3440925) (lf 9076861010750892507148) (lf 3440925) (lf 3440925))) (node (node (lf 26940786647049) (lf 7527082315773431414812) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436416071) (lf 963865983540903982) (lf 5436416071) (lf 5436416071)) (node (lf 1941613) (lf 140747421474836) (lf 1941613) (lf 1941613)) (node (lf 3244369) (lf 1153029266813255702) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11342520453) (lf 107212987547678) (lf 140750642348100) (lf 11342520453)) (node (lf 64324987297813) (lf 8264952079822667284510) (lf 64324987297813) (lf 64324987297813)) (node (lf 14832672917) (lf 8265105215404137693238) (lf 14832672917) (lf 14832672917)) (node (lf 113038991888536552793096246) (lf 1130533261996294212) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 7748434236364146507923) (lf 900825483422752832) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516139) (lf 7527172394363048755240) (lf 516139) (lf 516139)) (node (lf 15101304989) (lf 9371909871923351961676) (lf 15101304989) (lf 15101304989)) (node (lf 9408965512754617893054) (lf 101164196954120) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12953313437) (lf 138553498271811) (lf 12953313437) (lf 12953313437)) (node (lf 175926223028272) (lf 1116987273641574444) (lf 175926223028272) (lf 175926223028272)) (node (lf 16443547845) (lf 882790748511567884) (lf 16443547845) (lf 16443547845)) (node (lf 3457325) (lf 140747018207246) (lf 3457325) (lf 3457325))) (node (node (lf 1400875) (lf 7379562406379015110684) (lf 1400875) (lf 1400875)) (node (lf 99135754491495030974873608) (lf 7527091336166825705524) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 130307497500845) (lf 137999715532836) (lf 130307497500845) (lf 130307497500845)) (node (lf 3309923) (lf 101166076264484) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 90117) (lf 3309929) (lf 140749837729828) (lf 90117)) (node (lf 11745452171) (lf 9150449837458353291292) (lf 11745452171) (lf 11745452171)) (node (lf 127556839325892) (lf 9371765743541136310324) (lf 127556839325892) (lf 127556839325892)) (node (lf 69826438324271) (lf 891802896575283236) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1138699) (lf 1116999920575774750) (lf 1153049061244076102) (lf 1138699)) (node (lf 101716973740181) (lf 7379517371482252951582) (lf 101716973740181) (lf 101716973740181)) (node (lf 134154513055892) (lf 9371954895824997842998) (lf 134154513055892) (lf 134154513055892)) (node (lf 140204444672215) (lf 140750642962500) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10537312403) (lf 107215269249088) (lf 10537312403) (lf 10537312403)) (node (lf 94905178124558540946620442) (lf 9371846801737359360040) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14832738461) (lf 9372062994310682837068) (lf 14832738461) (lf 14832738461)) (node (lf 17249067257) (lf 101164197216264) (lf 17249067257) (lf 17249067257))) (node (node (lf 15101075613) (lf 138555109695608) (lf 15101075613) (lf 15101075613)) (node (lf 1153027620231151800) (lf 1135024765384966188) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449944167) (lf 137998105182220) (lf 7449944167) (lf 7449944167)) (node (lf 3244337) (lf 882783597659455502) (lf 3244337) (lf 3244337)))) (node (node (node (lf 872488965) (lf 3187075) (lf 1107975676206120996) (lf 872488965)) (node (lf 95119232770189) (lf 963856087936253980) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551661581) (lf 9150503893848021368884) (lf 59928551661581) (lf 59928551661581)) (node (lf 17248919785) (lf 12348424219) (lf 17248919785) (lf 17248919785))) (node (node (lf 10537246859) (lf 107213927071788) (lf 10537246859) (lf 10537246859)) (node (lf 9002857884217955877012) (lf 7527172388865490616350) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 999917328870719638) (lf 9371864829330008408128) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9372063017957162926262) (lf 138004279394384) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 118208171532435) (lf 963880277192015907) (lf 118208171532435) (lf 118208171532435)) (node (lf 9224227824150015983770) (lf 9371954888128416448552) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14967038111) (lf 9372062999808240975958) (lf 14967038111) (lf 14967038111)) (node (lf 3187075) (lf 6051171644292049518604) (lf 3187075) (lf 3187075))) (node (node (lf 95119098552453) (lf 9371657643955939688476) (lf 95119098552453) (lf 95119098552453)) (node (lf 13758963909) (lf 1135006073821233198) (lf 13758963909) (lf 13758963909)) (node (lf 1908841) (lf 882790748645785614) (lf 1908841) (lf 1908841)) (node (lf 3350935) (lf 738671708118220820) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 900827138327379996) (lf 1062958370958917680) (lf 13221601413)) (node (lf 11745452175) (lf 7895963155152276619294) (lf 11745452175) (lf 11745452175)) (node (lf 1062970472097415308) (lf 9372062981116543303732) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13724918087124272316468) (lf 17181138992) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 43432789794827) (lf 138550142591022) (lf 43432789794827) (lf 43432789794827)) (node (lf 135802102669463) (lf 138549068939294) (lf 135802102669463) (lf 135802102669463)) (node (lf 761931) (lf 918844280381472840) (lf 761931) (lf 761931)) (node (lf 1153058410315284712) (lf 140754334580840) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 153933104447496) (lf 1117004865827602499) (lf 153933104447496) (lf 153933104447496)) (node (lf 16980091037) (lf 9371756731943835041836) (lf 16980091037) (lf 16980091037)) (node (lf 1990885) (lf 101165472743432) (lf 1990885) (lf 1990885)) (node (lf 3195149) (lf 101164465389580) (lf 3195149) (lf 3195149))) (node (node (lf 12282306695) (lf 9371720694350722990108) (lf 12282306695) (lf 12282306695)) (node (lf 118210990497927) (lf 7527172397661583638574) (lf 118210990497927) (lf 118210990497927)) (node (lf 16712016041) (lf 85222083657748) (lf 16712016041) (lf 16712016041)) (node (lf 3227975) (lf 7231862349700968775702) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10134610055) (lf 783713201077731358) (lf 135252279214160) (lf 10134610055)) (node (lf 92487031301390908245950482) (lf 7379481342685233922078) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1513262256791060552) (lf 918834384776822838) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16443547829) (lf 135252279517302) (lf 16443547829) (lf 16443547829))) (node (node (lf 1171597) (lf 900827140072210486) (lf 1171597) (lf 1171597)) (node (lf 136901614280873) (lf 7895981175048344272936) (lf 136901614280873) (lf 136901614280873)) (node (lf 1728667) (lf 1135043458961965128) (lf 1728667) (lf 1728667)) (node (lf 2089087) (lf 7305577260705321746440) (lf 2089087) (lf 2089087))) (node (node (lf 8117414155484147122316) (lf 139646433083459) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819292335) (lf 9150485875051465343020) (lf 12819292335) (lf 12819292335)) (node (lf 7315693605) (lf 140747891343368) (lf 7315693605) (lf 7315693605)) (node (lf 3408159) (lf 738668407435853838) (lf 3408159) (lf 3408159))) (node (node (lf 12416524453) (lf 1135006072613273628) (lf 12416524453) (lf 12416524453)) (node (lf 57729259986953) (lf 8265105211006091182126) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104127639757) (lf 101165137092630) (lf 139104127639757) (lf 139104127639757)) (node (lf 3391835) (lf 1153052356557783062) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1106053) (lf 3244397) (lf 8781532974780047196196) (lf 1106053)) (node (lf 1417261) (lf 900805692616146972) (lf 1417261) (lf 1417261)) (node (lf 127556839325832) (lf 8265006135112823734324) (lf 127556839325832) (lf 127556839325832)) (node (lf 13503516619794991923246) (lf 1044925283906158628) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 13624254603) (lf 1144021518340046878) (lf 1108015258624950352) (lf 13624254603)) (node (lf 103916265447573) (lf 8264961087021922041886) (lf 103916265447573) (lf 103916265447573)) (node (lf 7986667591) (lf 7527172407557188288576) (lf 7986667591) (lf 7986667591)) (node (lf 136905775308983) (lf 1044943975603830854) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 12147990677) (lf 1008913531800387648) (lf 12147990677) (lf 12147990677)) (node (lf 1548443) (lf 1135019267558309928) (lf 1548443) (lf 1548443)) (node (lf 6510338127) (lf 138552827101262) (lf 6510338127) (lf 6510338127)) (node (lf 17249067201) (lf 7305793433487435923464) (lf 17249067201) (lf 17249067201))) (node (node (lf 352291) (lf 139654889758846) (lf 352291) (lf 352291)) (node (lf 680003) (lf 9371954890327439704108) (lf 680003) (lf 680003)) (node (lf 7449927751) (lf 1130533258238197772) (lf 7449927751) (lf 7449927751)) (node (lf 3391797) (lf 1153049057485979662) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483134469) (lf 3383707) (lf 1153049058962374692) (lf 2483134469)) (node (lf 130303739076749) (lf 1144000075715428380) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939107644646129676) (lf 1008905279020580916) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17181819116) (lf 107762541953072) (lf 17181819116) (lf 17181819116))) (node (node (lf 10537246853) (lf 1008913530458210348) (lf 10537246853) (lf 10537246853)) (node (lf 1396149973036711958) (lf 9150485867354883948574) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 9076798001593970114710) (lf 138551350640704) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147509) (lf 138004682096720) (lf 8121147509) (lf 8121147509))) (node (node (lf 118209782210711) (lf 1008916280780783688) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575901) (lf 7895990184446622285868) (lf 4362575901) (lf 4362575901)) (node (lf 1585320401457348688) (lf 1144052858850623584) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3350935) (lf 828743704692031500) (lf 3350935) (lf 3350935))) (node (node (lf 99517413499013) (lf 9150341751067296202780) (lf 99517413499013) (lf 99517413499013)) (node (lf 13490495621) (lf 7896026214343152943150) (lf 13490495621) (lf 13490495621)) (node (lf 108807751456828358694338600) (lf 1044920335231418382) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3473729) (lf 101165002522644) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7231862348606289805445) (lf 107212853329948) (lf 140753058463792) (lf 7231862348606289805445)) (node (lf 16040452239) (lf 6641602572536254922782) (lf 16040452239) (lf 16040452239)) (node (lf 61028197523471) (lf 864791189248278582) (lf 61028197523471) (lf 61028197523471)) (node (lf 16980549875) (lf 108864000450630) (lf 16980549875) (lf 16980549875))) (node (node (lf 9961593097067773902854) (lf 918841538447507508) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 16577454263) (lf 1135024764445442078) (lf 16577454263) (lf 16577454263)) (node (lf 104576584825608356753915930) (lf 9371864833728054919240) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1153058410180968632) (lf 1130538762238869612) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1302683) (lf 1144026463994478659) (lf 1302683) (lf 1302683)) (node (lf 4362592303) (lf 7896026213243641315372) (lf 4362592303) (lf 4362592303)) (node (lf 1892547) (lf 891797947497889800) (lf 1892547) (lf 1892547)) (node (lf 3244303) (lf 140749837533196) (lf 3244303) (lf 3244303))) (node (node (lf 15503581319) (lf 783712102304301084) (lf 15503581319) (lf 15503581319)) (node (lf 8486466154191170060422) (lf 9371846805035894243374) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449976939) (lf 882790749048438804) (lf 7449976939) (lf 7449976939)) (node (lf 3375433) (lf 8781388851895389683734) (lf 3375433) (lf 3375433)))) (node (node (node (lf 13355901063) (lf 864777994370547742) (lf 1108015263054217324) (lf 13355901063)) (node (lf 12282388627) (lf 9150368773764572102686) (lf 12282388627) (lf 12282388627)) (node (lf 1728659) (lf 1135019268497834038) (lf 1728659) (lf 1728659)) (node (lf 69827109511271) (lf 891820488761327684) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 1204243) (lf 1008906378532118582) (lf 1204243) (lf 1204243)) (node (lf 1116994424628740264) (lf 1135006073418580008) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1810525) (lf 1008918473160114252) (lf 1810525) (lf 1810525)) (node (lf 115457101795695841518534718) (lf 7305586267904576503816) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10551960982613777399822) (lf 1117010363385823299) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114325167) (lf 7896125292435443646508) (lf 17114325167) (lf 17114325167)) (node (lf 15906709733) (lf 698140415009931276) (lf 15906709733) (lf 15906709733)) (node (lf 3522847) (lf 738668409583337486) (lf 3522847) (lf 3522847))) (node (node (lf 15637881001) (lf 7527091322972686172188) (lf 15637881001) (lf 15637881001)) (node (lf 7047028805) (lf 9150593962542034059310) (lf 7047028805) (lf 7047028805)) (node (lf 15906676941) (lf 1130512368188047382) (lf 15906676941) (lf 15906676941)) (node (lf 3375457) (lf 90165322580004) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 8707755005684329529380) (lf 1138823)) (node (lf 26941055082509) (lf 1135017067729715228) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980235) (lf 7896107282434980642868) (lf 13758980235) (lf 13758980235)) (node (lf 16040911023) (lf 1071946881670430756) (lf 16040911023) (lf 16040911023))) (node (node (lf 7453250302387237781643) (lf 1008913530189774888) (lf 9076870070726705397868) (lf 7453250302387237781643)) (node (lf 134702591025301) (lf 7379562407478526738462) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426780905495) (lf 9150485886046581620800) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310323415) (lf 1071965573368102982) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 2080563219) (lf 138551552901184) (lf 2080563219) (lf 2080563219)) (node (lf 1564827) (lf 138549740027944) (lf 1564827) (lf 1564827)) (node (lf 6376054815) (lf 1144037459110920270) (lf 6376054815) (lf 6376054815)) (node (lf 141304224751809) (lf 8560181037701221892104) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 29140078338053) (lf 7084261378811794538524) (lf 29140078338053) (lf 29140078338053)) (node (lf 1728707) (lf 6715425586424339398702) (lf 1728707) (lf 1728707)) (node (lf 15638257863) (lf 1107970729880502284) (lf 15638257863) (lf 15638257863)) (node (lf 3359031) (lf 828744804740546580) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630814725) (lf 3506559) (lf 12348686384) (lf 4630814725)) (node (lf 1062952877763674252) (lf 9371909845535072895004) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130306960629957) (lf 8265105214304626065460) (lf 130306960629957) (lf 130306960629957)) (node (lf 7986913395) (lf 10402529328) (lf 7986913395) (lf 7986913395))) (node (node (lf 13758603405) (lf 1144021519279570988) (lf 13758603405) (lf 13758603405)) (node (lf 1396180759832092694) (lf 7896125284738862252062) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 712777) (lf 1135024766727143488) (lf 712777) (lf 712777)) (node (lf 136905775554745) (lf 17181139024) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 963870386419851410) (lf 138551888470088) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12953559221) (lf 9371729710346070769708) (lf 12953559221) (lf 12953559221)) (node (lf 843877) (lf 698136016694919176) (lf 843877) (lf 843877)) (node (lf 3514795) (lf 828752500785184780) (lf 3514795) (lf 3514795))) (node (node (lf 810742502202318980) (lf 6715389547731715719196) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8412634141899923931268) (lf 9371765740242601426990) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257865) (lf 1098963530759962638) (lf 15638257865) (lf 15638257865)) (node (lf 3178821) (lf 891794095449096212) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4764803079) (lf 1008913529384468508) (lf 140750643200068) (lf 4764803079)) (node (lf 35737416622121) (lf 774706002561171486) (lf 35737416622121) (lf 35737416622121)) (node (lf 100949364644899552838074382) (lf 1135012671427969078) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980582645) (lf 127555698122856) (lf 16980582645) (lf 16980582645))) (node (node (lf 10671480971) (lf 1008913530995081268) (lf 10671480971) (lf 10671480971)) (node (lf 106115288719541) (lf 9371954882630858309662) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056413) (lf 1144024264971239496) (lf 2056413) (lf 2056413)) (node (lf 2056435) (lf 1130538762373087342) (lf 2056435) (lf 2056435))) (node (node (lf 10478020865789331144716) (lf 123151745400899) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4228309023) (lf 9371765739143089799212) (lf 4228309023) (lf 4228309023)) (node (lf 1089999768121016514) (lf 1044920334828765192) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3424537) (lf 1153030365653811212) (lf 3424537) (lf 3424537))) (node (node (lf 126456052383878) (lf 1135002774078341148) (lf 126456052383878) (lf 126456052383878)) (node (lf 4899528773) (lf 9150503890549486485550) (lf 4899528773) (lf 4899528773)) (node (lf 16040943819) (lf 1062934734143586324) (lf 16040943819) (lf 16040943819)) (node (lf 3457359) (lf 101165136740374) (lf 3457359) (lf 3457359)))) (node (node (node (lf 9740205152082650513412) (lf 918821190502998046) (lf 1153030369411907652) (lf 9740205152082650513412)) (node (lf 1482805) (lf 7527082316872943042590) (lf 1482805) (lf 1482805)) (node (lf 16443400389) (lf 1116992771199713334) (lf 16443400389) (lf 16443400389)) (node (lf 69826975260727) (lf 1044942876092203076) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 12013707411) (lf 138550679461942) (lf 12013707411) (lf 12013707411)) (node (lf 499763) (lf 7896071247040891846696) (lf 499763) (lf 499763)) (node (lf 1843421) (lf 8265105227498765598796) (lf 1843421) (lf 1843421)) (node (lf 9445881521099734106302) (lf 828752500516749320) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14966579351) (lf 1144031961552699459) (lf 14966579351) (lf 14966579351)) (node (lf 1441187619047702576) (lf 9371864818334892130348) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443613413) (lf 137998104920076) (lf 16443613413) (lf 16443613413)) (node (lf 3326245) (lf 9002749776382260445198) (lf 3326245) (lf 3326245))) (node (node (lf 128104447385737) (lf 9150404801462079504412) (lf 128104447385737) (lf 128104447385737)) (node (lf 5436416009) (lf 9372062977818008420398) (lf 5436416009) (lf 5436416009)) (node (lf 15906480301) (lf 140747891458070) (lf 15906480301) (lf 15906480301)) (node (lf 3539297) (lf 140748494602276) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1597579) (lf 3211639) (lf 1153030367264423972) (lf 1597579)) (node (lf 90671650296583557193433100) (lf 8265060165114212745244) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535388921869) (lf 9371846808334429126708) (lf 44535388921869) (lf 44535388921869)) (node (lf 1144045712696983726) (lf 1107975678689460260) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 42334217674757) (lf 878307491996762156) (lf 42334217674757) (lf 42334217674757)) (node (lf 6936804533563976614036) (lf 8265006123018195828766) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122609976533143) (lf 7896125303430559924288) (lf 122609976533143) (lf 122609976533143)) (node (lf 9372063017957968363734) (lf 1130538759688732742) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 5838921751) (lf 918844288233209928) (lf 5838921751) (lf 5838921751)) (node (lf 2056371) (lf 1135024765116530728) (lf 2056371) (lf 2056371)) (node (lf 15101321431) (lf 9150593984532266614870) (lf 15101321431) (lf 15101321431)) (node (lf 17249018049) (lf 140746615816200) (lf 17249018049) (lf 17249018049))) (node (node (lf 88255274378863047984037892) (lf 7895918118056491204636) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953832472922519257092) (lf 810743595673223214) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1958119) (lf 1130493675953225742) (lf 1958119) (lf 1958119)) (node (lf 3359035) (lf 738671705970737172) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074084997) (lf 810733699330375708) (lf 17181376560) (lf 11074084997)) (node (lf 61026049810447) (lf 1135043456009175068) (lf 61026049810447) (lf 61026049810447)) (node (lf 990904631520952460) (lf 9150593965840568942644) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577880275) (lf 129752774836272) (lf 16577880275) (lf 16577880275))) (node (node (lf 112711552966797) (lf 1008901980485435427) (lf 112711552966797) (lf 112711552966797)) (node (lf 135802102669491) (lf 9371864810638310735902) (lf 135802102669491) (lf 135802102669491)) (node (lf 991329) (lf 9371954901322555981888) (lf 991329) (lf 991329)) (node (lf 141303956283625) (lf 1071984265065775208) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1543675913) (lf 963882476215304259) (lf 1543675913) (lf 1543675913)) (node (lf 12685058205) (lf 810742496161595436) (lf 12685058205) (lf 12685058205)) (node (lf 942115) (lf 738675560167014408) (lf 942115) (lf 942115)) (node (lf 3211529) (lf 8560027917512914272268) (lf 3211529) (lf 3211529))) (node (node (lf 1026919682631049348) (lf 7895981168451274506268) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 98530627489893313900199942) (lf 8265006131814288850990) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712016101) (lf 698140415546802196) (lf 16712016101) (lf 16712016101)) (node (lf 3293509) (lf 140747421122580) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9597689991) (lf 138551552606236) (lf 140750777417798) (lf 9597689991)) (node (lf 1369129474381430824) (lf 1135001674700914718) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 53331750395977) (lf 8265042165009354391606) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712114357) (lf 130854233006190) (lf 16712114357) (lf 16712114357))) (node (node (lf 11745353871) (lf 138551552802868) (lf 11745353871) (lf 11745353871)) (node (lf 136902151184567) (lf 6420241649148895789096) (lf 136902151184567) (lf 136902151184567)) (node (lf 2056415) (lf 9371909869724328706120) (lf 2056415) (lf 2056415)) (node (lf 9445872513900345131196) (lf 140753998405750) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10537312397) (lf 136352529055822) (lf 10537312397) (lf 10537312397)) (node (lf 8523341855) (lf 1135012670756880428) (lf 8523341855) (lf 8523341855)) (node (lf 7047258181) (lf 1071941932593037320) (lf 7047258181) (lf 7047258181)) (node (lf 3473693) (lf 6051198666989325418510) (lf 3473693) (lf 3473693))) (node (node (lf 57727649128485) (lf 810733700068573212) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729796874311) (lf 1008901980485697582) (lf 57729796874311) (lf 57729796874311)) (node (lf 13429720636300764741676) (lf 140754333892628) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3195219) (lf 1153030366324899862) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13490004101) (lf 963857187447791646) (lf 9076861041537218084932) (lf 13490004101)) (node (lf 11363464594523139899412) (lf 9150395795362336374814) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 16443285653) (lf 9150548930943806783542) (lf 16443285653) (lf 16443285653)) (node (lf 140204444672243) (lf 1071964473856475204) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1220629) (lf 900827140743299136) (lf 1220629) (lf 1220629)) (node (lf 516123) (lf 900812289685913640) (lf 516123) (lf 516123)) (node (lf 1810637) (lf 9150593979034708475980) (lf 1810637) (lf 1810637)) (node (lf 141304359002361) (lf 891787497708060680) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1581215) (lf 138553499082848) (lf 1581215) (lf 1581215)) (node (lf 175926223011888) (lf 138550008463404) (lf 175926223011888) (lf 175926223011888)) (node (lf 16443547813) (lf 1130511268005314572) (lf 16443547813) (lf 16443547813)) (node (lf 3359023) (lf 891813890819145742) (lf 3359023) (lf 3359023))) (node (node (lf 3154485291) (lf 7527136358968959959068) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147973) (lf 7896026217641687826484) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127393965) (lf 101166076878884) (lf 139104127393965) (lf 139104127393965)) (node (lf 3178857) (lf 1044936279626416164) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 90119) (lf 3342697) (lf 7305793448880598712356) (lf 90119)) (node (lf 15772016811) (lf 1135012669683138588) (lf 15772016811) (lf 15772016811)) (node (lf 110514207752328) (lf 7379562419573154644020) (lf 110514207752328) (lf 110514207752328)) (node (lf 69826438291535) (lf 1130512369127571492) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1006739467) (lf 138549068849182) (lf 9076861042636729712710) (lf 1006739467)) (node (lf 99517816152213) (lf 7527091324072197799966) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269451923604) (lf 1135043457754005558) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 140204444672183) (lf 140750642700356) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 12147925139) (lf 963875879145463872) (lf 12147925139) (lf 12147925139)) (node (lf 1564861) (lf 7896125290236420390952) (lf 1564861) (lf 1564861)) (node (lf 16980353181) (lf 1144052857508446284) (lf 16980353181) (lf 16980353181)) (node (lf 141304358969569) (lf 1044936277747367944) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 1843393) (lf 1144050653250650179) (lf 1843393) (lf 1843393)) (node (lf 565315) (lf 9371909854331165917228) (lf 565315) (lf 565315)) (node (lf 7986815079) (lf 1044920335097200652) (lf 7986815079) (lf 7986815079)) (node (lf 3309873) (lf 1153029266276384782) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 140748494864420) (lf 1409359877)) (node (lf 130303739125925) (lf 1008892084881047580) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114947140) (lf 1135019268363616308) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140753462198504) (lf 12349300784) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 11610988683) (lf 963864884029186092) (lf 11610988683) (lf 11610988683)) (node (lf 9002857885867424645268) (lf 900806792127774750) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108007568553951382) (lf 963875879145553984) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9372058511608756486326) (lf 129752774836304) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 118209782145171) (lf 963880277192015939) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548349) (lf 1144052855092527144) (lf 1548349) (lf 1548349)) (node (lf 17114587295) (lf 1144052858179534934) (lf 17114587295) (lf 17114587295)) (node (lf 3195139) (lf 1152999579327774732) (lf 3195139) (lf 3195139))) (node (node (lf 125905692598437) (lf 7379454319987958022172) (lf 125905692598437) (lf 125905692598437)) (node (lf 125907840344261) (lf 7084369475098456277038) (lf 125907840344261) (lf 125907840344261)) (node (lf 13282196222757368004680) (lf 891797947900542990) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3375425) (lf 8560027921910960783380) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074183301) (lf 918820090991370268) (lf 140750776483888) (lf 11074183301)) (node (lf 16040452267) (lf 8264898036627138740254) (lf 16040452267) (lf 16040452267)) (node (lf 61028331806791) (lf 1144052855897833524) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104933028083) (lf 17181925424) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 25840603750407) (lf 1144009971319988270) (lf 25840603750407) (lf 25840603750407)) (node (lf 12282388631) (lf 1144001175227056158) (lf 12282388631) (lf 12282388631)) (node (lf 1007709) (lf 7896125307828606435400) (lf 1007709) (lf 1007709)) (node (lf 9445854497302812360888) (lf 1071986464089030764) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 237595) (lf 1117004870861127756) (lf 237595) (lf 237595)) (node (lf 9298023808193998979228) (lf 7379517379178834346028) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1876163) (lf 138001058430984) (lf 1876163) (lf 1876163)) (node (lf 3244301) (lf 891789696731316236) (lf 3244301) (lf 3244301))) (node (node (lf 15503646889) (lf 6641611578635998052380) (lf 15503646889) (lf 15503646889)) (node (lf 1035945575462789314) (lf 7896107279136445759534) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638012073) (lf 81372115238932) (lf 15638012073) (lf 15638012073)) (node (lf 3260743) (lf 7305649325995941199894) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1171591) (lf 810734798842003486) (lf 17181376592) (lf 1171591)) (node (lf 12282405043) (lf 7527055295275178770462) (lf 12282405043) (lf 12282405043)) (node (lf 12470512451469747699730) (lf 7896125297933001785398) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 9298276040563618513076) (lf 138005219573878) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1171593) (lf 918841538581725238) (lf 1171593) (lf 1171593)) (node (lf 136902151184553) (lf 8264916056523206393896) (lf 136902151184553) (lf 136902151184553)) (node (lf 2056395) (lf 9372062992111659581512) (lf 2056395) (lf 2056395)) (node (lf 14093884496544902529118) (lf 666607517010395144) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1302559) (lf 139651063988302) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 1135017068803457068) (lf 12819292319) (lf 12819292319)) (node (lf 7852564549) (lf 140754333794312) (lf 7852564549) (lf 7852564549)) (node (lf 3440927) (lf 828752500919402510) (lf 3440927) (lf 3440927))) (node (node (lf 11342749833) (lf 9371756723147742019612) (lf 11342749833) (lf 11342749833)) (node (lf 5436416069) (lf 9150548926545760272430) (lf 5436416069) (lf 5436416069)) (node (lf 139104127639725) (lf 138001058545686) (lf 139104127639725) (lf 139104127639725)) (node (lf 3490139) (lf 101166076002340) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1138821) (lf 3309933) (lf 9076680879959936892964) (lf 1138821)) (node (lf 26941055131685) (lf 7896107269240841109532) (lf 26941055131685) (lf 26941055131685)) (node (lf 127556839309448) (lf 9150449850652492824628) (lf 127556839309448) (lf 127556839309448)) (node (lf 17114718443) (lf 1130531060825522212) (lf 17114718443) (lf 17114718443))) (node (node (lf 11476787339) (lf 900812289282998307) (lf 140753326932048) (lf 11476787339)) (node (lf 134702859493557) (lf 9150404802561591132190) (lf 134702859493557) (lf 134702859493557)) (node (lf 5839052823) (lf 900825483825446976) (lf 5839052823) (lf 5839052823)) (node (lf 140204310421719) (lf 1130531063107223622) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 12147925125) (lf 1116998268757762112) (lf 12147925125) (lf 12147925125)) (node (lf 2056381) (lf 963862685006020648) (lf 2056381) (lf 2056381)) (node (lf 8523620447) (lf 1144031961552699470) (lf 8523620447) (lf 8523620447)) (node (lf 141304358772929) (lf 882780299124572168) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 417827) (lf 6346391615862070296604) (lf 417827) (lf 417827)) (node (lf 1614019) (lf 1135043457082916908) (lf 1614019) (lf 1614019)) (node (lf 7986798663) (lf 1071941932861472780) (lf 7986798663) (lf 7986798663)) (node (lf 3424565) (lf 9076861011850404134926) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630618117) (lf 3408255) (lf 9076861023945032040484) (lf 4630618117)) (node (lf 846771849111306380) (lf 8265105201110486532124) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130305886871749) (lf 1116991671688085556) (lf 130305886871749) (lf 130305886871749)) (node (lf 17181819112) (lf 138001863180336) (lf 17181819112) (lf 17181819112))) (node (node (lf 11610988677) (lf 1116999921515298860) (lf 11610988677) (lf 11610988677)) (node (lf 1396180759832092722) (lf 1135017067863932958) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 6510272585) (lf 1144019866924728384) (lf 6510272585) (lf 6510272585)) (node (lf 8121147497) (lf 138005084799056) (lf 8121147497) (lf 8121147497))) (node (node (lf 118209782145159) (lf 1117002666804314179) (lf 118209782145159) (lf 118209782145159)) (node (lf 4094074925) (lf 8264925065921484406828) (lf 4094074925) (lf 4094074925)) (node (lf 17248821471) (lf 1144052860461236344) (lf 17248821471) (lf 17248821471)) (node (lf 3424517) (lf 6051207673089068548108) (lf 3424517) (lf 3424517))) (node (node (lf 125906229502117) (lf 1134999475543408668) (lf 125906229502117) (lf 125906229502117)) (node (lf 15369609413) (lf 8264961095818015064110) (lf 15369609413) (lf 15369609413)) (node (lf 13282196222757367775272) (lf 1062934733740933134) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3506497) (lf 7305793440084505690132) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1105927) (lf 963856087936163868) (lf 1108015258624950320) (lf 1105927)) (node (lf 1071961176664260750) (lf 7084324430306089467934) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100949364644900102929465414) (lf 7896071254737473241142) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104664576181) (lf 138001998348358) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9961593105863866925062) (lf 107214463942708) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 135802505322647) (lf 9371909846634584522782) (lf 135802505322647) (lf 135802505322647)) (node (lf 1827037) (lf 963880277192065096) (lf 1827037) (lf 1827037)) (node (lf 1040507) (lf 140753327317100) (lf 1040507) (lf 1040507))) (node (node (lf 1269907) (lf 1144026468625399884) (lf 1269907) (lf 1269907)) (node (lf 4362592287) (lf 8264961094718503436332) (lf 4362592287) (lf 4362592287)) (node (lf 1990891) (lf 1130512367248523272) (lf 1990891) (lf 1990891)) (node (lf 3260687) (lf 882782498147827724) (lf 3260687) (lf 3260687))) (node (node (lf 100067236446342) (lf 7895990175650529263644) (lf 100067236446342) (lf 100067236446342)) (node (lf 1035945575395639430) (lf 918829986730311726) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040960235) (lf 891797948303196180) (lf 16040960235) (lf 16040960235)) (node (lf 3375437) (lf 1153011674626949142) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1630343) (lf 878307491057238046) (lf 140753998643318) (lf 1630343)) (node (lf 16308953267) (lf 1135002774212558878) (lf 16308953267) (lf 16308953267)) (node (lf 16309215443) (lf 9371864823832450269238) (lf 16309215443) (lf 16309215443)) (node (lf 69827109511255) (lf 1130512371275055172) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1543675923) (lf 1008913531129298998) (lf 1543675923) (lf 1543675923)) (node (lf 1116998273120780456) (lf 8264961092519480180776) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 6510321741) (lf 1117004865827618892) (lf 6510321741) (lf 6510321741)) (node (lf 141304358953199) (lf 675614716265152520) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 86441664369572064459407374) (lf 1117010368419266646) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114325151) (lf 8265060173910305767468) (lf 17114325151) (lf 17114325151)) (node (lf 16443580645) (lf 738675560435449868) (lf 16443580645) (lf 16443580645)) (node (lf 3195173) (lf 8560027918612425900046) (lf 3195173) (lf 3195173))) (node (node (lf 15637749897) (lf 819740899323330588) (lf 15637749897) (lf 15637749897)) (node (lf 4899512329) (lf 1135030263077404718) (lf 4899512329) (lf 4899512329)) (node (lf 15906676909) (lf 1044920335768289302) (lf 15906676909) (lf 15906676909)) (node (lf 3408225) (lf 1044925280483147812) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 8781541981979301953572) (lf 1204359)) (node (lf 59926672416805) (lf 9371846795140289593372) (lf 59926672416805) (lf 59926672416805)) (node (lf 15772246155) (lf 8265042163909842763828) (lf 15772246155) (lf 15772246155)) (node (lf 17114718383) (lf 1130534359360454692) (lf 17114718383) (lf 17114718383))) (node (node (lf 1155085) (lf 1116999921246863400) (lf 9076897092324469669996) (lf 1155085)) (node (lf 103915996881045) (lf 7527136360068471586846) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038389123694614) (lf 1135017070145634368) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140204310323383) (lf 1130534361642156102) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 2080563207) (lf 1144019866924638272) (lf 2080563207) (lf 2080563207)) (node (lf 2056383) (lf 1144006672785195048) (lf 2056383) (lf 2056383)) (node (lf 8523604047) (lf 138555109081166) (lf 8523604047) (lf 8523604047)) (node (lf 17249050849) (lf 1153030365385375752) (lf 17249050849) (lf 17249050849))) (node (node (lf 55528894341157) (lf 7379409283991684235292) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 7084360467899201519662) (lf 1613893) (lf 1613893)) (node (lf 1908967) (lf 1130538755796418572) (lf 1908967) (lf 1908967)) (node (lf 3408183) (lf 7305586274501646270484) (lf 3408183) (lf 3408183)))) (node (node (node (lf 78582687194285503361908741) (lf 3539327) (lf 127555697705008) (lf 78582687194285503361908741)) (node (lf 1062952877763625100) (lf 9150593952646429409308) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 121509793800333) (lf 9150548929844295155764) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986896947) (lf 16844980272) (lf 7986896947) (lf 7986896947))) (node (node (lf 13758734477) (lf 864786790463569966) (lf 13758734477) (lf 13758734477)) (node (lf 11437512784544503578646) (lf 8265060166213724373022) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 991319) (lf 9371909865326282195008) (lf 991319) (lf 991319)) (node (lf 141303956300009) (lf 17181925456) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 963870385950048390) (lf 1144024264971190339) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953559213) (lf 6715425585324827770924) (lf 12953559213) (lf 12953559213)) (node (lf 876645) (lf 1130481580922486792) (lf 876645) (lf 876645)) (node (lf 3547567) (lf 7231862344203410636812) (lf 3547567) (lf 3547567))) (node (node (lf 1026919682631073957) (lf 7084324429206577840156) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1630279) (lf 7527136368864564609070) (lf 1630279) (lf 1630279)) (node (lf 15638257833) (lf 1107970730014720014) (lf 15638257833) (lf 15638257833)) (node (lf 3195205) (lf 8560181044298291658772) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1543626759) (lf 1116978477548462108) (lf 108863999836230) (lf 1543626759)) (node (lf 35737416605737) (lf 7895981169550786134046) (lf 35737416605737) (lf 35737416605737)) (node (lf 44535523156041) (lf 9371810780636921724982) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104933028021) (lf 138004280049768) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 11745222795) (lf 1116991671687995444) (lf 11745222795) (lf 11745222795)) (node (lf 101717107974313) (lf 1135043456143392798) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810587) (lf 8265105225299742343240) (lf 1810587) (lf 1810587)) (node (lf 2056427) (lf 140753461534830) (lf 2056427) (lf 2056427))) (node (node (lf 10478164998020038606868) (lf 123158389325902) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8523341879) (lf 7896071249239915102252) (lf 8523341879) (lf 8523341879)) (node (lf 1876069) (lf 1130531058946473992) (lf 1876069) (lf 1876069)) (node (lf 3375389) (lf 1062926485121794060) (lf 3375389) (lf 3375389))) (node (node (lf 126456052433030) (lf 9371729701549977747484) (lf 126456052433030) (lf 126456052433030)) (node (lf 57729259987013) (lf 1135019267960963118) (lf 57729259987013) (lf 57729259987013)) (node (lf 15772246187) (lf 1071941933398343700) (lf 15772246187) (lf 15772246187)) (node (lf 3178833) (lf 140749837615126) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11342520455) (lf 918841536971112478) (lf 1044942872669454404) (lf 11342520455)) (node (lf 29140480991253) (lf 810734799580200990) (lf 29140480991253) (lf 29140480991253)) (node (lf 14161584277) (lf 138550679552054) (lf 14161584277) (lf 14161584277)) (node (lf 69826975162423) (lf 1130531062973005892) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 12013723795) (lf 138551552819254) (lf 12013723795) (lf 12013723795)) (node (lf 499755) (lf 8265006128515753967656) (lf 499755) (lf 499755)) (node (lf 15101305037) (lf 9150548943038434689100) (lf 15101305037) (lf 15101305037)) (node (lf 9445881521099733975230) (lf 738665111048454152) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8191210140077751713934) (lf 1117015860944044099) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 175926223028284) (lf 963864884029276204) (lf 175926223028284) (lf 175926223028284)) (node (lf 15906676933) (lf 101165472776204) (lf 15906676933) (lf 15906676933)) (node (lf 3457321) (lf 9076536752677232869390) (lf 3457321) (lf 3457321))) (node (node (lf 128105521160329) (lf 1135007172124917788) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729796874249) (lf 1144052855495180334) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104127590605) (lf 140754333909014) (lf 139104127590605) (lf 139104127590605)) (node (lf 3162467) (lf 882806693040783396) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1597587) (lf 3252619) (lf 1044925280483409956) (lf 1597587)) (node (lf 90673421238059478307651620) (lf 9150503880653881835548) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59928820162629) (lf 918833285265195060) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960233) (lf 1130538757407031332) (lf 16040960233) (lf 16040960233))) (node (node (lf 42334217805837) (lf 900827139401121836) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002857885867424759972) (lf 9150449838557864919070) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653068439) (lf 8265060184905422045248) (lf 135804653068439) (lf 135804653068439)) (node (lf 9372063017957968363702) (lf 140750777180230) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 47832447049751) (lf 109956397858851) (lf 47832447049751) (lf 47832447049751)) (node (lf 1400987) (lf 9371909852132142661672) (lf 1400987) (lf 1400987)) (node (lf 17114603743) (lf 1135030265761759318) (lf 17114603743) (lf 17114603743)) (node (lf 17248821441) (lf 1153049057083326472) (lf 17248821441) (lf 17248821441))) (node (node (lf 88255274414891845003001860) (lf 8264852999531353325596) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681079912863791333380) (lf 7896017207143898185774) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781959) (lf 85221681004558) (lf 16577781959) (lf 16577781959)) (node (lf 3391803) (lf 828752501322055700) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221568645) (lf 864776894858919964) (lf 891820483057057840) (lf 13221568645)) (node (lf 11142112670088899674126) (lf 9372062967922403770396) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 1062962225558880396) (lf 1135030263480057908) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16577880243) (lf 138004547862576) (lf 16577880243) (lf 16577880243))) (node (node (lf 7527046286980775231620) (lf 1008901980485607470) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819308727) (lf 963857187447881758) (lf 12819308727) (lf 12819308727)) (node (lf 991305) (lf 1135043458425094208) (lf 991305) (lf 991305)) (node (lf 141303956283577) (lf 1130534363923857512) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 188437) (lf 963882483530252364) (lf 188437) (lf 188437)) (node (lf 16980091061) (lf 7896017206044386557996) (lf 16980091061) (lf 16980091061)) (node (lf 106994141370981130044981282) (lf 1130493675550572552) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227913) (lf 8781388846397831544844) (lf 3227913) (lf 3227913))) (node (node (lf 12282355881) (lf 8264916049926136627228) (lf 12282355881) (lf 12282355881)) (node (lf 98531217785703672605851654) (lf 9150449847353957941294) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241481) (lf 738675560972320788) (lf 15638241481) (lf 15638241481)) (node (lf 3342661) (lf 9076861015148939018260) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10134560903) (lf 1144000075715338268) (lf 127555697705040) (lf 10134560903)) (node (lf 1466419) (lf 9371720695450234617886) (lf 1466419) (lf 1466419)) (node (lf 12396644407632502292552) (lf 9150485880549023481910) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16980549861) (lf 138004682702958) (lf 16980549861) (lf 16980549861))) (node (node (lf 96217938911371) (lf 1144013269854871604) (lf 96217938911371) (lf 96217938911371)) (node (lf 136901614297257) (lf 7379472340983537303592) (lf 136901614297257) (lf 136901614297257)) (node (lf 1826971) (lf 9150593976835685220424) (lf 1826971) (lf 1826971)) (node (lf 9445872513900345000124) (lf 140754334695542) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12684861589) (lf 16912072739) (lf 12684861589) (lf 12684861589)) (node (lf 12953575607) (lf 7527172396562072010796) (lf 12953575607) (lf 12953575607)) (node (lf 7047258149) (lf 1130534357481406472) (lf 7047258149) (lf 7047258149)) (node (lf 3490077) (lf 6051207674188580175886) (lf 3490077) (lf 3490077))) (node (node (lf 57727112224777) (lf 7896017197248293535772) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120453641) (lf 1116988373153202222) (lf 44535120453641) (lf 44535120453641)) (node (lf 16980484331) (lf 738675561106538518) (lf 16980484331) (lf 16980484331)) (node (lf 3424599) (lf 140747555340310) (lf 3424599) (lf 3424599)))) (node (node (node (lf 110512261111941) (lf 1008893184392585246) (lf 1044943972181082182) (lf 110512261111941)) (node (lf 11363716799950764785684) (lf 1135006072747491358) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 134155184259268) (lf 1135024766056054838) (lf 134155184259268) (lf 134155184259268)) (node (lf 136905775538391) (lf 1130534361507938372) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1946329107) (lf 918839882200670272) (lf 1946329107) (lf 1946329107)) (node (lf 1007679) (lf 7896107275837910876200) (lf 1007679) (lf 1007679)) (node (lf 2072797) (lf 1135030265090670668) (lf 2072797) (lf 2072797)) (node (lf 17249067261) (lf 74772159791112) (lf 17249067261) (lf 17249067261))) (node (node (lf 1843359) (lf 1144037459110920259) (lf 1843359) (lf 1843359)) (node (lf 12953559225) (lf 1144008871808450604) (lf 12953559225) (lf 12953559225)) (node (lf 15369543845) (lf 891797947766325260) (lf 15369543845) (lf 15369543845)) (node (lf 3457327) (lf 101164599869454) (lf 3457327) (lf 3457327))) (node (node (lf 11745468587) (lf 864776895597117468) (lf 11745468587) (lf 11745468587)) (node (lf 110514274869385) (lf 8264961099116549947444) (lf 110514274869385) (lf 110514274869385)) (node (lf 9298226494919463764140) (lf 138001058660388) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3211625) (lf 1062950678135930916) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 548871) (lf 3178861) (lf 882795692287361060) (lf 548871)) (node (lf 15771984011) (lf 9371810766343270563868) (lf 15771984011) (lf 15771984011)) (node (lf 1044945627757707400) (lf 7527136372163099492404) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 69826438291503) (lf 90170356006948) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9597722763) (lf 138551552622622) (lf 1153056757825585222) (lf 9597722763)) (node (lf 134702322573461) (lf 819741998834958366) (lf 134702322573461) (lf 134702322573461)) (node (lf 134155184144532) (lf 9372062982216054931510) (lf 134155184144532) (lf 134155184144532)) (node (lf 136905775440087) (lf 108862053679174) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 99516339626117) (lf 963877535526600768) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548467) (lf 8265060171711282511912) (lf 1548467) (lf 1548467)) (node (lf 1826911) (lf 1008923970718318670) (lf 1826911) (lf 1826911)) (node (lf 141304358969537) (lf 1062950676256882696) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 123158188507292) (lf 1144050657881211000) (lf 123158188507292) (lf 123158188507292)) (node (lf 581699) (lf 9150593961442522431532) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 1130531059214909452) (lf 7047274567) (lf 7047274567)) (node (lf 3309875) (lf 1153030365788028942) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2483101701) (lf 3416479) (lf 8781695104366632828964) (lf 2483101701)) (node (lf 103915460010125) (lf 1116978477548552220) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344237589254090412032012) (lf 9371864822732938641460) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140753462198504) (lf 12349038640) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 13758472331) (lf 963877534184423468) (lf 13758472331) (lf 13758472331)) (node (lf 1499191) (lf 7896107270340352737310) (lf 1499191) (lf 1499191)) (node (lf 1108003719927611542) (lf 1008911876090347584) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2039929) (lf 138004547862608) (lf 2039929) (lf 2039929))) (node (node (lf 100615985488007) (lf 963880284506996808) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362575925) (lf 7379481350381815316524) (lf 4362575925) (lf 4362575925)) (node (lf 1144037465621446814) (lf 1135043460572577888) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3219847) (lf 6051198665889813790732) (lf 3219847) (lf 3219847))) (node (node (lf 99517145063557) (lf 7895963154052764991516) (lf 99517145063557) (lf 99517145063557)) (node (lf 112713432342661) (lf 7379517380278345973806) (lf 112713432342661) (lf 112713432342661)) (node (lf 13282196222757368004648) (lf 1130512367651176462) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3408193) (lf 101165002260500) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221666949) (lf 918841536836894748) (lf 129749620490288) (lf 13221666949)) (node (lf 12819226767) (lf 9150341752166807830558) (lf 12819226767) (lf 12819226767)) (node (lf 44535523106831) (lf 7379562420672666271798) (lf 44535523106831) (lf 44535523106831)) (node (lf 16712114419) (lf 107764488822852) (lf 16712114419) (lf 16712114419))) (node (node (lf 43433863667727) (lf 864790088998453300) (lf 43433863667727) (lf 43433863667727)) (node (lf 16577388723) (lf 8265105202209998159902) (lf 16577388723) (lf 16577388723)) (node (lf 1007711) (lf 9150503904843137646664) (lf 1007711) (lf 1007711)) (node (lf 1121531563521933496) (lf 1130534364192292972) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 253979) (lf 138552155930691) (lf 253979) (lf 253979)) (node (lf 1564735) (lf 7527091331768779194412) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 882790748243132424) (lf 1925351) (lf 1925351)) (node (lf 3162383) (lf 76971183046668) (lf 3162383) (lf 3162383))) (node (node (lf 12282355847) (lf 7379481341585722294300) (lf 12282355847) (lf 12282355847)) (node (lf 963880284776317062) (lf 9150485876150976970798) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 136904835670185) (lf 101165472841748) (lf 136904835670185) (lf 136904835670185)) (node (lf 3293511) (lf 738672807629848598) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355835527) (lf 878300893987373086) (lf 1062977067757174888) (lf 13355835527)) (node (lf 12148170899) (lf 7895990176750040891422) (lf 12148170899) (lf 12148170899)) (node (lf 1761491) (lf 8265060179407863906358) (lf 1761491) (lf 1761491)) (node (lf 2023543) (lf 17181376667) (lf 2023543) (lf 2023543))) (node (node (lf 1155209) (lf 107214598160438) (lf 1155209) (lf 1155209)) (node (lf 864792845495992488) (lf 8264925063722461151272) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1663131) (lf 1144052857240010824) (lf 1663131) (lf 1663131)) (node (lf 14093884496544902398014) (lf 1153002877594271752) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10551960965571011592206) (lf 1008923970718318659) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114325175) (lf 9371846803936382615596) (lf 17114325175) (lf 17114325175)) (node (lf 7852564517) (lf 698136016963354636) (lf 7852564517) (lf 7852564517)) (node (lf 3473695) (lf 7231862345302922264590) (lf 3473695) (lf 3473695))) (node (node (lf 15637749925) (lf 7084369465202851627036) (lf 15637749925) (lf 15637749925)) (node (lf 57729796874309) (lf 1135024765519183918) (lf 57729796874309) (lf 57729796874309)) (node (lf 130307900154029) (lf 882790749182656534) (lf 130307900154029) (lf 130307900154029)) (node (lf 3539291) (lf 882795691481890852) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204357) (lf 3162479) (lf 891802891542118436) (lf 1204357)) (node (lf 26941055131661) (lf 8265042150715703230492) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302231115) (lf 1135012671293751348) (lf 5302231115) (lf 5302231115)) (node (lf 16040943791) (lf 1062939682415673380) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624270987) (lf 918841537642201128) (lf 140753461166160) (lf 13624270987)) (node (lf 101716973625493) (lf 1135007172259135518) (lf 101716973625493) (lf 101716973625493)) (node (lf 7986667543) (lf 7896107289032050409536) (lf 7986667543) (lf 7986667543)) (node (lf 140204310421687) (lf 1062958374113345606) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 810733704834072708) (lf 1116999922857476160) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564851) (lf 1008898681950814248) (lf 1564851) (lf 1564851)) (node (lf 6510338079) (lf 1117015860944044110) (lf 6510338079) (lf 6510338079)) (node (lf 17249050873) (lf 8560172030501967134728) (lf 17249050873) (lf 17249050873))) (node (node (lf 1351717) (lf 6420178592157042720796) (lf 1351717) (lf 1351717)) (node (lf 1630403) (lf 9372062976718496792620) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 1130534357749841932) (lf 16040927463) (lf 16040927463)) (node (lf 3473717) (lf 1153052356020912142) (lf 3473717) (lf 3473717)))) (node (node (node (lf 2483200005) (lf 3441023) (lf 9076870031144286797860) (lf 2483200005)) (node (lf 1062952877763674276) (lf 9150548916650155622428) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 112713566560397) (lf 138550545334324) (lf 112713566560397) (lf 112713566560397)) (node (lf 17181802728) (lf 108862053597232) (lf 17181802728) (lf 17181802728))) (node (node (lf 13758472325) (lf 138551552737324) (lf 13758472325) (lf 13758472325)) (node (lf 11437512784544503578646) (lf 9371846796239801221150) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8120967255) (lf 8265105220901695832128) (lf 8120967255) (lf 8120967255)) (node (lf 8121131113) (lf 138005219033168) (lf 8121131113) (lf 8121131113))) (node (node (lf 819742003734659206) (lf 1117002671837872200) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4094074909) (lf 9150368781461153497132) (lf 4094074909) (lf 4094074909)) (node (lf 17248821469) (lf 698134917183275016) (lf 17248821469) (lf 17248821469)) (node (lf 3449251) (lf 1153003977374351372) (lf 3449251) (lf 3449251))) (node (node (lf 125905692565637) (lf 6420241642551826022428) (lf 125905692565637) (lf 125905692565637)) (node (lf 13758931077) (lf 9150404811357684154414) (lf 13758931077) (lf 13758931077)) (node (lf 13282196222757233557544) (lf 1071941932995690510) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3522881) (lf 882786896194338836) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1006706695) (lf 963877533110681628) (lf 891820490707484740) (lf 1006706695)) (node (lf 26941189365801) (lf 7379472335485979164702) (lf 26941189365801) (lf 26941189365801)) (node (lf 100948774286038799349235726) (lf 8265006136212335362102) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16443662517) (lf 12349300816) (lf 16443662517) (lf 16443662517))) (node (node (lf 9961593105864873598986) (lf 963869282075697204) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 16577388695) (lf 9150593953745941037086) (lf 16577388695) (lf 16577388695)) (node (lf 1810643) (lf 1117002666804363336) (lf 1810643) (lf 1810643)) (node (lf 2072827) (lf 1099009161364930670) (lf 2072827) (lf 2072827))) (node (node (lf 1269899) (lf 117653516173347) (lf 1269899) (lf 1269899)) (node (lf 8523358271) (lf 9150404810258172526636) (lf 8523358271) (lf 8523358271)) (node (lf 1925315) (lf 85221278613512) (lf 1925315) (lf 1925315)) (node (lf 3277079) (lf 891789697402585100) (lf 3277079) (lf 3277079))) (node (node (lf 126456052433064) (lf 8264925057125391384604) (lf 126456052433064) (lf 126456052433064)) (node (lf 1646665) (lf 7896125293534955274286) (lf 1646665) (lf 1646665)) (node (lf 15906726091) (lf 1130512368053829652) (lf 15906726091) (lf 15906726091)) (node (lf 3457357) (lf 140747555078166) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1122313) (lf 900806791725080606) (lf 891820483728162884) (lf 1122313)) (node (lf 16308920467) (lf 9371729702649489375262) (lf 16308920467) (lf 16308920467)) (node (lf 14430134419) (lf 963870381587415094) (lf 14430134419) (lf 14430134419)) (node (lf 69827109511223) (lf 107762542051396) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 3422740499) (lf 1116992771199623222) (lf 3422740499) (lf 3422740499)) (node (lf 1116998273120764072) (lf 1135007172930224168) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 6510321693) (lf 138552155947084) (lf 6510321693) (lf 6510321693)) (node (lf 140204310388927) (lf 1153003977105915912) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10671546511) (lf 138552827101251) (lf 10671546511) (lf 10671546511)) (node (lf 1581121) (lf 9150503889449974857772) (lf 1581121) (lf 1581121)) (node (lf 15638241477) (lf 1130493675819008012) (lf 15638241477) (lf 15638241477)) (node (lf 3227941) (lf 8707601871202370748430) (lf 3227941) (lf 3227941))) (node (node (lf 101716168319113) (lf 7896026204447548293148) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259970569) (lf 9371954891426951331886) (lf 57729259970569) (lf 57729259970569)) (node (lf 16980484301) (lf 1062934734277804054) (lf 16980484301) (lf 16980484301)) (node (lf 3490145) (lf 1098968476816900132) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1597575) (lf 3195253) (lf 9002902910864219226148) (lf 1597575)) (node (lf 59926672416781) (lf 918820091125661724) (lf 59926672416781) (lf 59926672416781)) (node (lf 1053954476615417994) (lf 9150485879449511854132) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 140203773485231) (lf 1098968479434702884) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 42333143932939) (lf 1144021519011135528) (lf 1153056760375722092) (lf 42333143932939)) (node (lf 134702859460757) (lf 864777995108745246) (lf 134702859460757) (lf 134702859460757)) (node (lf 118211661586583) (lf 9371846814931498893376) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310192311) (lf 1130537660177088582) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 3691241495) (lf 1144021520621748288) (lf 3691241495) (lf 3691241495)) (node (lf 1466539) (lf 8265105207707556298792) (lf 1466539) (lf 1466539)) (node (lf 6375989279) (lf 1144050653250650190) (lf 6375989279) (lf 6375989279)) (node (lf 17249050817) (lf 1044909887320621064) (lf 17249050817) (lf 17249050817))) (node (node (lf 55528894275589) (lf 7526983236581629083676) (lf 55528894275589) (lf 55528894275589)) (node (lf 55530505150469) (lf 7379508373079091216430) (lf 55530505150469) (lf 55530505150469)) (node (lf 16577847527) (lf 698140415144149006) (lf 16577847527) (lf 16577847527)) (node (lf 3424567) (lf 675621313334919188) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9463472261) (lf 711654507528044572) (lf 129754720993328) (lf 9463472261)) (node (lf 1433647) (lf 1135030261869445148) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 1135024765921837108) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577896691) (lf 127553751547952) (lf 16577896691) (lf 16577896691))) (node (node (lf 95118293049477) (lf 878307492130979886) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416639155) (lf 9150503881753393463326) (lf 12416639155) (lf 12416639155)) (node (lf 8120967241) (lf 9150593972437638709312) (lf 8120967241) (lf 8120967241)) (node (lf 141303956299961) (lf 1062977065811017832) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 963870386419851398) (lf 1144024269602144328) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 16980123837) (lf 7379508371979579588652) (lf 16980123837) (lf 16980123837)) (node (lf 942181) (lf 698139315229851656) (lf 942181) (lf 942181)) (node (lf 3383707) (lf 7305649320498383061004) (lf 3383707) (lf 3383707))) (node (node (lf 1026915284316102788) (lf 7527046286976412385308) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 47834058006599) (lf 864786791201767470) (lf 47834058006599) (lf 47834058006599)) (node (lf 136904835915977) (lf 1130538755930636302) (lf 136904835915977) (lf 136904835915977)) (node (lf 3227973) (lf 1153030366190682132) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4764852231) (lf 1116999920441557020) (lf 1044943977549987910) (lf 4764852231)) (node (lf 1369121227842879528) (lf 8264916051025648255006) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 53331750412365) (lf 900819986267308086) (lf 53331750412365) (lf 53331750412365)) (node (lf 16712114405) (lf 129754721378412) (lf 16712114405) (lf 16712114405))) (node (node (lf 10671480967) (lf 1116999922052169780) (lf 10671480967) (lf 10671480967)) (node (lf 136901614297269) (lf 9372062969021915398174) (lf 136901614297269) (lf 136901614297269)) (node (lf 1827027) (lf 9150548940839411433544) (lf 1827027) (lf 1827027)) (node (lf 141304224719085) (lf 140754334629998) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10478164998020038606860) (lf 136347495546915) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4228243487) (lf 8265006130714777223212) (lf 4228243487) (lf 4228243487)) (node (lf 7315726437) (lf 1062934733338279944) (lf 7315726437) (lf 7315726437)) (node (lf 3391773) (lf 140746884251660) (lf 3391773) (lf 3391773))) (node (node (lf 1384489) (lf 7379508363183486566428) (lf 1384489) (lf 1384489)) (node (lf 40136939708425) (lf 9371864819434403758126) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224444023324234301610) (lf 1107970730417373204) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3211601) (lf 7305793441184017317910) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13490004103) (lf 86866653634590) (lf 1062957271447371844) (lf 13490004103)) (node (lf 64324987412517) (lf 7896017198347805163550) (lf 64324987412517) (lf 64324987412517)) (node (lf 16443482309) (lf 1144014369366589494) (lf 16443482309) (lf 16443482309)) (node (lf 69826975031351) (lf 1062957274601717828) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14161207443) (lf 1144014369366499382) (lf 14161207443) (lf 14161207443)) (node (lf 516147) (lf 1135012670488444968) (lf 516147) (lf 516147)) (node (lf 16980386013) (lf 1135024767532449868) (lf 16980386013) (lf 16980386013)) (node (lf 9445881521099197104318) (lf 1153011673687425032) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1302685) (lf 1117015865977405536) (lf 1302685) (lf 1302685)) (node (lf 1441187619047702576) (lf 1008900880974069804) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906676901) (lf 138001058463756) (lf 15906676901) (lf 15906676901)) (node (lf 3391789) (lf 1153011674090078222) (lf 3391789) (lf 3391789))) (node (node (lf 1044936279962452104) (lf 9371765730346996776988) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 7047028745) (lf 7084369478396991160372) (lf 7047028745) (lf 7047028745)) (node (lf 139104127590573) (lf 90170355744804) (lf 139104127590573) (lf 139104127590573)) (node (lf 3195235) (lf 891813892295540772) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 873778601320824964) (lf 3277175) (lf 1071946878650286116) (lf 873778601320824964)) (node (lf 90673421238059478307651596) (lf 1135019266753003548) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535388872717) (lf 7896125296833490157620) (lf 44535388872717) (lf 44535388872717)) (node (lf 17248936173) (lf 140748495478820) (lf 17248936173) (lf 17248936173))) (node (node (lf 9887652997285959254020) (lf 918828887084204067) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 9002857885867424759956) (lf 1135012669817356318) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116066455) (lf 9150503900445091135552) (lf 135804116066455) (lf 135804116066455)) (node (lf 9372063017957968232630) (lf 140754334302278) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 84023517546408279781031942) (lf 109956397858883) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 2056363) (lf 9150593959243499175976) (lf 2056363) (lf 2056363)) (node (lf 15101321375) (lf 9371954913417183887446) (lf 15101321375) (lf 15101321375)) (node (lf 9482770506747171569856) (lf 9076861008551869251592) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 88255274414894044026257412) (lf 9150296715071022415900) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11953940559313576148996) (lf 8264952088618760306734) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 2023655) (lf 137998239137806) (lf 2023655) (lf 2023655)) (node (lf 3440955) (lf 7231862348601457147924) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10000375941) (lf 878307490923020316) (lf 107757508788272) (lf 10000375941)) (node (lf 91277957943850287122169870) (lf 1144052854287220764) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062970472097464460) (lf 9371954894725486215220) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9224480056519836713138) (lf 138004682096688) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1171471) (lf 1008913530592428078) (lf 1171471) (lf 1171471)) (node (lf 12416639127) (lf 1008893184392675358) (lf 12416639127) (lf 12416639127)) (node (lf 1549304248956272712) (lf 9372062987713613070400) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 136905641238713) (lf 1099005862830047336) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 188425) (lf 1008918473160097859) (lf 188425) (lf 188425)) (node (lf 12684992669) (lf 8264952087519248678956) (lf 12684992669) (lf 12684992669)) (node (lf 1892581) (lf 85221278351368) (lf 1892581) (lf 1892581)) (node (lf 3293449) (lf 9002749775282748817420) (lf 3293449) (lf 3293449))) (node (node (lf 11745435783) (lf 9150359765465805717532) (lf 11745435783) (lf 11745435783)) (node (lf 98531217821732469624815622) (lf 1135012670891098158) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241449) (lf 738671711003901972) (lf 15638241449) (lf 15638241449)) (node (lf 3162439) (lf 738672805482364950) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122439) (lf 1144021518205829148) (lf 129754720993360) (lf 1122439)) (node (lf 3691421747) (lf 6641611579735509680158) (lf 3691421747) (lf 3691421747)) (node (lf 1513254010252525640) (lf 1135017069474545718) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 139104664461493) (lf 134152767889524) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 96217938911367) (lf 1144021519816441908) (lf 96217938911367) (lf 96217938911367)) (node (lf 106115288703145) (lf 7527046293573482151976) (lf 106115288703145) (lf 106115288703145)) (node (lf 1728715) (lf 1135030264822235208) (lf 1728715) (lf 1728715)) (node (lf 9445872513899808129212) (lf 1152999579059339272) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14832345229) (lf 16912072771) (lf 14832345229) (lf 14832345229)) (node (lf 12953575599) (lf 900814488709169196) (lf 12953575599) (lf 12953575599)) (node (lf 7852630117) (lf 1098963530357309448) (lf 7852630117) (lf 7852630117)) (node (lf 3522845) (lf 675618014800035854) (lf 3522845) (lf 3522845))) (node (node (lf 57727649128457) (lf 8264952078723155656732) (lf 57727649128457) (lf 57727649128457)) (node (lf 7047028807) (lf 138550142681134) (lf 7047028807) (lf 7047028807)) (node (lf 15906726093) (lf 85222217875478) (lf 15906726093) (lf 15906726093)) (node (lf 3277145) (lf 1153049058022850582) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13490266249) (lf 1008913529518686238) (lf 1062958370958999622) (lf 13490266249)) (node (lf 11363716799950764670996) (lf 9371756724247253647390) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 120960373522580) (lf 9150593966940080570422) (lf 120960373522580) (lf 120960373522580)) (node (lf 136905775538359) (lf 1098986071620747332) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 3557007381) (lf 918841539252813888) (lf 3557007381) (lf 3557007381)) (node (lf 417835) (lf 9150485872852442087464) (lf 417835) (lf 417835)) (node (lf 1810589) (lf 9371954907919625748556) (lf 1810589) (lf 1810589)) (node (lf 141304359002337) (lf 140746615554056) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1581213) (lf 1144037463741677664) (lf 1581213) (lf 1581213)) (node (lf 17248559293) (lf 8265105209906579554348) (lf 17248559293) (lf 17248559293)) (node (lf 9003074085041038983332) (lf 1130512367516958732) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3506479) (lf 1071957875914293262) (lf 3506479) (lf 3506479))) (node (node (lf 11611234443) (lf 7896071240443822080028) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147913) (lf 9150404814656219037748) (lf 128106595147913) (lf 128106595147913)) (node (lf 1957999) (lf 882795697320525860) (lf 1957999) (lf 1957999)) (node (lf 3228009) (lf 1071957877390688292) (lf 3228009) (lf 3228009)))))))
set_option maxRecDepth 524288 in
private def p32744 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ac24f83caa3cf13ec24043c980c20f228f2c3cf0791445e2869116a3c347848f2805f1de9479680783e1090d20264128808a3c707b404051e1a01e121c1e7901d1ff20f841e98ef5200e07d48efc03d0101477641187469023207440851cd842e158421191cca377038411b8256a36700e404051b182de04c23cdc82b0f360c0a243c48700be121c77a8069236146ae2c5844b07791ed609e8fc6890f46cc77a901d090e1d2e1c7859307fe0f22243d01d23761d2a241c483099e121a3a5d00f23663bd480e8ff90e9644447e3474b83ea46ac2009007027a3e8c0738f39005a03947b5808500b20e1c7048e070b2a074c0e882c1057a0adc11b902322ca1f043e18825103a1ed43a58565019a40842258293203e0bbc122837d064546ae02c81f5070e0204010803d200e16540e985c90582155481191ab22c9476e1de91d9819a475e8c987c2a3ab137c26c84a0a3a703947b551c1880247028e4c38d008647228e8c29305dd473e1458283064547362e585daa397152c00f51c9886e0eca8e3c435085e13a28e2c8250f6a0e7a165c67b0aa50b1e16382cb0645470e039813f028200848cd8ff91f8e3e8c0ad829323051fde41287f70a7947062b785c8a37746ec7fc51bf8582074a8dec38500520e7a8ddc6c1204946e63ab8762a36f081419151b3a3664072888c595222146d611b80e0a36716547fc9111236304fc7e351af870e163424583bea35b05047d151ab873e46a686887c0a34f136421c51a58b56468e8a287fa8acb0e142b2839e895305748c144a7894e135c25451a180da439a8cfc4670949467631b85790aa5466e01380231e7145962c68493077d022601f80190112459419151998fd21cfa8cbc05d010146562b686bf0b91464e40e874aa323003c005812ea31f002c098518d8c6e1acc35043c5871e0f123a7c8130e9d462e03383c8854b069c08682a1854a0c1c15047dd80da1f728c4cc0f064e0ca45a0413789a613341b386f4826704dc00a8132a30f1a1423b5185808206ca8c1c0f1021d1de640a8778a303161c2d5517f8afa06ea23ac47509d10aee15d8322a2fb0d941b481d4a2f703c40984ab199d2046455851798f4620128bbc287021d066e0c4802b0432066a8b5c63722d545d6085829e8d4717342fe469f8d3e152435151738b3e07528b8c35f21c545be157916d905e1e5e4108796a2d7165c376869ca2d31a7434d82cf0945459e234863e902f1ff44128816a2cb0a0c087516383fe007a8abc05322ad0ef61c383bca2c30994191515f8b36154a8aec1e90b36017c0e8476d80e61db4412873aa2b71ffc3c1c81d0f0545668a287d4a2af0e1c1de80730f7e208c39c515587ea0f6c6a651538aa61b4c31d84e8a2a30c0c3d2882b0f35453e0c490cf033d45361a58372a2970d2c1ba514986560dd21cec3850739451e1c383b8a28b208c3df514389aa139c21d51418312066a31cc6d30c7144fe1c2855b07ce0e7231cc63909d144f62ad83eb0b5544ee33086dca27314941b686f6a26f13ec1d1843aa26b1b4429086970de944ce0a38353022e05a2898c14706ae031c0b5512f8b8218ba896c65d0c96154a895c52b06ee44a63f787f10f591b7e36883610a3a1c3437a8597066e13dc36f85cd223d449628e9124a24f1b3c27e86530dc14496368870d22470d8437b51218a021b7a88fc6cf0dba1b7c31b85730aa5447601d857b052207bc0dc472780121c9c392511b8ba6105a88cc6d10cf61bd426b863ea22f14ac374911590521faa3a9c8210ea5444e1b586f8a2230afc0f581d2a21f15740cd447786ce1bca239c47308ee13a2886c26d0645442e27d843ea213196c3635063a0ba1ab48315107803204c2882c0f102691be636886f8a2070e34024801ea203119c27450ff87f643da407c823101d36be6d88daf09d143f62be804907651eee3f487baa1f720943b650f984e60ba287bc59321dd1dce07983228e571cac3b94093829e024a3efc8130fbd0f1e1c783c6a1df0e3c1e450e7871e43ba3b0d0e70ec143d62ff824c889f113c879c7310ecd43c636881d50b36167c37c50ef8b420f22876c59f03a543ae07a812ea1d303c409750e790561faa872c1090206007a871c1fd04991f4627d847e8e6f142c277844f0e6e1f421e6c38f079943861c785a10799437e2d081d4a1bb13d421d50db83fa17c411950d988ce121286bc7b70e8b20743a250d590561f42405c81d1015434e36786dea1a320943da47dd8b42074a003c007000215842ed839d101620743db47d38eae1fb2398c7310fa51dde41387768e6f1cdc3f5852a8e5f1cbc3ee50cf8f761fa43b850cd866a431a865c78d10421d62379c6d10de543263da88250ff9431e0fe8232a18b1b3c1a085fb0dc1430e1a487aea1831e9c3abc8270ead42fe0d08339045942f63d3878b904e1e2a85dc391072613a285cc38f0b3242de03583c8a16b09943fa50b38656284a3fac1fd06720c8a3d7c25f055d1cd639a87ae8e471c8c3fa853c8efb20543be477b90561dea858c0f1003d42be2338480a15b1e94855c82b0ec142a641987698fe21da2414c82b1051429e19c822ea14b0ddc851c82910561e92399c50b0a1e2b021bdc7330eb90de61bd82f106f142860a284ef0656055284fc1470a1e0d340b4509d882210e284dc34906f142662eb831d09d1) (ReplayFast.packedGroup 6 0x1f0c1de85330b1a40347a08ff5883e0e72505c749232643443e1891f873a14cc1de40cfa2724264007805d0262059441180fd079600dc01e802101123da479b9005010a107c7f4859503a208dc1cd87b30f6e47743a280cf0142112410b9015123b1874809482380ba03f41e59099007a204c04440fda132003c02e8089226a04d407e82bf1eca111c7fb40fd8112426401e80371046008407e8f6d1e463d9c20f88270f6e1e8422f40fd80ba42640078135026244d4044803d006e208c01c8021123a247c0bb8a0b057e3fdc7998ff51f3a3fec02b8085104e03f400487b290470174411513980f2426289ac05d078d4496864853a90470f1c411901107ce4012804c3f107ca402284cc05d23c60174040805d078e02240eb909901ce07a47b28ffb1fee111c41084b519994446045842f222100c629d855b0062443e3fe90d10f7d426602e83c70ff202227b8c58707793dbe3d084608d531aa42d3482b8b0e0ef48ac8460904f107c89f48258d9618dc364482387b60f4480448218b0e16b43fd87ff228a1e841de845f00ae1064791841f08423d9c7b788178aea0eca321c8170c85028e051801e903f111c2228f70903b122c7f848158b360742409c3e507b240123fcc3f107b240421e5c59307951fc62cf916880b7016c87747ef8daa42623f4c3df23ed1f9e1c6919c8fcb0e1c8b247e381e645da3f0c189221d1f6e367913a8dbf1b7c8924155828a05520b5c14702d5067e0c4819e833306240cc419d831206720abc14502ad05660a2815882a705140a94399870a0e621cdc38507350e861c283a082db051c0b64169828e05a20b3c14702cd0efe1c383be8dd71b3437546e78d9a1b9a372c6cd0dc90eee1c383ba8dd31b3437447b187d647223b5c7b10ed51d7e3d8875e8f3b1fc43ce47a38fe21fba3a0c7a30e811ca63f487288f9f20543e74775902a1dd201ac82100691e36410878c8f0f209c3c34721904e1c823cfc82b0f3d1e4e41587928fb3204c40f47a1903a1f62232c82508c91d0e41287428013208c004453d8ff214f2265c7e709951e7e3f084ca8f3b1f9426547878fc6132a232c7db08c90c0e3d083028e5b1e7c18147218f3a0c0a131c78704c500d6396803480131c8400447298e520022898c5990789448e02b91aaa2430e3c8c5511b8da6459a0cdc563033544461c8911aa1fb1b3c89050ed8a2e44c286fc6d1224503e60a680f88c7f1b4c31f46f18da21bc237ac6d10de91bde36886f6882f0e4420b41638292058a2ebc6d50bad1b7636786dc8db71b3c36d46d98d9e1b621e5c38f079505d60a581748dc31b3c37043b3871a0eca862c06921d9408e2ce91e8a01f01a4888500786ce44d27fcc6d122713f1e03690de9ed70e3487e47b58a024312044c089201e1ed402b8f6a8773161c1c391a5077108d623384a08113022411a88191ff112a614b84a89f4716847d14f6ba3e23daa7d1c05d21dd3ce629a860a903307a48f643c9893e1674161918c850f0a1c191423587923fe2118c231061208d21e4c0891f8e0f2402a91d2879302240f4805f1f8e1ed409e8fa323660f3c1fe83c88e4b0ff4877453b8ab616a21e4c3c9200e156c1c287b501123fe40f487dd054e3f1c9019023091e1ab42c280e71e7203940168f6b010a471408985a50ffa1fec41288230e4a2064004853b0cf1471604487b500c23fe40f480e71e7203947b58085005a0f242ad83850b42074411b80c9238a1d228fec06121dd47d604280cca39300c41cf51c380c242d62cc90ee8f6b1ed404483c91ff21ab49019022a04b46a41de42cd859a05c4097501f8aea47223e3c36321691ed61e4900f0112017c3da83cf07aa401c01e808103d23fe23aec75d06061fc43d047b58f6a3e8c7fc901f0f8e1fa4401808900be07a48d983c90b46100c807858723ea1692810c1e900be45742cd8245049247f23dac0890792403c2c38ff903d2407c3e387e910061ed4812838105da1af481085590b49407e0449203204607a402f83c9201e161c1c383bf22ca12247e382bf03a607342cd91c3203d480e02f81e9237d4806376869ea3ff104c21f51fd83a647ee15b8322a3e3039404447b5857e1ed28e1c2370266059406d8f6b2356112c3e1919301a146b62909112a1db0b3c876519ba34616a289ec40d21dd3fae33c85370b493bd611b813302ca0342704c2c11c0f167c0e7439f870a156c1cf4805a1820dc223cc38723e111d623c8474811302247f547bf870a0e7a3a3c069059e45ca044cff91dea46b424487bf201e0e3c1e483f703be3824703806d027e3f1c24f82bf2046437c2c286ad046e05047d180f121d205940b8816f1ed6013c3a380730042466c00f815b01120a2c8c1474787921d0439c87a3104620143a3913d0192401c0418047003d1efe1e483f703be0e1c2c38053077e1f1c3df87e91046200c39c91f7238640828fcc15b021d47de2ac86af230147d62ac847b204146b677a91ad1ff147ce2798530a35b46b409f8fc700d20afc88251f1891a0efa8f7c29307020bba8f6c2bf0fb947862ad85830b5146fe2cf91bea2f305f409950b780da438280ec74122f216a2243d1790e810f2680e91e10b260e3c24383cf216e0f2477a473f8e7e095c3f48784a3d7164c8f2c38f23c942de80e91e10b260e3c24383cf027e42dc7e351e9871e)) (q (ReplayFast.packedGroup 6 0x16403f848d0b12480c7ba858d0fca1f0c3e291450f421d3c3ef87fb01d6207c0738f231fd611847b384bb08023ddc68485371ed903ae6cd8d9900be166c81081d3054e04f47ad803905160df40ae82ef021e1a9c25f80eb0a52047c2d2c165030d16260648f64819703243a480c9124643147ba920b1ed20224004848b0b1a017c1e78f6d0d5a032c40f91471a12451431687fb1eca14de2d286bd0ab23dca065c59b03a60afc7b240c98196002420083ff079e02242c487d90c66017c0f6859503a208dc07384470a6e015c064913f1e5a35b46b783bb0f821f0c8689193019a04f40018f270aca3cfc79986bf052640841be82ee8193015c2238085005a03348e280c88a6f015c29b91f523ae0eea319c7d90b12022406581ed00be039c2ca81d1046e002420083cf088e18cc02b920d0f821f0c86891930f42033400180850aca44fc79f8f330d7e342425d84608fb3162404480cb03da017c073859503a208dc0048401079e403c86284470fb23ccc02b844720491f6602b8f35201a02148ec91ae8c67015c8058f35224602148ec45898196017c073800908020ffc1e78089200a3cdc20f85890c6644e22c4c40107fe40140738f370112107c1e785890c673fa48c5891c8b1307b402f80e71e6e022420f80850b2a074411b90150b123f1402a91aa8b1307b40738f37005a107c86290190b123fa422f87d70faa43444078fc9073914de2468fc2819700241e780890c66111c02b88012406039c06590291e76163404283bd0f86464c066823722ba409c11c8fec81970224319844700ae00241e78587077a1f0c8c9880100be07a477a8089088e015c1e78587077a1f0c8c981e901ce480c40e80cb0fb202147d080cd0a6e08dc8ae47d98d5a3d0229bc6ad205d032e02b8587077a45143fd87c50fb21f0c4089193240607a402f85a50a6a14dc30580cb0b3645740e98237054e03340428f41227e19e2065c057077a1f143ec87c3232640bc79e8fcb0916021433c81170195207602b8587077a45143fd87c50fb21f0c8c9805f240e20747f88f310b4a021429b80cd0cf208dc15381cc9fff0d741c14feb805a107c48fc45f0fae1f548689145123d3f2629a860a900318cc02b8089088e017c00483cf10023fb403f80e71e7602147d090270b3607440e98237019a464c3e183bb235e123481482cf1f913e8602b912304724762400c6330012015c044844700be0f3c2c383bd0f86464c400859b00fe039c0e88237019a021479948018112111c02b8009079e161c1de87c30f42118425d80570b0e0ef48a287fb0f8620442d285351fca182c7ff474d84ca0a6a321c59f03a118ce02f8009079e022490881e92406482c80884032032161435686432272166c0e982a7057e3f148b2813d1f4211ec80b85590c66169433c87d91001190e0f480e71e6e021490190190d5a16147f4808900120f3c3a690150472482422f846108321084809901b0aea0e047f5921505ce0bb4139865b202e156431986430b49485615e82bf049a3f1410281fd22ca17f43878d089fd712c45ec474da4064064356858503d2017c2cd915d03a608dc15382bf1f8a01548b280cd0e9a47743ec87fb1fd5484e136911aa423482c7fb51f59f863cd402a91f4a41f08142a950c9a19216b289cd0e122713bd615f8ef50399483602b9123077612347e547f9a28a1fe2305c2390c15482e02f90e0a413160c3ea87a1101e1ffc30585350b49481e35692059fca480c7f852018f6247de86485a4a3e3196c23e51e9a012209a8e9d0d10731462e2b08085005a085c86bc0a121ae0e72812c085083e46aa7d2c529030d3e7e2ab85a49f3b01748bd4f6f8b320f32505c29308f9248e03f8008911b13cc23f48218d6e48023fcc7fb0a75033e2e687e68013022406787f900be0f1c0048f5d1ed22234040803d006e00e47b38f23124620847b6492380b2462c2498f75237e3d92446c1e91ec9002604480cf0ff2017c1e3800903da0204010803d006e16540e88237019200e4410c59503da20848ca8482904304f47ce40c99f8a3f0c796844700ae021420f8a0b0199002602f83c70ff2033c044902500aa20840408021007a00dc01c8009088e0324446813d1f4922362c383bd0f821ece868839e819304f47cf400980aa40448028f371f420e14413841f010a03b43d987b723ba00243a28923111a028408c80c9049e3fa2410c089019e1fe4812805500be0f1c0eb81e91fee111c03c80e71ff6161c1de88210f8612ec7b751c9820a03e2413c02d104d409602f83c72392020401e8037204947260f48fc0a38b464c3e1848d077546ae06691dd0faa117a8cec45f0b5210648ce51a9807a204e2b783b28ff30224409803d00be0f1c04081ed0ff146962c886b90b9146762aa83b2a31b09ac07c518b805a161c41391a9077d45de27d916988fe137c21d50259e5a3f247e28fc30b0e111c02b802d204a209a8b3c447091a33328b2c48d091e4062804c7a10f6d204e4098061079640222d7c3b30af212022d6c5af0a6616b289fc48d1e5944ee3fd85a4a27311242239014a26b01841e3509980c20f2a411c52502e903f6209809281a3380c70284e8819f022402e9099001e008401e803701fa208c09881652272033c0688749a01e3d92068c44700ae43142ca81d1046e03443a4919321a2) (ReplayFast.packedGroup 6 0x3a229cc57d00921f62113c069057e074a111c0450af60a640dc40ed83de3c7c7c6804f01da075c1118539210a14d411345398a7203342cd806d23ca075c0f78f1f1d96466440185ad0d5e425423d88149d97075c0f78f1f00e6009c113460b8aba207229cc1d703de3c7c83d83ef0052156c7e142279e7e40b2111c223019903b67c6904d019a03b4111d0910c42425a076c1ef1e3e077c066859b009e3b2c764906b01da073c3ee81d3049209148428015001614d4816860b06460a041388543037103b683581ef1e3e077c066859b009e3b2c76482bf057a0adc7f08223046e09140e38323044e008480b902d008201240228f5920f63ef4042838507de156c07680730e76466439388030a7216a280bc02103de3c7c0ef855d0a6a421487783cf202d089e83581ef1e3e077c027860b210a43bc1e78227205a009c2ae901780e61cec39e919921f61e0c401819d04b616b4139836f0d4e0bba144c7a706e9089e0f78f1f044e0a247ac81b32022082c39f4f698f06095a305c1ef1e3e013c29a902d044e182c7ac45358b0e0f8c29a4223856e0af4066859b03de3c7c02781d10026002c036908507c6161c111902d0a6b009c2ae891c84473b2c76485350c163d6411382228c17161c0f78f1f07c6008c8ab8447211514d60d981b7051215041048322819b424c7ae80cd212214d47ac860b1ed240b482690158aba160c392881ca023008c7d1c04f00e53da67b491991006182c84980cd2122160c7ae853b0b5241ec2aa855900924254835829103c606e27b9c1e323d93da67b48fe103de3c7c7b9804d009e3e340b781ef1e3e05047de906b057e43a27b9c60b03de3c7c29a8f5900463d740394f6983de04fc78f4f658046160c48ed01d00e5182e066909103de182c78f4535819a42440f78f1f0a6a182e1fa908a8a6b24747ae81ef1e3e038c7c6804f00e6038c7c69093019a42442c18f5d0e7246644078803209a16a429a90170c153cfe0f1906a8447088c191491d804207bc78f8027205a00947de813f1fc241ac0ad80f1051e043a40ac1411f7920062c184451e7d03360f78f1f102a42147b28f6920f6424c40a90850b1607bc78f80cd1eba3b2c7648065100240b4013891c900301244004f69a1262054842858b03de3c7c7ae8029123b455c222908a902b07bc78f891d00a220547f0491d9ee60334845806703de3c7c7d1891d005243fc83d491d819a422c0338f5d03de3c7c039873b21a23da448e8f589ed33da40228047205a3f2c83d4f699d963b2487b83fb20f63f2c816880183ce20027adc56f1ed1247607180cda09a3d7484981ef1e3e3e34027823920d6404480a914523ba16540f59017019a020c0428f59123a421403687dd03a20af412681fd1eb6056c01f80bd0832422c7d1807308be1e8439e4f5ba0d607bc78f900f1eb5405e224908aa02b41ac80881ef1e3e013c7ae873900e607bc78f83f3211540460f78f1f0042009c012902d1f7a40360f8857120170a3c0dc491d923a448a802c06b21ed3fd62b4839c9f9715a47fa4f6d8b16008c7b64fc98822175a7e2c26505a13f0e3df87bd0e8201ca7d1c1ef07e63c7a7bac59307f646527b9cf731f793db622291569ebb3d747b6909103de3c7c82681d920d640b480780451eb73d6c7f04f7383de050478f4f6d83de3c7c0ef904c9ed30fec1d94f678b4207427aec1ef1e3e3d7481681d920993d961ee908a9ebb41ac0eb81ef1e3e41340ef90910ae2403c0dc8fe1051e3d6e09d8fbc844f0a241134f4187b616a279fd19b07792076015821322811d3e2bd81b88c6709941b182d083df41ac40e8633205a07bc14788190e9d3cf612b915b0b5907be835881d00c218cc81681ef007606e429f83cd1e7a0ff42bd881908ce11f426684a49e7b207403081ef0c6640b479dc03b01013cd619c90c69e5b02d421e41ef8c6640b40f7906a903b18cc81681e5103a18cc8168f2380763bd602f8080923b0f64845481f8ae206da40ed085103a01fc03b8633205a00ec7658ec91002100a40ec07f079e18cc816803b209a3b2c764857d037206dc845833901ca3e3422380e71eb202148358fa12042424a392d0fb0ffa16a2319c0e52116413448e8fe1103a3e3440f86330e4a42141ec84471e46100477a4f23a09a207402e803d010207b477ac4b1097642442ae83b88e4b0ff47d1463380ba18cc02b90850b421c92319c05d1dea3c8c22384490c664212791cef500ba3c8c84890f7210a0f640f68afa9e470fc44159085103241aa48ec0e712393bd61e783fd080242148488923888e20aa48ec81f031e41347ac823104262474845892300c200f48358ae383d20202491c111210a129c24683d916c124768268f590426063c1188111103e0ff4200807f210a129c848848d03b62b8a40fd07b006615a482680e501ce3e348458f5907ca084c20f808521ad20760ed9091102b403c8354227844e06ca408c48d07b20efa3a7c74f1fc120062ca85710fb3074c0e881b90f8e06da3e1c57d03711d3e09e8fbc8e9715f40db474980c21d2a35fc03b036518ce85a90928b13018487b444380661efa21ec43d09a2110a29bc5f30c5111e62c383db077a1f0c8a287a10ff646720aec24b023f166c0ea40eb84962052065d125104d032602c84788013032400483cf0112482c7b480cb1eba))) (q (q (ReplayFast.packedGroup 6 0xf8c48e480b829e052c56d823901c236622edcd3b03ae077c0e885951c1510867b2842103ae07640ed81d10b2a354a210ce3306160c7411981f3034e29442e58e2f0ac6066c3b7880b0bb610843c192a7029e052c0708da89c673d94185831d046607cc0d38a511c5e35b469781d91c6635b42b1802103b2450487d87fd255236140f58d74a553160c1fb85a8a54b35a409d8d6a9c670c2c18e8233029e052c7198ada9ecb0c2c18e823303e6069c5288e2f1eca35b495281d703b64a346c252a58ac600f42e58021255245027b2c4d509ce07cc01e844106160c7411981a714a2172c7178f65254a158c0cd92a98ede202c94b85daa54f08e412b52a5807a37fc947c42300f22b7a7b2c03d03ae3d949538dfe9ecb075c01e81db1eca108c9468e729ecb075c9524a519c5e139c26a8d8d1c263d945288d5b007a110473d842315be076c9474a519b1a00840ec819b0ede1d146c684e709aa29427b2cd8d0042139c26a81d703361dbc3a28a51887e3aa421084e709ba1354271814f02962ca452880a1018203846d741a783e60c2c18e823309ce05340a484d5029e440c01d804508823d9473d8d8d1ab637542118217136e4aa40d380ff16714aa656f81df251f3aec946c59503a13d9626a84e7029e0534881844103e600ec185831d04664a3c7b28d2f03a216042ca8d8503be4a327b2c2171eca4a9e21192a59652137418981d10b3e1be45b9860916d13d966a381d10b4216547358e7300a60f8c2ab81df1ec94a3e010928f2526053c0a6910303c6391a949c423252315848e6880d07431eec1d0528f83ae079c6c285832519121e03984870a7538ce11c80e11acd38be717928f1b1138be10982171c1d07ce185831d0466139c26a92911c7635c40f9843f1bee086494d84211c6507ce6b88e3b06160c7411984e7029a13540a791032542007c2208e2b03ae0e3c2118561005a38bc0f9891b073a01fc3de8d3f0e824a4a0f9c3d507ae38dc0f98d3ea54305340a792a0a54701fc2e28406a54306dc94fc545003d4a761a68374a53705340a788a1003d4a5e94b8421083a35e294bcd81084639ba948c30b063a08cc273814d09aa053c00f838d0a8a11049488d89252e383c0db929983c6395a94bc38d1cee084c450841f1d494a4e0298072a5231354273838d08824a4c948529583b61c943f0529389aa139c1c68441042a22849498d79083a3602949c38d25254a462a2838d2522085c45092938846108473752919ada06dc0f18d74a51f08546b6528d829e05348818d79007601146978d6907de00c23edc4fd067a1f6a0dac29103694a2e0df81c107994a2604e8156a127177c2f585528853115c276809d02ae424c21452878aea15cc23e52218e1e4882942c5230d1604ac25252838e1e0d0c282925121a61914934528186920aac1ba927f8f2e1ea293ec6d524f7174c274527989de44fa93bc10d0cb6120a93ac1230252007a939c5ef0a02119c1d1925d08fa427489652718a1a1b340a284ef0f0d49be23384aaa4db119c23f524d85324932935c203049910a62768428a4d317a42ee8552a4cf193432f8552a4cb14242868cb4a4c710342028593079942661aa9098a4c31f4c295525f82c611ec21e525d8b660f04201525b89be136425252598a1a143c5505257a0ea3c5c1eb907ca4ab14fc2a385fd0c51494e2e78416a4a30d0c36e524f8a0a488210fc32904a2087a926c57b0375492e34185210de9087e0fd821ea49317bc21c52478e12491630a9240a4871cd4265524186d61bda91fd0a30dcd48f623780f8a4770cdc8695239899e12920b6c51906b619dc0b6523780ca073291ac35b0a321ba2919c52121bd48c6196819104fd48be1498664a45b06fc0e382eaa457083413d5229857e01a4874416d823a1bac854816ca1eb02fc87a477f8efe08fa913c5770369489634286f48eff1da43bf52238af615dc37050998a1a4262910c34321a510a62078428a43f1c4490ec6550db9486e3478695243317b42f08552a3af14448eb5217869e1b9a8ecc34123b148460569210a42b07f41b5824ca423029400f520d84ca0a7a903c653240d482e26c843ea4131464858520786821c4427b86dca2db45b437351f58f2e1d928ecc4f723b1073e2cd81cea3cb18541b591dd80ca09328ecc7152355475e33686e6a38b08b42bb81b8a363119c2514451881e11428d7c065003d46ae2f890d2a33b17cc8cdc0b50465464e8798450a3170d6c3739165a15205aa8aec59d0789456e30486e8a27f03fc0aa5139818e1142892c6770dcd435e08d82aea1630d5484cc66f0dcd425e06d824ca12b16540e750938f9e1d6a848c59d23f9422e33386e6a10b15ec0da507b882e13a2835c47d209b011c40b502f808a06ca816c1110cce0b42814c5710369409e03583c6a03315a440e4fe187fe42627aec06321610336066902703d641aa7acc76d10393cfe032815c9e3f018c8d840cd819a40b479f902683df009c3b6860a819b07bc78f80cd210a014c80c9090819b03b406680e31eb1033684880cd0b3203b403391e503de3c7c013818f204e3d74826860b03ee1dc40ae9199057e01cc0288fe0a04f033407580eca04b15742d4501d8a3a1bd280ccf5d0a69405e03390b4a01b00a41cf40eb80ca03aa7dec041036d3e36022900c9d9715a422148158082) (ReplayFast.packedGroup 6 0x182c0398dff027e014c7238de71ee639aa0f7c42103be05340a4814f220607bc6b6855d004e16b43fe90fb033a09cc09f81411ad635a42edc047230507be0f7814f029a440c0a6814b027e176a0f7c1df0c1643ec59c415d8842077c003814d029e1a9c35786ad15b6440c7178d5f1b22397c70b81ef202a013c7678db305820572717c1df1b26386c0f79015009e3b442e58db49abf11ec7178d5f1ccd38be23d8637029e0534881857506160c6436b86650536357e0a6814b027e05046dd82c3025d2b6e26a84e31c8e39fc7418e2f1d0115962108007072a159435386af0d5a357c0ef8ada9abf13542718d431abe358c6b08e2f8ae618dc36b922f08fd2b6e80690d10ffa2b6c29d4d718b36167c7684adb8842001c2b2900d21a21ff48f086ad0d4e0e542d184d509c6161c23e928708fe35c456d8ed11daa396c31b86d7245d35c626e84e31d263a6474e86ed0c6e1fc256dc61f081a3b6c8118ada9a6f014c1df45658aca077c864900c96731ff42d64adb827e37ca2b2c55b1a5e350c0168adb03ae076c69d8b390f62159469b82231abd2ce68df8d610b0a47da56dcadb0b0216146b082c1237e07540f182371a76084c79e4adb805a156c88785aa900f17348af44219c4a05340a58421029a053c6ef880715b60e3400f4adb95b605340a484d509c6282c08748079bbe201c01c8adb827a370a403c8071bbd20262c286ad0b55201e09f8d3e8f77156c2ae8e2b009237da3b8c1ab04590e860eb81dd1c4a402c6fb41f3829a053c8e5419f8a8e17f2025c6231c85001e0f98007009638ac01e8d3f008e067a025c0071ae238ec0f9804b043237dc01d80451a7e067e0a08dc28097135427383950882001c6b88e3b084607cc185831d0466012c0228e25033e370c14888091671067e1ca88068097135427383950882001c6b88e3b084615840f9830b063a08cc0cf8d3f009638940a59229027e377a0cfcdf7029226dc01080391b8603fc0cf83a10ee1016e1e78809229e0e72003c1f306160c7411984e709aa001c6c48f65088239dc56d8d57007638bc02d807b1d1e3a9420f83d116b9016e00381f315b6355c02d807b2169016e00381f315b6355c01d8e0f1eca39dc6c4802100b61eec7ba8eb707ce3a927bac00703e62b6c6ab803b1c1e3d9473b8d8900b60084870405b863a0c4c0eb81db1d6e16540e883ff00b609323ddd0190ee21eec7ba50118b0600c256dc00703e63d9473b80211b124044707804515b540460ec90190ee246648088eb7239a3a3c02983d700e540460ec90190ee246641f79011202a36b42e58ec4a39b0764870d0190ee21eec8f58f759f963a927b2c03d008e355c56dc1411ba5001e0f98adb000d36f601e803908fd028604280a095b700f401c84d509c611fa003c007123b053c0a581b501d1227e1d58b5c901b0f841f98e869013052407f89b6900f135427184848b97053c0a581b5849603820d3c06f01d1001e0f9801106160c7411984e709ba135418c84e30fde001c0eb81a703b2077c40385cb1c263aec0da8e5a900f0c642718d6d1b0a35d40dac5710b2a46fc0da45cb89aa139c0f984dd09c61fbc18e800703ae069c0ec81df101211040108011061608cc2e5929709ba138c9488dff1c8e39ac7b991bf0c63129487045cb8b9639cc2b091cd08460f5c40687bb0739172e2c58387042e172c2ca891d1bf6391c2b88561239a108c2a98807113e18c4391491d8b2a0c64271900f237e24742b881b58aa606d431f491d89ba0ed427184ab1bfe377470d842309262daa404c0491239069e00381d7063a0c4c0d3824d09aa137427384e30fde07cc008830b04660c644048adb1a5e085c7b283951b7a076c6a98d430b2a15bc80791bf0aa634e46b0863f1eea352c2518d4f092611145ba4f6595b634bc18e81f30626069c126880900424a4c6a34adb863a0c4c0d38a5181ca0932404c0e51ab5001e18e81a7046e07cc1858233000e008452888091a5e00f401d8d791c5e35b42b08ada9013085c12b8781101243ec8e6819b1b7b36f4024803d1a7536f66a3803b1bfd294627384d51b1a356c10b803d08824a3c73d4007834e08dc0f98021000e38bc528856315b745043b7cf690edd001e18e8313034e09340f9830b0466139c0a684d5029e440c2208045029e053488182370042052c0038adb1b7a3d9410b82570f0220248e692a99b9604ec6f38e4722430afc8c84f659af20f5c7b24dbd829e053488180730e761cf4868878304ae085c6bc8561252e0e7256dcd8d1cf6085c2118adf03c6396a003c14f029a440c56d805100a6053c0a69103029636f4003812f22420afc725512180a2001c7b99120800f172c6b580071bcd44862e58d751c8e001e10b8423000d36f602880531d2637c47b98e5a95b7014c1e78f651b7a2b6c7494f65879e2b6c6be4dbd842e095c3c08809239a39ac56dc5a1224129467178d6d1c26095c3c08809239a37fc48ec0471b7a202e0a6814b0276176e6fd8ddd08430afc09741a7834e3d9421085db1a760c2c18e823303e629447178021101624740ea8adb03d637ea56dc0211a7624740fb8e0b057e37740288adb00e60fbc09d8dff1c67011c6de4adb8b06155c27384dd09aa138c39e91990f06200c95385a91b320f3c1f1912101a124762c085a10b2a380c70580530aae)) (q (ReplayFast.packedGroup 6 0x7cc6c08ea102ba0e3c7b3801f046e00ec04481db0fab1dbc0f7415d8fae07cc7508ea9000a1d147378d8108423a1c1ea860b02b907ce002831d0626202c01d81f30fa9202e21080050fae1f2427384d50e8a10ec003831d061608b4453880b0b42294603d90ee9017139c26a843b10162da4570891d083e35b40ed8d84923b39cc0ed8dfe9017202c48e841f00f62d741e883e71d15247673584451cf5229e0a6814f003e4a6c2a2854f0bfa228c31684570e2a22aa3e4c20b123a229c3e4491d80764a82453c7450796229c1f38d850426382a453c7450796053426e84e3029e229c3c2838f0b42007c01c891d042637ec8f6891fa37e12941e6491d9ada36146c68d6903b64042453c745079605340a783b5101e35b46c2880b03b6224457d889f80f6007a407c213083e382c70991e91ee51f5e002831d062607b42ca87d594a207423e4cd81042602221e5c3cb1af11e1627384dd09aa138c6be821301a11d160a6814f071a00f400f473f8df61b721e5c2131bfd06d601d801e82bb03946d440a18c3e3aca002c42102ba0f2c0da8005000e188c75940058faa203c050842102ba0f2c0da80070fae001439f841f1afa1f24405473f9cd6111430e8e7a800b02843ea880f0fae1154210815d079606d400384e7029a137426a84e3029e0e34881861d10161cfc0688e9303b2084c3a287810f0a1d0c87d9199033201cc002809f003e03fc0238dcc8e7f139c26e84d509c6053c0a58053088a111c7098daf03b2084c0708073046e1cfa405c80b1af9203e0a6814f1b66440c72147d78faa0f2c3eb8d7d07ba10840ae81b5101e162c48e8d8c901f455c0ec8d6d1aea3e3480792a48faf1f54050842102ba0f2c0da8007083e1f5c73583dd0c3a39ec7b681d91bfe391c7c6900f15b51f5e3ea842102ba0f2c0da8007063a0534185814f220608b40a7814d2206139c26e84d509c6203c0688213101a1f5a407c623029e053488183dd0fae084c70f47d7829e05341c68b5f0756007a3eac42102ba0f2c0da8d63000d0286003842102ba0f2c0da814d029e0284697889f1a76440c6a3861d1a960f44016814f0296356c222858b0c163dcc69987d70faa0384868880f046e3ce41ce489f8842028469783cb1a9605740da8007063a0c2c26e84e3031e084c116889f03ae350c80791bf1a7212ac6b084930c3a2dd42228d5a913f0284185831d031e08b4697842104260f2c6a5815d036a24746ad84451c2e2b82050c3cb101a02823a2c14f02964a9c12b91b51b490286210800702ba0f2c0da814d029e02846be80530e8a07646b691031c8635e430e891f101711146c6474580a605340a787451ada440c7218d7900e61cec39e90d10f420e747b985331b1a455c3e4c4470b96359a3a2c053000e009c039873d0f423dcc74c40a1884205741e581b5000e008c05081d91b221d14735861d1eda39ea3a2cecf01420c2c18e818f045a1d1444f929a8e8b0e340a6814f075e007a050cecf084205741e581b5000e139c18e814d0616137426a84e3029e028411680d10e8a075c717900f237e37742558e1b0926229c5b5880b003e38cc8a147459eda3b6a050c42102ba0f2c0da8ed509ce13540a7814d220610ec76780230796014c3a287c10f9243443a18741014201cc0eb8df1088a0e6c74ece7b01d6368a6f8c14f029a440c2028cc28e8b3b3c210815d079606d400381e70e8a3e34029814f029a440c807861d15b63fac2228df095b72b6c6e54df19be23a723a2c053029e053488180231c8e3d643eb8f650f6e1d140508da101d6396c7b9c44508bd3d960a7814d22060e6c7234f59a1a21d0c1ce80a10a6636841de80eb088a396a767c42102ba0f2c0da8ecf00a601446f4900f1c953b3e210821302ba0f2c0da8ecf1c063b56725900f1f1a37a409d8dcc9d9f3b5422f87d5228a0ef42c58ece9db718747094ed5888a3b3e210821302ba0f2c0da80070c3a050474ece131cb63e346ea41b589ce053426a814f029636146a98ea11d160f7474e81b50426382c881843b080e246c00f80451ba204ec72f8e52836b36146a98ea11d163a741ee84e7029a052426a814f036a382c881843b080e28245ae891b003e01140d58dd101fe30420dace9d00a60f74011814f029607647b680731d761cec3a180a1036a36aa74ec05307ba008c0a6814f0296107c73991031c16076410980731eb21cf4299878322ae111c8dd8daa879705741e58d531d3a053c0a6838f003e011c0a08dd09d3b10840ae83cb1d42354c6c2814f029a0e3c00f80211ce6364470580451ba23a0c0a7814d071e007c0108d851d4236447058f731ca53a0e09d8dec9b230fa47418d909ccf191431f43cb89ba138c87f8e6703d647b48df84a524c60f2a733c0070c46399a6b1c6231ac53a6630e8d8c9be304ec6f84e83a19e3f2a72fd1211bd9390e01180291af138be0ec8dfa9c2f07ac6a14de785ae0a7a6d9c027004635b26c8c1d9203135ae022924c9abf357c1f783f51cdd357e6a783e71a8d05760ae83f707e2353a59cce6b0a6a37fa56dc13b1bcd15362a685fc890f00a4243453580a614d2305c08508963e822b2c05723b507be0ed860a82bb1084003814d029e15940ae8d2f1a8e440c69d81db202a356c30f8d6282bb10840ef815d03de35e42d6802303be1ff440190fb2332) (q (ReplayFast.packedGroup 6 0x43ec8a2914122461f942b38ebb1d8235c4067425b8f66069c0f988a714a2002c021803f00821eec1cf85cb0e82156c88791e10a7616b47098dd50b0a1a9c7688e5b058245cc11b87b10f6e1ef43c1872b04b606741b790f88e83052c954439f8086010401f838f03e6001c1cf8dff1b96368c2ae804f00e61cec8cc90fb100606742d482790b0a160c73f8e8115b639ea1cfc1f3073e052c3de90d10e821ff4039853b009e01442c28d971b6a2ce6167919095b7173431b857322bd1eee0d388a714a2010c0f98e2b0f76038c6ce804f1f8529463d9891f871e1e82453c7b3071e00843d047b3834e01bc0f980070f6600840148027004a229c21b8b391b9615dc11581bb051e391a453c149029e02f41158adb1bfd1ece52887b303e6001c743805300e61cec8688d3b0832229c48f4d3b83e6014c039873b21f6001c0a4814f017a082c11587e1011129463d981f314a21cec03980531a5f013c0718da494a34344697839f14a134be037800715b7102c80f4a5183e6001c59c8e6b031e161c8ab80e3088e24723d9c041008607cc0a587b30e7601cc02980511bd2448472547b383e61ecc59c4923841602f248fc4371cdd24760a4814f1b46366421b822b0179069e0028065034d229e2ad839c819f033c75f489f9b32448c70943a18896455a0f9c00703ae07cc44f88a70aee203c002800b112206e414780690742077c7418dd0874307cc44f81d7114e203c00280690741229e4538e3703ba37da453c1df03b2382a44fc1f30eda075c0508d3f1aa6203c0ed8d3a874307cc0eb8ddf1c6e07746fb8577101e001400583a10276370a448ce5303be38920f9c1d7112207cc407c041101d22463b68d631122188c70f489183b2012a410c31d062638248ee91be901f15dc11581b68f7f05340a7929e8edb017c0738004800f001c75240ed879e1efa003c0ed000e039c6c440ed9aae0fcc72b80071b121db4021838d01da3a3c3d0c14d029e01b400f40ed81da383c0138e3b03b21e846d6804f00e61ce48a2844722ae448c1dd858d1d8a12247648ecd058220823b6c7a11b5a03b470780071b12139c18e830b029213540a78e77087200cc3b68e8f088e0f441178e3b017a203c0058d5703b2395c8ab85870b1a3adc76481eb237d1db60768e0f1cee15a401984d509ce10e43d08dad000e36244078d5707d2013c3b68fc2901f0c741858149029e00dc11780bc8edb075c0768e0f03ba3adc4078e56892715a401981b58eda4502076c14d029e03b42498d5700be06d4881838f1cee0f44747449381da05340a783dd07d23a3c73b806d220503b6076806500be01b40348dad1bde4a6471d84931aae395c7c6813b1ba5124e6ab8eb703be3a3c223840b15f503b60038d89008205340a79103003e0e3c74787a11b5a111c49080ed03ca079c20340ed829e05340038d890082007c1c78e8f1b5a111c88180e71cae46fc0768493201e101a249c38f1d1e137427184ab1bde124c4a847a1800e038c6c44007812a001c3d08dac836b05340a781b4800f22446ab809500be001a448c0bf105702540d3480fa01e165426e84e300da247a405c51902d51f5e02292a08f57019407041f383e61e8603280048f0b43b4392d0ad06e9117e12c8449088e3a4a210c06d1ecd0f2e3bc87aa84b3139c26e84d509c636a46d784451b4907ce002805f01d105761ed892281a3146490490a92265032e1ee8f6c8143001403e80651a6501f605f80e880b700cc2b480d120310016002815d0142001a002c0050e8a10840a6814f03e6016c0eb81ed03ca01f40658e731c163a2c20f802d042615a48a083d101a3433c1ce40cb89ce137426a84e30796096441380cb0f7a161c39581ef01a109667358dff0b0e07bc2ae872480b700143a2805b0f0a09641e5c3db07ce39aa12cc78500b605742cd81d1046e07cc2ff80050e8a09647358e9d0b0e015c042844723b509660a7814d0796007c2a287850842016c0ae859b03a208dc0e980eb03e6139c26a80050e8a10ec003830b0292137418984e30296107c413888f0f6e187c0ed87830f42118c294818706de0e0c12c91bf044e0b4c10584ab037600221e5c7850842016c00380050e8a057430e80eb03e60c74185803b045a0f2c20f88270f6e1ef43d0872b08be07bc6cc84471c051e16002815d0b3605340a7838f14a2007a1e5c03b0796247403d8adc80b7001c27384d5000a1d1421d815d0c3a03ac21081f3063a0534185814f1ce6107c0168785071e007c01d8039045a382c6e882130ad2016c3e4c3e516b91e166d587451ce605340a78e8b07a2111c49c889f198507ce0ae800703e618746c241f3884205740f980eb1ace166c0e980050e8a35e4003814d0292053c0a583e70f0a15dc01d81b9003e0e3c6be844700ae20ac294818705a635d23c2c7451af20f9c6b3814d029e35b40ed8785003e0e3c6be844711211e166b681db0e8a35e401c8d691aea46fc6c98585006107ce00281e91ae90576002815d03d235d421080050e8a1f5c0ae81e903ca393c185831d045a139c26a843b03e61f2440583cb0f0a0f9c407480b89ce001426a874508761f5c0ae830b063a079411681e91c9e001c03c88a68f933a2c7058ebb1ce61114109841f16d107ce0a6814f00fb0e3c2d0801f00fa43ba0aec7d7000a10840a6814f0f92) (ReplayFast.packedGroup 6 0x3b06195832913793afe2f8870f09213aee04a81529d6f20140a94ea98bbe3f22752c5970d493a7633385ff0dd53a660d082308c3318648894e938be608c2216cff90c1a10b2715d0bb223d38967158e251b413a3e2f790fc9d1714548ad4e879b2220d2741d0a902d13a063fc902d02d139fe2e186269cf707f41b58615086e167c6f34e778c2a3fe2739d23521ea202a737c4cd2415397e36a8201064537fe3bd823c817702ec6ff4e5b8e06461a72bc3e320b9394e17f82ac81bf053413387f481bb037c06e421f843e393e3bc875a9c970e8c9364e4780d20742080c101020e007a6d2c4fb1b49390e1a687250b9538ee1d1843c9c6f0cec8ba4e33a15a05aa717c339062e0a141164e2b8e8e43c4032839c9c4b3cfc878806902e9387e18b8309063a37ba70dc31706120a7206ec0dd003d385e63c81191515384e134863e9c1f0a7414f8045036d382e45585529c131a0c8d64e0384ce007a6bcc4fb074635e423e477fa1da0d5c3bf4dff8a06058a6fdc80f0545365e34a8d969bcf379c1264df78822104c1044df1808610326f7d20f064537a61a683491515207e020881e9ba70d2c6e94de780ca074a6eed0c106f137568fa82589ba70d245d64dd184d20c8a6e6c38d071e100a6e5c3a90cc615fa6e3c3230402154a6d1c3391b45370e03490f09b6b06b41184db38e4a44ca6d7d0ad06e136b600c81349b57103420180610799073602f81cc9b5304441574da5874610e2046c08d0411368e117828106453686292836d0df1367608581629b3318642a94d978d1e154a6c9c2011f91364639a83749b1b0d340b54d89867e02ec1194d858c2a189a6c0c365064535f608e851302d135e626f84389aeb07f48534d718746120a6b6c1c90aa51a2633f86890aa535a619c81ad1acf07f41174d638c1e184c2a94d618a06497a6afc3d11fd5356e3669116904713fc41140a183ca0282214c331085120061ed88009aaf161c7a0480d8cb62032025c5670095352e0138d909a8f14648c54d3f865e44fa408c059102114d60ee853488cb0e2c2324263831a098a48ec33112391fe628c87f88fcb0d543f24491867a124269dc0331fe934e628292208e9701243a54d338a0a4942697c40123512b6e03683c694a301248bf492386b642ac41485190ff205a43338111094924762789288914f13c44029288913f13c41ba90c12511208e4078577037220860848162901b09940858de68ff30d6c37347e58a2244923ddc511069e19b491f83788f6f14741b386f48f6713d429847b18cb612023d0c70b21bd1db619c814901621f1c26981628743170c1d04741822e427a39ec6150e063fe239cc311060a08ba2e5c513023205a22c4d1150dcd14ce292836d0de9124e894852a8923195436d4087849a021c8d7445f8bf643f221bc36b0c2a1bca219c4910f0d0b2e34082ca885b0db42928ff90dea184416543a181620cfc0d082e3217e07dc18b807500f20a6c0809162873b0db441142b3885a10cc27442b18ae6201a12dc029221d096615982f70561059e28b844f02cd07ce8688eca834f10042c440cf80ba4412050c05f0b3e14e2028c4bd097612d466a404d829a053c067404b84f20672012c3a30819008e32986dc800f018c070400380061db401280071a960e3c3d0825b1a85001e012876d0006353c0118d33014207cc003814d09ba138c0a783b5088e012c6a3838d0086407c00f80691a72128c24685c51619012e6a783d9076a0e542028e1715f500963b680031a9e008c69980a103e6001c6a983f1004a352c205844700ae161c80f83bd0ff2351a012c0030eda0e3c3d080a10016010c20690e68047000c3b680e30141008601985692281000e00180231019000e001804b004201440f98007034e008c1d08e03004e172c749804d004a39aa026c1f3000e05340a4814f071a10dc00f80bd009a019410580731b4a1cf411c8f68804b34bc01380730e7643440a4814f09260e747fa4023871e00843d0400380a209640118025000636cc6b48f8d1ae9000e00380510042096401380290006012c22f808901c624742238fa11db5117e00383a100a109662e581a700a60ed4010805103e6001c1d080e300e61ce48a2889f0a66096422f91231d5114ce02981f300e61cec86880070292053c8ab85330b16082c05e8419086e3fd473d43a183ce203a1cfc0170aa50e7620c89228097001c02580508043002c010805103e60c74189839d0b2a172c1cf8741049a07440f58e4b1cb636842c583a08a671cec39c90fb228a0ef4299858b2282384a3a0c00b0c63038c00245cb80a21874003439f80160014021839f07ae0fa4743439f9cd60f74737439d82820e7212dc4e30016001c26e825a873b01440058005000e00fc26e84e31b8e096e0f5900f0c3a2084318405180de001c0d38051079e407c6af8051034e001c1e7901f1ce60fa475040cf8082007a028c25b034e052c1ce838f0f42033c72980511cbd033e12d81a7019e39cc1ce838f0f4201047058569073d0e760678e73005207cc0038149029e3a2c02985cb1c1608ac02080bd083201cc750873b21a20e7407185331b56111c8ab45cb819e39cc2b48053073f00a40f98fc2819f07cc003814d0292053c1c68043086e02f4105822b1c16009c3d0801f1d160134032806900e636ac6f6873b0e72))))) (q (q (q (ReplayFast.packedGroup 6 0x7f41b18d7ca6870d5c9a152cb8c8e4b2a9a8c91d21820dda8a7c4fd229d4d3e1a7834d15a54d363e18c32a67f052c99f8174a69701a4251534989fa44b436e534584be0d6c08b9344a68f1d543c4832f01fe34fc13e84eb0c821b729a2d2890ce94d0e3c982aaa683119c491529b82924d0270bd29b1c2d4d062828e2aa6570d4c995533f85920c8a99cc4ff08fd0b2616493389ce70d24739533d837200542a18270a677148437b46518bee194436d533981ea18f413851f586a647d2410c4fd21a50c0e27e847c823b047418140bb867e02ea05bc4ff067e02dc410525186aa494299bc523233d4cd61b192d8a6674214913918514a240bc22047538ea605a2984c35d26114c2e19b835d26154c1619b8022a1630c9c13e4ecb8c824cc2729c8290d9a3b2c72944c990524c1426490b0a663199c361532f8cfa1a1c90c51538b3a454a996c6750cde4cae3b287971b394ca61a9835b19054c9e0fd832d0e4136262f98d889b3b097c6ce53258a7e15dc8d6518b86b6462c8eb5323987e30ec0688bfc84ef1ddc39082770439117e1a0845e9bbb377469f527f9e8249fc12c532186820c8a98fc683233d4c7627d84e9085e121298dc4c51a7d4c6607f832f028a4b5413d84c504e94c5e8658d3e8ebb097c3ae52d5865e03fc96a8d3ea5ef0d8438392f6a62b0d3c98653138cde45fa955c35b25554a461a7929088e311c431f516f86aa494433b811b22dd4a0612f9280a6231b4c13783228b8f42ac4148d7c804b171c012530f864e4c02928c51124a14c1612f9304a61b43f469f530b8e264c2616d8382804713f401141a3834602e4118530782360c0a982c6cd0cde394a981d2db0f494c061a78374a5ff1e9441491d6a5fb0d241a78c82a5e7140497952fb8c6e1a7297cc35f25ef0b941c152f5866e1b72979c5f525e3194436c4edb86ce3b6a977c35d05b20e0a976c5930aa54bae18382d0a29f194c36c4f658df63d92396c365229d09d63c6872c843709d410d52e9a1da2dda973c7031ec90c0e1aa867722de1f92106c20d06054b961a68370a5c709ac19152e1808215c40dc52df84da4b76323911aa5b742ac40552d9a15620a474083171af939ce73990c2a5af195c3238d989ce749fc1b84d7d86b639ca3e1c3531af9012602487c2a5ab1d643c6827aa5a7046c5f151f5823a144c15791f502d14b460c89002a59f15b433241f983f21e6a966c35f07054b2e32b8552a59308cc11792c780821d3a962c1db03b23c12961c393071a11f2960c041007e0a6a95fc6fd1ced350e95f8d4319054afe95f8d290ce2347a95fc66f0cee346a95ec675237224728bfd17f0f494aee194821c9b33185c6cc52b99052485a887c7551052443c37352b7853e011414e52b58d3e41b2154c2a90ea94ace28c835b02d14ac619e866109fa1b82405c35b10154abe1d7810d0fa1110627d844109be1212956c03d08794aae1ba90ad0ce94aa626b8174a54b0f0420540a9840602a407e52a1888e411294fc34f0a2a0dd485190b0a537046c08b8ac6a533119c94bc3a30fa1041e08381b183620a82949c59f0d414a4674386e8a51f148437c4f43a06e3f9410c8f42a39b0cec391810b23994a268fa82aaa2cb48d41ad851922c93be60ee8ef8a4bf2d345c580d1170d3d9e7b38674a4a319dc375524d8cb219246b651b78daa46da91fc46721c313ec1d1847c855320a487086cd06a6051c855882910160aa405f879b03f20932917c1270242007a914c0692411489627d90ae85530d5428c87f9055205a2910d141246937463698dd0a41f00fc02082a0a41309348fbc59b03a51cfe19e86550e7d440627d9100a3d7195437d8d32a1af19c486b51e988de13a28eed0a306ef0ca41bb4e378cc238da7acc3651eb1476e4a0801ea36b196c27f91b4a39b46ec7de829a9d0314641ad90ab10523a028e5c367244946ee14d857b053d36061328d80a36b042c85745a78ffa169a3a9c7650ea6050a8d7c8330dd53a7674e86c4a35b07dc02f81d4a35314042f786e0a31720cc3b485caa2ff20a43fc514386b2450a729c3510f26394c3cd51758a4605d28b9c68505a1456e2e086caa2af13ec21c514f8a4604ac0ba51439d162dda8a0c37b106544fe1b0870b070544ee2e1862e9c9f393c10d5019a0320b42892c5730ada1892890c6110de53aa63068ea8a22f133423f511589c2134c23f510f8a2a329a87fc525217543f68608374a1f30ce4118829902c543d636785331ff214942cb8e2aa1cf1b3c19c8da3045e135414886e0a1c317fc91a50cf88da19f43248e129d070d6c28c8e8324693c7678e81db1ded350e63f866d18f122464488d42a1930f547884ee7827a3b9a816c05d025d408e18b822ca033167c03281d0a02b1da441987f8a023144c1ad87e5023a3a0a806c28506453fd63c987549fd7017409a4fcb8f2e09627e1c6670dd53e860e78e070de5190e02f86429eeb09342cd8f7380be074a7b6c1f700be45ca7b4c05f023d3d9e85492349ecb1a142994d698bda35a27acc68b02560b426cec117055d1c8e27f8d9c8ceb146489946738ce619d4391913a9e830d241ba4f39823619dc12c4ebb81f63aea712c52506da389276dc6970df13b5632a8ed18e1e34ca767c6e71d9b145455f4ecb89921b9a764c1fd067a17c43708291045d3b16373851516ed) (ReplayFast.packedGroup 6 0x207626f91568f0700dc6f8476f8b0a0fac2ad86ad24010af615e91fa8ba317342e8824c80e7017c8d9404f809e0fd403941b580a6009c0da460b88ce445c8d8405b883e016a2b3c56704261dbc40e45af8b5e11fa2acc1db2065121e2ae81db1aad0c86869924f09ee061a0f3c1e7090e394218ac6870941079e89e855f0b3e0c540f3913d009215642d1848722120c842af860b09b613849fe85a1094234240728db11c99182e89e859b0abd0c5689e855f0b360c5489e857d1cba373a243c321227a15f40f384d309c21e0a18ac489062a0c8489e83fd22690c562ac85a30642502489e81e70092121c74b8f3b101e1ffc3058e9b0d5a123c6f580e50bfe0c7c18a824d1b4e073411c82bf22122f72305c48b1b2a182c6db4f3b9d22122c0664ed385ae442274bc321088a11249fc4dcf9d2a122c76947ff9c62122c7204559864244f40f3857d09a613842ac8783a23a3e7a2acc321227a15642008e548ab33cec89e4321a27a502c1909153227a157c2ca8e8c864350440f3913d0afa503c80580490522502c2af85810e96082c1c686d50da6504c74b8dcf0ab238c40ef83210ffe457c3c18e9504ae4a9c09d82371b4e37ac15f9236a827454c89e5411a27a502c2be8e5d1a99503ea05913d0abe1684726540d82a2061aa05c3b5227a157c2be838d0daa1b4c2ca915f0816079c89e874b0a6e3daaa04d409227a17642be838d0daa1b4c8af8628a80f501c3a55409a27a16542af4db1888e11146d85407816a3daa8a0d14110193e7e805848087330e6435790d10ffa3e7a8e9d1d30ff9357e02b84471abd500e02b84471ee14ea62e08dcca5db1b4c368859f05821a72805c045201544f689e915589c2134c23e513d83ce088c88a4571a2aa35441f18e88890f121c2b883cf1e77079c3a58f6b063e0c348ce45718ae20f941e98e888ae339b41ec8e70890f0f3c243913d03ce15c2243cf3b090e0fdc73a91538afa397289ec48722a6355279dc3eb03ce121ca018d55079e15c60308f3a890f15c497641e783ce079424385a10abe1684036913c890f121c0f18e4c9cbb1b54369838f2751121e0f181e5090e351269ac59b0daa1b44223861b049634d2243c1e7090e078c72a4487890e157c2cf86d50da615f41c6915f07c6161c02981e303ae397473286ad0b5a1fec8a283bd088a3942243c3e30b0e014c0f181d7090e39228dec6d30da2167c34d46a98ffa4344354515387e23542354c55b23790c8619083f50b510c8636a84e50642136c2698e891d5a454c3548eaea37b0fbc8de54058b323a32a01c3e91d4535ae6b586c6925f19b476e48e3925e19bc47152ed8daa1b4c1c792eca8030fac1f88e70a7ff0fc472853fd8d5a39929fdd3fb07b60f9c73653fb9d120f5473853f981ca369a6dbc0e51b6d4fde2cb861a8abf1b54369838d0afa154a1ccc55f083a0e629fac57927a54fce38d82e1259946be28c835921da18243b491aea7e344a47a053ef8be618aa9f6c34d0a1e44aa90fc33d09ee487a963c2ef05a1457614892c6893312648ae53eba7d60f841f99080a7d73c6c1ec8f14a7cb4f9484083e520e54f961da83d927c94fa682a83d320a14f9e1f283d920e54f9683c83d321014f8e40290a09d0f3a1c90b535f8a1a4d7c90b53e183223f929efc4df09a211f29eec51b23614f6e279847d27b3135c29845898a1a16229ebc4fb08f94e6e199939b0705469e27a91a70a614f5619b86daa7a713cc85753d19a7e46e42e55303a6060de29e7c34f279b14ac6c8cd910fe54f2e2f793c2a7930cdc38b8e8ea60b1c4c98253c786d61bca9e2c59307894f0e387914e8b6f16dc2014fc98bc63f229e0c32706e945ae032928c82bb015c0ae465186821942745c6b122d520361ac8e8a80970cec406402f805e012a93cc32f24f111c61378470a77f0c7400185d9061608ca9dec33b0202380c15153bb86aa2e929d9c32b27654c460a6931095e32bc42568af297670d3c1a5834917654ee625d84b117014ede25d8a58a76b0cc40ab53b3a1fa055a9d8c50d0a1e142456653af869a172a9d6c34d22914eae3f6852a8ec31d8429553a98b42154a9d3c48108fe198c02183b2a74b0d6c6ad53a3897612e467253a1a18a1282103c2070bad4e7e26f84d109014d7e9af88328b131624295539d8a1a485a9cdc30f060a0a729ccc50d069e44aa9cbc5050dc14e561a78d5aa72713b45855391862e09946f3472386761c8a9c7c46b04cd04e62358138a6f309a49bc4d818296360244fc331113d4e362f892b0a7170cac0ab5389938e12dc4e84f55842a084c7aa4cc78976331a9c3c56d0ae20a728b6c32914b50ad68b682b4a70b42b41bb538386ba0d7c7e353818cde27ba453c33104aa229a9bfc33d24ce1b822a6c5430a994726057801e84cf099c8e4419f8a7e067a9bec66305394dee27784ed143d4de6327911aa6ef12ec25884b919ad4dd633182a2a6e71d2c23f829908f9371e19c8dc6a6e30c1437c4b59993e2d6448e8a02a6df1d5c48e536d86560ca44e047618ec205a2719c34d1c654dae18b830905454da62768ab8a6cf13b46505365a15644ca9b1c33b02924d867018322a6bf1e8c295535d89722f229adc50f069a4d66295876102d50ab61a482aca6af1c940b55355896212ec6584dad802636b29a9c5510a961a826bec8292156)) (q (ReplayFast.packedGroup 6 0x228e43c850f1096228c48e8755215644cc4739007125712c44a8483f907e23fa485c4ef09da211a476c1e70fb1234e05890c6917f1b4487f48ab8be234e2449c7db021e121243fc3410be21b6a429c3412355074643f885328160744485832b0022007400d801712f636fc8ed84f102aa1d5c3d3837512f60d2c1a7834d117e37144bf487f91da234c0bf890b12f621fc92785f1002215140dd88ab0686008c6ca892b1b9e224c1778955832209547f248ed92f61f6c43fc97b27d2141c282838f0e2e1c3c37e890b12ee25fc1a78f271c161e9485588291f221ba490b91d70cde25a4476852305aa255443f88931d2e05ac45f844b08923b2445582552081382e4bd93e91e4e1c5c48586fd12fe0d3c1a185050a9e152c2a2855106ea0ca470580b10be243e43704f91869e141c414921723ae19bc4b488ed0a4609944aa887f1d023a5c1b188be9e4f25ec38b890b0dfa25fc1a7870f12ee141c469832725fe4c044b489550f4a148c74b90ab10fe22fc0b4811711da375e0de836305de4b626e2d2bf10fd36fe28092488eff492c1b6838f003a005c1c98703200e1484341812f0955182e0fd80c70efd09d61c8838d09fe02cc21d427181661c8a0e8d41f02a20074008810f0c1609c4a0f88d303a223b412f827483a3152c00b82d903a1250638b85f1247509d6a0f88d3065e502c13a8dbf04f909d63c8837b283e234c13a941d1a7e25ec275923a84eb09d42f8897a84eb182c13888bf283e234c1978151028a502c2a2801d002222ac0dd81fb12820b6408788ed04be0d4413a8dbf04fa1e243c8879b06f613146e2821302b136fe1c683930c8250244bd42759b7e09d413d49418a8a00440dd88ab117e234ca05801d11260644127810f1f35182e4bd860b0ebb1c5c2f884fd2475182e4558271117e07ec4bd8337283e234c19781450e2e4f2489f8383128225fc1a3835d123a1b343ae88ec84e309c44bf941b06be182c6eb4dbb8c2a0932305c151283e50841be827112fe05ec43f86d111a6502c2a2801d002e004430582d9200e224c0dc8969026204646dd8f91032222ac0fe82bc8c173c9c4bb8151283e5084469817b11da007400b887f025e4fe43054f2782a2507ca10827112fe0d7c469940b071e007400b924b05b625a409a817b11da046c43f825f1f2a122c8fa427186be507c469941d04e205ec43f8dd705b64d144764dd787060cdc4bd427192f625dca0e86e30d9a0d7ca0f88d3065e05440a2940b0a9600742a886cf066e3c9c44992ef11da09c434e942104be0d543378dd7064607e49a34f27866e507c46981512816151400e80110036075c0dc93c91282508c45580bd032202740878f26a84717c46b35421803a0044087541fa83a1f6c4bd541d8e2e25eaa0dc70112f5505e38b87daa81703eca0b940aa833140c0598162a82f03ec99c5415864e390a97fc34f25fd4ce61c683932671502e42980ff2816234aa09c34302c53ffe1698ffea82302c4391540ba81625ea88bc333222d503e19e829ea2e709941b39172a8170e341c98661281313f424252ff864e4bfc98053f984be19c48fa53e98d9e052428290baa18343040aa5237a0f2108c7ab511784ca0b4c14f489d8656452a421c8431236027444e4db183d2074a493c1110cce129a438c0e7080920fe22b8902907313cc0c08839030a0e441c68871071e101407390dd11fe20fc49387630eae247444d91d91225249e0c08839030a05f4436801710e20e3c1c6840501ce00146d8891706b6240c28a81690b96044488b8906907320e442bc709109f14748f9483990e2249c2e29237069e4fa44258515109e20d439a83750652216c8ec8838909f249c43885c110ae0d3c1c78393242e475c33393f3109d4fa6438834f124e17041c7839306564fa44b089830a2a0dd43d28829242e475c33393f312e14fa638a801d00224fa2924c391071a492291bc391071a217c44b898b09ee476491b88b3111609541a693512492253298ac32f262948de27b86cf07220e4c91b53e9a7f21f6c08752f789ee147437f8530a23b052427c8db0924f0e3c1c6840310e336541c7801d002e4fa497b89330e2a14c428d851f124e21c409881191fb644747ee53f38a3612829f4cd950e12147429892f789ee24ca91bc14b246d445e1c783932087146c2514f45a0863fa410c8f449b2b36541e7838f071a4fcc88b940b07b24bdca0493e8a817445c9f98d95079e0e3c1c692f7209e50262a585452811445e6ca83cf002e00441e983e5222e0202a04c1f50d8217229fcc38d07262232305c38f071a182c4b453f3871e0e349f252f7871e0e3497b907107e241ba97bc3df07b241d2953c4f72547146c29852378a3e13a2900c3e107ee0fb483851fb87a60f7c78743038ca60c0a8a9c333227d3e7e2a280111f3e4bdc19981ba86070e341c98302a27b0fac78947618a1e0d4c3b0511d8a3e24dc4908871088e11148b251179b2a0e3c1c6906f07d641f40fa90549b2b36541c7838d222d43261f790c8a22f445c78583d91e19445e1f283d31e2136561f68d949f3f0cd497b4f3b86664fca74bd0ab105243b4406887f0a4a25fa728c391071a37c627d843a9bd717042014dcf871e0e34951496d897612c44b64db78976251422b895a9b631b4428e90ba9b4f12c44934d95871e0e341f983e120dd) (q (ReplayFast.packedGroup 6 0x4bc253852687af0e0481a43918e361704364401b86c21bca008c01b00220e4489b801b071e0e3443843478b8218b200dc01107220e348ab801b030a074400893c912b6006c1a380e71ca200421a3c38f071a0f8c31188e0803700449e48932802306140e8834711660d1c0ab854b0a8a10cc008801b0b921c6c315401b871a1b940089077071e41fc219834702ae152c2a8801b03ea0b9416c8f19111e1a741eb893711c6033200dc6e520be00462198623068e05fc6ca8011003602f44218f568dcb0d1c2ec81570c561c5c6ca89328a9f08641099046868f06140e884330b820d1c38b88ae868f10cc2e08347002215146e781b7011206140e881570a9e18ac2fe84bb282e2252219c1570a9e151431686290e2e17f21a3c18510be0742181c1e70112085471a41f1863e07c20dcc34f2765055e0ab883903a1055e44b81b902ae17fc18188a3068e10cc0bb88f0886705fc1a3c5ff0372225c0ab830311464e542198d5b06b62282181c8970372055c2ff830312160d1c9ca8432868f0c0c38b833702ae242c44b81b90bfe356c1a3835b06aa05ec1c1886905b6220a219c1571216225c0dc850d0bfe356c295835b06b21b94219886d116e241e06d872c860705fc44b8157026217fc25d8303121d23c69ca93a510d9225e0ab8897116722cc49c845b124122ce22b84591235225e0ab885e90f321e422b887490bf4ea46db47d99b5e4eba0dcc1b90262217c4838916837304c40ab894d116623c40988157129a152c2a2801700220e3475a8eb32092373c44b81b9246e423430e87d9211106e67598eb511e204c442f891702ae153c2a5838f00220e3400d817f017a262c07385f1080e06e430d48f1826224dc0ab894d08b6217c48b88f1120f1c5c4c548f1920e0e3449e80e70c3a23c2483c38f071a0f8c31088e1a0f242041eb8f1a90bf04c442f8d95126d217e42f86211b99217e0988157129a217c459c45712c9217e098854b0a8a005c0088eb31d6a412442f9089127a24dc6e788970fb31f644b0485f8262055c4a688e109da14ac3f68757071a41e430e908d116648dc21180b12716217a470c1310a162592459c94d1166262c48e924f10bd1b961a7835511c110ce36685ff0fd61fb441490d50dd21b9417d834f11fe241c481840f086611324a2c3331ffd243e4a2890f130e13b49ca485b86aa356a0abc2751b7e254409885ff07220e344c5850d10b613bc6ad852b05e2055c3f6496183b602224a8c391071a25448ab495b88b225824a8c61d0c3e36fc1c7838d27ce373449949498162058a0f8c1e7045d06e60fe854500220d7c19a8383045e368c0f881b8927b0e3c1c6907921020f54844492b867a4872489d261123923d619b8701070523c691b908c91cf0074008838d072647c408748e589fe4b0a46bc3271e81234e856929c915b498469f489b8666226a3bfc707261112be19f88d287c70e3c1c684af24ae0f541f18f0c895f0e3c1c6906f219241f2098c4af02621c0c3bf8893871e0e346ca8deb12651dfe00e8011071a0e4c27e8653112504c6257877f02620d0c456477f8e061dfa098c1490da204c427f90ba826304c4495488781ca064400441318a4a12bc3818887026122b62588970910f09d444388ad00462522456c50709da115c29587eb2156008c9d78970910f008c44344af915a12bc9f4852112d912be45684ff095e260a466c36b1b7512be3688149217614842578970918309541bb4821868217c441048bf88ae14aa456c8ad115f12ec4c148ad82620dbc2948187029613f445f488382f612ec44142bb86da492a098c8cd0576152c00b870b02f600741b0924b026222bc45681d28ab3156482e48ad8e16152c2e18f9f05ca18b430a91ac857723340bf801d00220e341c988e50576043c23f4895912a235c0c888ac85772334385817b0576007400b801b11721f6c447812f0c2a038444384bb12b623c446080c7022e3d7a472c8cd06c21c2c0bf817b071e007400b84cd09fa1bd447288b9025e46c49a948e58a8a00740088551071a043c332848291b71bf43ed48cd919a12ec48748cd871e0e346ca8deb11f5228e2768948911f1c2c1b087a10de614849a9484b8a16143c43c48478fa649e215dc84b04e60aec2a2801d002e00442a882751b7e211c447870b200e043c0bd8131114622be1b382db0d0a4bac98448a38cca0e341c984fb0909223e44782ba908f0aec6df884b122636fc13a885b065e36fc42388f4914305ec443484b8576212c6df88f5057636fc48988b911b5212e451884b1141228e15d838d0be63cb2450c2bb04ea36fc42d489b85c20e0a425c84b0576226c9e488ae90970aec425888f9b7e244a425c3312792211e0bd888709de0e441c6850f22661d8c0abc75702ae02546f842bb907e0d84385884b1272116448d8dcf02fe223c48588470576228446688e511ce232c19988a291cf064412f92d4919b1c2c0bf88471216401c49e88b9119649e40c8875525aa42ac17b817b0b9621d245cc2d322a50aee1b0870b127205fc423850b0da20cd40bd838310ea233446592790eaa42ac89990ed11ca22e492281fd086e137415d48cd8e160d8419a88a392a20e0a425c83f0e160d8422b817f109605ec43c88a3066a0e0c4739279119a25461708db691cf143c3aa90ab2266239c803930912d9) (ReplayFast.packedGroup 6 0x1ff430490fb03de363a0c4c1e7033903360f380cd203e187c0c4819d8112383469e8e051ade38540ef80ca8313084c6c38d310a6a35fa066c1e7019a06740c48e111d7214d47484189833a01cc02181e7042a383470281df0aae014c40084790312111c149cd9b04b71b54368859b0496186a0cec1e71a7a08546ac40cd86063a9a039c1e700e61ffc7084073842a084c6c5405b83ce0c7c186822d203e07c2018c7e903ce00c47068ea31cea15a402d820b00e635541f481d9036a46847464073863e0c340f380e70459016e3f480311cea3a8c1f287e90062016c0f38e0d03b235540eb80732229016e3f480311cea079c70685690066033401786d50da6134c36784e100b617f420c8d3b0f7a1cac0ce827308fa1af4332405b89a613849434031819a00bc0f38031011239c42b481db0c3e3aaca00841c80630334017839904b6187c1f381e7006238540ed80e700b500c60f383ef0062075c03992031b821dbc70e40318b060f9c26984e108fa079c36986cf0d7a15cc3328293006237021f7c58307ce076c425405b83ce385402d8d8e84b700bc066839907ce096c1f7861f1ab90fbe0f38d3d03b6156c20e425b805e03341cc83e70ab6079c0ef83ef0c3e385412d91e087df00bc29a81df07ce156c30f83ef083b110c8f043efa3423a521ccc1e71c020e641098d7b07de039c6a443ef83ce0fbc700439983ce38041cc8d4907df14d441f4399863e0c340f38399045a004401b831b09c207a4039805f232e03e4908439983ce38040ed83991a9250040f48adc8733079c70083f5004e1f8430f90fb1cfa1ff42c19024819b1fa40f3831f061a1b3c11780cd1c0239e410a8b65280239d2066c4d309ca10e43f4802f03ce03342b083ef0afe161420e839901123ab4181803303b61f8487d86af0b4d0e6620e81e707ce14ec1cc8e18883b00440f3831f061a08bc36a86d31c1a3a8c10a841d16ba0f4431494050aa5161600886d50da621b21f7c02f0fd2033426984e50872079c18f830d045e1af42d483ef0b0a50043e4841d16ba08549768e1c8f934bb475745a983ce0c7c186822f0fd238347518215083a1f221f7c4d309ca10e40f3831f061a08bc2d483e727f60fbc0448d5103b6018443384231b0600dc5714867860607a456f45a98ac2079c29d8089083a2d7410b8d6f0b52077c0738d3c8b53474c2d4453b8ac200cc10a9294819b079c7538e111d7215a40ed83e710ce1af429d858525da0332433c0111d72079c36a86d30afe219c436c5810aa5219e0f38e11109715a429dc53b0887110c3fe483fa34239b23ffc2171add1fa6008859503d61b4c36a85530ade46548aa46b389c2136c25087ff1c6a38fc1ec8445199906260f38e15042a3b1a017c02f1d8639a43598189107e075c26984e10b2a465424246b3802200bc761856f0ce71b5436983b98b2a154a0c4c1892342212c74f4189805e3b0c8d08e9f1cd21b440c48489077207ac8de8b03125e2bfa1dcc6b909163b720c4c02f1d864684734818909b6138480784a2831300bc7618e6903d62bf2017d1a11d3e0e1c73481e71c42062426d86d109c215741ef87e91dae00bc76e84a109161ab466d8cd710ce2bf41dc82dd0c0219cc62c402f9cd2079c710802f03ba480c6b2402f8fd23b5c8d08e9f1cd24bb41ef858703ce38842ae86a70d6616ac76c87fd0ff643ec8a2802f0192448c6ed8df51b7203c41618063026a12249018d371ac91fa68d08e9f07be161c73481e71c421b4c26d86d109c2166c43687f10582480c35986a51aca3b6424481dd1a6e468c3f4486d80221b548d08e9f0b360f7c2d184db09c23b74250848b0d5a335c96586c290cf079c71081db1c89110e868844283e707cc3fe484b87b23ad241fce4503ae079c71081d900e6359241cc46708f91f56008836304ca1f1c06f814f277e4b040e3801e8dcb0d849474551862e0c2414d452783b6084c3ea40ab8022029c8e440a3802202ac05144939e023c141ed8f02872700442bb8806871f00440268004871b003c8c74275901a42a487641d186563d0200ed1290a9500460e8801d002205dc1c6839311ce11fa0e8c01d002205f40e8814b04ea1b3c85d852312d909d6008817d115e074200ec01102fa074427e801d115d04c606d836921c5007627e889280230074008911d026100460088839030d00760088d95107207440c3884b2672042c249801d122e237c49b832704ea2534276929d22521b9200ec493002220e40c39339021607444258d950a4e0e4c1c7890311f609d447f883f09da23c437286090fd6373c9d488b712460bbc99a801c871f0d6c99c810b107207446ca838f0a8a1e943f58551278223222a8c2750dca13b498788ca8a8b42ac414909f124e485a249c0111072061c99c810b03a2212c436888b10ce0d3c13a832710f221d41ba84ed0925149e00885450aa220e40c38527267223949f4810b0cca4ea441c81d11b2a369a438c3292539217e1b490968dcb217c295454b86564c02098c13103a10ad612f82b488670d74219415786c223d200bc0b10459004637280170a96004419a871b2612055c0ea48698b8618b2421c1170ec1055e00883352612055c2a5835f03fa4be46f346e5830a0744457875d00211a7638090de88670b4c7e243e386b6172a00ec54b0aa21a741c7801d002e)))) (q (q (ReplayFast.packedGroup 6 0x1f6a450c4ef09a9225e26092b8912b3e6c79482191f51224e2829412912345fc2a5416d8c12031c0b6488f9ffa40dc1098f489107094440690a322991fd694b815b226d1f5633b87ae8df30d2426a456389e64a8a2a9c4f70f6617bc90544e38ca642ba26ac32f2619134e290931e89a3143c28c85171a2511de719837887271a0433d841d27850c662ee83190dee133426c90d30612175a18cc3050622434c26885d6850b155c23b422b8d261fea0a7c6150df104ee34b85212236158c8894065829a053c00f404d89a60d7c1998383046e082c0fe80df050a01940a584e3063213749df92c105360a7c04381a1009a1f54310805f00da3a2c4488e63030a02d403484ab045604ec2588b0715da385c58784550ce2377c79e8dec84572c145868b1708ae04ea032c4d306be0ccc0fe822b214e06b46e8806501be0104270808682773f4c7d5813b1e0508ae032835f03fa0ccc6e8828504560a842b980e30533154c126406589a61f1c1af87f503fa0ccc85f822d035601942d580d52411019619981fd06be37441c9806522e10a160fe84d306660d7c1428e2f277e0c8a142c0b506be07f444190a70666134c1428323009a017c0d0829909aa138c3ea803f01be021c1c1847d0fba3dac310840a911747ec785488383fa0d7c19984d3007e037c043861f07050f5e44183d71df23f92441d2c51ff6077c77944e581ba0932269c3330636079c14d829d06be0e0c00086d50da6220c086847b020a222c26984e50c5216cc0cd44e58daa1b4c12d44d38daa0c7c27284d30d9e17f430f80870875222e0f3831f03e208b430f808691070c6c0f3937c8e4b1c940b44879869621d612893508fe31fc43aa486d840a3f22433c5ff1ab5212e98089230f4920fe85690ec903309448a648098f921bd2403c46f02461292401c6930d1a066a400c34f23ae428c2a5439383fa0e4a3ffc1fd21c60e4e863839304591ff619590c10a95176e24085db08f91fee29086f08fe342ac8764229a01e206420141cd857e0732112c22504520c8a3f4c6dd099a0b2c37a47e18cc242ba29ac5470a9214fc29a47c98b2e434c2e6819c8f7b019c1e3476f8b9a16640cd472b8b821b0a36fc02327860c1c18291190de61ace308841c8d531c6443446898a3608d2045c5cf0116105a008c0111eb919ce00893bc8cd700446e345ad80224dfa2d5c0111c0516a600893608b4f00449b1458580224d22080c0110201160e00892ca8b030044917457180224cba2b2c0112499158e0088d988ac3004496b40dd802203722aec0111bdd156e0088e1e885b004421645578022365a2aac0112435021e008808685970044165404d802201322a9c011100d0ac600882b0874300441d0453b8022486229ac0111ad913860088d62890f00443444479802249d2221c01125051076008926887df004493943b98022424a1ccc01124cd0c0e00890e4856b004490842938022458a12dc01122bd07ce008912c836b004436f419d8022447a0cdc0110aa5007e008801e819b43bc2a3841680a7148434186f0805f111c2b24001805e014c00081e704b637f2017d1a1000203340088001033a1b4c36a81f3005e15e42a986cf09c2136c2cf84a11cca39342458cd8819320a4406402f8022014c2ae8001036a07cc0ce85a303ce1b54369830d09b61b4418d84e1053a00bc2ba85530b02167c2d584a10d8e1fec66b8aff19ca305c8a28511038a39340648c5d09160d5415a402f800239640f3831b061a000414e80530aba06d40f9819d005e393403985872302011c3fe87fb21f645140cd80c91aee379413cc0f123f100be0f3831b061a000414e8053036a06742d18c170d8e199c01781f1166d00be368819d183600bc10a87190e363054602850d069e477490b41f3833a014c00091a1019a39240da8e4d03e6096e0ed8e2883e715740f99180836b1b4c26d86d109c21a9c3f893fc833b00049ff8052819b079c6fe4053819a014a0c4cd4503ce07646fe40cd805e000436786d3019a032c0c4856f22a906260088672819b004436a86d3061a0c6c9c383b881971aec967407383ce37f473082791b91016e0f380731bf235cc10c8e3c80a7000472a404fa2a20dca013d3270f4d000600087e900a638e400886d30daa457c2aa859b04b638d41f884db09c2367c01380cb044e38c46f084a322cd009e1f881e71bf2075c0f48d41004e013c8cc88030b5a202435392ed1c81014e3f4800100b6079c71c8e351bf238fc0668e31088a014c57d81dd1a82480c359405383ce37e42ae81d703d220040298d40819b38fc71c858300b6397406581d703d235040668e2d0aea18a2066c1e71bf21aa481240cb80da2b6c26d84e123da46fc252405ba34238e471a83db1c6100c60f48ef48003000402f8031000207a48ef40018062016c3f4802f03ce468406680cb000202247068e111a7a38141fa855703be355c31487fb228a500c14940018da206242b881db0aba2d9c0ce87fd0ff643ec8a287e10002009c6a88d4d10023dc469a8d5c833b076c0ce8e890b0e40920cec1db090e16b481286a70cd64bb474d41899d463ae46aa8e8d0ac607641ee81b48197033402d86d50d9e15d480f85fd0c3e06240ce8ea31aaa361c7468ebd03b2032a0cec01103121b4c368857103b62d9c56e8b5f212616040e09025164e) (ReplayFast.packedGroup 6 0x12541fc84270e2a168c2b18985096a25ca36bc3271095168e27987150a62135c32993c327b64134240442787f21c548ec817d069e060441d8861113e20da212c4f109a90fe60be8989092a24c41fc845512bd0fe62d188cf0f9a1f2c47083850712109421385d9012a06041fc8145028e20da2d1c5190dad0fe6366838b07121e743c388330ec6221440580bf070a0e1c91a85ff0c5203a42d1806f07f1233e36688e107160e24467888491c313c447048f7896612f44b548d386960d3443148cf828e231628c879e900b25cc467873f12d51c1619588051a7d113e063844e892b215c0be8705092a2212432c7a70a951c1624a817d11121c1424a91d910c20ca41a7871509ee060441b85310a3621ec4008881243e219407f889f1b0e21cc04a85529167046c4bb48a582561a5c99b47cf84ca3d62382c1850e0910ae3e7842a8e0b12540be886a8daf145443b44958dae125438292f71b6d1b5e38292f70dad113e1c383890a2e113c0b546d7892a1b5c4b1472f81f619849cf46d7869a125438284f70a2e060442e832b0e5e05ac0b490ed2266172c05f8111118a23dc4b9851b0a620dd43d38757233e1a6436f88b1123a252c1d1923f0dae42740f9472f892a060442e832b11a5125638287150e0a13dc298851b09b222cc1ad84950eaa42ac6d28dba892b06040c2870509ee14c428d84d911660d6c45287650e5e12546d2c5ef1b49125628c838b070e24ec08c84b5092a250c3338ccc914b36ec22f85cb120a2134452832919c936ee2e5893a91671c146df883b89ee14c428d8185030236ec49588b3109a20f4a0a883a916714641ad86cd028e0e2c1c484f10f3e22cc3aa81191a7e233a6dfc7150e0936ee6dd85190d9a051c1c58389120a0604426854b09e2490a6ddc51906b61b3425a81191166060427888549167051c1c5838909961dac0b447058e0a22cc2b1896e9b73146437548b39166262428e870523e522ce25a898102323a0c2ff8ade8e0b1c144b784b50e322602382c705030a2442382c7051312146c470870d9166152a382c705130212d44b7870d11c3060442c470d88ce1c34488851d0656238428b895e91c34a743d290ab069a1c94899811111c223ca012c07f0049211687088449b6f061448a41e1832207826d7c5232361369e19991609b4712ec6544d9fa56219846fd4d9d84ca483415182d51f79013e1a786cd03f60ca40274921a15620a44904d9b84ca503a6ccc1fd09c239fc9644d978be21bf49274d9583fa2334381843701c61a0433d853b0465364e0d08f6c9b1f34fc7fa87ae9b170c9c07f8d87a1fa054a2f1c5e30335360e2e0840c8a9f3d542a74d7f89fa256a6bdc0b31ac30d0c2f78d61235135de3048d5a9ae717cc8664d6f9606465a6b6c2030125359e0be8aae844b079479141b7844a06da6b2cda509be4a5a305c6090c150f3628d83cc9ac71a0c6d04d5d81fe3e9a6acce3b0101355e19492aa9aab44cc856909a9aa3194c91f44dd8626137437b421f813a087c48e48f586d623d26a6c369125d35260d28d669a83160c6a04d458e9601142414d4189fe0c0c8574d3d8fba4e8269dc62d0b9a18ba69cc719254516ae0d585aa9a6f09ac91e4d358afa402a698c67f04da0b42672c4d909ae44dc75d9296999b13f4329870f278617a42ee86dd0d860c1c2d88c5da236066a60dc6531da130161a19396964f15b42b586d885230a443a74b03801e002c09a4aff829a0ad49df4afb8a1a4a42024c231009210f22acc55901111ffe1b186d321c61b5412d85ed03e11b7e1b181fd038e1b3c1a086df056a053497146df86821b3c1b181fd277e44343ff43938df60e4c32986de95df0cac3d287a721561d5c84f813d02a92b8e1b1831704da0a622a7c54f1e8d2b7e38c83468e571c64395422583ce08922a9c7150aa51f8627e87e095bb0f848fd40a183ce028218cc6fd0631138e27e84e2900f148c4034839866a4b320a7c36b029d156e279883884f300fc13c443185ae45ca186c3110ab5022e218808a83e30c340f84adb8bce364a13bc32d04ed262e1a88dfe930f1b3c71549838d9e4a6a4bfc14b21e925ee187939092ef0c9c7394971864e4a024b6c3532659157e2b593248a73157c29c496986a636722adc31f0ab510b6381842c92cb148440186f492b7148434ec33706c21a72404c26d0c7d1a7638088090d39254637d8022929b4cd43d2493d8dfa3a3a2a2c3610e0e492a255c93d14924e4c27789ad098202cc0bf872315ee2bac1a683270e4a390c088811716362bbc2338545164a14841b386970956053c2104545927a2924260939309de26b40bf8af7069a02cc3918aeb27821e941938e43163620a43928111273a199c2a2925b226e46822a2c93d14924e4c27789ad02fe2bdc059872315d60d349e087a509820c9c7218545163524f62778177135924e60fe8d88926f0d042fd919a926702d4749492f8d9e4c82493c36b0645005e19f80169243202c11c92349237145c39249178cde394a08ec25f0239243e27893b29217097c85849038a1a498247fc341284523ee19593e291eb147437b48f1865613c40aa48e78a2a485a472d2390a61238e14693d2909f1c1442748c98a3a2322470c6970949237e28e924691971c643d948c98e121eca45bc50f226522ce9a087a4915f1d5448e48a38e2a)) (q (ReplayFast.packedGroup 6 0xbc43ed88dd065e13f417d84ef028a0e141c5838902aa1d543ab879f0f4e0bf47428dd906ea11ec97a89148e270bc43b5875e878f1c4c1b7816502f205441e381868e270bc438984cb121a1c044c2475f89960bec47b82fb09620bc41c98972899712ec17d42f1909a0bec286817909de0e2c1c492710fda12ec1788959117e250c9e4898085e30bec0bc84ef09961d7c69f88c702f20bec27784cb0ebe0bc40aa80fb109a4c1447587e911b123ae1aa88f291a3196c91f48c785f612e442688c7260a24c2463c84d0e360e2c1c482fb02f249c4416850d118b1ba4432c5ff068d213617d850d02f213bc1c5838924e21fb429584cb0ebe219425884bb1a7e12e4482890d118e23e432d923f109a23f2432c2fb02f20e2c1c4927110c910ae0bc82fb09de0e141c485d90be210aa45ec3370b0922a62f493d490fb13f40f986d8909b115c48047e98cb6445a265c17905f613bc0a2838b07121b3428684ca8e7f160c36285bb25be066a359c6852396135c3598137230e1844306841d25e2066a359c26d1ccd124639f8491067a195426784cd0bd217743f482cb061e18fc35986f0885722c404e891d08561d6a3b5c989229e19f666685e90bba1156343867d03350bee1e38979078e0bec484817908aa25f42a5887d09820f1c426893f0ed60bec484845512fa1e944149217279625d44a984b50cde20344b388eb120e22f243ec3c7109a24fc17d890902f211544be834f09aa2344428c5ef256121360bc84f1078e11544be86cd028a0e2c1c48851109a1e92428c3c708aa25f40bc82fb0a9624223b5c3c705f650340bc42fb878e11544be86cd02f205141c5838912a61454428893f09e20bec26587550ed605ec43e90ed0cea34fc48e88bd11d6234445488b585a60132428c3c7279225e2426c9190f3d0bee1e3845512fa213417d4455878e25e422a839312e911561e3885108a9218e278809d069a4eca428c3c712f21bf41e388510a421bd418983050ff625e4368846709fa1b7486984e90cba192c3b791d490b31b4437b84dd060a261c27485cf21a521560e8817890a31a3434983c712f213f437e841d0db207cc34ec60d0631113e34b814e85f705ec43e417985f60f1c34e897508aa0bec1e3817912fa1484428814909fe1b4423384e9089e21f442c869724b6254c088851710aa24241a68725064e25e43f088d090b3215417d83c7089e21444bc87e1078e0bec43e890911d6045c1a988d1064e218a22ac4b512cd05e617d83c708aa0d6c28c817905f60f1c34e897510a212d425e89671252215448489791a66493c3ed864b11a20c9c98787250f4a044441487f90cce129c1e0841c82f30bec1e3885902f2259a42cc3c705f61a7425a897482f30f1c17d885112f21f84468817910fa1a744ba80d111d62164484930f0f4a20a44a9880d1bae22f242ec1bd05dd21661e382fb0e2e25e20bcc3c705f621444bc869d12ea12d44b381790fc22424468834f261e1e94414891b05f60f1c34e89750cce19bc99b812b11d521561e382fb02fe2142426c14707160e2436688c490930cfc4a4469d85f60f1c34e8978908b148c23c8174889f0bec1e3844e908308040ff907a8d3b0f1c17d8c1b10a10bee17d84bb0962215442684670d3a2174269885909fa194c39f85da8d3b0bec42284b1109a12ec42a84b910820e2c1c486cd0a1a212434e845710b222fc3f5870f1d621e7a34ec4670d39211617d84b1109a119c25d885509722104276869d90b2194c42242fb85f61a7460d8989096225bc3fac89911691a7617d8c1b0d3a1fd4258896e8feb46d446c84b91262119c1ad81470a1a1b341c5838902fe24449e087a50f3e248c27684d90fea251a17dc2fb11ab12ec4c042fb92be235425d84b9125a0fbc4a184ed0fc2143436682fb117e256217dc38b07121fac3f9879f0e6a0bec0a3893a92bf12ec47bc4b112d5235627f84bb096226044c2896b0fc2256c46a890d064e23dc290850f069a1c940888117233e1a5c477487b896221ea49dc88111aa05e49e0890c924b1c5c4a2491b8dce246628a89528fc3042c3f048f782ee2202470c6fd249e34cc2ee81f311a7184411548cf88f24cda461c6fd200d22d64b78545122122663418521078e25e41c383890e064914029853312be230c46985ff110a142c063845321e605aa431c91b12a521863418521029e1c0c29988628e271c4c37d891490971844029483d81ae034c00f483b8bf61ed423d8f2c8d3b05dc442449589fa1a7222ac87d089f05dc428442785ae366a1e3c427078e06144828495096623e2213c3c7030a109c48a845502fa21ac480844f11be22d2227c357089d11560c283c7084e245422a88c911f911560c283c7092a23e422a8900884f0f1c0c2838b07121b3441d88fd030205f441e842710d613c428c879f0eaa247444c91d9122120ee1e381850a361ecc38a8910906f48d4224880a8f9b10440cd4427828a051c41e817b106d0f1e1e38495084e05f40c0886f10820d3425a832b06ea24943d2851b08ce248c49892f71269109e25e83c687f3146c8cf43c787f2109c24a892d11ee146c1e347cb8e22158a213c4f31a720fe424a8427279625bc25989308f0f18ac32284e0884f2464259893a878f250c4c087150f650f161e283c70a7e002c1d944198766156a1fcc8570832) (q (ReplayFast.packedGroup 6 0x312415d8ca30c12216a207d367081e35dc660440f881e142c29186831ac617fc45f87eb21aa11326fdc5ff089b11341da82349bf337846f7c4bb197937b61b680ad014a038c42243c7867224446ec8233035606b40ff8201078d11462918edb0e5a17fc2284de19bc237ae33e8de78976327a6f0c67d1bc2379625d8bbc9bc3377c25d8ca9197e13b46bb4ddf86da1bf434e853312ca1a4c2f4887c9bb70cf432f86da9aef0d646bb467d8cfa4f0a40cc3291031376648882309baf0ad41194451817e11426e7c4bb19d937362768d98882b12ec68a4207882a081a6e5c101112537260dd80450082224a273c4e722ad371e99e92089b8b07747f94dc18b061b1a6dfc1df03b240aa6d5c60d1b5507c629d81f0978f12e425d8bc69b77119c27e84e888a3142c2284db7852608b26d7c5bf033536ae1b089649b3744cc5d74d99897634026c9cc57199e2a940688cd29b0b018c875446d88da0aca6c1c08f24a53536119862904024fda6a2cd931f8e12822dcc05d00c246c2204c1f3078216e4204474788da3512251c747094534de0928d369a8b1a444044d0383ce13a25d4c52121e23f1c9a54adba00a1282566c1fd066a47148664773829a1dca548c62d1a76186a4c4c2330aee08b24c3c4ed17a9261634e8803033618443fd498184be03fc13e497d87ee0fac78645e58b0617924bcc4bb197d25de063892892eb100c01e840a92e71484922496f8c5a18ac2d8853a92d719642dd86ca92cf16f46e5476b85c61daa4b1c2011d51257e08292968f6b1bb43da48f38cc623ca035c467094201ac8cf49598976340a2f2c6830e061b0c2e0868689c70eac93b4315a19e119c95884e30bca0f0418a4953869e0d24548494b8a962f5a4a4c34f06962f824a3c34906962ea23dacadb1005113e290844e89c7119c27e83410ca6138c89387b520d51a1e23385210d06134c38187fb2172128222ad3370d0e115222fc70f08bd250e0fe8d4c927f4fac01e93e492770c9c4ec493593c6074460049318be24f0a0d1c32b147d02e605c81a30091205e01e8816925b05348f449278da207f449349298a1e4d6248dc12d024a007a48cc1a1214d24560f1823092230db42f085ed1006259430f8da0921b094c1bc47cf8f4a4a4422492da8d330b5c3e745f985aa3f122f3c5f90bce066a1cfc6990d220e7a484c413060524160f3900c92030d3c1ac93ba91fb3f5409f8f0891f33f7409f8f1a91ef0334274445588ce160c22a88f3875a4f5a31fc46d0c7d23be00c846f20f523ae9e08c2e91bb4f0462148d9a78229ea372c5f11809073e0e78e070dc9235630a8e08918f0f0c20248b1a4f230d244cc557086d222607f8eb68d030b5434f46518e1e0d042f8887f0ca219146cc43198c2a0c6492284cd086e1a0433d8889083a4bc2444c2cb278d086e3bb8327069607ec10d932683270cac19389dc82f3064c0ca8178910b09ac00f42fd88d60bf2440c4ef09da28622f2c5f70bca066a43dc1c10c2a0dac2e187031b0a1bcc33d853a90ef0b1c31e929290e73f2c417486fa15643b4652486b8e164912430c50f10c105e6394817890c728bc9c08a3290c3142c55e44cb89962b3242cc0bf02e9098e131879a90ab1454948484d8da6443229ec34f069a2b320bcc1790a791fde0bc87f68e5305e4394472782f21c9a402c34d0696299a3fac33505e11fa61b4817489cb0da40a585f3067207f46b48f351ba207c405c84e101be13922cec4030b3a36aa3e3c3a31b051e7e2f98e3a8ed7170c884475f8976342239bc71b11351c4e8dc927889972b243378a88896f143422b840f21da031c304919287174cac89940f581ea0e2a24ac609252110ae1a78329101a0944852438b80d204d21c4c4570c124e521c3c34d04a24e1487643858e360e442e0862f104a18b42cb853a861706cc8428d44860307f41b187c71ba207c40e4853a85fb040c94b42fb86223a02178c71b26110abe27d80ab075e45a20bcc2fb09760e1417882fd02f210ac2994179870a0bec4ac850b092a0c2c48682f105fa05e4277814507160e24333869711de0d241c388551b5e1e9408887930f3e0c04157438785e21254349868d070a256417e82fb02f20e1c1c4849f073a02fc033873721de115c4a180e3077238ea24ac38511ee0bea215c6fd13010f1e40188ce85e30e1417884cb13090e16178838513120e1417893cb278610ac4a5438587260e1417e830b1222215497388f2870b1e9c3ab817905f60e1485080fb0d4e13bc2588d3f078e138c44c43c785e225bc27e8804870b0bf418582fb0962241415dc70305750bf617e82fb10f60bf417d8385097622021c2c38505e20bf44448179061621ac195914b10c10e1617e817905f613bc3d687a310ee142c45f852b10e6116444283ef10dd0c2e18582f105f64c141c284bb13090e1627e82fd05f612544ad852510f50c2e17e817b11090bf617e82fb070a235417e896f0fea0c2a1c2c4b105f50c2e17e82f113110bf63af846709fa0f1c17e8521070a4a1c18586dd0c9612dc3fd822b10b112de3e4876f09410c2e290830506161bdc93e8964870b148423384fd0d9e1b64869865d060a0c2c4b2927b0ded0bf61e384fd0ebe0bec28782f102f21c4c4c284b7126a0bf407d8e4b12960e1491d90d3122a0d0443188b0870b0bc421542fd82f2) (ReplayFast.packedGroup 6 0x4a222b8c4670576148c8d884a1024604a42b882b51a99103e00e840f1942115c655440f881e37aa218c33d07321b72207c01d08ae19f46d1431591c2061a0b3d0ed1a2d007618a8167081e10c42f28987003a29b4287834d0a561fcc39a93c10bf246d45d145f9881e17941da401d930e17e44c38a6f003a263a2fcc50f0a561fcc39a93ad13a5179633e840f0bca13b425d8bd28bcb10c42f2834d0a1e103c29587f30e6a4f042fc898389762e822fcc7e10bf125de25d8bf28bf30c547d245e58862103c0b3831514ca29bc276834f0a1a14ac3f987352782297c2f287e1131d17962a58a6e8863103c5df867d1bca103e0b383150862103c276867d26d2341413a8cee881f103c1a58431062a179428693950a5618243f587f30e6a25dc286852b0fe61cd49e08a75236a143429587f30e6a152c4cc45e58bca103c1a5843102ce0c5456c850f26b614ac06387f30e6a206448693c1275a28fc6188b7d07422c52207c167062a17e420785e58cfa10c60b3831508621794276898304ea373a4c1c4ed0ff712ec55b45e589da2562218c5e50ff64e5430484150bca0d2c3fd850d0a561fcc39a890d10321fac9ca860912ee0c54286852b0fe61cd49e08a7514a629042a585f1086226624bbc92106f11fee0b383150ff5252e0638d188ff71fec49ac4bb1a2d1fee285852b0fd642ac876876189762b5a2f2c167062a17942fcc4ed152a328c13a8c988bcb179418a816724b214ac3f590ab21da368a2f2c31502ce496429587eb10522a844068a9688a334dc051443181623a620b3c4510bca143c1a6876102ce261c29587eb0fe642ac39a816902221d049e083b5176210c45d143b589762fc20b3c7610bca114429087fb0bf21a0c49a84c308ce134c08884a119de0ed40638166926b143c9ad852b018e1fac85587410e06212e8038c628bf31d846e685f88ff713b42fcc4510bca0d34287852b0fd642ac0b481110fe61cd49ad80c70ec224343fd869706ce23ac2fc8b128ff7143c29587eb21561d049ad80c718e91d86425876109761fec5e947619096179422883150a521bf444e9007129624d42ff876118c60e1c5a3494b8dfa401c294889d045617fc3b084bb18d11d862878d552266045c12887670ec22da439884c32271212e22885e5069a143c276852b0fd642ac0b481110e82212c26986fd200e12ec5d7484b8bca143c276852b0fd642ac22887410fe61cd49ad83150a52031c40c86fd113a401c5a445e5862a179455c84bb0ff62ada2f2c3150bca29b43fd84bb14d51fee37d924b060a25422f2c3150ff6230c029c70300a6212c30685e4922701fc20548c389762b523fdc4ed08a20c5429489130dfa1fec4258443030d1fee1a584bb14b20ca41288733225508ae34e86fd0a421fec115933a88a311444618bbe928f1fac855913318a5230e2289367081f0c54207852b0fd642ac54f90ed1955114618a8451176a298428784ed0a561fac855913311862e92115c22b060a260c0c349358df6014a228c91311860c542288a951892045c3b084ef11c227ea228c3150d3a1bf420784ed0a561fac3f690ab0eae11448998a4d123a264c9278d330bd226142a481f292270c54294889d9b2e061a228ca8121da312a207c50b0a1e2a5a1e3c35712ed0e269b38ca1198228145ad850d12250c5618a8389078e2f54677850b081e14ac3f58829101a3412207c17726f50f1e1c4831517aa0e2418a840f078e114415d8dce88a3142c1a5852316e20ca412888191b3244ac3d286831ac6130c86a8dfa878f0e2418a840f02ee37b41a5937b08a2142c50b84d5078e3072228d37b069614ac3f98735121a4f046f68c25113a2c2a1c4c40f062a05dc22884ed07122f844e984ed0a1622fc3f987350a962fd21c4c38914520d2c276832b1a3214349e64389869613b42858389117e1fcc39a9149147d1146228893517be13b428588bf0fda1d5c4e9891d166124d69b6893509760aec68a4935869613b42858d91117d11462768ded08a224d44e588a5128e13541e38b9a926b0aec2768a29069637b426a84bb078e30b2228c4ed0a1622fc3f590d508a21fcc39a87ed0eae24d44e98d3f1bda07441e38b92926b13b428588bf0fd6435422887f30e6a0d2c9e08ded121a0dd41958935135a22764888e98862b05dc6ef840f0a46227418a8bcd1392142c277852b0fe61cd44a54315862a26bc4db8a17085628824d7c4ef135e33c46fc8b68935f0cac277834b0a1614ac89587eb04a220a44068b72862b0d2c4d78a171442203441a8735278212ec4ec8315143926be1a584ef09aa36ec277850b0a561fac414880d271a309a44ecddf081e35dc276889d17c2142c45f87ed0fe61d5c39a89b9135e2754599c329260126e648e854b16652276276889d1bc226e45158df9865209449cc4de189da21e400e8b7c913b0d2c276850b071222fc3f98735113a270c12883769aef13b46ef840f1aee25246dd8a2b0a1a14ac3f9873527824e344ed4dbb89aa36ec286938d186136ee19593cc97c3272c5f0801d8a1a00742954d7789da377c207850b117e1fb43ab8d770cfa17c46dd84bb13a136ee1a086cf0a46052c9c58095046607fc10084171b7535de276850b117e1fcc39a83890cfa0d2c8a4844d897628f2207cde1195637845df8df91bc24d9c2078467250a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22a60bd930519de09d455c484b82fe28823e9c50f06ae24a429580c70fd633c4855870b2266212a11cc2db0721014e482801d1152082c11c845708b6014c20a85450e361f4c66949058dc60074454820b0472115c22d8053135e1c6c3e98cd0915308e422b8053003a26bc2a28d19003a014c11c845b08ae26bc0bd871b19a22dec56183470fea17fc7b38c748fa71704897819f15211a5e38590068b1312e467344a78fa61bea210c52b04db142c2868ac484731624029801d047209b44824239803a014c2c4826d09da10842a2871b047224ea210c01d00a6162413684ed094e05ec210876108ce22a2210c35d02f61d84290870b0841129e1ac8d5b0c1205ec40d44218d2e1bd2136c4ed0a1e14ac3f58829122e09b42a2871b068e17fc91a8bf484db245c276850f0a561fac855826d12ee1c2c803842084db245c276850f0a561fac41490ab25661fe40888667094e09b4210c50f0976366a136c17f0fd620a485592b3022248d42ff87ed0eae274c48e826d0c5a0ffc47c426d86ba20a43fc866721564acc088837f070210842e2826d20c62cba48bc4ed0a1e14ac3f590ab21da245c4ab85450b821c6c548859b068d255e23389350e16401c45449178a1e13b429587eb124208e41c09032917f42ac8768d188b13014c2c4935c8e670d7416d9309060e3a022c4c01d0e6613b42a28589117e05ec25c8aae917f15142c483591ab618240bd84b91549227693c89988b130d5c49480c70b1212e46694733803a227400e84ed117e2f1c399846706ae24a4063891711530d845d44733a00e05ec45445898a1a0d642c4852b0cce1ccc3f549538bda36d24a4c5bf0c5d24ee0bd8ad8913b05ec44e491782ca12e46c9490582f629b245fc01d0e1613b40bd8bc711534e8c28683590b1214ac33387eb0e66227625d84b915551cce85592b302224684253426d85a20c5c135826d038a070c29d8dd68bab175420b41b18cc604340d8416780f203a2029c01d260a1ccc0b3845b00a5219e4fb891d16a51f56086801e8947128c25047c98b6618b211cc35910ce08e2399c01d260a00743ea873308ae05ec38b8935066e13f486985dd117a0f042d9862d0bfe1f2425381111d06206e25d8ac08e67007498281668473423c11c904882cf1f5400e84ed103605ec824817f09761ccc29587eb0fda42ac3ab8167113a27443ed927917412276414880d12422b020b3cbf302ce2b5a11cc2390c5a3e242e2916a8bab1754191481b8e2e00723fbc50b0df51f566bf801c8f9f0ca45b8479d9bda37622bbc33d1b3d06de2bb81b68e4b13bc57746fb89da22fa1ebc38107ad1b863858daa8db70cbc4c04295852a2412359c71922b51a1e1ae8da688130d542044679869a254a328c34121b518d675f865086331bec18c44918df612422b8c6fd0d65119638b88a8839b07a40e6441b86a2245a207c34d0e49102608d87d4872f0d042f886e0862b4f0460c41978656284201ac34b069e0d34537401d832e007401a84b9198500760cb801d006a103c22c8bc3062a0e5c55182750d0e332a1cbcbc30696148c15d8ccb101a10ac41a8b5d0e6a4f044868c1115f2119c34c82e30b86351218ac197006a007422c8bc30a5233244c38aa3062a09d46654197803a116c01a845719a219f400e845b006a014e22b84bb199d00d6029803519de103c2b8803500a62ae45ea834d21da42ac3d293c110324a744ec8c2528222dc2029c67d006a373c33e850b003a00d42b8840f0a52014c1a68315127610243f0819704ea2ca45cc83290f9e4f020cbcbd716e6031c128847681371bf434e86da80a700d42b887fa806b22742078571003a026c0ca85c100a6115c5ef8d19006a0c9c1958c2f236a28a201ac6cd08ae25741a6850f028e1a9c2768489255631d43458ed3185e4f0494887250f4a1ea43d686070c060454089813f027a42ac414816b273a030411d879b0c6a19e440d87f70e4e11941cb81970f3a106c01a489d803a115c04d8414832b115c561409b8cfa007422b89b9081e007422b8571113a25244c28409126a026c19480ef89762de204dc6cd091212ec560895716f2051c95581fb10321e943d487e1215620a43cd8c2d213e202c91a939d01de18d408a813f027a030430386030cf2206c3fb8727032a0e5c04d803488130d0c2f880b10dca224c1188233044611ec100807f081126164a484ed139621e425d898516f1272e25d8a26930b12ec51384d51309227600e8457113a26e625d8bdc913b007422b840f0a523e94282822b113a1a7437e8611200e34cc92784310ae618741748dc9207646b4129825115c11b6e19e84310732133c36d85e9083a200c7094571937215c420789cb19de0aec0bb850b13b22f5424a8d0493b30cac50f49cb937215c46cc49b98cfa26e24e4c32b252126e62b88dcf130f05dc2078ddf127724ec1a5834f17ad24ee285898713922884304842b136e4a449c6893a930f13bc26a895909762f4c611842b271a2dba2b8c987003a103c4dc817708ae28a422b84ed0576252426a832b0b822f7c6178d1910f2433c2868b7b06724a442ff85710c520f0429d49b9930e00744d7c4570829261e33e801d081e05dc6ef8457129213b425d8a2717ba21e426a8b79130b4e3461645f98bf2326422c8c8a8bf3116c22b8c8c8bcb0d5c33a811704be) (ReplayFast.packedGroup 6 0x22f40bb817b09da221425d897912062d6245ec2b50ca112be026801d06d2036c8ba812902461cb44d7817b0a521c7c0bb88bd118212bc276850d0a5612ec3f6936f1475231625d8b8e918312ec5c648bd82f6036c1b481fd056a482485f82e920c9221622b8da29047028c91d85dd1179206e16f92cc8f930c0c44946df87024cd22d6c36322c1108638b9417117a06560e481c105d5028e30987c8809b0074051804d084213b446a89730dfa065429584bb0a162b02210c4ed0842115c25d8ac10cfa2b0a026c04d0dbe028c49d801d103623543f987350cf24f0444288230b5a3b54194930114fd221645591b514f9206e3f98735103614840a789730d1a1a4c37e898510472a3c8b68f4090371fac41487f30e6a19e49e0881b0fc2230a40dc90514fd1d86269806b11de04ba36fc0a31276007436f876109da113c438819508411d8636f80a3003a13b4227876108ae206a3b0c52b0a1a1d8236fc04d0fe61cd4051893b003a1b7c411887188861c3c30985b10c5916b652e8ed50b59208e4118329089e4c0456c4823802e296a36fc04d0fe61cd4051893b003a230c22787e1097623641a78ad68b5b4c3c525404d814624ec02683018602306c54f430189762a72115c109020605ae06a80d9003d04061b1814903fa1b7c49780b701aa036444240a39276013400e80a30202306c0b5850f04561bec1a691b5185e208c63a422b8fd642ac1a687f30e6a4f042879133236a30020b5c50f0d1605ac37d822b11aa3462115c34d236a11443d288ea82d70d3428787eb0fe642ac39a909f02d64f0408880bf126a0cfc8c4929c8203306c28781010df632aa080c50f0fd642ac8998c5311aa330422887ea814724ec026801d0a52231405181010c2a08aa080c95b0a1e04042d686fb09760c0425d834d0a1e0c9c6d98c728b5b0d3428787eb0fe642ac39a913327821f844388b3482030d342878101124a1bec22884bb0f4a4f04180c7e1185904064ad87eb0fe6114439a83010d9e05241a1836304ca0c8c10191b70a0a07240e385ad0732372c08084158bd23672180c34d09762372051c8c50a1e24ec026801d0602113c20a8615069a143c3f587f321561cd4899909f02d64f0408880bf242a028a180c01d127623142878301082b1bec20a4823864e36ca180c3011045028e4608723271e028c0df81cb05da25ec8e648c189762ffa411c7eb2156143c89984bb19090c0618084af897634b219fc36302920cfc0fe80b1095e21344c482988603143c22887a50fd61bec25d8017069a06f458888c116f1005e0a4833f03fa12bc0de83011046005a462c50f009a00744628973089e1bf44a38956930b14ec25748c5809a23144bc498186c649ac0e3830292ef224c69b81c701451db63b68295002d231600e850f127601344ab87eb215644cc22888c492b702c432849578a1e1bec6d1445186c613fc2e383090406071c181845102c524ee0268fa4926b0b5c31949198cfa32aa48bc32b13411c9619587252539231625d8c50809b05fc02648a98fd61fb48558757226634fc48e8b348a8b34fc48e8b4084db1d5c462404d809a151400e88a9123209b448b4919a60a268248bc71b1e76151427689170c6a4c2c46287550eae20a43f6886a922f29f493c87570fda1bec56148a9809a151400e88a9122e4c1451f49179e764c142878545188a49e43aa90ab2266322425c805319cd22a6026801d11524c1438d891713ea045c25c8e8310ca284a48bc50f0e361ccc3f586fb145122a6982850f0e363cec2a284ed10ce0c240fe82f111521bec63a9345185d22a63f6936f1151219e287835f09da171c3aa87eb1a7e1bec617404d809a219c25d899e90cf013400e884b089a143c02688670df6272a433c01d0a1e0d7c3f590ab0b8e44cc184820510ce27d438b92cd282e0bac0e0858490cf00741af87eb0b8e081418481c910ce1c5c2c24867897628ea026c01d1096219c3b0850d009a245c3f68757123a4eda48bc6fb1035231669f891d14950136286835f09da07f448b87eb0fda20a43ab8d3f118a241402688c30be2439a482ca71213229ea462c929116a29f2433c01d109613b428788c5123224943f587ed21561d5c899890510cd249637d8934920b247448289251721246600e884b118a143c49d90ab123244cc4ab86fb097631ca4abc4ed0fda1d5c69f891d166a505c5a8493b8a1e1d543f5891d0df603ba48cc01d10962314287835f0b8e4cd410282d3039224ec37d8919082924ee27687ed0eae34fc48e8b4112331c5c45e48c58a1e0d7c27681fd122e1fac2e387ed0eae34fc3f590ab226607f449d8c89118a23fc32887170be221fc48c915d009924ee49488b5188924a636f80e30ca1245e37d84bb0eba3452482cd3f123a2d0a462c7eb0fda42ac3ab91331a7e300a454c7eb0fda42ac3ab91331a7e2d0c3998b3490d709b437d84b9158a2a1c55283551189212e290886a8fa7044408b8c6b06ba1a2c16d92eb05e108e633e937a80a71a2c11c401d80a600743e98bd509764c145e947d3803a014c4548917003a014c454884b02f61f4a425c4eb120a13bc42547d3803a014c4548dcf12b2148438587a10dc21fec3e985e91b3122a600e80531152014c00e817b1b9e09d43fd49178a8a4c14682490582fe256c9bd47d38fa6116431785bd198d)) (q (ReplayFast.packedGroup 6 0x12c429acd2510ce2b2a154c01d05524d5227fcdd109c10aa60bd80a50a52061c258801d02121c5c1549376821312ec69040a5803a0294084817b071312c44ff41098962266c51989cd096e288a052c109003a02941c4817b09c612c4052817b24ca2ee41ac893116aa24743aa8829211633321c4c01d02120294258817b196502961c480a489c712c465a43898a520e169828186852b4f0c66685e90bba121a052d3b1014a12c41c48cb309722b2c38d84d30eae0e1414a44d3905a1d8c91a91330bfe0d1c62c438589da1d5c69f8c3719b20b841c24451a26631f21c4c4ed0a52061c1ae871b05e20b6c3fa889b060e078441683770cce1fe4373835914cd0dde36482d10b8616c472341e18eae1512084c01d0572040400e810902f64d52084c10909764ec42588c7b159232c489987630eae505c4584109897604242588ac917ca32c438b8337128a4bbc61a88b116321d543ad90ab12421dd4959813f0eba07849dc42b9897612c45174295923a2e0a0d4c4bb02f632f209dc4b1146104262588d228203007402940a589623492029c4bb009b12c4690401d8202029400e8177009a382430b80530d061484368814909fe1d82029c6831c12148423384ff09a6158424084a100d611f408490b51eb60ea436382b902750136080867d052a013402980a502ee0ddc3e781a8852b0074052810110e20e24083c68b06c6052419d82d70a6a09948678935038e46dc0cd81250aca46ec083801f053a080c14a4389809a014c00e80a51a0a05dc612930f0f4a114455c4377803a02940bb810111aa0074052810100a6013400b863503520c9c8da8c24835331ac55c92ab1a090406052817703520404052801d12b6013402984bb16de0ca41bb41a9809a014c08080a5003a06a4682852109c6053c3468693130a1f3c1c444e386920d34542438986ea1e948558c6b0e822ae21bbcab718d2143c11cc34d1b6506a66808c6b01a22ae2080c01d009a113c4ac81a9003a029411c8101009a12ec5b74239814a013400e8017089e34145b881a98976014c1a780a5009a007455b84510f4a0ddc12a81bd1611014e00e804d00a606a40528871194106a6029804d1bcd03be06a80d901c61f22052c0a50cfa007405288d5009a014c1c48d05047232844ec8a1f069e14341b480db09aa309494893b30bfe025493580e9108a00f493b40a5803a0134052838903522562052c01d009a014c05283890296148c06d872d1b3203bc27789fb143a27ac4db8329095f4264851930081df1b3c25d8a1d193e119c27e834f09aa1ff4274872f18450296052801d009a0e241b480db0e5a45d46e78123025211640778cc6814b00742578651015a02941c4836901b62112257d37b003a07f4029804d0712036c42f872d0bfe4e5442d8c488713014c7d242a989fa208a029c17f02f60074425804d095e288415482391e76309c69f875521560e2455d850f226631b40298ccb08b233c2257c17b003a0aa479d804d260a17e2154c04d055200744258958855305ec271801d009a1c4c15484ef143a265c06889ea85530d7c3fd84bb282e28742578c2318d20cbc15444e3803a1ba44a28389009a373c22c87fb0dbe0cdc27184eb09de48ec36e8a090bba028c0f944e38dd2013400e84bb066e4b341af84af09c61d5236fc6df0ff51ba602686e88e271fec68080d118d51ba638b8d988dbf4dec36f84bb095d1b7e3aa90ab1052202c91a844919dd17e650f8ab90fa6309438992b2871305fc1c4801d009a08e438d8f3b109605ec2fc8abb1442309c28788ac8bf3143429587eb0fda42ac3ab85f90e6644cc5fc927913d517e64cb8d3f14e50e26026817f071213bc25d8a1c8713013400e884b02f60e241af89590a1a14ac3f58d99066e4b343fd84e38b8e081421044af943a34fc611438982f605fc026801d10962564286871726f614ac3f590ab07121fec8998c6a8713143438b937b0a561fb43ab87eb07121fac169933515710e269bd8a1f1a7e1b7c53943158bfe183c3758583266103be0fe82b5117a4822026c0ef009a00740d4c523029e1a4c3468615089e212c15d836901b6217c1ce926b218a0c5c184830d08f216fc0d4807903ee0ba4086937481df03bc33e84af08ae116c1c4801d009a036c396817b02ee0da48ba8111024604a407783151a3201340bb834f09c6227c51444e38a1a013400e817726da0da406d917502221cb45a492910bfe49ac42289711676138c5af44af81de19f41c4801d009a036c396817b02ee0da48ba8111024604a4077831526da12bc68c850b0df64fc464444afa6da23121c4c04d02f603bc1c4845712310e2600e804d01b61cb40bd817706d245d40888123025203bc18a867d07110c5606d836909da07f431a90e3056a48242ff90bf095e17e4286834f272a1ba422d883501d21cd403f83148bf317e44b88c448bf327dc63b8c030a16211c37d44af83fa42fc2768cc1095e17e445ec07f01d122163f687f6895f143442d852b13ce211c5fb40ef809a00741b480db22ea04a409181770e5a12bc45e88851182115c07788d918ee0d2444f8a2a91b305dc1a784bb113e289a460c4ed1182236425d8a3d190e027446ec3492765236619488c589da14349e748c1918a143429587f30e6a12ec2a589be910b0074026836901b645d40918129095e) (q (ReplayFast.packedGroup 6 0x4ec08082a902ee115c3d287ad21561e8c3fb84b1157a342c3a085710632078222bc4b108ae0c6430a8b831cb60ca47a08c7c88af20149e0845723d62cf440c8b9c88af2e0c40c8be68553040409d81ab014a00746cb82a90f5a1e8c3fb84b11a150aa61c48d97055211462588be6855312c41a593c1121a365c3538535186d040609d8177027604040d580a5003a12c4154442786860ae6282869d0dfa434c2f482850c221612154cd97097621842768b8115923424194834d08ae36cc9f68c7b04a209545f281bd163104ee052813b05720aa422881ab003a109c19484651eca12c451189ef0a164fc437d4427896226ea15cc2a9003a0ae216ac6110d1e107443e42a9827611440d580a5003a0b541548f6509620cac213891d0eae1e9c3f68f410fee31ba213cb75084e142c89486fa85531c9425882a885ab06ac228813b003a0294258872505520b54253891d0eae1fb43fb92bf17b1129e16a92bf16550b5643c84bb17010aa61548abd10c2129a09dc01d0276040422881ab014a007425882d50a4a15143fb8d0a8a8b1fb43f987570e6a2474363842689c7149406d814f073a06f48624451814a114426ec6fd1041134e1a593c088cb11940d54451803a02940d584b108a111961b78fa488a3042438184dd05a90e26381861510f6396c73d42d595961c9451841ad9b5a0e720d5c0a50356236c0d6410b84ca042c3918e3705aa15da0d5c1ab003a0bc20d5c17b096206b40d580a50712029400e817f1172218468586fb0fd61fb4855875708a20aa64cd891d14a906b60d681770551116e1a1895086ef0f3c7d142a9896206b40bf80a5003a32cc28283430dfa1a7469990d30ae6329454c850f09da115c37d845b0fd6226485590ed177106b600e81ad02f6138a0d6c529030e06ac052801d096206b2136c2db0d0a396c2cd860d0e7d06b643081ad04da1fdc15493051a1509b627687eb04da42ac4cd88b713dd06b638584ed06ee4c2c34e82a90fda06b43ab84d30c2a2264892846486ef1c2c1b0854505b61dfc3428307086e0dda2a2c4ed05521fb43ab854514610aa63fb875e835b1fac3f690ab0eae06b20d5c1ab28220aa225bc35105550aa60d582a9014a3e9400e84b689bb10b4265c5bb0bda18ba25bc4b119661bf443f869d0a663fe42cb8398878f1b441b580df03fa0ce446691e501aa2bfc15a87710b510aa625880a5003a0aa21c4c7010fb50aa61b087370e16042443f89410d3a0e6426686110f4107862768bab18de2a2422b83c6835706ac00e81e10962138c0bb84ed0712116a0f0c1e1014a00740fe833506c21b4430a870b09ba1bcc6ca8877124d07860d5801d096205fc3ae84ed02f6218432a87eb0fda42ac3ab82a9035b17e487681e0835712dca0884cb096e02947d281ad034206aa0d6c6d1067236040ff836704ca052c72f81ad0546193c331866b0aae18446d041ad821a04142c0883d073906ae36883391b0207fc1b382650296397c0d681ab0aae16046d080eb0739132e25b88b9014912de25b80170995138e25884ed09c61d5c4428ca4896f029400e84cb02fe12c45dc84b70a1e18d443787ea8997029400e871309951cbe1a0869d0dfa13f44bf47138a4a05ec9aa86c78e06472a265c4b10996218431ac6fb0ebe329419a877e899713b43f6875709c60cd43bf84bb099517e65118d3f1851138e4ff8d3f1811132e4588a2e885300d49e0441586520c9c5a140a5803a105405284b10976349460d8d22814b0074052841509c612c45c28d25085212ec3ed870f1a4510a6519891d0eb21e3419584ed1872132c6ee80ff05ee09ec10a84291a19138e27184b1271a3492271c4b109da30e45198d3f0eae1fb43fb8d0c899730e426a8a32882b12c431a84e3014a007420a85f90a1a1b1c3d287ad215620a43d1939d0df612ec2658ed51a15132e63d913302ee132a363cb3317063b549dc45f98bf21eb43d184bb0a1a1e94414939d0cce1bec3d387571a161b1c48e8ccd10c51b1e6668b808bf32ccc213cb4b03a226ea20ac4e3014a0074213833b097617e408587232562198420a45f980963482213c34f0bf21c4c3d287a710521d5c9ce866709761b1c44f84268e2712ec2a58a2f0dd31c3c3ed46c7999a28ba213d0a1277203ec21345f98a1a1b1c2fc46358c6a4e34271463589c6029400e84b10c691b7e0bb8ad48c6b143431a86c78f5a1e8c32ac6fb1a1518d6a0885f98a9628c229acb1b07423482271c0a5003a138c2588535069e158460d893113ba227c59e4561897630d229ad30f0f4a20a49ce8667199a143498787ad0f461bec258875e89c7029400e84b109c6115c685452b864e09540c892bb05fe09ea271c50d09da14ac3f98735261e30da213c655084d134e595891d1399116e54c884318990aa65d5913314cd07864cd8d3f14ed029600e80a503c20aa4258845a896f05dc54c445b82fe21c4659438988ae3292154c0a5003a05fc0bb84e309620aa20f0c01d03c24d52154ca99177212dc65241e182fe029600e80a5055207841c4801d09624c1451841e183c2499422d84b116aa24743ab87ed0df6329222dc63505e312c465941e182f6158425881e1260a34920f0d30527621c6c79d84ed05e209b4295845b03c2134c416886a84db1fb4454826c85e33cec17883090a69158679d81fd0c6a) (ReplayFast.packedGroup 6 0xbbc65b818706ca107465d8359047e4c64095872d04ba406210cc20916ae013c5dd842719762bd412781771536182c6534209809e08642b884ed04122cb45c583590d1d08262768219009e155c2b8827727961bdc1044277987e277c1a7935127963082104c209103209da37bc7a70f161ddc3ab85570fe206449e185d90a564aec07f81fb139d1a3e59f8b2d15ca26f4129870527961fda2abc25504a22b9a276cc1b043110565cf895515cd086620a8219009e0bbc2ab841d8dfa1a7414284ec882b013c1778505084e05dc20a841d167e2cb452b83270e81107626083290dee10743d244c1948a255453c441da156202c20e895508871d7c5cf441d95ce031c587441597de2e2c3fd8ad2809f06f4027415994021be4278815884832cfc5c392ff16fd013e09d804f030e105410c8b57177632dc1ac823f0e5a02fc6538609101a07ec418877d048108fe25a8cae8433061c1b28ec1069e10745f58c3b170e28d40fd8251103205149a887a50f4e33ec3bd82190bde0254737910b087a343c20983af0c12160442c823e883b0d3c76083750f4a20a420e9143165910761a783750f4a20a48eb87a70eae061c20e8b9f139e2f8c48e8d3f1b161cb45e884eb0982025406b85ef0dce086c3338806883b0d3c1ba87a51052475c3bd842b03f60944683872d017e08f2027c177009e0714221404f882a013c5dd8a9b031b09d4653404f882a013c5348a5708562afa027c4150a0a14640278b2d11762e7c5f58329261e1e94948840f215620a408a811317b6202c3fc8601089218143e780c58cd205e4044404f883a141413a8b770a32051c37182510652206402793032522103c3d2818d018a03043038603022620a43fc86690ebe05e47f281eb0d5a3fb220ecb8704a2182c6874415882a1074694813b8e1e04ea20ac41d19762fbc5c58c3f082a0d2c12888190f4e1fec5698177147205149a8821919fe02542f78e3b097a33822abcbef171632ec128834b082a30fc4108ad3103205dc71187a714724d4410c8cff012a17bc7a18a510879107637e869d084e0a140c385330d1e155c20e8948904305940c3842717de2e2c3fdccbb070e344a2edc65308ce176a3fbc4f116d91fd686592308fe72eb45cf896d17d51fc6583891d1351042e0858186841f05141a786cd0652152c6c587a5041e1e6a3f6c3291e821aae3d287a70f261e2c35547eb86920ca41b882110f4d1aae36d86ab21851d063a08b768423051410844c59436051426247bb947228b43dd8a348fa712cc25a8cdc842303fc12f8210898b286c6108c6701fe082412f84c48ec30dbc17487611865131610887a684ef0d3c5f7421b887a10fc1d78413003d08663ab93b502a6131410d42118f161d5c0aa815304f609f42628219042209da3e7c0c301822f6a3e4d34d17f91f0e355923088ef031c23b47b7848a0c8a106c145065203fc10643cb83f620641e592ba8f5b4bf4268cad3190613446d944c7a5fa2b4c6418c3f17de051c10480270f4a131c9b247a393be28b445989f083ef0ba428281f68eff347c9558c788eeb0d3419383750f4a42ac0a381650e8231c489984c7004d1d865f18c7916fe04cc70b8de3004d14161a18505244637220d6c6fd035a04dc53c475f987e09d46154741907e1bda39fca6909921e9437b47379d9a485a0cec6fd086e167c0ce473399064afc5454723987e4afc53c47138bfe217a0cec69d086e4914266819c8e0328e495f899c8df725341ba46c5901a31c234ac60b1449164e3aa90ab25d113b634e86fd10fa07cc2f486c508390b562c98c2a81371bf4469809a826f1a7437e82d5026e1a54276420d89e202749da87590f1a0dec12f827b041a4d4217dc31705f51be65ab809d14011bde94e8375069629a2362c5572425062e0c5818d0f351a8617f82408cd713cc240410182021f0a2aac34b06e7094c1b9436786ce1edc37b85550d1e1a543068daf0c5d195671380268c7b0274727891c804f0d2c12f8027103118d6989930e83c31bf40f045f98eae15da2fbd0bd04fd164e3f8891c8aef13c49c5424983fa06fc12493110569151683a83ed1e2d14d61a085f71a91142e900888a880b10342c98404894f414c7a5841f20c90236299808d0d410e1615c846511b60c6215cc2b9014a00741c2817702f612c463288811432307c37c8c9a870b11941c2817f014a0ae400e84b118ca2acc60f8c9b022e143c193840e870b00740528529070a129a218c11b02322a1216ac6fd0d3a10c4142c53f05090ae623282d506860ae418c44ed8d1e155c20e8dda85ab119418c84ed0dfa1a747fc82d50a6513b6052801d0a1613b2142c6110509142e052801d055212c464d872515650aa6052801d09620aa218cc4650632029400e8c1b094f12c425d8cf488cb029400e84a68633007423280a5003a13b400e80a50632129c2588cf9069e12ec26a8cf50dd2307a276c4b11431129e2588cf688cb12c444044578406007a18cc4b1003a029464d801d014a0aa625d8cf5260a33da104c32706e106b67fc86110c1a17c443e408d9ff2183473b853306da052c36886370c7a21fc1918209011a06b210ec5830d85078634e8615248a226426685e9164e189a0d5c1fb049e087209dc5c305ba18b43178d3b0bd2121c3628645056104063b4883324a1029600e80a50356)))) (q (q (ReplayFast.packedGroup 6 0x1f6c6f483290dfa13420fbcbd1113e273a085c10b004d0566280870f0bde1b643228e8f060a4bcc34e82cb2242066a0abca8b0cde1cda077c5ef0dfa1a7449e887d060a184437985910c49030e06a926a809f24b40554027804e4c14013817b0186295c0278b4d167e2e1c077896d1715030e0139305018503168dc92b28187030c01393c9066e1c5c0bd804f02fe13f436e864101de03144ef8a7918424af461f40c582ae031436d87890f2242ac1bd8675123a2ad20abca3903c2432c36d40ef8e2e13f491d85dd066e1b740f981570c220bac2da862c818b26744b68a348187009c0278bfd2792319c0bd8a8b066e1c5c0bf89f101fe24743aa875921561e3427e923b0dba177432081f324622bb463890ed03822eb2013c04f0186009c5ab8b3f169a26f41a480c50cfa0e4c9e58b7f17162db433b811b01dd03165ab89bd169a0d2459f8b87030e03145c5930f0cde1e9444b84d4818b377c25a8b7e804f030c027802718162ff44ef80c50e1e19f41c993cb00464f0c6198c3f18420c242ec891d043e1d545cf90ab10521f24928871314f1031660589df17fa30ec0c380c50a9619bc3d28829242e145461540c582ca277c5fe8349065230fc3918219173e17642f78251043e1312013c0c3004e28040278c4f018a19f41c993cb195e32ec64e867702360d54077c4f11b1d031601380c3140203fc0a2804f189e097c104832d05d232dc06292bf01b60da465d86cd06aa19bc077917502221ebc3ca81f7042103be6278cb7197619bc1aa86cd04be1a7c6579039081207dc3ca40c5940203fc0a28c4f04be0cb45dd81fb06a24c640c7819115ea031465d86cd0f361d540ac8153193a025410985ef1e85031637e85331ff2086430e8f6c804f0824061804f018a1c3c33e83932796008c9e1865325fa0c1c18283090bd203bc12f820f028a03fc3f58251004e036c14c911b0cce0ab43ca8757263607da013c14525fa2fbc3668026841f28b451c867722de1e8c2ff825110be273a077d2fd13e231e46418c670a222474077875501b6217c41482990bfe3f0c88d40c5865a03141a4825f041e036c110814501fe1fac12086cd03ee0a22120c0c5041e036c1108369257e0d241968d29048245d408886ab06e9090669484b51a3d08861b492bf04be0d240b28a350e02088497f866f0f4a28b43c98da922e9083e12f832d04821fac1288beb041e2fbc3f68ddf25a509061a48a35139e20643d2879321ae28b46ef841b147103160b28c7f13e2031495f873325fa067497f8c7907de12f462d40c5865a374c5d6825126a2319c2f78219018a320a110d30f1471086637e869d0a663fe42cb887c8413030c0c341f7865a1e2c915872083c328e448e8cfe833b27c444f8c66804f03bc106802717a103be5d6887518cd030e60d8343018603bc0bb8b87009e2d3459f8b5714ae18d40ce8b8a81df030c0278177170e2d3459f8b5714ae051c31a93f9171623843b040c5975a220c63840c3809e0ba42828343018a05dc07781e1033a030c991415b9876034461f40c38686030a077c0c5009e0ba428280ef03c2051c0ad8bbb15ea093c9f041e189822a6a0adc9550aae105432a8aec81df03140278c0b15d22e7c53c8dd306520dcc0ad87a4818b013c1a1817701de06740628c3f18162ff46ab8a78818b013c1a1850501de030e0ce832d02ee07dc0f08177065a07dc0618a8b15360d247a0866f0f4a20a476740c3865a25b49948519189e23a4948840f06ea045408987a518e242ac41486010c0a202c3fc80c3089203120fbc7ad1975078665b81ab959e4aac63f40ef809e05dc0778c0b17fa2e7c53c81fb103209443d2898b018e30aa077c04f01de34cc927865d0c9617740cd85b503ee3da431640ef809e1bf40d580ef17d62b3c2f28c7e835732ec5f78251098d03be196804f01de2a2c39f8a9a81df013c4b687f30eea313a027c04f01de1c5c19b835d07064c2c27e923b0bba1082077c04f02f64f240bf80ef167e2cb452b8b6d137a13c42c98d3e81df05fc9e4817b01de2e7c4ef8a7905aa30820add0ab21da30aa077c717066e05fc9e4832d01de064427e841d24761b742ec864102b603fc13f878f0f221de41bd891d03562f420adc17b139e28e44ce824f0d2903be38b833725de05fc9e4817b15ce29143f88755215643b4587404f84322d5c605804f15ea0644196820901de28040ad825d193a247437c84f10eb64b543bc82ff044217649e1415b843203bc1048cb7030e036c396823e81df08645ab8c0b009e2bd40c8820903c221c40bb850505de32dc54d93e1048203bc1a1897702b62604799860f0c26085c2c2861f111d090665d918b195d086610481e104322e2c027824110e209dc0c3425d8e1e14042f792f30f0e1b62120c34f167e0c9c17782410df6241c52b42198412097410c827781b61c3c1b193c3004617742f48ae30612121c96e8298843308640c3425d843208240f0825d187e277c61d81871002036c3968c3284bb013c1778219041207840c380db0e5a097412a89550f7640bc6ae425d963e2c8c4d48801162d0866194820903c2013c43881770a0a0bbc9a784c10432255437d8c3e84331bec59142098412302c10c8a0116ae013c57a81911776093c0fd832d0c7a32749e58209043228045ab8c0b009e2bd40c88bbb03f6) (ReplayFast.packedGroup 6 0xce48ce80b512a604da110c275197d08461888305233907e69e48384835706ac15c81f927922e8a0fcc1ab009a297c5ca8725138a0ae46bd8ba2835707e405282a90356114415481ab0972196c91f8bc883f3029415493c9076906a616f913e814b01341c282711f49023619e8e8e809b05ec026808d0352029460341a9811a01340d480ef181d06a60bd808d009a0c640d484bb181906a69e58c0e82a313ec88084670cc60eb46fb91cf090902360fc804d070a06a40bd84b1097232544688cb2809b02340268983011a01341c293cb1745023625d804d05720234077804d02a207de2588c3682a3023402682bb1881023618c808d009a05440bb89e113ca276c215845f136105460bb89e2811b0c640268151011a4f2c0fb408d985e02342588c3882a305440268211044207de1958c2d03ee310a110c5230d9e052c88084110a02176c22a4211809a30bc622808d865607da026c4bb070a05dc026808d13a205dc0d589d2811b0134046821109622f92108c1ab08a102360268211011a0aec5f84211809a084434c8bc707de2fc2108c04d0a46052c11080fb042208845f880fb03710846367821084432ecc19590fd2141013625d804c8423140410842199a1a116466d41ad867217cc9f7919d0c5e08042c7861a809b06b4046804c84231984958846705664362046c4910119083e107842c809b119410882190099087e090938e84331494368814b2202104c208846711e6200c467806b100e04341574211885a1c0c107c5bb041317ac31741ad835a07e64288384835b0e140d680b506720dbc294919d12a60c5c10081f90b36186a0fdc46b020a479a0fcd3ef0a6e1c7c2d886b50d7631720fbc60915f5078625c84b119ce234469241ad82ee06b44e08a3f085628a20d6d36d070a06b45c88afb0c122dea0d6c1ad1a5a12c41a5825111f603ec0dc865b1ae212e466d41ad903212c43d28829101a342c68a84b90359070e33f92de8373196c91241ad8356234466841ab8e1e14044954049816a17cc024419d869a1f620c7c7030c2a18b20c6d2272052189a0adc43d22160eb43e64145828a25f42a2414587ca0fc41f98f0e800f018c883800681733c5c1ef8f1080a3011c1d9404180f601dc00f402380824f2402080230bf64ac401180410bf60d048938023008224dc1888317016a17ec0ad85011cde10fc05c84df1c7620ec0a287d300a2346a0adc0230082055e280883b1092061a0a2c14b125e05140ff8478828b03e441e81748083008c9c68040826f0c4410089648217165c0cd404180461d7402040b18016043a020c0230162256c0c3865111fe010449481fd0682052c42f80db06d2250c3078dc7049214d412d40c9822225c2058c0c901622eec64e8c4f021628042788c0b189e042c50080230be2097c1a88341026e32ec36680ff065e051496a8155031e1d540fc822e826f008c2f883410dfa1cbc190410b804622ac0bb8d97196e082454d40b18192008c0588bfd0be2042c9e18c2113be13c401185f117fa0d043678c3b035630fc0688801037229e4619809509fa052c2918467108208ca085c0231156365c0ad818c8163008c498802309fa0e5c32088530dfa03246e980b1026e0c9c9e087a50f4e20a43c5810b0db628d42648a3882171b1464140b18be202c44498c05046203ec0ce40c98046055c0648bbb1816327454d81770e5e280465d8ca709e2450469f40c982ae0634085834f026e06b44ef854b0f4a032461541ad869e04dc1a793c10f4a20a44068a25084a33aa085c1570046070c1a5810b035a30fa0e1c02317de1cbc534410b82ae06340d5810b19fd06ae26e8022831b008c2f881770162224c6cb86e514f208c407d934f0339055e0b281571776061c0118d970319055e0b281ab030e1b8c1a680230be202c444986e5046203ec320818f02ae110a0d5c34d0b4a008c2f880b11126365c372823101f630fc0cec641031e055e19385f706e904de5e889cf084a2e7a085c4251471009e06386a08047009c428802281a742ac17d880b038602fc05580fd003d026e9e481868047009ca0b8027067a026c38780228137026c5ab802711b6034c92f8a5717162e1c5a6866f069e05dc4de854b0f4a20a476240d381362d5c5c3802711b62e2c5b6833d04ca042c0bb89bd09e220043fe8b7f01f61cb427e866108ce34dc24282a301a6035c881409b81361c3c013833d0045026e01394170136009c0ab808d1976327465b8137189e0d5433781771402443c48e41378136009c0ab808d197632740bb8a01026e1cb406d8ca7123a45045dd4137813608fc65b408d8dfa04dc046409b804e06743ed408d867a3fe404d8611011906760ab817703560d3c0fb8211065206ac1a783750f4a20a40bb819d0cde485c28a81e083ef055c0d5834f02ee07ec0fb80db0e5a083c108ccfb113e28d2107c34f06520dd43d287a710521d5c8eb8cf3123a28b20fdc42b069e0786512889f19d506ae0bb86fd03f6078497e834b0eae2fbc3d3837904aa06f4591415782ae042c6278cb7153606ac104c0d1197506ae46d8026831b063465d4157804e042c0ab82091bd206741948375035603443d3899d26de2ad2104cde90fb607ee37e8cff113e28e20abc10b03f637a4194837503561e9441481571052475c3718329004e1f843bf41fb804e)) (q (ReplayFast.packedGroup 6 0x1261ab850f028e02941c2801d02fe02cc0ac86cd04ea12c46bd8cab1a1630bc4ae8467064e10a495587a5081e4a449ab8c75022a044c3038603018208ec3cd826100922dec0bc83550bb239bc4914049870a02cc2f980bb016e0124081891501a505660bf83570a1e02941c2801d02b235ec622832712964d5a0acc0b31ac233020a4c0b303ed00d6052801d14fe2a8401a84d4821307e44d0406ba60a2b5a00ec053021200740358525009a053c95f86150cce06ec1c284b109c6036c098839d23120444862814902ce0d020a4d27f17f501ae084839714fa12c41cb806b070a05642878109003a052461b8939089e462411c8c0080d704240d5806b072e29f2035c1bb072e12c41c28109029230dc2908c2f070e2d044998049042202ec6c481a50f6a07fc035830283770e5c0acc109003a303a0a4ca7d0e4a278a084c1bb070a1c0c107810903760e140ac84b102ee02cc0e7832702920a140e58acb047231f20e7c1bb070a073c0a4c6830a420524368846722021284208841300d63504181859926e250620e7c1bb08b6073a0ddc397037507de89b841303ed06ee0dd84bb0dbe007425d8cbd064e143ca0a8239253a348464287a5089e0a0a0fbd29907460bf402088c706050786424822b067d073e00e82f0837706ec25d81e1147612c426a8d2106960d245f8844f190906ee00e8dee82133e9400ec01d00a61c2c1b0838504da09dc1bc81bb1f41007602981f902f61c2c00e897303ee1c2c30a92450a0e10dc3338973070a12c431585eb0bbe2264565838b097631ea00ec4b10e160424803801d039d082632382410b050076919801d0dc216fc104400981ca0022108c9630422012449981a512c90b9612a88a703220be419e4167815e059a0ddc2e50b8644ec316859b235a157c0dd800b03a90f2e1dc8e6e876b170405987c7074644dc1478061121245da1ccc0b31ac229f21cbc0ef07090e4e9e58a0486f735ec1c242858e06396c3638685050a1834737858324260ee21bcc5f3227601221a8c90117820d4462a4221844232a21b9c3270aa908fe33b823e86ab09441e5421b89f6086a19ec3310c790cb69e585a2864b4dcc1854037806e4ab2190c049266509fe056827e850b151c14240a584e60292187c14d11dd0ab62a7808885530c242e342778e06185421b867b04ed0a963aa8757050e4eaa14cc4e1051309340e4830c850f42ac4148836850742ac5f890ed1a290a06088840e84e30d3c56242698fca428c46b423f90e61f9210fca8f15b21f9456542198e0649120fdc525029d079614b828683c313bc51d40cf86c607f40a4876c80a70e1413880cf279209cc0528f3b00a609cc0528f3b2792024c0f281e107460aa402088c683cb12ec25c8ce2819f033c7d241e188d6257a053c0d90c61024e10180d50826029c04941cb8a1221820dfc4d9099a02bc11f40f584ca16b40f3829c819f0e1413980a509ca0e1413980a509f60a2432d8369029603d416b82e301b6078419e80cf271e05d415c84d709b6072c24088f30506473c18692dd0d6e1ae4122862c819f052c1b4865b05c60b5c06d81e1067a0a04914831f26d6441406781cb01d205cc09a842f08e904d627d93d727be0dcc21c40f584e60294144865b01ea0a940fd80db06aa000409a938f037e0ab209ac0db037a196c034813508d604140a582a103ca03a40b9931c81eb09cc05284fb05121ba479d873d0cb60da40a580db03c20a6410f80f502ea135c47993d726e60e8c70d824d1eea17fc270826925ba3744192830f096212e410c8afb191d0c3e333830f0c4223e2187c559061e12ac57884ad26be2c7207ac273014a0a241b4865b01b60a6410f873d03c203d491483090642386c14f832d1ad50dce23483b886cb142c9008add22790a3e1d18402850313ec140828f036e1d2c40e8484867b13ec1d7810d16064aa4242430f89622bf210fc0db043e071c156c33d003d0a6627d83af021a06c41878365090a11a414c41e183c20d020fdc65b06d2052c29188d103f6000406e82ad22010d961d7810d241e11021aecfdd091a42021aac5c300fe4a2c2054343868636fc78e4343a096371477f434181b60da48ba81290246211419ec0ab01f90cb60d68e0f062e09a4752824c86430c5c18482fe861f0c5c18492b685ff4e1c70742fb86d2052c0fe8d69067213fc09842d5a0924a847bc428989620a22165c03b10290ae622b9208855f0814126428982f60a22154d29903c20aa2156c41310890aa6082801e85470ccc40d4289870a09cc052828902120cf42f791a90cbe1934270886d0c5216541cc428981b60da48ba872d0252048c05580fd01d2211403c803b00720bb42a8920884ff07f419c8770847f03a401e843a81fb080c07e41e188ce4aba0d6c5430a7e1a92052c4b10149054619d9418826f02d43cf40a5814a04dc0fc81090e360b8425c865b22b6336209bc1ab014a08fc00e81372792054425d81e104ea34520a8c4fb08ce0b8438d865b23e206b49cd86cb0b861d2a09bc01d06661b441b0870b0a421e8489f81370dc217ac317856f09ce05420f0c4bb03c234b211fc0a5047e1c6c00e82e10666226c187821112d6196c70785c30d9509de315862d049316c41dc423f814a013411f42418772427211fc01d2792230a0d4c333035108be7e384a2826f) (q (ReplayFast.packedGroup 6 0x148c06d80d721e102b619c83230b5216ac056830720450cc685590ed0355008e1c381aa803b00740114319803a4ca218ac01d25f9057600e815c861b00745f64303803a1172180c01d1a4d0bf600e8cfc85f3007451b42f7803a118a178c01d08c10aa600e84be854b00744f84299803a316a147c01d19010a1600e8cd485070074563427d803a28b213bc01d1a39098600e8aa884bb007453c4241803a32e2115c01d1921084600e8c0a841f007461e4209803a30fa103c01d171107fe00e8b2083f300744de41f7803a28020f9c01d1471073e00e8a0e839700744ef41bb803a26a20d5c01d1a21069600e8a2482f30074568416d803a337a0b3c01d1a55056600e8b8a82af00746704155803a33720a1c01d182904ae38a8530821314641a68117255644cc17992888207460c24140d59f5e3ee41ea8fb28183030464a84b31966007465c80c1192a13cc25e8d391979034e34986188183007465c80c101a632cc06a81091981034e00e8103197234e406940d5803a0d6c65585171972034c2e081810b9628143b187670ed21d5c398883301aa2efc0638609235e05b43338c531da6303c69f84c30916114a06ac7190b822b7c051831481a7007465c81091982040c6558cbd01a628140958cb30a36158c233892304ea03443a887550f122efc6298157028602fc07180e501aa351c333919f12360eac206847d08fe1714311864101f60114086815482870d8c14c801d1972146c348919f26f20444607832f01fe054c415814282af040c2de83a9250e103423e847f00f601fc07386410cc61d3c07d815595ee303c118923116b50526270830d049904ae65e810923163302084c01d10ae32e2081c01d09e632e2069c01d030232e2060c17d153d02ee36986d5033502be1b5901c814b223c10a82171e65014e00e89a912aa26f2026d015256501263768207100500d633f8808804b350c00ec053009a05ec01a8385009a02949e484b1009213bc012801d14fa311461b8b410a1e0cc461782a502aa03ec94c80ba80d70ee40cd85bb0c51013601a838500d6036c012804d068202bc074803700f617bc05dc4b9183101362588385186e09742b04049804a013402489e2814b02d46b94049804a01341c2803504ba12ec4f04025814a13bc024801d097612e493c80ff0eae1e9c05d802519ce3344286930f054a32540bd8aac804b0e1427d87570f4e1d643c6801d074604dc91f925d0c82009498782090a1a32f468a817b054a2b52012cd2d172200949188b24817712c41c28d2119b21704059d0b7051d02960248385009a12c425d84b9146228ec50984fb247e0e8c05282088153177c84e40a5878216da024c1f9014a02a42779315006a0e1412e8048815300d41c284b104ba0e1402684bb097228bc1f78a10814b0e1401a80a509de0cbc258927901fe12e43ac878d0152135417b827d0c82097425d801d274648fc69140a9803a25e464b8d5119690296026801d063212c425d84b9146628f46a88a14813707cc909406b9f4a013600e831900a6013425884b91af630dc0a48c18809b05dc00e831909620dec0268acb029212e4556404d809a0c9c00e8319006a143c1a6929d26ae1e9405f80a9016603a4035805f0606506418282a880d7007418c8d7b00d605242c4406b803a0c646bd804d282a3492026c17f06f6007418c804d076a12e464a404d86f637ba024c01d063212ec25c935507de324a01ac09b00d600d402680490182029498787a70eae49e44e9806b006a013406080a5261e1e9c3ab92790092007405d8318814b0304024806b006a01346f284b1014a19f45df40c1809201ac01a804d003a12c45e08be913aa13bc26a8bb3097604ac5f9868b266d02965dc89cd069e2282035c03502f6007418c806b06b2143401a804d00920294193930f25221e943d385ff0c1220a43ab86e724f2199c51484b11446148c9e585ef07de289c25789ed0e5a04ac06b926f016f43dc31440a5803a0c6425884bb014a2034416875724f20e4c50140a5994a2464654409b82f600d2035c03502f6007401a804d009212c403584d30f4e1d5c93c8a33147e19f4226406b803a0c6466084bb279632fa024c177006b00740248035035601ac4c7927909761d5c53587a7085229849828a6c80d7012401a83851af629b201ac049014a0e1401a8a7d09764f2c53d403580d600d42868049003a026c05b832708521e9c94887570c12227204dc06b006a01241c293c90212026c56140b793262a5c04dd14124f101ae052804900d60e641c2406b806a1434024838500d605fc180406b864e4a443048d7b158500d6024801d15b2012400e837b134613bc01a84bb00d5012604d80490356143c05b84ef0e4a49e425d82a5176e2f749828bde816f01241c280b713a602ee25889cd27960fbc9c440b780920e1425880b7029235ec9ae40b7870a35ec5f3409b809200745fa8049003a0dec4ea872503f22f02024c0a5070a012404d82750e4a02dc6558c2f24f212ec3aa8d15105212e438d923510ca334205bc725003a4f249e584bb0441026e02480a5003a026c6229279117e1d5204dc4b106ae02941c2801d013619f41f793a2813713bc00e8c3909aa12ec65a93051a45012602480b704ea28a41c28529013502de0248385003a14a451f93c9140e055c4e183871455) (ReplayFast.packedGroup 6 0x19d43b4883301560c0433791af035502ae2e1865b1d3a18b2011c0a702ca0074060828f022e02ac065817f03120b8c0ca830d031a008a0cac01d0c2a235410c843703560d1c13b8133093205b41db8fd083130d2400e81ff031209dc2e5876521561e5c3d2819504a609541868389040d065608b8349003a07841b8830d05e612da0c4c01d03fe25cc1868189035505fe065801d051e03040bf8166831b0e840c3417f8cea42ac3d28117069200741ba90111d060ca413b85ff040e433c4b740cb803a0a3c18080cb01a2059a065c01d0602032c4b9805a81970074060830d02fe1e9440c80cb040e0caca0882f88313094c11e40cb803a032c060417f803a0cc2065c01d061a0a3c1a480f481570074060820f051e097c08b834901964f0405587a526860c32065c01d0182083c193828f2556059a053c0a7003a030414780cb06021c0c0b392ab20220cac193827705f246d410740cb803a0a3c05380c10d4e1c7c055830d0196008e011820681970074060828f0d4e1c7c055830d0692032c07ac7850355032e00e832b064e0be4a08820e8157007405583270652083c1e381ae8157007411c85170355029e38587170e36059c052c28f01a20c0204ec03d1de901ce18d843118c900ee0c2801d007606f40ff406580b60c0201dc01d02fe0be4055820f007603fc03281e7038e0b041c78073040e0cd40fe82c680e7075c1059227205240bc8c281b301963cac10b8fa680cb02ac00e820f02fe0be40bd817900760b3c0e482c100ca081c0c88fc1023209dc348837b01ce0e2c79983b9013a0bf2032c03b0582071c19a81fd045a2bfc16380e7031238a202dc4b504ed00ee0c2803b05b6007418082d90156083c1af817b02fe0e041be817905f210dc07f832f02ce12d413b806500e6081c15f8195056e029405385ff048a48840a9891d012a0bf4002805b109a0ee202dc00500b61eda053c01d041e0934102862b003a07fc103832f01fe18b42b585c90bfa48fc8cf86410fea3392052c35f014e092c12191b70c5618b4426856b033501ce0e4836303fa0cd457f884d03e20af201bc0e7006e3562032c03b05b602ac916403b830a00740bf82f900761c2c0c2801d02ce05ec0c2801d00761c6c0de806502f20cbc05593350eaa03fc69f815309e2025417e8d7306424cd43c4820703fe0c040c880ff0f864002032c185003a02ac107403b830a007401d81bd015620e40c6820f003a081c96881fe807702ac1b18065107206141c18337037a092c0ff820700764b44107403b807606ca032c1c706fe061400e817f0156019400780a5041e187c0de824b03fe188401d83d7007201ca01dd185007603a2065d03720ce076c0ef8ffd00763c1a052c2b50c3e431a032c17f01560194135810f037a029415a8acc814b061400e81b3041e187c052807380e6081a052c621041101ce073838b037603fc052889480cb01940c2801d02f617fc1b1817f01560b440de824b048a04448c18323109a1b440f387ff03ca01cc06580f501ce08261eb81fe83cb0974741820881eb0ac414e40ab86c622d4199826505a625140c2801d015606f40e381e5048a03d4111862103fe0f5c0738005236e2134331825a83cb07940e4829f086507961678397037a071c0558185003a25141698333116a0d8c12280f5044618dc31081ff05620f5c27080e700721efc0f2829d80b6081a07ac1bd038e099414e87d701e902ae055859f06660b4c0e3839281570ccc169874d015610cc0e381c9071e1a1c122829f84ca0b4c0e3833306c60a7c0e3817b06c6030c8bd810d12350e5e16981c706660d8c06181c907264e3c3ea439384ca0d8c14fc0ab0e9a0a7c8dd838f0c9e15721c5c0e7014a4f8217ac18d20623ddc224808883c349144b98437099a09dc333819d05e60cac19491f505f2081c0f0828e847b0d3418680c721da1d9c855877d0f4a4b9417a823c870b17fc30a816710aa06aa064c369019245d217bc41f104e402417b40478832156c02393d286f73f0409f8ef286f33f4409f8f0086db05540ab866f05310d662fa85e284432a741108bbc86af3f4c09f8f0286833c6c2238ede817302e41f983f107b23c4a05cc0b907ee0f8483e41dd89260d047fb81dd20ad0d061ee8e56867f04644ff431b8862045c559409b8136066a15dc31d10810a6e1958888852b0cac721427b8cda086e1a78e86840307440bb82f883f305dc0e741af803a081a0a7c0d7131a05f40fc41038cce0fe206bc0d7136a07e42798103137e34e44dd8119275e1d943cb814f243e333414a89b10cce430c4d9414fa6da390a081c0d7136a0d340fc810326da390c1ba89bb0f4a146c233892310ae270a081c0d7136a07e438a87db13624bdc2b189c325fe26ea06bc18503f102b677481411f2502ae18d81e70535012612f80ff04f501162918045029e3892022c36d0a46035c0ba8123025205dc19f8ff901561e744888ded043601144a981af0af6040a022c0ab12221e7419f8ff906da148c06b81750d1a04a415d86d1003a052c40180490402211405685d7008a19949cf421ba20615f402440ab86da148c06b81750252048c1a086930d1a0d5c05583b904350d5e00e82fc868305ec0bb834086ab007417c4341803a0be410384f1013a090446e828e867f1854712433d8ade15d431740d786da))))) (q (q (q (ReplayFast.packedGroup 6 0x2bc8ec80d7043209444e340df815e03dc4fc80df00d2034c4ca8a13039e022c50891d901ae095409d89a481bf284c0e7808b1422487c4eb80f713f20c9c06992ab132902be0e780df01a6265450981cf0116284490f89d7064e06743e58a0c8117073c04580fd141a02bc8c58a1481fb284c05581ce815f073c0458a13039e06d44fc86ff069a03f44eb93c1282a1e945068793200e01a412f811712d2199c9a180af138d03f650981cf0dfe1f6a07bc185039d037e0c289f881bb144413d40d382fa073a045c17d132901a662f808b188e0a640be8a8300d2476446f8b45174e0e1c62b40698116311c14c818113d20cac0be8a8318c21464034408b830a0a62034c0691c86086c0818c5880d32a0c28c8280809b03440cb92aa808b034c807804d081a03dc02283a90175011615f900f01a60134205811f0252125c24d840d00d203dc0e981e303aa011406e919121d204bc00c8181030a037c174808b01d2091c12188e30b51022e8e380bd011635d206fc01903c6037c07491c7017a022c39c810909e624b2045c08b08e64f4a06fcf3f0d5103760be8045857e403c069804d0816047c09484970936103403480f703aa01141d383a5238e0acc06f812308f2037407e40df857e047c24f849b00d2074c0ea90eb21d204bc06f8503125a058c208837d0676066c174863f117a1af479f862a81bf037c45e411f8296464448f4109882e174c15740458252403c069804d0816126c20680f7057e01a40ea804502ee43ac097810901d2057c4969111011618a2084cf3f048e090c1918161125a0c3c2e78628808b403c069804d081603dc15f806903aa011407480db1b0a037e12180de808b0074094900f01a60134205849f081a03dc15f806903aa011408880950f0604248be817b01b611e4935860f0752096c9bc820f04820c544b88d8b0549042615f806921d604bc00c80bd03fa037e0c3837d27060c8a026c0d3201e04c402640cba7ea0eca026d1a1057e01240be80cb057e01a402281290222037c333849d023e0424541804d18c1042612c87990f2e1da43d4810906a64acc0b4851719a5042627985310702074454940cb857e01a407b81d303c6011409481110212464409780df0032199c24e811f0286265450a80cb13d1050e0c184f90a621adc17492fb0ce5047e13081570532032e28c80ca821305f40fc40f781a60114094900f057e01a495285a10b3e02e406f85230469037e088812f01ee1284283851b04c2055c14c831922661d943cb825905560db412f814305c2042411540d38252403c15f806903d207348fb822701a634f426684db0a36148c816919121d2465c114811f01be1ec417640df803a0d7c06f83a324a9047e17584810d7a028a069c4670251011609482bf00d2148408f80d31b62011208fc52100d2389411780f7025d011609482bf008a047a098d1a1017101160be8044823f047c15f806902520dac09886d1232243a40978019029a03dc0a882430b52169c14693d3030d0546368836b01be053400c852102a6061c0a885a701d208140af830e82a7148436880e9030202f48e384f508fd04c629082bf06c20b7c6e180d3044d047e094811f0a420afc1b08dc30da201a41c0837d24821bd479f82450c2e0b2499f8803064646443df411f857e047c1744129a16e04a415f813111be0122098c129057e3894099411fa01e0afc03487030c5a063c08f4129a01e04c42058129057e04440a982bf22f1054e1428299047e055a098d00f057e01a40f48feb1ee6073409991f71ade053407b813102fa100c00e885f0c520c7c0cf8173056504a680782bf079e02e40f48d6e821b15e43f3847308220eca064c5950a7e15247c090650c5e18b4834876f02ba416a055c715254d024604882110656072a048c327065e07da032c4cb09c225ba024c01d0035009e04883228037009c120801b02f20194024827702ee02ac0b380c905f2200418085ff068e12cc0b640c9851e494441787971e7102ae73b8e24814f12d418040a58bfe21a2024c01b02f205dc00d817900ca009c120828f05f20cac0228167014e04440b8812902de048c052810d009207fc15c9209015607f41034049846e04440eb80c90092083a086c241060219bc93f40c98382170c86782e302921964365404986560d2407f825f05561e543cb87570f161ea40a9890b0092159c1b840ab8692095445387eb05fa083c08681b8814f148c05280db0fd102960d581670a2a0904195849506190196013801b02f202940b38045004e006c0bc80a502ce1c0c03240a5851e090405282770a2219dc98382f304350296371871f051e0904052866702ee06ac28a8523051e090417c832b25221824233830d0942036c06487dd0ed6083a052c1ab0a2a485c41a87350401009e00d801d02f605e2011d3170db5006e0538023003a0a3c00d801d041e097c08b83530356145c944913280370074147811706a6006c05281670356145c89987670eca1df43cb862d0bfe18541868027096d029600e83530a3219d43b48833014a199c337830105c21b22052c6eb0bfe18b200dc01d01560b84180828f014a059c25e816d0b7a05fc333867100361b8413b417f803a045c0d585170197375489940a5803a0292055c0ab06664b3484a40ab803a0a3c1a982df054606a418681670a32) (ReplayFast.packedGroup 6 0x3e04029906902ba42dc82d4053803a1c7c7c0903b20ca014c0748f0925c207fc0ec900280a7039c8e08fe11e96414c6af905a808305f4032402582fa01940be801d01b600bc1ce817b00361c7c02080e703fe0094317880f068500960be817b02ee036c017839d0036010401282fb06d205d403484d7231a007438f84cd038e0724029806b029216f49d3406982fa00740bd817701b600bc1ce801b0082009417d871f06d205d426d814b007e071c0e4938f00a6007c34d8203239e3f12029c507003a4de433382c1011a40ea020c17d0036036c017801d060200941b4817509b2135c0748d6d00a600d4082804080a746340208035897a013200dc36901b600bc0ba84d7006a099c06d8369005e05d426c801b1ada014c01a82fb09ae022c309860f01d2017c00f82cb007201e40348f750b064daa034c2d70aca0a8201ac17d006a01960de8048806b05f4024836901b605f4017817500a6006c07484d7003a083c0ff803500ca1afc44382068037014c1b480db005e05d428384d7073a05dc0bd817d003a025403480c300e2083c00d8167037a0d3c0ff829b04aa02bc0d74071812206940f9827d039601c413485ff054a06f487182f5037606440a740c382fa05ec05cc01d018102be03280358c8e00d2034c0e700a60da406d802f02ea135c0be82fb0116183c02482d70c6642dc24385bb067a01a2045c24d0c5a0d1c18b83090b8616c42dd81490c92384c8d282fe8107102c041407183ee4a440f9405382fa01241b480db005e072485b807100a619fc3588149037a0da406d8175099a135c045408d83fe090412a936d04360562035c093037e007a029c02f126a0da406d817d039201c485b81c7037a05d426d84cd09ae05dc0bd801d029602341a28053012606fc00f826b25ba46dc3db806a811b01c4871860f0b0600d40a4808b88fa0ea404e808381720132038c5bb0d8234c40a4405382fa05ec017893502ee02441b480db02ea133426b801d0482014c1c2862880a7174494385fc805f05dc0bd817d003a036c1b480af024e0b14017804d204e01c42c082cb010606f40e482bf059e4b740a485bb03620ec432b83650afe46cc29d80d50482083c07f8052810702bc017902700e21604026817d09c605ec00e871f127d01c60268121024e05f400e80db06d2003406181bd232e0afc07482b503fe02340388f090c420772017c0af024e138c1b483cf0116020c061860f0c263dbc15f82cf005e17046e0402f82f605f400e80db046e1c7c017408b815e0484093858100820eac931402582f605f400e808b05da0092057c17d0091009638f8025256900be832906d1f02416c2c6802e811b501c40f80688117036c0fd90c5073901a62038365009b01340348c95009a01a4115808b25ee325a045c04d00d23254057808d00d201340458a93026204a2057c069009a037c64a408b809a01a40be822a80d30614081404d809a040c091808d02a6047c0a881430206060404586ff0fb6034c8ec80ef083a01a409d87eb015e2e5a08fc10309ee013408f851b0255054e0a18103030242cc0be81530e12158c556819d19b105461a581568287050c0a880d302aa2f220abc0d302060d340be8a6282ab040c0a987090a3a1b44046825104a62d94580815500d2057c0ab862d014a18bc3088cc90bb217b429d8cd10006058440186ef0c7633640be8aad27f230642798339057637420b0c1030302022c384851d0a661bd4556831121da1d8c3ab88f10aee025485f80ff1831055e081870902be0604045851d02ae14cc37a86f119a22ab418283110c3a43b48ce82330ec6332404a85f882bf1784306862a82af16fc0468803096a33620aac7090a3a0d9a0a9c04d19cd0546026810302471c64091884f0205050e06f80d3009a040c04691d9028601a420e8b6704a22f2a0a1c1030e2a05f4069804d027609445e58a6311b6158c5cb93f9178904ee081871523b205f40268a4f16ce236c2b18b3727f22d82069c10311be013467380d30205048e2b1811e81a702ac08f40a58be618ba026c10301a60cac09d80a50a32013406f808d02061c548ec834f2316048c948889f0bfe33142f7862a82770134098c0ab0205029602680df011a040c38a91d902fa293c19480dd0ac62a9a026c13b009a040c0c081030a361c34045404d8276040c0be81310e32336408c804d1d060294580413b820605f45564131955a02348c58cd88253462c647410983020072081c01d02d902360aa8ce30e2a158c0aa8ce30e2a023455581031926335c3ed9415182d040e0c28154811b05f40aa404d809a023400e81810e22487c045832b275a390c3d38c130eee1e2c8a7920701fe17642958b60811b33640b681031c850136026810919c5013600e836f03ae0d6c28c81810e2a4764045804d02460cac4488069114e390c2078667198a0444747808d060e0c14963412396c2462c5b1411f99b6047c0458123192e055c14a8d66824706140ab411f8302055a084ccd902da19b4288821b0207060485940fd899e4f6206bc51b11c9035606b80d481ef05f400e40df803a194c38780f701be1b0c90186ca81ef0cb406f87cb216e102a06fc5c10659035e06b8fb507a23ec206bc3db07ce3eb2069c181011502be59b88751821022e06989951426073c0458a1101be285428e81b513f2)) (q (ReplayFast.packedGroup 6 0x192028c11f102e020a013cd2f0092039c0a08167000201440c8815303fe07542dc81df03fa119c01c918301e21f8c14b92fb059a246c002802682a716440ef4051806a012e0d58d208027004c02590f680270f140008467036a06bc09184e900260ecc028800b02e9050e083843d0876188c26c8170815f078c0b3804d036a39ac73681ff03be07540fe84670b7200e407884a90fc60b34057404d8396013208fc153023e050a0a9c1530252030c8384153a0ea049c83e41438286054c8374175835e05d4091800d11ed05de2b9817683ff119c0fc40f583fe04a407a41ffa0a2049c82a412b825604a4061903c82574104093903e802f04ac00b417b82f6005a0dfc1bf002d05fe0bf801683fb4f7400b41b38366005a0c4c189002d07ee821801682eb05d400b41f9911a005a09cc139002d01b6036801681fb03f400b40cb8196005a055c0ab002d011e023801681af035c00b41f78d66005a0f9c3f9002d07c68f9801683d723d400b41e995be005a0f2c8c9002d078e2b1801683c31cac00b41df8d12005a0eec553002d07562ad801683a34f4c00b41cfa34e005a0e6d3db002d07263d98016836b146c00b41af89e6005a0d5c715002d06463848016830b147400b41818e32005a0bec51f002d05e638e801682e314c400b41678a5e005a0a0c52d002d041e27a801681eb030c82740e1836a005a06dc0170a36158c35a80b6819f061400b40b9a7e6005a053c17d002d016e00b83cb119501260c08016807700ec7738eee8077050409f8f98805b3a9430f8824803b3f54246905a802f012406d801d002e00b401d805a802f00b400b8697014d016e0bc8167061a09d40d5402d8172005e1b7802d01b600740bc834d0092005c0d7832902e203d4227830c802f0dbc024805b01b600740bc834d002e5044186820f039203d2025c00b102500b6024801d0182059c0d581d106aa00b4025827701b605e413a830d019e06f408381af03fe1c7c19482552092215422493028097007406d817923164044180804b051d00b6024801d0356059c06d8179039a007410781c903a20d540b380db02f20304016885d01c100b600e820f018207240d580db02f2073c0ff8017035e09540c8830b0059073e16e81ce83a3036ca0641cf803a09d4070830c839b09d418640db81b60122095c4f70255072e0a5812901863c2a091c1cb1d42048c6a741cb8296047c6a9418d9fb6123c843417b89ea100429880e709b243720bbcd3b0319036e0bd80db02ee016a06dc17b02ee007400d80db04820d5419581ab10aa182418640db803a059a053c01d04ee012412080db014d02be01380ae83930c9c12041bf89ea47fa027c435009d01360268f0d028a41ba026c04d024e3c420ddca99022e31320d4c05108ea004e29f81a9002643ba0dcc0530c4610f20dbc327033906d60c0899e804f009c27441b1868a1dca0d4c541075a105a0d3c32b0652053a0c3ce33275905c60bc8e4304ed016e0c3801d25ce0c04452805a82c711142238f7e82c33f3c246904482b3162c222815882734f4c09c866a82af055c77e81452081055e094814b1df500b60168ef102ae04fc7df4159836205620abc0451fc900b67f2802d008a3efa016c157034e00b41fe8fe908023fb42c381b502c602220abc1571fca069c01684011fda1abc3568fef1fe211ec1618f9b027a3efa0abc1a7005a0ff47f484011fda161c0da81570f8a1f7c0b081a71fca1a9c7f9838100fe0bb20b1c81102e21f12016c1a700fe06a40d3802d07fe3fb43578fef1fe61ab47f88fe507923efc09e8f9b0d4e47ba016cfe9005a1634902402d9fd2039c7f380891e62107c01681a702ae1f04868816282af06d404481a702ae111c0728f6283533f9c0da8089034e03940738f631e62107c02b8fe903521ee40b8c7df02c1015e02b844702e205520dac4890011069e0d38fe9025202220d3c0890186047c7f381a71fd906ce07e9042836345640b64171a2b205c20d4c3fd0e923f9c4138fec834b03ec3d8419784ca0ce49df81fd04fe3cd41b181b7045906561958d86831f07a40f58082831b1b2c364810b0c59062638d8adf0d6644bc2e68391021718dc085418399ca33b20bfc03d019505d627985ae805f0ab4094802e82e70ce41194171879e0c0a0b6c3cf05e1058e1e7839a82c30f3c154415f879e0efa0acc3cf0779055e1e7914682ab0f3c1dd404d87da01320a9c3eb009905461f4804c82970fcc0264149896601320a2c3e10099050e1ef804c82770f74026413187b60132094c3d90099049e1e9804c82470fdc026412187ea013208fc3f1009904161f382f682072ecc1a840ef91460072070c35b0df5036e383826c81ab0d2410640d3a26a4f1402940c9819209f40be899a819305dc0c08282816315bc0284015802a02c2061c3e5009902de8cf846715b502be2ea84e8815b04949c740918e8e1a4431c925b0826246a036c5a100da0f3200cc019021d023600780150101022e15a8db680f3476400e4071815a04f409f8ee080cb019409e81411dd901a600c801501c101967cb813f1dc9014e0a2840d0099010685a80b6805f3d140178f37042a3d42017c213042e404a012c46d0771008e0118ecb1b1d006e00d80db02fa1cb4024401b82f605f400e80db005e0e7400d871f004a010417780c920ca) (q (ReplayFast.packedGroup 6 0x124514854b0f4a248c0538ac2803300fc00c80bc805f42ac41485cb246a32d2009c5c1002500b62248f7a805711142258f7c804f0644011400d83020034011c18503e10036006802705ba008a013c181225e17040bb81f6804706040f1800d0046037c06080310056009c0c0912f0ae6003416b81e9014e0cac01680a701be349456c8513069a00ba018c02b001a07a42ff80a70046037c0608031159614644e44031801a029c0f482d7030244bc013857301be008c01580c1065600b41a78511005e29240188a6d04a60dcc38287a709e21d5c0f88ce5157100c62e081811a76028c2c1402f81fe17040c0811927a21d4c275806f02e201b4041402d81be30dc53e8aeb033a070c12984e1174500ae0c0912f004e15cc00682d703d20124053802301be070c27080c11342278c4d68a3113a6094c0db4027801a06042e08d3b03c21a2c243833d0b39008e0c082db225e07dc2b98188801b06040f1800c80432b6428b8d18801b060407e85c1004606b4053804903d234ec08590e1001a0082011c02301be033c060402383c217040c0836f03d234ec364865b043a0b9c2cc8912801b060407e85c101be033c0f480a50bfe003401580c10cf200b46928d0515b228fc08c93af09e2008c3b18027188900b6018802d005e04042788cf6806328c408089a0805f00b408b86750202008c3b18cf7186e009e3ab802711e100b655c8acb24a245bc416825f035e1d5c53e81a511e100360c085c1014a07a42ff80cf01be0034635402781f6009a015c18103c5003607e80c1151e27d4644867909e200343aa88f11a7e03ec6008027835e1ec2006c519215620a41f181691b72003463e402181be060489781e9033e153435186a50ae60782008c32b1475003e0d380dc801b044433380d6801706d40b84007878a06d40d480cb001a002c87780cd0a7e11cc0234005800e001400781490042205c7b5913501ce00bc118803927862e0a007c021000a00f4018800f028206140098041002207140de8a908023003c0a080130c5a001c00280a7001e135c0c2814101ce39bc0208075004215d400980e5005a1b24013806b00221382013c013001e0504003800501ce17fc0538133226a07740138fdb1fba04c47ef40278292003c0c280cf0206001c02480a70376009c015404180420274002402d805a1a7a01cc149006a2e02015c11b13dd009e19583750f4a20a410f92351a49007e5ba8b5510aa2e1200dc32b081d004e0108005007a009a007c1c90096001e2338021000a00f402f8081000e06f400d800f21d207048fe81fa801f0084002803d00be020400381bd0382006c0da817f020e024c00f800108de24b420891fd017207ec3f38138800f0014010803d00be02040da8467045e128c0e291fc800b001c010800501d2407c0078083226218a2007c007278a003c026401184de04cc34f80f908f611c2007c04b000f008400280e9035e407c02180950092029c06781b508ce078c00080070ade204c05b80db0c42471c21780b50b220794189814d063a1fbc02787e7010e0e7c0e880fb020600d411081a70022003c0ca899e80232ebc5a78c730856321a007d2ab032a28f2003c0010106048c8e38012800b00840718007202e019c002801321ee1ef40da80010055001e01080a70022003c02885f300a2176400180a7008201a402480e301060044010800f0072001c1d7805b0da611a49bc82b3021e050401d405b8042029c008800f0106055c028805b008200842b7819b029200d42da824916322e041278be480b7014405380110042177c0074051814e010407180110042003c0df87aa8083033c053804901c6020c0088021001e00e400383af0ade03640b5938f008211ec079911b0b2a090c12380bb02b6179c1ac81b0808311ac041918d0b2a074c0c78070800f00842b78133000e16540de85c90386016a01cc0a7002200e416781328073029c02080690cce038c0418021014e00440078039017e052401a804b03d6017435c8d231a8e2b22020c0410042029c008800f075e020c2b78049021e012c0e4818500a201761ab812906f101468d286b90d01012e01a814900950136026814b028a4202026cf1502523c6a020c083004215bc038818f2349003e041856f076602c4007838d00ca052c0948ee3027a3baa008c021010615bc07180a703be07f42c880630176001459c81b5035e119c274808f00c6246c0868011027100e6310861d1cde0722015c62908ce0aca013c05f23c500868d08041009a039c0a181490042075c02480a7019e00ac01c8181004d00e60da804d011a03f40d984a100ba04bc16180f48057052401a81d7009a012c07e802b035e36f40e6865b03f20054040402b81fa075c0e681f923a203d2010c0410092029c01080c3025200ac0a191a1006a0524057803901fa012e0c0804a8073013401c8fd7027a03d47d681f5236600540d78a0a80733e740fc4021804200ae07380508043468409580211e9e049c7a6402180820184074805f044a07b4044928d010200ac10982370072095c3c0874321f600840cc8f831f5e021407f809e80c30394028d1a100990106029811f00c2034c02090b500a218b2069c11f00a601840738df101a6424426f84d90826129408387d11b7a03c400f411b8236045c4cd4051a342188c02840659e3e) (ReplayFast.packedGroup 6 0x7c0194009800a001c1ff835d0026003a003c04301ce001403f8009209242247ab8023000e00f48328055080642041ae858702be1f0487d81ef011234d4018402380120114832400981ca0024011804520d1008e00280a701ca0024011804301fa013c1fe81f8809f0574022905a808703947c48043009e0022021c0e701ca3c947c4800507fe10047c2841f0085013e07280451f01010e04a800501ca05ec053807f01fa0e5400e8035804607e2019d0811ea6107c839402383c63e7200fc005000e0164246801302da45640aa4013814e007c0098040803f001c09f8033027a06cc00280cf006a2bcc00f8f1b20ca41247dd908101ca3e24225908f0046100c8448d3512c1008e0728f57000a10040bd9079003a108c30e908c803f001406781b3000e04fc01a80a703760a9c54c8049008600cc02780e5004610040bd801d094e009c0068cb505de0a1c457801e809f00cc0748f15088a03ac7904035800a01fc2e280828027001c09f80330a2e04f408b81b300920014009807f1e3603a478a80bf088a06bc8b2818702e2061451940138066001406780131d663c6c75a90651f7642040728f890896423c027800d05dd00ce07380e306823c52009c34d0a2e06cc02480a7019e00cc00f819306ea1e948558d8d017e111c074905b0046004c01a4033869a145c19483750f4a42ac6c680bf088e0b54074905b1ea63edc10980231f1a406a00fc0510066007a028c051177209d40138cb480a3145c02889cd134e094c23b4051900a4eb419587a50f0a0a1c0138be8806701e40cb8c7c803f145c5aa814f004e061c0d38449003d00760d980a7019e001c0398ab105aa00745598b05193600cc1298255183e2f3c0cb8b6a803b001c2468119096a00740c686b9156d008e0728009807a00247c59083088e003a004c03d000a100c02f87450366001c02880571f0e3de401180590b0e05640af8f8f0f8201fc2cd90fb0a7207bc004405780a200f4002840300be1d144ba81b300fe029c024805b00ae057402e901b0afa23b42cd862c80bb076c2938b0d018e290a02bc085000e015400282d5208a05544a78abd1446015c3e0811301321c9a02dc00500fe017c3a2803d036605840ae818d0142190c00482370a4d014602880e71e49014601e815d01ce3d4a01ec00507fe0ff4073803d2406035c85b404f8516408201ed0691e9641940829052804712347c340079fba008c7ec8007007a0fec7ed85c5001e11142238fe301d63d8201ec04f01063f6c7ef80e502ba3d82003c05b007a008c7ec8df31bea34bc0038eef02763f6a01ec0231fb2014402e80611fb604ec01e8eee80c3017402881e327890176028805b9fbe04840988eef1fb6470c316405180460e8c7ec402981fa1f42011c023000a039c797802907fe04147ef40298046039c79780e51ec2357c7ed40239f9e3bbc0148151072a014c01d88fd1f1a3f346a5856903b23cbc0718f6106ee1cec8688022809f01b40f8404b953a0464025404d836a0722021c33f1325010606780430082012402680ab004e03bc02789a301924bfc4c8404f808600140678041009a005c26c8da5015601e4013804f0a7a295444f8ab2809f12d4021404d815612d454c4041819e0304024804300b60d3c002804d01ba0dd456587a508ce20a40d7804f00ba29f402886670cde4de4547800f10aa20342ff8a6d037a0d8c8718041064a4a1c4b3405d800a010c02d804d01ba2b2c1a789a1009e0dd43d3878b084a362c07f8ab9012a04dc91f88bd14b619049188a4880b7009c56c404380860384021802715ae1b340678a9d15aa037c0778a7b00f2296400b800509b2369455b82e501aa21e45238a8d037a29aa027c049014e06d4055800d15aa26842a587a508ce20a402784a50cce0146473800e809f05bc024804d069e0dd43d3875701ca038c0da80630c6226840d781e3009e04dc55c842511e229f407d833924da0eac0288a8f024a246c045808f1a05014694f800e809f296c48e8ab9074606e2026c1a700f2245a025cb59197e031454e4047820e01b485b87dd123e024201cc5b3007101061b18288807b10040024039820e00e4054819a807315b42b58d78800302ec1d28000806b07d41774033808600e401a803902ca009c01e81ab006633da01ec039007a12d464d403d804e0c9c01e85190c6a0374948821b18ca17fc33381af0c5618b467b80fd250e00fe2ee85b3013500f625a8cf88073327ca0a8cf480673284193941501ba2aea018c13d1f75008e076803300523bda007c0490062078c0138023001e12d4686400f8046010403c80cf007200f400789fc807b00e40678041002e05f40138023100200fa01cc0cf0082005c0be8079007a009c6528a2319d22dd401c889e8083009c0208022807b00141d180270062008c0538047020e073c00585ef0079011e01881e3008e012406780a7004e008c6528a2319d200e401e889f00f22dd2023c4b50047008c021c00d0009008e01180cf1951008e01880430046345a021c031069e345403c8b79065203dc56081e30fb604246848c2d144e4ebc9e88763029213c43ab818303e100c60c0803103563452018c191035600c4020c0a7007b00f4685403f995a462c54b403d9a32462c5614039869a09c2018c031035605e465540318356009c68c814108ce)))) (q (q (ReplayFast.packedGroup 4 0x3444e48891030e006c3d28669022a044c0c58cf718fa243c6be8099012e2f9c394823b04c50036002800b001a009c00180490022004c51e8a2f275e42ac51d87a500f206ac3ed81a7029e27840ce881904aa04744e889ab037a27ca009c00b06560044001834d000a00340008e4319ea227c5c080791a410046002800300160d340068027009206d4055846700220dd43d289231a59002e01380cf0016005400984b51969004e00a800b0026001401380030002033c1ad80d12316313464d80c100f206ac5aa891d0eaa20a401787f90bfe199c315862d0bd200fa00ac00b000a00340138001019e01240538cb1009601e4060400b819e002a009c005001a009c00180cf0092281c501918b13fe002e05580c08007029c02040018002004c00283a300a6101401c8623026a193c00540018002004c00280070c4602ca000c003009a06d400986230001000e00283a3000a01fc009804d0c4601ec201925d008e0ee2000c0130bb2000c0028053254a0004012400b800a0e8c0838049000e002c014801524c5004e02480051c76004c6bc83a31aca014c01c864f0c6e09e400a81f324c5004e002807700fe00da004c00f0012415401590608013058c0169058800f0014003840101fa029c01a8005000e05ec07283ff0802039c03f8009003a) (ReplayFast.packedGroup 3 0x2400a8b828013012400581a7004e000c0da8467253a1e944918b90800b002c0008005035e000c1a68027002606d4233800d06564eb43d287a712461d5c682890f11e2025407d926d03a20eac0078c89015a00241e1812d2361003e00580270006029c01082388013193c9df846703c606d419c8001035e0014045829303ce0684148817309d2187c29d8d8307820022006c013001a009c0018049147e03444fa800f015a09d44e981bd032e071c15a40138092004c5188015801a002c01380030092390c8c581a28027002c001832b1c8609cc00880271a490046005832b00020034001834d028e1b3428c854b2316)) (q (ReplayFast.packedGroup 2 0x12400281a7253a1e94855851904364acc333811103e60054002800900160004001834d009228c444f8cf6800b002c0008003069a001400a800d0a32003c448801b0cce04440f98011084a33da007c015001a002c00180491462278c0da84670dad0036001800b069a009c0008049147e31142128d048013) (q (ReplayFast.packedGroup 1 0x1e40d587db002e069c0038507253a103c3d28111215600ec6c6801900f900160028009001601240008003069a009c0068a3f113e3412006c0030016) (ReplayFast.packedGroup 0 0x920004001800b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32744 : (runProg 6 (evenMask 217) (s32744,get4 s32744 0) p32744).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h28 h44 h62 h64 h72 h76 h80 h83 h88 h103 h104 h106 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u19 := (R u83 Z936 83)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s32744 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3797,(R Z7520 u28 28),(R u1 Z3 1)⟩,⟨(R u93 Z1077 93),Z5143,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1860,(R Z5596 u62 62),Z1860,Z1860⟩,⟨Z2801,Z6364,Z2801,Z2801⟩⟩,⟨⟨(R Z191 u76 76),Z4243,(R (R Z7775 u64 64) u104 104),(R Z191 u76 76)⟩,⟨Z1335,Z5247,Z1335,Z1335⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z5700 u62 62),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z3030,Z6562,Z3030,Z3030⟩⟩,⟨⟨Z491,(R Z4523 u103 103),Z491,Z491⟩,⟨(R u29 Z1479 29),(R Z5380 u62 62),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2363 109),(R Z5814 u62 62),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3294,(R Z6830 u28 28),Z3294,Z3294⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z4723 u62 62),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u80 Z1651 80),Z5496,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2575,(R Z6070 u104 104),Z2575,Z2575⟩,⟨Z3546,(R (R Z7127 u28 28) u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z35,Z3861,(R Z7543 u104 104),Z35⟩,⟨Z1120,Z5164,Z1120,Z1120⟩,⟨Z1940,Z5620,Z1940,Z1940⟩,⟨(R u120 Z2871 120),(R Z6400 u64 64),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R Z270 u8 8),Z4336,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1357,Z5267,Z1357,Z1357⟩,⟨(R Z2236 u108 108),(R Z5723 u62 62),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3049,(R Z6606 u104 104),Z3049,Z3049⟩⟩,⟨⟨Z550,(R Z4560 u103 103),Z550,Z550⟩,⟨(R u93 Z1498 93),(R Z5410 u62 62),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2420 109),(R Z5860 u62 62),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3317,(R Z6880 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z920,(R Z5071 u62 62),Z920,Z920⟩,⟨(R Z1737 u42 42),Z5518,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 (R u83 Z2617 83) 113),(R Z6126 u28 28),(R u113 (R u83 Z2617 83) 113),(R u113 (R u83 Z2617 83) 113)⟩,⟨Z3595,Z7206,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4151,(R (R Z7652 u88 88) u104 104),(R u65 Z67 65)⟩,⟨(R Z1174 u19 19),(R Z5200 u103 103),(R Z1174 u19 19),(R Z1174 u19 19)⟩,⟨Z1975,(R Z5650 u62 62),Z1975,Z1975⟩,⟨Z2946,(R Z6488 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z314,Z4412,Z314,Z314⟩,⟨(R u83 Z1395 83),(R Z5289 u103 103),(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨(R u45 Z2297 45),(R Z5752 u62 62),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3096,Z6666,Z3096,Z3096⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4604,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u93 Z1535 93),(R Z5441 u62 62),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2507 113),(R Z5984 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3359,Z6957,Z3359,Z3359⟩⟩,⟨⟨(R u83 Z969 83),(R Z5100 u62 62),(R u83 Z969 83),(R u83 Z969 83)⟩,⟨Z1799,Z5541,Z1799,Z1799⟩,⟨(R u120 Z2671 120),Z6180,(R u120 Z2671 120),(R u120 Z2671 120)⟩,⟨Z3644,(R Z7309 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4195,(R (R Z7708 u28 28) u104 104),(R u65 Z118 65)⟩,⟨(R u29 Z1261 29),Z5224,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R (R Z2055 u8 8) u56 56),Z5671,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R u106 Z2991 106),(R Z6524 u28 28),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R Z352 u103 103),Z4472,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1452,(R Z5319 u103 103),Z1452,Z1452⟩,⟨(R u109 Z2323 109),Z5782,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3209,(R Z6753 u28 28),Z3209,Z3209⟩⟩,⟨⟨(R u80 Z713 80),(R (R Z4644 u62 62) u103 103),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u93 Z1583 93),Z5467,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2528 49),Z6022,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3460,(R Z7067 u64 64),Z3460,Z3460⟩⟩,⟨⟨(R (R Z1010 u19 19) u28 28),Z5124,(R (R Z1010 u19 19) u28 28),(R (R Z1010 u19 19) u28 28)⟩,⟨(R u44 Z1827 44),(R Z5565 u103 103),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u120 Z2764 120),(R Z6248 u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩,⟨Z3733,Z7390,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3811,Z7525,(R u1 Z18 1)⟩,⟨(R Z1091 u81 81),Z5148,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1868 u108 108),Z5602,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2807,(R Z6372 u104 104),Z2807,Z2807⟩⟩,⟨⟨(R u65 Z226 65),Z4251,(R (R Z7807 u64 64) u104 104),(R u65 Z226 65)⟩,⟨Z1344,Z5252,Z1344,Z1344⟩,⟨Z2189,(R Z5707 u62 62),Z2189,Z2189⟩,⟨Z3034,(R Z6572 u104 104),Z3034,Z3034⟩⟩,⟨⟨(R u106 Z503 106),Z4535,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u93 Z1486 93),Z5387,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2383 45),(R Z5825 u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u120 Z3298 120),(R (R Z6838 u28 28) u64 64),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4731 u62 62),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5501 u62 62),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2586 49),Z6082,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3563,(R (R Z7151 u64 64) u104 104),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,Z7555,(R u1 Z39 1)⟩,⟨Z1139,(R (R Z5170 u62 62) u103 103),Z1139,Z1139⟩,⟨Z1948,(R Z5626 u103 103),Z1948,Z1948⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R (R Z6452 u28 28) u88 88),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨Z282,Z4351,Z282,Z282⟩,⟨Z1376,Z5272,Z1376,Z1376⟩,⟨(R Z2240 u108 108),(R Z5729 u103 103),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3054,(R Z6614 u104 104),Z3054,Z3054⟩⟩,⟨⟨Z556,Z4571,Z556,Z556⟩,⟨(R u29 Z1502 29),Z5422,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2435,Z5867,Z2435,Z2435⟩,⟨Z3325,(R Z6905 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z925,Z5083,Z925,Z925⟩,⟨(R u106 Z1752 106),(R Z5524 u103 103),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2651 u56 56),(R Z6138 u104 104),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3616,(R Z7233 u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4159 u103 103),(R (R (R Z7666 u64 64) u88 88) u104 104),(R u65 Z71 65)⟩,⟨(R u83 Z1192 83),(R Z5206 u62 62),(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨Z1987,Z5654,Z1987,Z1987⟩,⟨Z2976,(R Z6496 u28 28),Z2976,Z2976⟩⟩,⟨⟨(R Z321 u8 8),Z4432,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1402,Z5300,Z1402,Z1402⟩,⟨(R u45 Z2305 45),(R Z5759 u62 62),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3103 u108 108),Z6682,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4616 u62 62),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1554 29),(R Z5446 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2512 113),Z5992,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3384,(R Z6987 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u83 Z980 83),Z5106,(R u83 Z980 83),(R u83 Z980 83)⟩,⟨(R Z1814 u103 103),(R Z5549 u62 62),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2678,(R Z6192 u28 28),Z2678,Z2678⟩,⟨Z3651,Z7314,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z4208,(R (R Z7722 u28 28) u64 64),(R u83 (R u65 Z128 65) 83)⟩,⟨(R u93 Z1287 93),Z5230,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5677,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z3000,(R (R Z6532 u28 28) u64 64),Z3000,Z3000⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4493,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R Z1462 u76 76),Z5347,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2328 109),(R Z5790 u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3235 u64 64),(R Z6768 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4676,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1593 93),(R Z5473 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2532 49),Z6034,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3465,Z7086,Z3465,Z3465⟩⟩,⟨⟨(R u83 Z1023 83),Z5128,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨Z1831,Z5576,Z1831,Z1831⟩,⟨(R u120 Z2771 120),Z6258,(R u120 Z2771 120),(R u120 Z2771 120)⟩,⟨Z3756,(R Z7503 u88 88),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3821,Z7533,(R u65 Z23 65)⟩,⟨Z1101,Z5154,Z1101,Z1101⟩,⟨(R u109 Z1905 109),Z5608,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2818 120),Z6384,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4284 u103 103),Z7835,(R u65 Z239 65)⟩,⟨Z1348,Z5257,Z1348,Z1348⟩,⟨Z2203,Z5712,Z2203,Z2203⟩,⟨Z3041,Z6584,Z3041,Z3041⟩⟩,⟨⟨Z512,(R Z4547 u62 62),Z512,Z512⟩,⟨(R u93 Z1490 93),(R Z5394 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2394 45),(R (R Z5830 u62 62) u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3302,(R Z6848 u104 104),Z3302,Z3302⟩⟩,⟨⟨Z894,Z5060,Z894,Z894⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5508 u62 62),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2603 113),Z6090,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3569,Z7174,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3884,(R Z7563 u64 64),(R u1 Z44 1)⟩,⟨(R Z1144 u88 88),(R Z5181 u62 62),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1960,(R Z5631 u103 103),Z1960,Z1960⟩,⟨Z2893,(R Z6460 u88 88),Z2893,Z2893⟩⟩,⟨⟨(R u72 Z287 72),Z4367,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R (R Z1384 u19 19) u28 28),(R Z5277 u103 103),(R (R Z1384 u19 19) u28 28),(R (R Z1384 u19 19) u28 28)⟩,⟨(R u44 (R u12 Z2249 12) 44),Z5740,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z3079,(R (R Z6625 u64 64) u104 104),Z3079,Z3079⟩⟩,⟨⟨(R Z560 u76 76),(R Z4583 u62 62),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1508 29),(R Z5429 u62 62),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2482 u104 104) u108 108),Z5956,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3335,(R Z6947 u88 88),Z3335,Z3335⟩⟩,⟨⟨Z929,Z5089,Z929,Z929⟩,⟨(R u106 Z1758 106),(R Z5530 u62 62),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u120 Z2659 120),Z6156,(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3620,Z7251,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4171,(R (R Z7689 u28 28) u104 104),(R u1 Z90 1)⟩,⟨Z1203,Z5213,Z1203,Z1203⟩,⟨Z2001,Z5660,Z2001,Z2001⟩,⟨Z2983,(R (R Z6504 u28 28) u104 104),Z2983,Z2983⟩⟩,⟨⟨(R Z325 u8 8),Z4451,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1409,(R Z5305 u62 62),Z1409,Z1409⟩,⟨(R u109 Z2315 109),(R (R Z5766 u62 62) u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6694,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z671,(R Z4628 u103 103),Z671,Z671⟩,⟨(R u29 Z1564 29),(R Z5452 u62 62),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2518 113),(R Z6000 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3432,Z7004,Z3432,Z3432⟩⟩,⟨⟨(R u83 (R Z985 u81 81) 83),Z5112,(R u83 (R Z985 u81 81) 83),(R u83 (R Z985 u81 81) 83)⟩,⟨Z1819,Z5554,Z1819,Z1819⟩,⟨(R u113 Z2714 113),Z6210,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3680,(R Z7344 u28 28),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4216,Z7735,(R u12 Z161 12)⟩,⟨(R Z1304 u81 81),Z5235,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u109 Z2128 109),(R Z5682 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3009,(R Z6540 u104 104),Z3009,Z3009⟩⟩,⟨⟨(R u65 Z434 65),Z4504,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1468 29),Z5363,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2338 45),(R Z5795 u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3258,(R Z6794 u88 88),Z3258,Z3258⟩⟩,⟨⟨(R u80 Z756 80),(R Z4688 u62 62),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z5479 u62 62),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2552 113),(R Z6054 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3495,Z7091,Z3495,Z3495⟩⟩,⟨⟨Z1030,Z5133,Z1030,Z1030⟩,⟨(R u44 Z1835 44),(R Z5584 u62 62),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u120 Z2775 120),Z6278,(R u120 Z2775 120),(R u120 Z2775 120)⟩,⟨Z3763,(R Z7510 u88 88),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3850,Z7537,(R u65 Z28 65)⟩,⟨Z1114,Z5159,Z1114,Z1114⟩,⟨Z1924,(R Z5615 u62 62),Z1924,Z1924⟩,⟨Z2831,Z6392,Z2831,Z2831⟩⟩,⟨⟨Z265,Z4327,Z265,Z265⟩,⟨Z1353,Z5262,Z1353,Z1353⟩,⟨Z2232,(R Z5717 u103 103),Z2232,Z2232⟩,⟨Z3045,Z6594,Z3045,Z3045⟩⟩,⟨⟨(R u12 Z519 12),Z4555,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1494 93),Z5405,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2398 45),(R (R Z5837 u62 62) u103 103),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u120 Z3307 120),(R Z6858 u104 104),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨Z904,(R Z5065 u103 103),Z904,Z904⟩,⟨(R Z1733 u42 42),Z5512,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2613 113),Z6114,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3578,(R Z7187 u64 64),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4132,(R (R Z7641 u28 28) u88 88),(R u65 Z63 65)⟩,⟨Z1158,Z5186,Z1158,Z1158⟩,⟨(R Z1971 u104 104),Z5642,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2927 113),(R Z6472 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z292,Z4388,Z292,Z292⟩,⟨Z1389,(R Z5283 u62 62),Z1389,Z1389⟩,⟨(R u44 (R u12 Z2260 12) 44),(R Z5745 u62 62),(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z3087,Z6656,Z3087,Z3087⟩⟩,⟨⟨Z564,(R Z4592 u103 103),Z564,Z564⟩,⟨(R u93 Z1531 93),Z5434,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2498 49),Z5966,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3351,(R Z6951 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R Z933 u81 81),(R Z5094 u103 103),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1786,Z5536,Z1786,Z1786⟩,⟨Z2664,(R Z6168 u64 64),Z2664,Z2664⟩,⟨Z3637,(R Z7266 u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4183 u62 62),(R Z7701 u28 28),(R u1 Z103 1)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5219,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2035,Z5666,Z2035,Z2035⟩,⟨Z2987,(R Z6516 u28 28),Z2987,Z2987⟩⟩,⟨⟨(R u72 Z332 72),(R Z4463 u62 62),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1444,(R Z5312 u62 62),Z1444,Z1444⟩,⟨(R u109 Z2319 109),(R Z5777 u62 62),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3205,(R Z6708 u64 64),Z3205,Z3205⟩⟩,⟨⟨Z696,(R Z4639 u103 103),Z696,Z696⟩,⟨(R u29 Z1568 29),Z5461,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2524 49),Z6012,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3454,Z7029,Z3454,Z3454⟩⟩,⟨⟨Z1001,Z5118,Z1001,Z1001⟩,⟨(R u44 Z1823 44),(R Z5560 u103 103),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2734,(R Z6231 u64 64),Z2734,Z2734⟩,⟨Z3691,(R Z7361 u64 64),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z4224 u103 103),(R (R Z7747 u64 64) u104 104),(R u72 Z179 72)⟩,⟨Z1327,Z5242,Z1327,Z1327⟩,⟨(R u106 Z2180 106),Z5693,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3023,Z6552,Z3023,Z3023⟩⟩,⟨⟨Z455,Z4515,Z455,Z455⟩,⟨(R u29 Z1474 29),Z5373,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2359 109),Z5806,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3263,(R (R Z6818 u28 28) u88 88),Z3263,Z3263⟩⟩,⟨⟨(R u80 Z806 80),(R Z4703 u62 62),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5485 u103 103),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2556 113),Z6062,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3531,(R (R Z7117 u64 64) u88 88),Z3531,Z3531⟩⟩,⟨⟨Z1042,Z5138,Z1042,Z1042⟩,⟨Z1841,Z5589,Z1841,Z1841⟩,⟨Z2779,(R Z6356 u88 88),Z2779,Z2779⟩,⟨Z3773,(R (R Z7514 u28 28) u104 104),Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3799,(R (R Z7521 u28 28) u64 64),(R u1 Z4 1)⟩,⟨(R u93 Z1082 93),Z5145,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5597,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2802,Z6366,Z2802,Z2802⟩⟩,⟨⟨Z194,Z4244,(R Z7786 u64 64),Z194⟩,⟨Z1336,Z5248,Z1336,Z1336⟩,⟨(R (R u106 Z2186 106) u108 108),Z5701,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3031,(R Z6566 u64 64),Z3031,Z3031⟩⟩,⟨⟨(R u106 Z492 106),(R Z4524 u103 103),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u29 Z1483 29),Z5381,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2364 109),Z5815,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u120 Z3295 120),(R (R Z6831 u28 28) u104 104),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨(R u80 Z819 80),(R Z4724 u62 62),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R Z1654 u88 88),(R Z5497 u62 62),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2576 49),(R Z6072 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3547,(R Z7129 u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,(R Z7544 u104 104),(R u1 Z36 1)⟩,⟨Z1127,(R Z5166 u103 103),Z1127,Z1127⟩,⟨Z1943,Z5622,Z1943,Z1943⟩,⟨(R u120 Z2877 120),(R (R Z6449 u28 28) u88 88),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u72 Z275 72),(R Z4340 u103 103),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1358,Z5268,Z1358,Z1358⟩,⟨(R Z2237 u108 108),Z5724,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3050,(R Z6608 u104 104),Z3050,Z3050⟩⟩,⟨⟨Z551,Z4565,Z551,Z551⟩,⟨(R u93 Z1499 93),Z5411,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2421 109),Z5861,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3318,Z6887,Z3318,Z3318⟩⟩,⟨⟨Z921,Z5072,Z921,Z921⟩,⟨(R u106 Z1749 106),(R Z5519 u62 62),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2628,Z6130,Z2628,Z2628⟩,⟨Z3613,(R Z7207 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4152,(R Z7655 u88 88),(R u65 Z68 65)⟩,⟨(R u83 Z1186 83),Z5202,(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨(R Z1976 u104 104),Z5651,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2970 u42 42),(R (R Z6490 u64 64) u88 88),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨Z315,(R Z4415 u62 62),Z315,Z315⟩,⟨Z1396,(R (R Z5290 u62 62) u103 103),Z1396,Z1396⟩,⟨(R u45 Z2299 45),(R Z5753 u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3099 u108 108),(R Z6672 u64 64),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4611,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1536 93),Z5442,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2508 113),(R Z5986 u28 28),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3373,(R (R Z6971 u28 28) u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u83 Z970 83),Z5101,(R u83 Z970 83),(R u83 Z970 83)⟩,⟨Z1800,Z5542,Z1800,Z1800⟩,⟨(R u120 Z2672 120),(R Z6186 u88 88),(R u120 Z2672 120),(R u120 Z2672 120)⟩,⟨Z3645,Z7310,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4199,(R (R Z7710 u28 28) u104 104),(R u65 Z125 65)⟩,⟨Z1278,Z5225,Z1278,Z1278⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z5672 u103 103),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u106 Z2992 106),(R Z6526 u28 28),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4476,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1454,Z5321,Z1454,Z1454⟩,⟨(R u109 Z2324 109),(R Z5786 u62 62),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3211,Z6755,Z3211,Z3211⟩⟩,⟨⟨Z722,(R Z4647 u103 103),Z722,Z722⟩,⟨(R u93 Z1590 93),Z5470,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2529 49),(R Z6026 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3462,(R Z7083 u88 88),Z3462,Z3462⟩⟩,⟨⟨(R u83 Z1017 83),(R Z5125 u62 62),(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z1828,Z5572,Z1828,Z1828⟩,⟨Z2768,(R Z6251 u28 28),Z2768,Z2768⟩,⟨Z3735,(R Z7394 u64 64),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3813,Z7527,(R u65 Z19 65)⟩,⟨Z1095,(R Z5149 u103 103),Z1095,Z1095⟩,⟨(R (R Z1869 u104 104) u108 108),Z5603,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R Z2810 u56 56),Z6378,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u65 Z227 65),Z4252,(R Z7810 u104 104),(R u65 Z227 65)⟩,⟨Z1345,Z5253,Z1345,Z1345⟩,⟨(R u44 Z2197 44),Z5708,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3035,Z6578,Z3035,Z3035⟩⟩,⟨⟨(R u106 Z504 106),Z4536,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u93 Z1487 93),(R Z5388 u62 62),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2384 45),(R (R Z5826 u62 62) u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u120 Z3299 120),Z6839,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4732 u62 62),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5502,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2587 49),Z6084,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3564,(R Z7162 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R Z7556 u64 64),(R u1 Z41 1)⟩,⟨Z1140,(R Z5171 u103 103),Z1140,Z1140⟩,⟨Z1949,(R Z5627 u103 103),Z1949,Z1949⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),(R Z6454 u88 88),(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u72 Z284 72),Z4352,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R (R Z1381 u19 19) u28 28),Z5274,(R (R Z1381 u19 19) u28 28),(R (R Z1381 u19 19) u28 28)⟩,⟨Z2241,(R (R Z5730 u62 62) u103 103),Z2241,Z2241⟩,⟨(R u44 Z3055 44),(R Z6616 u104 104),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨Z557,Z4572,Z557,Z557⟩,⟨(R u29 Z1503 29),Z5425,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5868 u62 62),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3328,(R Z6906 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z926,Z5085,Z926,Z926⟩,⟨(R u106 Z1753 106),Z5526,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2652,Z6146,Z2652,Z2652⟩,⟨Z3617,(R (R Z7240 u28 28) u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z87,(R Z4160 u103 103),(R (R Z7677 u64 64) u88 88),Z87⟩,⟨(R u83 Z1193 83),Z5209,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨Z1996,(R Z5655 u103 103),Z1996,Z1996⟩,⟨(R u106 Z2978 106),(R Z6498 u28 28),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R Z322 u8 8),Z4436,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u83 Z1404 83),(R Z5301 u62 62),(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨(R u45 Z2312 45),Z5760,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3104 u108 108),Z6684,(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4619,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1555 29),Z5448,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2513 113),Z5994,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3385,(R (R Z6991 u28 28) u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u83 Z981 83),(R Z5107 u103 103),(R u83 Z981 83),(R u83 Z981 83)⟩,⟨Z1815,Z5550,Z1815,Z1815⟩,⟨(R u49 Z2682 49),Z6194,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3652,Z7316,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4211,(R Z7725 u28 28),(R u65 Z129 65)⟩,⟨(R u93 Z1292 93),Z5232,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z5678 u62 62),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z3004,Z6534,Z3004,Z3004⟩⟩,⟨⟨Z406,Z4495,Z406,Z406⟩,⟨(R Z1463 u76 76),(R Z5350 u62 62),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨Z2329,(R Z5791 u103 103),Z2329,Z2329⟩,⟨Z3237,Z6770,Z3237,Z3237⟩⟩,⟨⟨(R Z748 u16 16),Z4683,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1594 93),Z5475,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2549 113),Z6038,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3467,(R Z7087 u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u83 Z1024 83),Z5129,(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨(R u44 Z1832 44),Z5578,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u120 Z2772 120),Z6260,(R u120 Z2772 120),(R u120 Z2772 120)⟩,⟨Z3758,(R (R Z7504 u88 88) u104 104),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,Z7534,(R u65 Z24 65)⟩,⟨Z1107,(R Z5155 u62 62),Z1107,Z1107⟩,⟨(R u109 Z1906 109),Z5611,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2820 120),Z6386,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z244,Z4296,Z7844,Z244⟩,⟨Z1349,Z5258,Z1349,Z1349⟩,⟨Z2209,Z5714,Z2209,Z2209⟩,⟨Z3042,Z6586,Z3042,Z3042⟩⟩,⟨⟨(R u12 Z513 12),(R Z4548 u62 62),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1491 93),(R (R Z5395 u62 62) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2395 45),(R Z5831 u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3303,Z6850,Z3303,Z3303⟩⟩,⟨⟨Z900,Z5062,Z900,Z900⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5509,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2604 113),Z6094,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3572,(R Z7177 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3885,(R (R (R Z7635 u28 28) u88 88) u104 104),(R u1 Z45 1)⟩,⟨(R Z1145 u88 88),Z5182,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1967,Z5638,Z1967,Z1967⟩,⟨(R u49 Z2895 49),(R (R Z6462 u88 88) u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u72 Z288 72),Z4368,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R (R Z1385 u19 19) u28 28),Z5279,(R (R Z1385 u19 19) u28 28),(R (R Z1385 u19 19) u28 28)⟩,⟨(R u44 (R u12 Z2251 12) 44),(R Z5741 u62 62),(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z3082,(R (R Z6626 u64 64) u104 104),Z3082,Z3082⟩⟩,⟨⟨(R Z561 u76 76),(R Z4584 u62 62),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1527 93),Z5430,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2490 49),Z5958,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3337,(R Z6948 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z930 u81 81),Z5090,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1761,Z5531,Z1761,Z1761⟩,⟨(R u120 Z2660 120),Z6158,(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3632,(R Z7257 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4172,(R (R Z7696 u28 28) u64 64),(R u1 Z92 1)⟩,⟨Z1206,(R Z5214 u103 103),Z1206,Z1206⟩,⟨Z2003,(R Z5661 u62 62),Z2003,Z2003⟩,⟨(R u106 Z2984 106),(R Z6510 u28 28),(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨(R u72 Z328 72),Z4452,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1440,Z5306,Z1440,Z1440⟩,⟨(R u109 Z2316 109),(R Z5767 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6696,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4631 u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1565 29),Z5453,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 (R Z2521 u81 81) 113),Z6006,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨Z3434,(R Z7008 u64 64),Z3434,Z3434⟩⟩,⟨⟨(R u83 (R Z986 u81 81) 83),(R Z5113 u62 62),(R u83 (R Z986 u81 81) 83),(R u83 (R Z986 u81 81) 83)⟩,⟨(R u44 Z1820 44),Z5556,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2719 113),Z6214,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3684,(R (R Z7345 u28 28) u104 104),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4219,(R Z7740 u64 64),(R Z164 u8 8)⟩,⟨Z1307,Z5238,Z1307,Z1307⟩,⟨(R u106 Z2170 106),(R Z5684 u103 103),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3012,Z6546,Z3012,Z3012⟩⟩,⟨⟨(R u65 Z440 65),(R Z4507 u62 62),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1469 29),Z5367,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5802,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3259,(R Z6795 u28 28),Z3259,Z3259⟩⟩,⟨⟨(R u80 Z757 80),Z4691,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5480,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2553 113),(R Z6056 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3496,Z7092,Z3496,Z3496⟩⟩,⟨⟨Z1031,Z5135,Z1031,Z1031⟩,⟨(R u44 Z1836 44),Z5585,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u120 Z2776 120),(R Z6290 u64 64),(R u120 Z2776 120),(R u120 Z2776 120)⟩,⟨Z3764,(R (R Z7511 u64 64) u88 88),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3852,(R Z7538 u64 64),(R u65 Z30 65)⟩,⟨Z1116,Z5160,Z1116,Z1116⟩,⟨Z1928,Z5616,Z1928,Z1928⟩,⟨(R Z2839 u103 103),Z6394,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z266,Z4328,Z266,Z266⟩,⟨Z1354,Z5263,Z1354,Z1354⟩,⟨Z2233,Z5719,Z2233,Z2233⟩,⟨Z3046,Z6596,Z3046,Z3046⟩⟩,⟨⟨(R u12 Z522 12),Z4556,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1495 93),(R Z5406 u62 62),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2409 109),Z5854,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u120 Z3308 120),(R (R Z6862 u64 64) u104 104),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨Z906,Z5067,Z906,Z906⟩,⟨(R Z1734 u42 42),(R Z5513 u103 103),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 (R u83 Z2614 83) 113),Z6116,(R u113 (R u83 Z2614 83) 113),(R u113 (R u83 Z2614 83) 113)⟩,⟨Z3589,(R Z7203 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4139,(R (R (R Z7642 u28 28) u64 64) u88 88),(R u65 Z64 65)⟩,⟨Z1164,(R Z5190 u62 62),Z1164,Z1164⟩,⟨(R Z1972 u104 104),Z5644,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2933 113),(R Z6474 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z293,Z4401,Z293,Z293⟩,⟨Z1390,Z5284,Z1390,Z1390⟩,⟨(R u44 (R u12 Z2261 12) 44),Z5746,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z3089,Z6658,Z3089,Z3089⟩⟩,⟨⟨(R u12 Z567 12),Z4599,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1532 93),(R Z5435 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2503 49),Z5974,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3352,Z6953,Z3352,Z3352⟩⟩,⟨⟨(R Z934 u81 81),Z5096,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1787,Z5537,Z1787,Z1787⟩,⟨(R u120 Z2665 120),Z6170,(R u120 Z2665 120),(R u120 Z2665 120)⟩,⟨Z3639,(R (R Z7271 u64 64) u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4184 u62 62),(R (R Z7704 u28 28) u64 64),(R u65 Z115 65)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5220 u62 62),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2041,Z5667,Z2041,Z2041⟩,⟨(R u106 Z2988 106),(R Z6518 u28 28),(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R u72 Z334 72),(R Z4464 u62 62),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1446,Z5313,Z1446,Z1446⟩,⟨(R u109 Z2320 109),Z5778,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3206,(R Z6710 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u80 Z708 80),(R Z4640 u103 103),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1569 29),(R Z5462 u62 62),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2525 49),Z6014,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3455,Z7039,Z3455,Z3455⟩⟩,⟨⟨Z1002,(R Z5119 u103 103),Z1002,Z1002⟩,⟨Z1824,(R Z5561 u103 103),Z1824,Z1824⟩,⟨(R Z2757 u56 56),(R Z6232 u64 64),(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3699,(R Z7369 u64 64),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4231,Z7761,(R u72 Z180 72)⟩,⟨(R Z1328 u28 28),Z5244,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u106 Z2182 106),Z5695,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3026,Z6554,Z3026,Z3026⟩⟩,⟨⟨Z459,Z4516,Z459,Z459⟩,⟨(R u29 Z1475 29),(R Z5374 u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z5808,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3291,(R Z6820 u88 88),Z3291,Z3291⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z4704 u62 62),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z5486 u62 62) u103 103),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2557 113),Z6064,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3536,(R Z7119 u28 28),Z3536,Z3536⟩⟩,⟨⟨(R u29 Z1044 29),Z5139,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1847,Z5592,Z1847,Z1847⟩,⟨Z2780,(R Z6358 u28 28),Z2780,Z2780⟩,⟨Z3793,(R Z7516 u28 28),Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3800,Z7522,(R u1 Z8 1)⟩,⟨(R u93 Z1083 93),(R Z5146 u62 62),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5598,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2804,Z6368,Z2804,Z2804⟩⟩,⟨⟨(R u1 Z195 1),(R Z4247 u62 62),Z7789,(R u1 Z195 1)⟩,⟨Z1341,Z5249,Z1341,Z1341⟩,⟨(R u106 Z2187 106),(R Z5705 u62 62),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3032,(R Z6567 u64 64),Z3032,Z3032⟩⟩,⟨⟨(R u106 Z495 106),Z4531,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u93 Z1484 93),Z5384,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2365 109),(R Z5816 u62 62),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3296,(R Z6833 u28 28),Z3296,Z3296⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4727,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5498,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2577 49),Z6078,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3550,(R Z7136 u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,(R (R Z7545 u64 64) u104 104),(R u1 Z37 1)⟩,⟨Z1128,(R Z5167 u103 103),Z1128,Z1128⟩,⟨Z1945,(R Z5623 u62 62),Z1945,Z1945⟩,⟨(R u120 (R Z2887 u104 104) 120),(R (R Z6450 u28 28) u88 88),(R u120 (R Z2887 u104 104) 120),(R u120 (R Z2887 u104 104) 120)⟩⟩,⟨⟨(R u72 Z276 72),Z4347,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1359,(R Z5269 u103 103),Z1359,Z1359⟩,⟨(R Z2238 u108 108),(R Z5726 u103 103),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3051,(R Z6610 u104 104),Z3051,Z3051⟩⟩,⟨⟨Z554,Z4567,Z554,Z554⟩,⟨Z1500,(R Z5417 u62 62),Z1500,Z1500⟩,⟨(R u109 Z2424 109),(R Z5862 u62 62),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3319,(R Z6900 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z922,Z5078,Z922,Z922⟩,⟨Z1750,Z5521,Z1750,Z1750⟩,⟨(R Z2649 u56 56),Z6134,(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3614,Z7209,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4155,(R (R Z7659 u64 64) u88 88),(R u65 Z69 65)⟩,⟨(R u83 Z1187 83),Z5203,(R u83 Z1187 83),(R u83 Z1187 83)⟩,⟨Z1983,(R Z5652 u62 62),Z1983,Z1983⟩,⟨Z2973,(R (R Z6492 u64 64) u88 88),Z2973,Z2973⟩⟩,⟨⟨Z317,Z4419,Z317,Z317⟩,⟨(R u83 Z1400 83),(R Z5291 u103 103),(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨(R u45 Z2300 45),Z5755,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3100,Z6674,Z3100,Z3100⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4612,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1552,Z5444,Z1552,Z1552⟩,⟨(R u113 Z2509 113),(R Z5988 u28 28),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3375,(R Z6973 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u83 Z971 83),Z5102,(R u83 Z971 83),(R u83 Z971 83)⟩,⟨(R Z1812 u103 103),Z5545,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u120 Z2673 120),(R Z6187 u88 88),(R u120 Z2673 120),(R u120 Z2673 120)⟩,⟨Z3647,Z7311,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z4203,(R (R (R Z7711 u28 28) u64 64) u104 104),(R u83 (R u65 Z126 65) 83)⟩,⟨(R u93 Z1281 93),Z5226,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2107 u42 42),Z5674,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2994,(R Z6528 u28 28),Z2994,Z2994⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4480,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1457,Z5322,Z1457,Z1457⟩,⟨(R u109 Z2325 109),Z5787,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3232 u64 64),(R Z6756 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z724,(R Z4648 u103 103),Z724,Z724⟩,⟨(R u93 Z1591 93),(R Z5471 u62 62),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2530 49),(R Z6028 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3463,(R Z7084 u28 28),Z3463,Z3463⟩⟩,⟨⟨(R u83 Z1018 83),Z5126,(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨(R u44 Z1829 44),Z5574,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2769,(R Z6252 u28 28),Z2769,Z2769⟩,⟨Z3739,(R (R Z7501 u28 28) u88 88),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3816,Z7529,(R u65 Z20 65)⟩,⟨Z1096,Z5151,Z1096,Z1096⟩,⟨(R (R Z1870 u104 104) u108 108),Z5605,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u120 Z2815 120),Z6380,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u65 Z232 65),Z4273,(R (R Z7811 u64 64) u104 104),(R u65 Z232 65)⟩,⟨Z1346,Z5255,Z1346,Z1346⟩,⟨(R u44 Z2198 44),(R Z5709 u103 103),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3037,Z6580,Z3037,Z3037⟩⟩,⟨⟨(R u106 Z505 106),Z4543,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1488 93),(R Z5391 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2385 45),(R Z5827 u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3300,(R Z6840 u104 104),Z3300,Z3300⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5058,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5506 u62 62),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2589 49),Z6086,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3566,Z7165,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3882,Z7559,(R u1 Z42 1)⟩,⟨(R Z1142 u88 88),Z5178,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1956,(R Z5629 u103 103),Z1956,Z1956⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),(R Z6456 u88 88),(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u72 Z285 72),Z4360,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R (R Z1382 u19 19) u28 28),(R Z5275 u62 62),(R (R Z1382 u19 19) u28 28),(R (R Z1382 u19 19) u28 28)⟩,⟨(R u44 Z2247 44),(R Z5731 u103 103),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u44 Z3060 44),(R Z6620 u104 104),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨Z558,Z4579,Z558,Z558⟩,⟨(R u29 Z1505 29),Z5426,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u80 Z2471 80),(R Z5872 u62 62),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3332,Z6918,Z3332,Z3332⟩⟩,⟨⟨Z927,(R Z5086 u62 62),Z927,Z927⟩,⟨(R u106 Z1755 106),Z5527,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2653 u56 56),Z6150,(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3618,Z7248,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z88,Z4167,(R Z7680 u88 88),Z88⟩,⟨(R Z1198 u88 88),Z5211,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1998,Z5657,Z1998,Z1998⟩,⟨Z2979,(R Z6500 u28 28),Z2979,Z2979⟩⟩,⟨⟨(R Z323 u8 8),(R Z4440 u103 103),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1405,Z5302,Z1405,Z1405⟩,⟨(R u109 Z2313 109),(R Z5762 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6686 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4620,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1556 29),Z5449,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2515 113),Z5996,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3386,(R Z6993 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u83 (R Z983 u81 81) 83),Z5109,(R u83 (R Z983 u81 81) 83),(R u83 (R Z983 u81 81) 83)⟩,⟨(R Z1817 u103 103),(R Z5551 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2708 113),Z6198,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3671,(R Z7319 u64 64),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z4212,(R (R Z7732 u28 28) u64 64),(R u83 (R u65 Z130 65) 83)⟩,⟨(R u93 Z1293 93),(R Z5233 u62 62),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2121 109),Z5679,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3005,Z6536,Z3005,Z3005⟩⟩,⟨⟨(R u1 Z408 1),Z4496,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1464 u76 76),Z5358,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u45 Z2331 45),(R Z5793 u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3242,(R Z6771 u104 104),Z3242,Z3242⟩⟩,⟨⟨Z750,Z4684,Z750,Z750⟩,⟨(R u93 Z1595 93),Z5476,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2550 113),Z6046,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3489,Z7089,Z3489,Z3489⟩⟩,⟨⟨(R u83 Z1025 83),(R Z5130 u103 103),(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨(R u44 Z1833 44),(R Z5579 u62 62),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u120 Z2773 120),Z6270,(R u120 Z2773 120),(R u120 Z2773 120)⟩,⟨Z3759,(R Z7506 u88 88),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,Z7535,(R u65 Z25 65)⟩,⟨Z1108,Z5156,Z1108,Z1108⟩,⟨(R u109 Z1917 109),Z5612,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2822 120),Z6388,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z247,Z4304,Z7846,Z247⟩,⟨Z1350,Z5259,Z1350,Z1350⟩,⟨Z2215,(R Z5715 u62 62),Z2215,Z2215⟩,⟨Z3043,Z6588,Z3043,Z3043⟩⟩,⟨⟨(R u12 Z517 12),Z4551,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u93 Z1492 93),(R Z5396 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2396 45),(R (R Z5835 u62 62) u103 103),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u120 Z3304 120),(R Z6855 u64 64),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z901,Z5063,Z901,Z901⟩,⟨Z1712,Z5510,Z1712,Z1712⟩,⟨(R u113 (R u83 Z2605 83) 113),Z6096,(R u113 (R u83 Z2605 83) 113),(R u113 (R u83 Z2605 83) 113)⟩,⟨Z3574,Z7179,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z61,Z3886,(R (R Z7637 u28 28) u88 88),Z61⟩,⟨(R Z1147 u88 88),Z5184,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1968,Z5640,Z1968,Z1968⟩,⟨(R u49 Z2908 49),(R (R Z6464 u88 88) u104 104),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u72 Z289 72),Z4379,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R Z1386 u19 19),Z5280,(R Z1386 u19 19),(R Z1386 u19 19)⟩,⟨(R u44 (R u12 Z2252 12) 44),Z5742,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z3083,(R (R Z6628 u64 64) u104 104),Z3083,Z3083⟩⟩,⟨⟨(R Z562 u76 76),Z4587,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1528 93),Z5431,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2491 49),Z5960,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3339,Z6949,Z3339,Z3339⟩⟩,⟨⟨(R Z931 u81 81),Z5091,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1765,Z5533,Z1765,Z1765⟩,⟨(R u120 Z2661 120),Z6162,(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3633,Z7259,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4179,(R (R Z7697 u28 28) u104 104),(R u1 Z99 1)⟩,⟨Z1212,Z5216,Z1212,Z1212⟩,⟨Z2031,Z5662,Z2031,Z2031⟩,⟨Z2985,(R Z6512 u28 28),Z2985,Z2985⟩⟩,⟨⟨(R u72 Z329 72),Z4459,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1441,(R Z5310 u62 62),Z1441,Z1441⟩,⟨(R u109 Z2317 109),Z5774,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6698 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4632 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1566 29),Z5458,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2522,Z6008,Z2522,Z2522⟩,⟨Z3451,(R Z7011 u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u83 (R Z988 u81 81) 83),Z5114,(R u83 (R Z988 u81 81) 83),(R u83 (R Z988 u81 81) 83)⟩,⟨Z1821,(R Z5557 u62 62),Z1821,Z1821⟩,⟨(R u113 Z2726 113),Z6218,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3689,(R (R Z7352 u28 28) u64 64),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4220,(R Z7742 u104 104),(R u72 Z173 72)⟩,⟨Z1315,(R Z5239 u103 103),Z1315,Z1315⟩,⟨(R u106 Z2171 106),(R (R Z5685 u62 62) u103 103),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3017,Z6548,Z3017,Z3017⟩⟩,⟨⟨(R u65 Z446 65),(R Z4508 u62 62),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1470 29),Z5368,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2357 109),Z5804,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3260,(R Z6798 u104 104),Z3260,Z3260⟩⟩,⟨⟨Z776,Z4699,Z776,Z776⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5482 u103 103),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2554 113),(R Z6058 u28 28),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3512,Z7093,Z3512,Z3512⟩⟩,⟨⟨Z1035,(R Z5136 u62 62),Z1035,Z1035⟩,⟨Z1837,(R Z5586 u62 62),Z1837,Z1837⟩,⟨Z2777,(R Z6292 u64 64),Z2777,Z2777⟩,⟨Z3765,(R Z7512 u28 28),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3854,(R Z7540 u104 104),(R u65 Z32 65)⟩,⟨Z1117,Z5162,Z1117,Z1117⟩,⟨Z1936,(R Z5617 u103 103),Z1936,Z1936⟩,⟨(R u120 Z2867 120),Z6396,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z267,Z4332,Z267,Z267⟩,⟨Z1355,Z5265,Z1355,Z1355⟩,⟨Z2234,Z5720,Z2234,Z2234⟩,⟨Z3047,(R Z6598 u64 64),Z3047,Z3047⟩⟩,⟨⟨Z531,(R Z4557 u103 103),Z531,Z531⟩,⟨(R u93 Z1496 93),Z5407,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2411 109),(R Z5855 u62 62),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u120 Z3310 120),(R Z6873 u64 64),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z907,Z5068,Z907,Z907⟩,⟨Z1735,Z5515,Z1735,Z1735⟩,⟨(R u113 Z2615 113),(R Z6122 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3591,(R Z7204 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4147,(R Z7643 u88 88),(R u65 Z65 65)⟩,⟨(R Z1169 u19 19),Z5191,(R Z1169 u19 19),(R Z1169 u19 19)⟩,⟨(R Z1973 u104 104),(R Z5645 u62 62),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2934 113),(R Z6476 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z298,Z4403,Z298,Z298⟩,⟨(R u83 Z1391 83),(R Z5286 u103 103),(R u83 Z1391 83),(R u83 Z1391 83)⟩,⟨(R u44 (R u12 Z2262 12) 44),(R Z5750 u62 62),(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨Z3091,Z6660,Z3091,Z3091⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4600,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u93 Z1533 93),Z5437,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2505 49),Z5976,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3353,Z6955,Z3353,Z3353⟩⟩,⟨⟨(R u83 Z967 83),Z5097,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1788,Z5539,Z1788,Z1788⟩,⟨(R u120 Z2666 120),Z6178,(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3641,Z7285,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4187,(R (R Z7706 u28 28) u104 104),(R u65 Z116 65)⟩,⟨Z1254,Z5221,Z1254,Z1254⟩,⟨(R Z2052 u8 8),Z5669,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u106 Z2989 106),(R Z6520 u28 28),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z340,Z4467,Z340,Z340⟩,⟨Z1448,Z5317,Z1448,Z1448⟩,⟨(R u109 Z2321 109),Z5780,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3207,(R Z6712 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u80 Z709 80),(R (R Z4641 u62 62) u103 103),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1580 93),Z5464,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2526 49),Z6016,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3456,Z7054,Z3456,Z3456⟩⟩,⟨⟨Z1005,Z5121,Z1005,Z1005⟩,⟨Z1825,(R Z5563 u103 103),Z1825,Z1825⟩,⟨(R u120 Z2762 120),Z6238,(R u120 Z2762 120),(R u120 Z2762 120)⟩,⟨Z3719,(R (R Z7376 u64 64) u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z183,Z4235,(R Z7770 u104 104),Z183⟩,⟨(R Z1330 u28 28),(R Z5245 u62 62),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z5696 u62 62),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3028,Z6556,Z3028,Z3028⟩⟩,⟨⟨(R u12 Z460 12),Z4519,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u29 Z1476 29),Z5376,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z5809 u62 62),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R u120 Z3292 120),(R (R Z6821 u88 88) u104 104),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4707,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u80 Z1644 80),(R Z5487 u103 103),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2558 113),Z6066,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3540,(R (R Z7120 u28 28) u104 104),Z3540,Z3540⟩⟩,⟨⟨(R u93 Z1070 93),(R Z5140 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1848,Z5593,Z1848,Z1848⟩,⟨Z2785,(R Z6360 u28 28),Z2785,Z2785⟩,⟨Z3794,(R Z7517 u28 28),Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3810,(R Z7523 u104 104),(R u1 Z11 1)⟩,⟨(R u93 Z1088 93),Z5147,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1867 u104 104),Z5599,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2805,(R Z6370 u104 104),Z2805,Z2805⟩⟩,⟨⟨(R u65 Z221 65),(R Z4248 u62 62),(R Z7796 u64 64),(R u65 Z221 65)⟩,⟨Z1343,(R Z5250 u103 103),Z1343,Z1343⟩,⟨(R (R u106 Z2188 106) u108 108),Z5706,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨Z3033,(R Z6570 u104 104),Z3033,Z3033⟩⟩,⟨⟨Z502,Z4532,Z502,Z502⟩,⟨(R u93 Z1485 93),Z5385,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2382,(R Z5823 u103 103),Z2382,Z2382⟩,⟨Z3297,(R Z6834 u28 28),Z3297,Z3297⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4728,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5500,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2578 49),Z6080,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3560,(R Z7144 u64 64),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,Z7553,(R u1 Z38 1)⟩,⟨Z1138,(R Z5169 u103 103),Z1138,Z1138⟩,⟨Z1946,Z5624,Z1946,Z1946⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R Z6451 u28 28) u88 88),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u72 Z277 72),Z4348,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1360,Z5271,Z1360,Z1360⟩,⟨(R Z2239 u108 108),(R Z5727 u103 103),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3052,(R Z6612 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z555,Z4568,Z555,Z555⟩,⟨(R u29 Z1501 29),Z5421,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2433 u103 103),(R Z5866 u62 62),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3320,Z6903,Z3320,Z3320⟩⟩,⟨⟨Z923,Z5082,Z923,Z923⟩,⟨Z1751,Z5522,Z1751,Z1751⟩,⟨(R Z2650 u56 56),Z6136,(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3615,(R (R Z7227 u28 28) u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4156,(R (R Z7662 u88 88) u104 104),(R u65 Z70 65)⟩,⟨(R u83 Z1191 83),Z5205,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z1984,Z5653,Z1984,Z1984⟩,⟨(R u106 Z2975 106),(R Z6494 u28 28),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨Z320,Z4427,Z320,Z320⟩,⟨(R u83 Z1401 83),Z5298,(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨(R u45 Z2304 45),Z5758,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3102 u108 108),Z6676,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4615 u62 62),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1553,Z5445,Z1553,Z1553⟩,⟨(R u113 Z2511 113),Z5990,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3382,(R (R Z6974 u88 88) u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u83 Z979 83),Z5105,(R u83 Z979 83),(R u83 Z979 83)⟩,⟨(R Z1813 u103 103),Z5548,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2674,(R Z6190 u28 28),Z2674,Z2674⟩,⟨Z3649,(R Z7312 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4204,(R Z7718 u28 28),(R u65 Z127 65)⟩,⟨(R u93 Z1286 93),Z5229,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5675,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2999,(R (R Z6530 u28 28) u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4484 u103 103),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R Z1460 u76 76),Z5335,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 Z2326 109),(R Z5788 u62 62),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3234 u64 64),(R Z6763 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4675,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1592 93),Z5472,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2531 49),Z6030,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3464,Z7085,Z3464,Z3464⟩⟩,⟨⟨(R u83 Z1019 83),Z5127,(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨Z1830,(R Z5575 u62 62),Z1830,Z1830⟩,⟨Z2770,Z6254,Z2770,Z2770⟩,⟨Z3741,(R Z7502 u88 88),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3818,(R Z7531 u104 104),(R u65 Z21 65)⟩,⟨Z1098,Z5152,Z1098,Z1098⟩,⟨(R u45 Z1873 45),(R Z5606 u62 62),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u120 Z2817 120),Z6382,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u65 Z233 65),Z4280,(R (R Z7814 u64 64) u104 104),(R u65 Z233 65)⟩,⟨Z1347,(R Z5256 u62 62),Z1347,Z1347⟩,⟨(R u44 Z2199 44),Z5711,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3038,Z6582,Z3038,Z3038⟩⟩,⟨⟨(R Z506 u76 76),Z4544,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1489 93),(R Z5392 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2386 45),(R Z5829 u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u120 Z3301 120),Z6842,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨Z883,Z5059,Z883,Z883⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5507,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2602 113),Z6088,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3568,(R Z7169 u64 64),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3883,Z7562,(R u1 Z43 1)⟩,⟨(R Z1143 u88 88),Z5180,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1957,(R (R Z5630 u62 62) u103 103),Z1957,Z1957⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),(R Z6458 u88 88),(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u72 Z286 72),(R Z4364 u62 62),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R Z1383 u28 28),Z5276,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u44 Z2248 44),Z5738,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u44 Z3066 44),(R Z6624 u104 104),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R Z559 u76 76),Z4580,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1506 29),Z5428,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u80 Z2477 80),Z5954,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3333,(R Z6931 u64 64),Z3333,Z3333⟩⟩,⟨⟨Z928,Z5088,Z928,Z928⟩,⟨(R u106 Z1756 106),Z5529,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R Z2654 u56 56),Z6154,(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3619,(R Z7249 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4168,(R Z7688 u28 28),(R u1 Z89 1)⟩,⟨Z1202,Z5212,Z1202,Z1202⟩,⟨Z1999,Z5658,Z1999,Z1999⟩,⟨(R u106 Z2982 106),(R (R Z6502 u28 28) u104 104),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R Z324 u8 8),Z4447,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u83 Z1406 83),Z5304,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨(R u109 Z2314 109),(R Z5765 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6690,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4625 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1557 29),Z5451,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2516 113),(R Z5998 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3427,(R Z7001 u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u83 (R Z984 u81 81) 83),Z5110,(R u83 (R Z984 u81 81) 83),(R u83 (R Z984 u81 81) 83)⟩,⟨Z1818,Z5553,Z1818,Z1818⟩,⟨(R u113 Z2713 113),Z6200,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3675,(R (R Z7342 u64 64) u88 88),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z141,Z4215,(R Z7733 u104 104),Z141⟩,⟨(R u93 Z1299 93),Z5234,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2122 109),(R Z5681 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3006,(R Z6538 u104 104),Z3006,Z3006⟩⟩,⟨⟨(R u1 Z420 1),Z4503,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1465 u76 76),(R Z5361 u62 62),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u45 Z2333 45),(R (R Z5794 u62 62) u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3255,(R Z6778 u64 64),Z3255,Z3255⟩⟩,⟨⟨(R u80 Z755 80),(R Z4687 u62 62),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1606,Z5478,Z1606,Z1606⟩,⟨(R u113 Z2551 113),Z6048,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3491,Z7090,Z3491,Z3491⟩⟩,⟨⟨Z1029,Z5132,Z1029,Z1029⟩,⟨Z1834,Z5580,Z1834,Z1834⟩,⟨(R u120 Z2774 120),Z6274,(R u120 Z2774 120),(R u120 Z2774 120)⟩,⟨Z3762,(R Z7509 u88 88),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3843,Z7536,(R u65 Z27 65)⟩,⟨Z1111,(R Z5157 u103 103),Z1111,Z1111⟩,⟨(R Z1920 u103 103),Z5614,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2828,Z6390,Z2828,Z2828⟩⟩,⟨⟨Z256,Z4312,(R Z7848 u64 64),Z256⟩,⟨Z1352,(R Z5260 u103 103),Z1352,Z1352⟩,⟨Z2230,Z5716,Z2230,Z2230⟩,⟨Z3044,Z6592,Z3044,Z3044⟩⟩,⟨⟨(R u12 Z518 12),Z4552,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1493 93),Z5403,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2397 45),(R Z5836 u103 103),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u120 Z3305 120),(R Z6857 u104 104),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z903,Z5064,Z903,Z903⟩,⟨Z1731,Z5511,Z1731,Z1731⟩,⟨(R u113 Z2612 113),Z6106,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3575,(R Z7180 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4123,(R (R Z7638 u28 28) u88 88),(R u65 Z62 65)⟩,⟨Z1148,(R Z5185 u62 62),Z1148,Z1148⟩,⟨Z1969,(R Z5641 u62 62),Z1969,Z1969⟩,⟨(R u113 Z2921 113),(R Z6470 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z290,Z4380,Z290,Z290⟩,⟨(R u83 Z1388 83),Z5282,(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨(R u44 Z2259 44),Z5744,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3085,Z6654,Z3085,Z3085⟩⟩,⟨⟨(R Z563 u76 76),Z4588,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1530 93),Z5433,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2492 49),Z5962,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3341,Z6950,Z3341,Z3341⟩⟩,⟨⟨(R Z932 u81 81),Z5093,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1770,(R Z5534 u103 103),Z1770,Z1770⟩,⟨Z2662,Z6164,Z2662,Z2662⟩,⟨Z3635,(R Z7264 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4180,(R Z7699 u28 28),(R u1 Z101 1)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5217,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2032,(R Z5664 u103 103),Z2032,Z2032⟩,⟨(R u106 Z2986 106),(R Z6514 u28 28),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R u72 Z331 72),Z4460,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1443,Z5311,Z1443,Z1443⟩,⟨(R u109 Z2318 109),Z5776,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3195,(R Z6700 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R Z695 u16 16),(R Z4637 u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1567 29),Z5459,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2523 49),Z6010,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3452,(R (R Z7015 u64 64) u104 104),Z3452,Z3452⟩⟩,⟨⟨Z989,Z5117,Z989,Z989⟩,⟨Z1822,Z5558,Z1822,Z1822⟩,⟨Z2731,Z6226,Z2731,Z2731⟩,⟨Z3690,Z7353,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z4223 u103 103),(R Z7743 u104 104),(R u72 Z174 72)⟩,⟨Z1316,Z5241,Z1316,Z1316⟩,⟨(R u106 Z2179 106),(R Z5686 u103 103),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3018,Z6550,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z447 65),Z4511,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1473 29),(R Z5371 u62 62),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2358 109),(R Z5805 u62 62),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3261,(R Z6805 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4700,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5483 u103 103),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2555 113),(R Z6060 u28 28),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3528,(R Z7094 u64 64),Z3528,Z3528⟩⟩,⟨⟨(R Z1041 u88 88),Z5137,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u44 Z1838 44),Z5587,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2778,(R Z6354 u88 88),Z2778,Z2778⟩,⟨Z3767,(R Z7513 u28 28),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3855,(R Z7542 u104 104),(R (R u65 Z34 65) u81 81)⟩,⟨Z1119,(R Z5163 u62 62),Z1119,Z1119⟩,⟨Z1937,Z5619,Z1937,Z1937⟩,⟨(R u120 Z2868 120),(R Z6398 u64 64),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R Z268 u8 8),Z4333,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1356,(R Z5266 u62 62),Z1356,Z1356⟩,⟨Z2235,Z5722,Z2235,Z2235⟩,⟨Z3048,(R Z6600 u64 64),Z3048,Z3048⟩⟩,⟨⟨Z538,(R Z4559 u103 103),Z538,Z538⟩,⟨(R u93 Z1497 93),Z5409,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2412 109),Z5856,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3313,Z6876,Z3313,Z3313⟩⟩,⟨⟨Z908,Z5070,Z908,Z908⟩,⟨(R Z1736 u42 42),Z5516,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 (R u83 Z2616 83) 113),(R Z6124 u88 88),(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩,⟨Z3593,Z7205,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4148,(R (R Z7644 u88 88) u104 104),(R u65 Z66 65)⟩,⟨Z1172,(R Z5192 u62 62),Z1172,Z1172⟩,⟨(R Z1974 u104 104),Z5646,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2942,(R Z6480 u88 88),Z2942,Z2942⟩⟩,⟨⟨Z300,Z4404,Z300,Z300⟩,⟨(R u83 Z1394 83),(R Z5287 u103 103),(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨(R u44 (R Z2263 u42 42) 44),Z5751,(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩,⟨Z3093,Z6662,Z3093,Z3093⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4603,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u93 Z1534 93),Z5438,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2506 113),(R Z5982 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3357,Z6956,Z3357,Z3357⟩⟩,⟨⟨(R u83 Z968 83),Z5099,(R u83 Z968 83),(R u83 Z968 83)⟩,⟨Z1789,(R Z5540 u62 62),Z1789,Z1789⟩,⟨(R u120 Z2667 120),Z6179,(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z3642,(R Z7308 u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z4188,(R (R Z7707 u28 28) u104 104),(R u83 (R u65 Z117 65) 83)⟩,⟨(R u29 Z1255 29),Z5222,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z5670 u62 62),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z2990,(R Z6522 u28 28),Z2990,Z2990⟩⟩,⟨⟨Z343,Z4468,Z343,Z343⟩,⟨Z1450,Z5318,Z1450,Z1450⟩,⟨(R u109 Z2322 109),(R Z5781 u62 62),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3208,(R Z6747 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4643 u62 62) u103 103),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1581 93),(R Z5465 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2527 49),Z6018,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3458,(R Z7060 u104 104),Z3458,Z3458⟩⟩,⟨⟨Z1008,Z5122,Z1008,Z1008⟩,⟨(R u44 Z1826 44),(R (R Z5564 u62 62) u103 103),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u120 Z2763 120),(R Z6246 u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩,⟨Z3729,(R Z7387 u64 64),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4236,(R Z7771 u104 104),(R u72 Z186 72)⟩,⟨(R Z1333 u28 28),Z5246,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R (R u106 Z2184 106) u108 108),Z5699,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨Z3029,Z6558,Z3029,Z3029⟩⟩,⟨⟨(R u12 Z471 12),Z4520,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1477 29),Z5379,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z5810,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3293,(R (R Z6828 u64 64) u88 88),Z3293,Z3293⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4708,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u80 Z1648 80),Z5494,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2574,Z6068,Z2574,Z2574⟩,⟨Z3542,(R Z7124 u28 28),Z3542,Z3542⟩⟩,⟨⟨(R u93 Z1076 93),Z5142,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1854,Z5595,Z1854,Z1854⟩,⟨Z2787,Z6362,Z2787,Z2787⟩,⟨Z3795,(R Z7518 u28 28),Z3795,Z3795⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32744 ok32744)
