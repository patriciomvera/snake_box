import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s36115 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391755) (lf 1130538762373087342) (lf 57349)) (node (lf 3825541157) (lf 1135007172595253302) (lf 3825541157) (lf 3825541157)) (node (lf 57729259986953) (lf 864790088797028392) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892515) (lf 116561923440716) (lf 1892515) (lf 1892515))) (node (node (lf 598025) (lf 3539279) (lf 9076861011850404134926) (lf 598025)) (node (lf 3691421747) (lf 1135030259721961539) (lf 3691421747) (lf 3691421747)) (node (lf 12322920488879339946054) (lf 7084333445201925619756) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 131957033566408) (lf 1130493675550572552) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 117108525670547) (lf 3473791) (lf 7969885253729721565240) (lf 117108525670547)) (node (lf 35737953542185) (lf 8855301932278463594524) (lf 35737953542185) (lf 35737953542185)) (node (lf 103367511432038939215151126) (lf 8265006131814288850990) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1144046262788341934) (lf 738675561106538518) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10551960965571011592206) (lf 112161125400616) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8523341871) (lf 810734799580200990) (lf 8523341871) (lf 8523341871)) (node (lf 8389369885) (lf 9372080995515052818484) (lf 8389369885) (lf 8389369885)) (node (lf 135805189939383) (lf 1130537659237564472) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1335435) (lf 3408159) (lf 6125057697579801018376) (lf 1335435)) (node (lf 8633859947400709554314) (lf 12885450816) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311039013061) (lf 12214255656) (lf 119311039013061) (lf 119311039013061)) (node (lf 6778560549) (lf 14362001486) (lf 6778560549) (lf 6778560549))) (node (node (lf 11611119755) (lf 3375457) (lf 6789140491931134230550) (lf 11611119755)) (node (lf 101716973740197) (lf 17047249022) (lf 101716973740197) (lf 101716973740197)) (node (lf 7718232147) (lf 9297978762848117375020) (lf 7718232147) (lf 7718232147)) (node (lf 68726792233005) (lf 1044920334828765192) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5838921751) (lf 954848888547205148) (lf 1107999870696734788) (lf 5838921751)) (node (lf 516123) (lf 116558702215196) (lf 516123) (lf 516123)) (node (lf 9076798001593970114710) (lf 11677581358) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16175145169) (lf 1107970730551590934) (lf 16175145169) (lf 16175145169))) (node (node (lf 15033958558) (lf 819749701120606252) (lf 15033958558) (lf 15033958558)) (node (lf 12953559225) (lf 109961766567966) (lf 12953559225) (lf 12953559225)) (node (lf 6510338079) (lf 116560447045686) (lf 6510338079) (lf 6510338079)) (node (lf 68727329366077) (lf 1130534361507938372) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1220741) (lf 3391797) (lf 936856483759947784) (lf 1220741)) (node (lf 4228243471) (lf 13690830915) (lf 4228243471) (lf 4228243471)) (node (lf 1663051) (lf 13422362664) (lf 1663051) (lf 1663051)) (node (lf 7986864231) (lf 138552693194836) (lf 7986864231) (lf 7986864231))) (node (node (lf 5301723143) (lf 3342697) (lf 9076861016248450646038) (lf 5301723143)) (node (lf 9002857885867424645268) (lf 954848888546983964) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135043605) (lf 1008900880974069804) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104127590573) (lf 882790748645785614) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3825393685) (lf 878296495940796446) (lf 9076861052532334362712) (lf 3825393685)) (node (lf 2056363) (lf 783713199668396062) (lf 2056363) (lf 2056363)) (node (lf 123159866671304) (lf 9372080992216517935150) (lf 123159866671304) (lf 123159866671304)) (node (lf 68727329169461) (lf 1130533259848810532) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 125906229502117) (lf 878301994572759086) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747322053) (lf 9298122870339612098590) (lf 117111747322053) (lf 117111747322053)) (node (lf 1585320401457348696) (lf 1080969471202017344) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17114783983) (lf 118761215164443) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 4765048839) (lf 3227973) (lf 9002677718788222386190) (lf 4765048839)) (node (lf 385069) (lf 139651063988302) (lf 385069) (lf 385069)) (node (lf 130306155323595) (lf 14227767336) (lf 130306155323595) (lf 130306155323595)) (node (lf 9076870068535266164902) (lf 139654889193596) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10134659219) (lf 3277175) (lf 1098992669294493732) (lf 10134659219)) (node (lf 135801968418983) (lf 6715425576528734748700) (lf 135801968418983) (lf 135801968418983)) (node (lf 9003002018649834406084) (lf 9372026947921477763116) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69826438291535) (lf 1130493676355878932) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 253979) (lf 1080971123556745246) (lf 253979) (lf 253979)) (node (lf 16980123837) (lf 774706002561171486) (lf 16980123837) (lf 16980123837)) (node (lf 1728715) (lf 112162266251316) (lf 1728715) (lf 1728715)) (node (lf 9298262528114529304756) (lf 1130533259983028262) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 127005875298439) (lf 98961281417251) (lf 127005875298439) (lf 127005875298439)) (node (lf 98531217821735768159698950) (lf 963864884028997672) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 843877) (lf 13422411848) (lf 843877) (lf 843877)) (node (lf 1144052859925168320) (lf 1130534362850115672) (lf 1144052859925168320) (lf 1144052859925168320))))) (node (node (node (node (lf 548883) (lf 3522833) (lf 6789068426640514777096) (lf 548883)) (node (lf 57728185999397) (lf 918841539252813888) (lf 57728185999397) (lf 57728185999397)) (node (lf 57730333745161) (lf 954862082686615592) (lf 57730333745161) (lf 57730333745161)) (node (lf 1990851) (lf 9371909871923351961676) (lf 1990851) (lf 1990851))) (node (node (lf 109960357789828) (lf 3539285) (lf 7305586274501646270484) (lf 109960357789828)) (node (lf 12282388627) (lf 16107462768) (lf 12282388627) (lf 12282388627)) (node (lf 100949364644899552838074382) (lf 95669054717996) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906726059) (lf 1130504670667014152) (lf 15906726059) (lf 15906726059))) (node (node (lf 117110136348821) (lf 734173611149213724) (lf 1071971072872398904) (lf 117110136348821)) (node (lf 106115288719541) (lf 9298059818845317169180) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610110881943) (lf 900815588220796974) (lf 122610110881943) (lf 122610110881943)) (node (lf 7584211053) (lf 1130504671606538262) (lf 7584211053) (lf 7584211053))) (node (node (lf 12819095703) (lf 123158389325864) (lf 12819095703) (lf 12819095703)) (node (lf 12953575583) (lf 9297969747952281223198) (lf 12953575583) (lf 12953575583)) (node (lf 15101304989) (lf 7896107283534492270646) (lf 15101304989) (lf 15101304989)) (node (lf 1112522164304265398) (lf 1130512371275055172) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 7158066364012550996100) (lf 3522847) (lf 8560027915313891016712) (lf 7158066364012550996100)) (node (lf 130303739125925) (lf 109964249645128) (lf 130303739125925) (lf 130303739125925)) (node (lf 119310502109321) (lf 105558351282216) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241445) (lf 1144037459110920270) (lf 15638241445) (lf 15638241445))) (node (node (lf 13758603397) (lf 3490145) (lf 9076536757075279380502) (lf 13758603397)) (node (lf 103916265447589) (lf 6641539521041959993372) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309199059) (lf 105564659515436) (lf 16309199059) (lf 16309199059)) (node (lf 132507057873101) (lf 1071941932593037320) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 118208171532435) (lf 1080949679992627228) (lf 1044949476047650886) (lf 118208171532435)) (node (lf 1548467) (lf 8855401011470265925660) (lf 1548467) (lf 1548467)) (node (lf 6510288983) (lf 9298113871936450363438) (lf 6510288983) (lf 6510288983)) (node (lf 7986896979) (lf 1130504672546062372) (lf 7986896979) (lf 7986896979))) (node (node (lf 319523) (lf 900827139401121836) (lf 319523) (lf 319523)) (node (lf 581699) (lf 112160789856286) (lf 581699) (lf 581699)) (node (lf 8523604047) (lf 123157516910646) (lf 8523604047) (lf 8523604047)) (node (lf 14020088513050138345532) (lf 138002669551686) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 13221666949) (lf 3424567) (lf 7969885227341442498568) (lf 13221666949)) (node (lf 96218744414351) (lf 1144026466477916236) (lf 96218744414351) (lf 96218744414351)) (node (lf 15772262603) (lf 1008918473160097832) (lf 15772262603) (lf 15772262603)) (node (lf 7986798631) (lf 131955757547606) (lf 7986798631) (lf 7986798631))) (node (node (lf 43433863667727) (lf 3211631) (lf 8560036937906308562980) (lf 43433863667727)) (node (lf 65424767508503) (lf 10469310492) (lf 65424767508503) (lf 65424767508503)) (node (lf 102762974726246480931749908) (lf 1144008871808450604) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9298240007368016167084) (lf 114358738968590) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5973155863) (lf 864777994370547742) (lf 5973155863) (lf 5973155863)) (node (lf 4362575917) (lf 900806791724859422) (lf 4362575917) (lf 4362575917)) (node (lf 778323) (lf 7527136372163099492404) (lf 778323) (lf 778323)) (node (lf 13724936101521842143284) (lf 828753601303609382) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1026919682631049378) (lf 107214061289518) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 117111478853765) (lf 9298239963929923944478) (lf 117111478853765) (lf 117111478853765)) (node (lf 193520556802136) (lf 8855392024062220468288) (lf 193520556802136) (lf 193520556802136)) (node (lf 17114833121) (lf 127557308735592) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 13355786375) (lf 3162439) (lf 936838891976294414) (lf 13355786375)) (node (lf 532527) (lf 1135023665269669972) (lf 532527) (lf 532527)) (node (lf 15906480331) (lf 14362001448) (lf 15906480331) (lf 15906480331)) (node (lf 13282160193960349040680) (lf 137999849668635) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 14161207443) (lf 3219847) (lf 9076861023945032040484) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 8855247889082935050268) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002017000365523092) (lf 7084360467899201519662) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 110621361578709332567834702) (lf 1130504671472320532) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1269907) (lf 13087522846) (lf 1269907) (lf 1269907)) (node (lf 12684992669) (lf 94568603549726) (lf 12684992669) (lf 12684992669)) (node (lf 1663131) (lf 12080234548) (lf 1663131) (lf 1663131)) (node (lf 69826975260727) (lf 882806692436803640) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1035927981061849222) (lf 12080144436) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 127008023044231) (lf 1144008871808172072) (lf 127008023044231) (lf 127008023044231)) (node (lf 843843) (lf 116561655005256) (lf 843843) (lf 843843)) (node (lf 3195139) (lf 1130533264412213352) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204357) (lf 3424537) (lf 9002677715489687502856) (lf 1204357)) (node (lf 7046766601) (lf 963875879145463872) (lf 7046766601) (lf 7046766601)) (node (lf 128106595147973) (lf 12080021544) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315726437) (lf 9298239989218691383372) (lf 7315726437) (lf 7315726437))) (node (node (lf 13422895236) (lf 3490135) (lf 936838892378947604) (lf 13422895236)) (node (lf 1482805) (lf 1135039058432458864) (lf 1482805) (lf 1482805)) (node (lf 132506252353737) (lf 98967589650476) (lf 132506252353737) (lf 132506252353737)) (node (lf 9224444023324234301610) (lf 891787497707888648) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 954862087519248530) (lf 810737553593761820) (lf 8781623057767711047736) (lf 954862087519248530)) (node (lf 12886417590) (lf 9298077833243826683932) (lf 12886417590) (lf 12886417590)) (node (lf 135804116164807) (lf 7822338317239982850094) (lf 135804116164807) (lf 135804116164807)) (node (lf 16175194349) (lf 114359612391446) (lf 16175194349) (lf 16175194349))) (node (node (lf 8191210140077751713934) (lf 1335336) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325175) (lf 8264961087021922041886) (lf 17114325175) (lf 17114325175)) (node (lf 16980353229) (lf 112162400469046) (lf 16980353229) (lf 16980353229)) (node (lf 1024123) (lf 972885282054144068) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4630585349) (lf 3326245) (lf 8560036922513145774088) (lf 4630585349)) (node (lf 15906218149) (lf 13423370312) (lf 15906218149) (lf 15906218149)) (node (lf 128107132035209) (lf 12885426216) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443547845) (lf 16912449614) (lf 16443547845) (lf 16443547845))) (node (node (lf 112160656146564) (lf 3195235) (lf 9076626829067826954262) (lf 112160656146564)) (node (lf 134702591025317) (lf 86871887822876) (lf 134702591025317) (lf 134702591025317)) (node (lf 8929188018558074372242) (lf 7822320301741961707564) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 130307900154029) (lf 1107970729612066824) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118209782210711) (lf 13087506460) (lf 9076861042636729712710) (lf 118209782210711)) (node (lf 1564851) (lf 123155772080156) (lf 1564851) (lf 1564851)) (node (lf 6510288969) (lf 9298122879135705120814) (lf 6510288969) (lf 6510288969)) (node (lf 16577880275) (lf 1130512369127571492) (lf 16577880275) (lf 16577880275))) (node (node (lf 1368227) (lf 954870334929666092) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 1080950779504345118) (lf 1630403) (lf 1630403)) (node (lf 17114603743) (lf 139650191573046) (lf 17114603743) (lf 17114603743)) (node (lf 2089087) (lf 1044943975603830854) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1543577607) (lf 3350935) (lf 1071971069651173384) (lf 1543577607)) (node (lf 131403384938639) (lf 117653516173379) (lf 131403384938639) (lf 131403384938639)) (node (lf 1679437) (lf 123151745400872) (lf 1679437) (lf 1679437)) (node (lf 15638257863) (lf 9372081014206750490710) (lf 15638257863) (lf 15638257863))) (node (node (lf 86871016292486) (lf 3178869) (lf 936856485638996004) (lf 86871016292486)) (node (lf 93696104730989123407855638) (lf 9371720694350722990108) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470319301) (lf 9371900847131911159852) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298240007367613317292) (lf 1130522263255973902) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5973155849) (lf 918821190502998046) (lf 5973155849) (lf 5973155849)) (node (lf 4094074909) (lf 1008893184392364062) (lf 4094074909) (lf 4094074909)) (node (lf 1827037) (lf 8855301945472603127860) (lf 1827037) (lf 1827037)) (node (lf 139104664461525) (lf 1130512369261789222) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 88858040197222780681601030) (lf 1080971124630487086) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7822338331541218279556) (lf 783720896249823272) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101305049) (lf 123158187999296) (lf 15101305049) (lf 15101305049)) (node (lf 17114603713) (lf 130855843618926) (lf 17114603713) (lf 17114603713)))) (node (node (node (lf 11208417415) (lf 3457353) (lf 8781478919489890746382) (lf 11208417415)) (node (lf 7583834157) (lf 14362632278) (lf 7583834157) (lf 7583834157)) (node (lf 15906513101) (lf 1135030259721961512) (lf 15906513101) (lf 15906513101)) (node (lf 13282160193960214593576) (lf 138005084799003) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1946329107) (lf 3441021) (lf 972891879862108198) (lf 1946329107)) (node (lf 9076653869361651826838) (lf 7527091322972686172188) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106488855) (lf 819750794927980590) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192058031) (lf 114359612375060) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10478164998020038606868) (lf 1144003926154002462) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362592311) (lf 783713201815928862) (lf 4362592311) (lf 4362592311)) (node (lf 6510321741) (lf 117659824472116) (lf 6510321741) (lf 6510321741)) (node (lf 13798732086116386390070) (lf 138002669436984) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 22542605918217) (lf 878307492667850806) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486466154191170060422) (lf 900815587817930792) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892581) (lf 138551887888456) (lf 1892581) (lf 1892581)) (node (lf 3326211) (lf 1130534364192292972) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204359) (lf 3473693) (lf 936831194992132104) (lf 1204359)) (node (lf 11611234443) (lf 1008913531800387648) (lf 11611234443) (lf 11611234443)) (node (lf 114912455614601) (lf 100060793061416) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852630117) (lf 14227767374) (lf 7852630117) (lf 7852630117))) (node (node (lf 1663115) (lf 3440987) (lf 7969876226739257507860) (lf 1663115)) (node (lf 64324987297813) (lf 16912449603) (lf 64324987297813) (lf 64324987297813)) (node (lf 131956429430984) (lf 819749695416352812) (lf 131956429430984) (lf 131956429430984)) (node (lf 68727060930637) (lf 138002669043720) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 2080563219) (lf 900827138327379996) (lf 7969885260326791331908) (lf 2080563219)) (node (lf 499739) (lf 10469621788) (lf 499739) (lf 499739)) (node (lf 8191327264458147414166) (lf 954858784151945262) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16175194321) (lf 1062934734277804054) (lf 16175194321) (lf 16175194321))) (node (node (lf 15101075613) (lf 139646432772131) (lf 15101075613) (lf 15101075613)) (node (lf 1581121) (lf 8265006123018195828766) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 1080963973643878454) (lf 1826911) (lf 1826911)) (node (lf 2056435) (lf 1130531062973005892) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1122437) (lf 3326247) (lf 8560117987306438590472) (lf 1122437)) (node (lf 3154468879) (lf 112163272900684) (lf 3154468879) (lf 3154468879)) (node (lf 8560226109437932765320) (lf 109956397858856) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449944167) (lf 123159530176596) (lf 7449944167) (lf 7449944167))) (node (node (lf 112161730035844) (lf 3178857) (lf 972891878788366358) (lf 112161730035844)) (node (lf 9002857885867424759972) (lf 819740897712603164) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327403610181) (lf 112161729380396) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104396091597) (lf 738675560569667598) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 963870386419851410) (lf 1144000075715338268) (lf 1071984268622545000) (lf 963870386419851410)) (node (lf 1466539) (lf 138548935098396) (lf 1466539) (lf 1466539)) (node (lf 123709622493385) (lf 131953073193006) (lf 123709622493385) (lf 123709622493385)) (node (lf 2007157) (lf 1130522264732368932) (lf 2007157) (lf 2007157))) (node (node (lf 29140078370853) (lf 13087637548) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115943860034904130) (lf 116558836432926) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 17114587295) (lf 7822338327135587500096) (lf 17114587295) (lf 17114587295)) (node (lf 14093884496544902529086) (lf 1071965573368102982) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 2617368583) (lf 3522881) (lf 9076861008551869251592) (lf 2617368583)) (node (lf 1071961176664260750) (lf 1597518) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1495245658989871172) (lf 139646433083432) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 16040911015) (lf 9372081019704308629600) (lf 16040911015) (lf 16040911015))) (node (node (lf 783713206178758790) (lf 3162487) (lf 972891879727890468) (lf 783713206178758790)) (node (lf 101717107859607) (lf 8855220867485170778140) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704738771141) (lf 123156845821996) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129856700463) (lf 1130533258372415502) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1261056277933637640) (lf 954870333990141982) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 8389107741) (lf 1144001175226744862) (lf 8389107741) (lf 8389107741)) (node (lf 1810587) (lf 109963242962996) (lf 1810587) (lf 1810587)) (node (lf 1135041812513980628) (lf 1130522264866586662) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 88859811120685952352403462) (lf 1135002774548742190) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 900814488306286632) (lf 1630279) (lf 1630279)) (node (lf 15101272273) (lf 138551351017536) (lf 15101272273) (lf 15101272273)) (node (lf 16175079617) (lf 1044953871208480856) (lf 16175079617) (lf 16175079617)))) (node (node (node (lf 1122313) (lf 3490125) (lf 1071971070053826574) (lf 1122313)) (node (lf 925737) (lf 15033720928) (lf 925737) (lf 925737)) (node (lf 8707854109071898132676) (lf 1144046255204073512) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131957033582820) (lf 1130484879457419272) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 5704687637) (lf 3359103) (lf 9076861025044543668262) (lf 5704687637)) (node (lf 31339772813353) (lf 9297978754052024352796) (lf 31339772813353) (lf 31339772813353)) (node (lf 65427317907527) (lf 9371765740242601426990) (lf 65427317907527) (lf 65427317907527)) (node (lf 1144046262788374758) (lf 1062934734143586324) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1810589) (lf 105564055535656) (lf 1810589) (lf 1810589)) (node (lf 4228309039) (lf 95668115193886) (lf 4228309039) (lf 4228309039)) (node (lf 8389369941) (lf 9298239976024551850036) (lf 8389369941) (lf 8389369941)) (node (lf 135805995245751) (lf 1130531062167699512) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7046766631) (lf 1080963977066709046) (lf 7046766631) (lf 7046766631)) (node (lf 57729259987013) (lf 1008901980485435432) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876131) (lf 963882476215320652) (lf 1876131) (lf 1876131)) (node (lf 3482023) (lf 1108015261108060268) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 286725) (lf 3522827) (lf 1130538762775740532) (lf 286725)) (node (lf 2751766537) (lf 1144014371850010678) (lf 2751766537) (lf 2751766537)) (node (lf 57730333745221) (lf 900818886352863272) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990891) (lf 9298113888429124780108) (lf 1990891) (lf 1990891))) (node (node (lf 4899282953) (lf 3277139) (lf 6051207677487115059220) (lf 4899282953)) (node (lf 12282405043) (lf 1144037461594194016) (lf 12282405043) (lf 12282405043)) (node (lf 12322848423038629232654) (lf 783720898397323308) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7449976939) (lf 747682759421771784) (lf 7449976939) (lf 7449976939))) (node (node (lf 117110136283283) (lf 3506559) (lf 9076689898154307928120) (lf 117110136283283)) (node (lf 4362543157) (lf 105563585773596) (lf 4362543157) (lf 4362543157)) (node (lf 135804250415315) (lf 8855301942174068244526) (lf 135804250415315) (lf 135804250415315)) (node (lf 1144045712696983726) (lf 747682760361295894) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10551960982613777399830) (lf 5234819107) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523341855) (lf 8264952079822667284510) (lf 8523341855) (lf 8523341855)) (node (lf 15101305045) (lf 7527136373262611120182) (lf 15101305045) (lf 15101305045)) (node (lf 1144050111280365782) (lf 1130538758749208632) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 1597579) (lf 3440927) (lf 6789140484234552836104) (lf 1597579)) (node (lf 1417261) (lf 13087801408) (lf 1417261) (lf 1417261)) (node (lf 128107132035269) (lf 1135007169977434152) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906709733) (lf 1135024762163740750) (lf 15906709733) (lf 15906709733))) (node (node (lf 13758603403) (lf 3408225) (lf 7305649325995941199894) (lf 13758603403)) (node (lf 99517816152213) (lf 1144052854756982908) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839151123) (lf 9371765739143089799212) (lf 5839151123) (lf 5839151123)) (node (lf 110016824881924623630630988) (lf 1130531058946473992) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 47832447049751) (lf 963856087936163868) (lf 8560262135479863541828) (lf 47832447049751)) (node (lf 1007679) (lf 9298113862040845713436) (lf 1007679) (lf 1007679)) (node (lf 1777753) (lf 1135002771931119662) (lf 1777753) (lf 1777753)) (node (lf 1085498367919587536) (lf 1130538756467507222) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 15033958556) (lf 864785697394393132) (lf 15033958556) (lf 15033958556)) (node (lf 1581245) (lf 7822338308443889827870) (lf 1581245) (lf 1581245)) (node (lf 6376054863) (lf 117659958689846) (lf 6376054863) (lf 6376054863)) (node (lf 14020088513050675347548) (lf 1130537660042870852) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1351813) (lf 3424565) (lf 7969876220142187741192) (lf 1351813)) (node (lf 7449468943) (lf 13691805772) (lf 7449468943) (lf 7449468943)) (node (lf 5302231115) (lf 1135017065582231592) (lf 5302231115) (lf 5302231115)) (node (lf 7449927751) (lf 139652204838996) (lf 7449927751) (lf 7449927751))) (node (node (lf 3154370575) (lf 3195245) (lf 6789149506826970382372) (lf 3154370575)) (node (lf 1499191) (lf 963856087935942684) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 1080958476085739564) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 130307497500845) (lf 1130511268139532302) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5972877333) (lf 783715955963707422) (lf 9076861061328427384936) (lf 5972877333)) (node (lf 2056347) (lf 810734797835272222) (lf 2056347) (lf 2056347)) (node (lf 778333) (lf 100067638165556) (lf 778333) (lf 778333)) (node (lf 13724936101522781798484) (lf 1130534359360454692) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 125905692565637) (lf 900827139535339566) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840344261) (lf 9371909846634584522782) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401457348696) (lf 12885540928) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17114718431) (lf 118761215713368) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 9597689991) (lf 3260741) (lf 6124994650483552600078) (lf 9597689991)) (node (lf 7583686701) (lf 14228414548) (lf 7583686701) (lf 7583686701)) (node (lf 14027432139) (lf 1135023662652096552) (lf 14027432139) (lf 14027432139)) (node (lf 1908841) (lf 137997836312584) (lf 1908841) (lf 1908841))) (node (node (lf 12013707411) (lf 3342711) (lf 1107999868549251108) (lf 12013707411)) (node (lf 135801968418967) (lf 7084360458003596869660) (lf 135801968418967) (lf 135801968418967)) (node (lf 8117540287063797563540) (lf 138550008840236) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 69826438291503) (lf 747682760227078164) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 221195) (lf 10603487262) (lf 221195) (lf 221195)) (node (lf 12685058221) (lf 7895981169550786134046) (lf 12685058221) (lf 12685058221)) (node (lf 2056403) (lf 9298077846437966217268) (lf 2056403) (lf 2056403)) (node (lf 1135041811574325428) (lf 1130534359494672422) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 819750800901554310) (lf 954862087988478004) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 127008023060679) (lf 1008900880973791272) (lf 127008023060679) (lf 127008023060679)) (node (lf 942181) (lf 1135017065582280776) (lf 942181) (lf 942181)) (node (lf 139654084690112) (lf 1130537661385048152) (lf 139654084690112) (lf 139654084690112))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178773) (lf 936830095480487944) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 105558351306816) (lf 57727112224777) (lf 57727112224777)) (node (lf 12101532535098123517960) (lf 963869282075574312) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1990819) (lf 123158993305676) (lf 1990819) (lf 1990819))) (node (node (lf 109960357789828) (lf 3359063) (lf 936831195797438484) (lf 109960357789828)) (node (lf 16308953267) (lf 16107044931) (lf 16308953267) (lf 16308953267)) (node (lf 123709085556937) (lf 9371729710346070769708) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040943819) (lf 882780298318929928) (lf 16040943819) (lf 16040943819))) (node (node (lf 117110136283269) (lf 711654507528044572) (lf 1098992670636671032) (lf 117110136283269)) (node (lf 105565532897460) (lf 8265060165114212745244) (lf 105565532897460) (lf 105565532897460)) (node (lf 135804250415303) (lf 7822320302841473335342) (lf 135804250415303) (lf 135804250415303)) (node (lf 7584211049) (lf 882790749182656534) (lf 7584211049) (lf 7584211049))) (node (node (lf 14966579351) (lf 131948911853603) (lf 14966579351) (lf 14966579351)) (node (lf 17114341567) (lf 7379517371482252951582) (lf 17114341567) (lf 17114341567)) (node (lf 14832804045) (lf 109963377180726) (lf 14832804045) (lf 14832804045)) (node (lf 1144050110474928310) (lf 114362363895876) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 1089541) (lf 3178789) (lf 6789149491433807593480) (lf 1089541)) (node (lf 15906218155) (lf 1080973874818842696) (lf 15906218155) (lf 15906218155)) (node (lf 128106595131529) (lf 954868679756480552) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443613413) (lf 16107044942) (lf 16443613413) (lf 16443613413))) (node (node (lf 13758734469) (lf 3514795) (lf 7305739397988488773654) (lf 13758734469)) (node (lf 103916265447573) (lf 6715326497336932417564) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295916691) (lf 9298023798844391161900) (lf 14295916691) (lf 14295916691)) (node (lf 132507057873069) (lf 1130534357481406472) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 118209782145171) (lf 1080971123422527516) (lf 1107999870830952518) (lf 118209782145171)) (node (lf 1548459) (lf 117658213859356) (lf 1548459) (lf 1548459)) (node (lf 5973401673) (lf 9371900848231422787630) (lf 5973401673) (lf 5973401673)) (node (lf 16577896691) (lf 882795697320525860) (lf 16577896691) (lf 16577896691))) (node (node (lf 352291) (lf 918841537910636588) (lf 352291) (lf 352291)) (node (lf 614467) (lf 9298077834343338311710) (lf 614467) (lf 614467)) (node (lf 6375989279) (lf 9371954895824997842998) (lf 6375989279) (lf 6375989279)) (node (lf 114852565098911132447113276) (lf 972886377069330459) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13221798021) (lf 3359035) (lf 8560181037701221892104) (lf 13221798021)) (node (lf 131403384971431) (lf 1144026463994478659) (lf 131403384971431) (lf 131403384971431)) (node (lf 13758980235) (lf 1080976068271767592) (lf 13758980235) (lf 13758980235)) (node (lf 6912794663) (lf 9372026971011221946454) (lf 6912794663) (lf 6912794663))) (node (node (lf 96217938911371) (lf 3244399) (lf 936849888569131044) (lf 96217938911371)) (node (lf 65424633159703) (lf 1134992876326158364) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311307530437) (lf 8855392013067104190508) (lf 119311307530437) (lf 119311307530437)) (node (lf 8855504637150434525356) (lf 114359612325902) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3825377289) (lf 878307491057238046) (lf 3825377289) (lf 3825377289)) (node (lf 4362575901) (lf 918821190502776862) (lf 4362575901) (lf 4362575901)) (node (lf 778315) (lf 864790089736650804) (lf 778315) (lf 778315)) (node (lf 139104664576213) (lf 1130504672680280102) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1026915284114751620) (lf 954870335063883822) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377247941) (lf 138549069316126) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101321433) (lf 116561118134336) (lf 15101321433) (lf 15101321433)) (node (lf 17114833089) (lf 138004280246376) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 10134610055) (lf 3211591) (lf 936839991487938574) (lf 10134610055)) (node (lf 925743) (lf 1135023667417153620) (lf 925743) (lf 925743)) (node (lf 130306155323589) (lf 1144031961552699432) (lf 130306155323589) (lf 130306155323589)) (node (lf 108807456308923179341512744) (lf 138001057775643) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14161436819) (lf 3375485) (lf 936849888703348774) (lf 14161436819)) (node (lf 9076653869361651925158) (lf 98966515908636) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002018649834291348) (lf 8264952088618760306734) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 110621361578709332567834670) (lf 882790749048438804) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1269899) (lf 1134996726899245086) (lf 1269899) (lf 1269899)) (node (lf 16980091053) (lf 7084333437505344225310) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956932425629850) (lf 1135006070466002996) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 69826975162455) (lf 1130511270958104632) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 8486322024707295297670) (lf 13087703092) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035945575462789314) (lf 810743593928343592) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 876611) (lf 117661166649416) (lf 876611) (lf 876611)) (node (lf 3219847) (lf 1130534363923857512) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 3375389) (lf 6051207670890045292552) (lf 1335429)) (node (lf 57728185999369) (lf 963877535526600768) (lf 57728185999369) (lf 57728185999369)) (node (lf 110514274869385) (lf 1135006070465789992) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852597349) (lf 138552156323916) (lf 7852597349) (lf 7852597349))) (node (node (lf 9814001136677396004875) (lf 3539287) (lf 936849887495389204) (lf 9814001136677396004875)) (node (lf 31339638464533) (lf 1135039060579942512) (lf 31339638464533) (lf 31339638464533)) (node (lf 123159329734856) (lf 9297969755648862617644) (lf 123159329734856) (lf 123159329734856)) (node (lf 1941613) (lf 891797947497889800) (lf 1941613) (lf 1941613))) (node (node (lf 954862087049461892) (lf 864780749122306076) (lf 9076770962947600744504) (lf 954862087049461892)) (node (lf 12886417588) (lf 9371864809538799108124) (lf 12886417588) (lf 12886417588)) (node (lf 118211661586583) (lf 8265060175009817395246) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507192107217) (lf 138002669158422) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12953313437) (lf 548904) (lf 12953313437) (lf 12953313437)) (node (lf 12819226783) (lf 8855256897381701435422) (lf 12819226783) (lf 12819226783)) (node (lf 14832738461) (lf 9298077847537477845046) (lf 14832738461) (lf 14832738461)) (node (lf 1040507) (lf 972885279906660420) (lf 1040507) (lf 1040507)))) (node (node (node (lf 2483200005) (lf 3162407) (lf 9076545756577952743432) (lf 2483200005)) (node (lf 1062952877763674276) (lf 1135017070347386952) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107668906121) (lf 1135012667535654952) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443547813) (lf 17046683726) (lf 16443547813) (lf 16443547813))) (node (node (lf 112161729888388) (lf 3228003) (lf 936856484699471894) (lf 112161729888388)) (node (lf 134702591025301) (lf 9297870667660967264284) (lf 134702591025301) (lf 134702591025301)) (node (lf 1744981) (lf 109962706092076) (lf 1744981) (lf 1744981)) (node (lf 139104396091621) (lf 1130538755527983112) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 118209782145159) (lf 1134992876326379548) (lf 1044953874765250648) (lf 118209782145159)) (node (lf 1564843) (lf 131951865233436) (lf 1564843) (lf 1564843)) (node (lf 123709622509781) (lf 9371909855430677545006) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577880243) (lf 114360216412196) (lf 16577880243) (lf 16577880243))) (node (node (lf 1400995) (lf 1080958479508570156) (lf 1400995) (lf 1400995)) (node (lf 1663171) (lf 10603839518) (lf 1663171) (lf 1663171)) (node (lf 15101321375) (lf 9372080996614564446262) (lf 15101321375) (lf 15101321375)) (node (lf 69826975227999) (lf 1130531063107223622) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 2617319431) (lf 3375425) (lf 8560262102494514708488) (lf 2617319431)) (node (lf 855780147877691534) (lf 131954482479182) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 59928551710789) (lf 131948912164904) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638257831) (lf 131956428636256) (lf 15638257831) (lf 15638257831))) (node (node (lf 95667109314694) (lf 3195253) (lf 936857585150640164) (lf 95667109314694)) (node (lf 101717107957927) (lf 7527055294175667142684) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510599237829) (lf 8855401020266358947884) (lf 121510599237829) (lf 121510599237829)) (node (lf 1957999) (lf 1044920335231418382) (lf 1957999) (lf 1957999))) (node (node (lf 1261038683465875464) (lf 86866653634590) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 8389107765) (lf 1080950779504033822) (lf 8389107765) (lf 8389107765)) (node (lf 1810643) (lf 105565196386356) (lf 1810643) (lf 1810643)) (node (lf 139104664461493) (lf 114360350629926) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 88859811120685952419553314) (lf 11678277678) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8412634141899923931268) (lf 810742494416699432) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101305049) (lf 9371954901322555981888) (lf 15101305049) (lf 15101305049)) (node (lf 16980517089) (lf 138004682899566) (lf 16980517089) (lf 16980517089)))) (node (node (node (lf 13355901063) (lf 3244363) (lf 936857583674245134) (lf 13355901063)) (node (lf 925741) (lf 14362001475) (lf 925741) (lf 925741)) (node (lf 130306960629957) (lf 1144037459110920232) (lf 130306960629957) (lf 130306960629957)) (node (lf 132506789404873) (lf 698136016694919176) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1946329093) (lf 3473789) (lf 1044949473900167206) (lf 1946329093)) (node (lf 9076653868811560468630) (lf 8264961085922410414108) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426915254295) (lf 7896026214343152943150) (lf 65426915254295) (lf 65426915254295)) (node (lf 140203907735727) (lf 138002669142036) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1279072875734867994) (lf 1144021518340046878) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 4362592303) (lf 7895990176750040891422) (lf 4362592303) (lf 4362592303)) (node (lf 8389402717) (lf 123157382692916) (lf 8389402717) (lf 8389402717)) (node (lf 13798700558169410289718) (lf 972878684984377400) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 57727112241189) (lf 918834384642424867) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035945575395639430) (lf 918829986595848232) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925349) (lf 139651399532616) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 1099008061853302892) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335431) (lf 3490077) (lf 7969669054559328321544) (lf 1335431)) (node (lf 15772000427) (lf 1080969471201902627) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906183) (lf 954863182198259752) (lf 128107668906183) (lf 128107668906183)) (node (lf 7315693637) (lf 1135023662652096590) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476787339) (lf 3473755) (lf 7969885233938512265236) (lf 11476787339)) (node (lf 93089501971846011145191444) (lf 16913031292) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1728595) (lf 8264961094718503436332) (lf 1728595) (lf 1728595)) (node (lf 68727060930605) (lf 972852292208517128) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 2080563207) (lf 918820090991370268) (lf 8560181070686570725444) (lf 2080563207)) (node (lf 1007677) (lf 1134992876326469660) (lf 1007677) (lf 1007677)) (node (lf 9076798002144061571222) (lf 963865983540903982) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16175177961) (lf 1130533258909286422) (lf 16175177961) (lf 16175177961))) (node (node (lf 12886196380) (lf 139648916504616) (lf 12886196380) (lf 12886196380)) (node (lf 1441187619047702584) (lf 8855301933377975222302) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510338135) (lf 12214452278) (lf 6510338135) (lf 6510338135)) (node (lf 2056427) (lf 1062957274601717828) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10000343173) (lf 3178801) (lf 8781478916191355863048) (lf 10000343173)) (node (lf 4228243495) (lf 954875284275494988) (lf 4228243495) (lf 4228243495)) (node (lf 8560262138234951729288) (lf 954873077803057192) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7986815079) (lf 131955623329876) (lf 7986815079) (lf 7986815079))) (node (node (lf 1171471) (lf 3211625) (lf 1107999867609726998) (lf 1171471)) (node (lf 9002857885867424759956) (lf 864776894657396764) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48933972254741) (lf 9298077842039919706156) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104396091565) (lf 1130493675953225742) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 963870385950048390) (lf 1144021518205829148) (lf 1071986467645800556) (lf 963870385950048390)) (node (lf 1466523) (lf 139648446742556) (lf 1466523) (lf 1466523)) (node (lf 1008925627905638600) (lf 9372026949020989390894) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 68727329415253) (lf 1044925283906158628) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 88255274378863047984037892) (lf 1144021519279570988) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926090784102505085681668) (lf 9371900839435329765406) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1144037465621446814) (lf 112163071557696) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 14093884496544902398014) (lf 1130534361642156102) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4764852231) (lf 3547567) (lf 6789068429939049660430) (lf 4764852231)) (node (lf 1071961176664227982) (lf 138546787237955) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1495254455082893380) (lf 963886874261880872) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 16577781959) (lf 138554572243056) (lf 16577781959) (lf 16577781959))) (node (node (lf 122889) (lf 3211639) (lf 1044949473765949476) (lf 122889)) (node (lf 135802102669479) (lf 95667980976156) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307415701) (lf 9298167914032467279916) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826438324303) (lf 1071941932995690510) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1261056277933621256) (lf 1008895937332641822) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 12953559221) (lf 6420241643651337650206) (lf 12953559221) (lf 12953559221)) (node (lf 1827027) (lf 9298059832039456702516) (lf 1827027) (lf 1827027)) (node (lf 1135041812513980596) (lf 1044926383417786406) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 100617059360903) (lf 1135014320159031342) (lf 100617059360903) (lf 100617059360903)) (node (lf 47834058006599) (lf 918828887084204072) (lf 47834058006599) (lf 47834058006599)) (node (lf 15101272273) (lf 139650862661696) (lf 15101272273) (lf 15101272273)) (node (lf 139654890127584) (lf 1130531064315183192) (lf 139654890127584) (lf 139654890127584)))) (node (node (node (lf 73735) (lf 3359055) (lf 1098992667818098702) (lf 73735)) (node (lf 925761) (lf 15033172035) (lf 925761) (lf 925761)) (node (lf 61028197556295) (lf 16912449576) (lf 61028197556295) (lf 61028197556295)) (node (lf 1080992019110461640) (lf 698140414741495816) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 46732801187861) (lf 3383707) (lf 936856486981173304) (lf 46732801187861)) (node (lf 3825655861) (lf 7527136358968959959068) (lf 3825655861) (lf 3825655861)) (node (lf 65426780905495) (lf 7527136368864564609070) (lf 65426780905495) (lf 65426780905495)) (node (lf 9372026984762366017710) (lf 1130533258775068692) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1302559) (lf 109955994943523) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 9297942726354516951070) (lf 4228309023) (lf 4228309023)) (node (lf 6241820701) (lf 9372026952319524274228) (lf 6241820701) (lf 6241820701)) (node (lf 140204310323415) (lf 1062950677531951160) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 31338833174537) (lf 12215148598) (lf 31338833174537) (lf 31338833174537)) (node (lf 40136939708425) (lf 11677319208) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925351) (lf 1008918473160114252) (lf 1925351) (lf 1925351)) (node (lf 3514795) (lf 1108015258960576620) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 548869) (lf 3375377) (lf 936826796945555464) (lf 548869)) (node (lf 7046766629) (lf 1144014369366499382) (lf 7046766629) (lf 7046766629)) (node (lf 48933166948361) (lf 918833285130780712) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925315) (lf 117661435084876) (lf 1925315) (lf 1925315))) (node (node (lf 4899282953) (lf 3391829) (lf 6789077440436839301140) (lf 4899282953)) (node (lf 12148170899) (lf 1144037459110920259) (lf 12148170899) (lf 12148170899)) (node (lf 12322920488879339945998) (lf 7895990184446622285868) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040960235) (lf 1130494775062216712) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516339626117) (lf 3539327) (lf 972891881070067768) (lf 99516339626117)) (node (lf 3825639465) (lf 9298023790048298139676) (lf 3825639465) (lf 3825639465)) (node (lf 119311441748119) (lf 105564793733166) (lf 119311441748119) (lf 119311441748119)) (node (lf 1974385) (lf 1130494776001740822) (lf 1974385) (lf 1974385))) (node (node (lf 10551960982613777399822) (lf 116561319460904) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575607) (lf 8855247890182446678046) (lf 12953575607) (lf 12953575607)) (node (lf 15101305037) (lf 8265006136212335362102) (lf 15101305037) (lf 15101305037)) (node (lf 1144050111280365750) (lf 891820483057057819) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 1335443) (lf 3473695) (lf 936838891573641224) (lf 1335443)) (node (lf 7315234853) (lf 1135012667535679552) (lf 7315234853) (lf 7315234853)) (node (lf 114912455598217) (lf 1144014369366392872) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443580645) (lf 1144031961552699470) (lf 16443580645) (lf 16443580645))) (node (node (lf 13758734475) (lf 3440993) (lf 936838892513165334) (lf 13758734475)) (node (lf 134702322573477) (lf 1144052852273938499) (lf 134702322573477) (lf 134702322573477)) (node (lf 102158438002440724053245970) (lf 7527136367765052981292) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 110016824881924623630630956) (lf 1062934733338279944) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 84023517546408279781031942) (lf 1008892084880957468) (lf 9076861041537218084932) (lf 84023517546408279781031942)) (node (lf 94905178124558540946620442) (lf 9371900838335818137628) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 53332287348821) (lf 1144009971320078382) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986913395) (lf 747687708499165220) (lf 7986913395) (lf 7986913395))) (node (node (lf 1335331) (lf 864785690951942188) (lf 1335331) (lf 1335331)) (node (lf 1581241) (lf 8265060166213724373022) (lf 1581241) (lf 1581241)) (node (lf 8523604055) (lf 9371909859828724056118) (lf 8523604055) (lf 8523604055)) (node (lf 14020088513050675347516) (lf 1130538759554515012) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1613957) (lf 3359031) (lf 8560172030501967134728) (lf 1613957)) (node (lf 61027123585063) (lf 1135019267223158860) (lf 61027123585063) (lf 61027123585063)) (node (lf 5167996939) (lf 1144024264971190312) (lf 5167996939) (lf 5167996939)) (node (lf 7449927719) (lf 9372081013107238862932) (lf 7449927719) (lf 7449927719))) (node (node (lf 5301854223) (lf 3244397) (lf 936839992964333604) (lf 5301854223)) (node (lf 31339772698647) (lf 1008892084880736284) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762089264516544363790356) (lf 11543363628) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104127393965) (lf 891797947900542990) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3825393673) (lf 878297595452440606) (lf 9076870070726705397868) (lf 3825393673)) (node (lf 9224227824150015983770) (lf 819741997224230942) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 761939) (lf 9297978767246163886132) (lf 761939) (lf 761939)) (node (lf 13724936101522781667380) (lf 1130537657895387172) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 125906229436549) (lf 918829992434565166) (lf 125906229436549) (lf 125906229436549)) (node (lf 112713432342661) (lf 123155906297886) (lf 112713432342661) (lf 112713432342661)) (node (lf 193520556818524) (lf 1135012667535769664) (lf 193520556818524) (lf 193520556818524)) (node (lf 9408965512754617893054) (lf 118761215451224) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10134560903) (lf 3293509) (lf 6789077437138304417806) (lf 10134560903)) (node (lf 4362461225) (lf 14227767363) (lf 4362461225) (lf 4362461225)) (node (lf 130305886871749) (lf 1144030862041055272) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129453998121) (lf 85221681618958) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 14161191059) (lf 3449251) (lf 8560262117887677497380) (lf 14161191059)) (node (lf 135802505322663) (lf 810733700068573212) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002018649834406036) (lf 139649520484396) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 61029808201775) (lf 1130494775867523092) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 1286299) (lf 10940039198) (lf 1286299) (lf 1286299)) (node (lf 12685058205) (lf 8264916051025648255006) (lf 12685058205) (lf 12685058205)) (node (lf 1728667) (lf 1008905279020580916) (lf 1728667) (lf 1728667)) (node (lf 2023543) (lf 1130537658029604902) (lf 2023543) (lf 2023543))) (node (node (lf 1035927981531652258) (lf 1008905279020490804) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 118210990497927) (lf 11543085096) (lf 118210990497927) (lf 118210990497927)) (node (lf 827459) (lf 1144024264971239496) (lf 827459) (lf 827459)) (node (lf 138554573062336) (lf 1130538760896692312) (lf 138554573062336) (lf 138554573062336))))) (node (node (node (node (lf 1106053) (lf 3162391) (lf 7969660047360073564168) (lf 1106053)) (node (lf 3825541129) (lf 107215269249088) (lf 3825541129) (lf 3825541129)) (node (lf 114912455614661) (lf 1008905279020367912) (lf 114912455614661) (lf 114912455614661)) (node (lf 8929278100447367282850) (lf 9371954907919625748556) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 109960357789828) (lf 3408215) (lf 7969669061156398088212) (lf 109960357789828)) (node (lf 16308920467) (lf 16107724912) (lf 16308920467) (lf 16308920467)) (node (lf 132505178579145) (lf 8264952087519248678956) (lf 132505178579145) (lf 132505178579145)) (node (lf 16040943787) (lf 882790748243132424) (lf 16040943787) (lf 16040943787))) (node (node (lf 810733704834072708) (lf 878296495806578716) (lf 1107999869891428408) (lf 810733704834072708)) (node (lf 105565532897460) (lf 8855355975473992138780) (lf 105565532897460) (lf 105565532897460)) (node (lf 119311441649815) (lf 7896107279136445759534) (lf 119311441649815) (lf 119311441649815)) (node (lf 7584194665) (lf 1130511268676403222) (lf 7584194665) (lf 7584194665))) (node (node (lf 12819095695) (lf 131954482479144) (lf 12819095695) (lf 12819095695)) (node (lf 12819292335) (lf 7527091324072197799966) (lf 12819292335) (lf 12819292335)) (node (lf 16980353237) (lf 8265060179407863906358) (lf 16980353237) (lf 16980353237)) (node (lf 9372058511608756486326) (lf 138002669535300) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1409359877) (lf 3195173) (lf 936839991085285384) (lf 1409359877)) (node (lf 12684992677) (lf 13422362659) (lf 12684992677) (lf 12684992677)) (node (lf 128107668971721) (lf 1008911876090232872) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906676933) (lf 1135039055815114830) (lf 15906676933) (lf 15906676933))) (node (node (lf 13758734493) (lf 3539297) (lf 936849887629606934) (lf 13758734493)) (node (lf 134702859493557) (lf 7526983236581629083676) (lf 134702859493557) (lf 134702859493557)) (node (lf 16309215443) (lf 9371810775139363586092) (lf 16309215443) (lf 16309215443)) (node (lf 139104127639757) (lf 1098963530357309448) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 100615985488007) (lf 10940022812) (lf 8560262136579375169606) (lf 100615985488007)) (node (lf 1548443) (lf 9298122869240100470812) (lf 1548443) (lf 1548443)) (node (lf 6510288981) (lf 8855401021365870575662) (lf 6510288981) (lf 6510288981)) (node (lf 16443662547) (lf 1130511269615927332) (lf 16443662547) (lf 16443662547))) (node (node (lf 417827) (lf 107213927071788) (lf 417827) (lf 417827)) (node (lf 680003) (lf 963857187447881758) (lf 680003) (lf 680003)) (node (lf 8523603999) (lf 131953610063926) (lf 8523603999) (lf 8523603999)) (node (lf 16980549869) (lf 972886381565771846) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1105927) (lf 3391803) (lf 972891877848842248) (lf 1105927)) (node (lf 131403384971407) (lf 116553870327843) (lf 131403384971407) (lf 131403384971407)) (node (lf 15772246155) (lf 13690830888) (lf 15772246155) (lf 15772246155)) (node (lf 16040927463) (lf 138552827412566) (lf 16040927463) (lf 16040927463))) (node (node (lf 96217938911367) (lf 3285391) (lf 7969822192339821985828) (lf 96217938911367)) (node (lf 93694038668630720082395158) (lf 1144000075715117084) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704738771155) (lf 116559775957036) (lf 134704738771155) (lf 134704738771155)) (node (lf 9298240007368015970476) (lf 138002669092878) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5972860937) (lf 900827138461597726) (lf 5972860937) (lf 5972860937)) (node (lf 8389140541) (lf 86866653413406) (lf 8389140541) (lf 8389140541)) (node (lf 680011) (lf 7822284277342989189172) (lf 680011) (lf 680011)) (node (lf 139104664576181) (lf 1130511269750145062) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1026919682161262724) (lf 963877534318641198) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 117111747289221) (lf 139648580960286) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101321425) (lf 117660629778496) (lf 15101321425) (lf 15101321425)) (node (lf 17114734817) (lf 129756331991148) (lf 17114734817) (lf 17114734817)))) (node (node (node (lf 11208351879) (lf 3293511) (lf 936849887092736014) (lf 11208351879)) (node (lf 368681) (lf 1144030862041055299) (lf 368681) (lf 368681)) (node (lf 14027432133) (lf 1080987063388209192) (lf 14027432133) (lf 14027432133)) (node (lf 13282128667113555558440) (lf 16846028827) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7748434236364146507923) (lf 3391869) (lf 7969822193439333613606) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 9297969746852769595420) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 98967723868206) (lf 1761367) (lf 1761367)) (node (lf 110620845065368920025317422) (lf 1130511268542185492) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1286173) (lf 1134993975838007326) (lf 1286173) (lf 1286173)) (node (lf 16980091037) (lf 7379481342685233922078) (lf 16980091037) (lf 16980091037)) (node (lf 1810525) (lf 1144013269854961716) (lf 1810525) (lf 1810525)) (node (lf 69826975162423) (lf 1130512370469748792) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 2751782949) (lf 1144013269854871604) (lf 2751782949) (lf 2751782949)) (node (lf 963880284776317062) (lf 819750793317302312) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 942147) (lf 123158724870216) (lf 942147) (lf 942147)) (node (lf 3227907) (lf 1130537662458789992) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1597573) (lf 3391773) (lf 6124994647185017716744) (lf 1597573)) (node (lf 1400875) (lf 1008911880586788928) (lf 1400875) (lf 1400875)) (node (lf 119311039013063) (lf 1144013269854748712) (lf 119311039013063) (lf 119311039013063)) (node (lf 7047258181) (lf 139651667968076) (lf 7047258181) (lf 7047258181))) (node (node (lf 1171595) (lf 3359067) (lf 7969822183543728963604) (lf 1171595)) (node (lf 64325255864357) (lf 1144046255204073507) (lf 64325255864357) (lf 64325255864357)) (node (lf 131955422757064) (lf 9371756731943835041836) (lf 131955422757064) (lf 131955422757064)) (node (lf 68726792478797) (lf 1130512367248523272) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 954862087519248516) (lf 864776894858919964) (lf 9076861034940148318264) (lf 954862087519248516)) (node (lf 516157) (lf 963856087936253980) (lf 516157) (lf 516157)) (node (lf 135804116066455) (lf 112161863598126) (lf 135804116066455) (lf 135804116066455)) (node (lf 16175194345) (lf 1130522263792844822) (lf 16175194345) (lf 16175194345))) (node (node (lf 15100797085) (lf 1597480) (lf 15100797085) (lf 15100797085)) (node (lf 17114325167) (lf 100066161770526) (lf 17114325167) (lf 17114325167)) (node (lf 16980353181) (lf 963870381587415094) (lf 16980353181) (lf 16980353181)) (node (lf 2072827) (lf 1130522266879852612) (lf 2072827) (lf 2072827)))) (node (node (node (lf 4630683653) (lf 3211559) (lf 936849886690082824) (lf 4630683653)) (node (lf 1433647) (lf 1144024269602144328) (lf 1433647) (lf 1433647)) (node (lf 8560262142083443769540) (lf 1144019866924613672) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15369543845) (lf 1144052852273938510) (lf 15369543845) (lf 15369543845))) (node (node (lf 112161730035850) (lf 3260771) (lf 936857584211116054) (lf 112161730035850)) (node (lf 134702322458773) (lf 774704900767809564) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135158341) (lf 8265060173910305767468) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507057823949) (lf 698139315632504846) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 819742003734659206) (lf 1135014318951071772) (lf 1108004269548552280) (lf 819742003734659206)) (node (lf 1564827) (lf 9298239962830412316700) (lf 1564827) (lf 1564827)) (node (lf 119311441764553) (lf 8855446057362144362542) (lf 119311441764553) (lf 119311441764553)) (node (lf 16309182643) (lf 138002669273124) (lf 16309182643) (lf 16309182643))) (node (node (lf 1466531) (lf 1080971124496269356) (lf 1466531) (lf 1466531)) (node (lf 1728707) (lf 1134993975838097438) (lf 1728707) (lf 1728707)) (node (lf 17114587351) (lf 109964048269376) (lf 17114587351) (lf 17114587351)) (node (lf 69826975227967) (lf 1062958374113345606) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 4764803079) (lf 3408193) (lf 8781623031379431981064) (lf 4764803079)) (node (lf 1071961176664260774) (lf 1335374) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 59929625468997) (lf 639016) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577847527) (lf 138553498501216) (lf 16577847527) (lf 16577847527))) (node (node (lf 95668115988618) (lf 3277173) (lf 7969885242734605287460) (lf 95668115988618)) (node (lf 135802102669491) (lf 783712102304301084) (lf 135802102669491) (lf 135802102669491)) (node (lf 134705007239381) (lf 117659287601196) (lf 134705007239381) (lf 134705007239381)) (node (lf 69826572574799) (lf 1130531059349127182) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1261056275651919880) (lf 107212987547678) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 4094009373) (lf 10603528222) (lf 4094009373) (lf 4094009373)) (node (lf 1810635) (lf 9298023803242437673012) (lf 1810635) (lf 1810635)) (node (lf 139104664330421) (lf 138002669289510) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 88859811084653856798556166) (lf 11677491246) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670170696942895236) (lf 819749693805658152) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15101305041) (lf 131954281152576) (lf 15101305041) (lf 15101305041)) (node (lf 16980517057) (lf 138005085552756) (lf 16980517057) (lf 16980517057)))) (node (node (node (lf 13356032135) (lf 3391821) (lf 972891878251495438) (lf 13356032135)) (node (lf 532521) (lf 1135024766928781398) (lf 532521) (lf 532521)) (node (lf 14832738501) (lf 16107044904) (lf 14832738501) (lf 14832738501)) (node (lf 132506789388489) (lf 1130481580922486792) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3557007381) (lf 3506557) (lf 1071971071664439334) (lf 3557007381)) (node (lf 1515577) (lf 8855256896282189807644) (lf 1515577) (lf 1515577)) (node (lf 65426781003847) (lf 8264961095818015064110) (lf 65426781003847) (lf 65426781003847)) (node (lf 140203773485231) (lf 1130522263658627092) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1286293) (lf 94560953106467) (lf 1286293) (lf 1286293)) (node (lf 4362592287) (lf 8264925058224903012382) (lf 4362592287) (lf 4362592287)) (node (lf 6510321693) (lf 9371954894725486215220) (lf 6510321693) (lf 6510321693)) (node (lf 140204310421719) (lf 1130522266074546232) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 3825541159) (lf 918834390481076278) (lf 3825541159) (lf 3825541159)) (node (lf 1646665) (lf 95662746484776) (lf 1646665) (lf 1646665)) (node (lf 1990885) (lf 9372081006510169096264) (lf 1990885) (lf 1990885)) (node (lf 3416479) (lf 1130537662727225452) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1597575) (lf 3522845) (lf 8559964864919107715080) (lf 1597575)) (node (lf 11745452171) (lf 1080969474624847936) (lf 11745452171) (lf 11745452171)) (node (lf 119310502125705) (lf 963870381587218472) (lf 119310502125705) (lf 119310502125705)) (node (lf 7852564549) (lf 1144030862041055310) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624270987) (lf 3490139) (lf 8781623037976501747732) (lf 13624270987)) (node (lf 93091568025198314593337364) (lf 17046986878) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839167571) (lf 8855256905078282829868) (lf 5839167571) (lf 5839167571)) (node (lf 62129722466349) (lf 972862740790706184) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 3691241495) (lf 85767142006812) (lf 972891881875374148) (lf 3691241495)) (node (lf 516147) (lf 1144000075715428380) (lf 516147) (lf 516147)) (node (lf 9076770979996205891734) (lf 1008901980485697582) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 132507057856721) (lf 1130534358420930582) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 15033680028) (lf 878297596391964716) (lf 15033680028) (lf 15033680028)) (node (lf 12953575609) (lf 105563719991326) (lf 12953575609) (lf 12953575609)) (node (lf 6510338127) (lf 1135007169977630774) (lf 6510338127) (lf 6510338127)) (node (lf 2072701) (lf 1130533261996294212) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11074084997) (lf 3244337) (lf 9076626821371245559816) (lf 11074084997)) (node (lf 3154436111) (lf 963882476215304259) (lf 3154436111) (lf 3154436111)) (node (lf 8560262142083443769480) (lf 963880277192015912) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047274567) (lf 9298239993616737894484) (lf 7047274567) (lf 7047274567))) (node (node (lf 2080497675) (lf 3228009) (lf 8560262110191096102934) (lf 2080497675)) (node (lf 9002839869819446395028) (lf 900805692213231644) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327403610133) (lf 954857684640317484) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507057627309) (lf 747682759824424974) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 963870386419851398) (lf 86865915215902) (lf 1108015264664830060) (lf 963870386419851398)) (node (lf 2056371) (lf 9372080982320913285148) (lf 2056371) (lf 2056371)) (node (lf 123159866687700) (lf 138550143057966) (lf 123159866687700) (lf 123159866687700)) (node (lf 68727329415221) (lf 1130531060825522212) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 88255274414891845003001860) (lf 810743601377476654) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681079912863791333380) (lf 8855401012569777553438) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843297) (lf 9298077853035035983936) (lf 1843297) (lf 1843297)) (node (lf 14093884496544365527102) (lf 1130537660177088582) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 2617434119) (lf 3178821) (lf 936830095883141134) (lf 2617434119)) (node (lf 8781505959233624260750) (lf 138551552344142) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1495254456089550922) (lf 1008922871206674472) (lf 1495254456089550922) (lf 1495254456089550922)) (node (lf 16577781927) (lf 139654083887216) (lf 16577781927) (lf 16577781927))) (node (node (lf 18253725704) (lf 3228023) (lf 1062963872275464228) (lf 18253725704)) (node (lf 135802102669463) (lf 9297942725255005323292) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704738771093) (lf 9371954890327439704108) (lf 134704738771093) (lf 134704738771093)) (node (lf 69826438324271) (lf 1130534357884059662) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1269787) (lf 1008913529518686238) (lf 1269787) (lf 1269787)) (node (lf 12953559213) (lf 6715389548831227346974) (lf 12953559213) (lf 12953559213)) (node (lf 2056415) (lf 8265060178308352278580) (lf 2056415) (lf 2056415)) (node (lf 1135041812513849524) (lf 1130531060959739942) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 127005875364007) (lf 1144009973803499566) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217785703672605851654) (lf 94563234840616) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1843417) (lf 9298077857433082495048) (lf 1843417) (lf 1843417)) (node (lf 139654890127552) (lf 1062968269717995608) (lf 139654890127552) (lf 139654890127552)))) (node (node (node (lf 73733) (lf 3408207) (lf 1107999867072856078) (lf 73733)) (node (lf 11216124835161132335144) (lf 15033983072) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 61029271330887) (lf 17046683688) (lf 61029271330887) (lf 61029271330887)) (node (lf 128108541542600) (lf 1130485978969063432) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 83418980840616371454885892) (lf 3408255) (lf 7969876246530466807864) (lf 83418980840616371454885892)) (node (lf 4362543159) (lf 864776895597117468) (lf 4362543159) (lf 4362543159)) (node (lf 103367511432038939215151174) (lf 864786791201767470) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1080995317913796782) (lf 1130534358286712852) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 34636696838159) (lf 109964249595944) (lf 34636696838159) (lf 34636696838159)) (node (lf 8523341879) (lf 9371729702649489375262) (lf 8523341879) (lf 8523341879)) (node (lf 8389369933) (lf 138550545711156) (lf 8389369933) (lf 8389369933)) (node (lf 140204310323383) (lf 1130533261190987832) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 57728185999399) (lf 12214362166) (lf 57728185999399) (lf 57728185999399)) (node (lf 57730333745223) (lf 1144009971319816232) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990887) (lf 13690847308) (lf 1990887) (lf 1990887)) (node (lf 3547567) (lf 1130538762238869612) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 548871) (lf 3457297) (lf 5534689829625983565832) (lf 548871)) (node (lf 31338833158153) (lf 918839882200670272) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259970569) (lf 98961281417256) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925283) (lf 9298122895628379537484) (lf 1925283) (lf 1925283))) (node (node (lf 9195012228) (lf 3424597) (lf 7231799298206673846292) (lf 9195012228)) (node (lf 16308936883) (lf 1144037463741677664) (lf 16308936883) (lf 16308936883)) (node (lf 12322920488879339913230) (lf 8264925065921484406828) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 15906726091) (lf 828747552714588168) (lf 15906726091) (lf 15906726091))) (node (node (lf 117108525670533) (lf 1335363) (lf 1044949475108126776) (lf 117108525670533)) (node (lf 4362543145) (lf 109961632350236) (lf 4362543145) (lf 4362543145)) (node (lf 135804653084887) (lf 9371810776238875213870) (lf 135804653084887) (lf 135804653084887)) (node (lf 62129856946281) (lf 828747553654112278) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671546511) (lf 123151745089571) (lf 10671546511) (lf 10671546511)) (node (lf 12953575599) (lf 98966650126366) (lf 12953575599) (lf 12953575599)) (node (lf 16980386013) (lf 105565330604086) (lf 16980386013) (lf 16980386013)) (node (lf 1144050111280234678) (lf 891820488761327684) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 1597587) (lf 3490079) (lf 7969732104954111623176) (lf 1597587)) (node (lf 11611234469) (lf 1144019866924638272) (lf 11611234469) (lf 11611234469)) (node (lf 128107668906181) (lf 918839882200645672) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241477) (lf 15033172046) (lf 15638241477) (lf 15638241477))) (node (node (lf 11611119749) (lf 3473761) (lf 7969732112650693017622) (lf 11611119749)) (node (lf 134702322573461) (lf 1144052856904466556) (lf 134702322573461) (lf 134702322573461)) (node (lf 14430150867) (lf 8265006130714777223212) (lf 14430150867) (lf 14430150867)) (node (lf 110016382146554406048989228) (lf 1130533257969762312) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 100615985488019) (lf 1080953531236483100) (lf 972891882009591878) (lf 100615985488019)) (node (lf 1564861) (lf 8265105201110486532124) (lf 1564861) (lf 1564861)) (node (lf 5973401685) (lf 116559910174766) (lf 5973401685) (lf 5973401685)) (node (lf 7852679251) (lf 1130494776941264932) (lf 7852679251) (lf 7852679251))) (node (node (lf 303139) (lf 878307491996762156) (lf 303139) (lf 303139)) (node (lf 565315) (lf 8855355976573503766558) (lf 565315) (lf 565315)) (node (lf 6376054815) (lf 8855446061760190873654) (lf 6376054815) (lf 6376054815)) (node (lf 14020088513050675216444) (lf 114362498113606) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 11074183301) (lf 3408183) (lf 936857583271591944) (lf 11074183301)) (node (lf 61026049777679) (lf 1135019269370642508) (lf 61026049777679) (lf 61026049777679)) (node (lf 99740291179273090748661770) (lf 954875276826345512) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7986798663) (lf 123159664394326) (lf 7986798663) (lf 7986798663))) (node (node (lf 5301985295) (lf 3162479) (lf 7969741127546529169444) (lf 5301985295)) (node (lf 65424767508519) (lf 1080949679992406044) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726248130400632852) (lf 1135001672419491884) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9298240007368016167116) (lf 1130512367651176462) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5972877321) (lf 819744752982736926) (lf 9076897092324469669996) (lf 5972877321)) (node (lf 4362575925) (lf 864777994169024542) (lf 4362575925) (lf 4362575925)) (node (lf 761931) (lf 9371765743541136310324) (lf 761931) (lf 761931)) (node (lf 13724904574675183108148) (lf 1130538757407031332) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 810742502000967812) (lf 918841538044854318) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 125908377215173) (lf 131951999451166) (lf 125908377215173) (lf 125908377215173)) (node (lf 193520556818520) (lf 1144019866924728384) (lf 193520556818520) (lf 193520556818520)) (node (lf 17114833137) (lf 138003206504536) (lf 17114833137) (lf 17114833137)))) (node (node (node (lf 11208302727) (lf 3342661) (lf 936831195394785294) (lf 11208302727)) (node (lf 385065) (lf 14228676692) (lf 385065) (lf 385065)) (node (lf 13758980293) (lf 1080981565829988392) (lf 13758980293) (lf 13758980293)) (node (lf 13282160193960349040712) (lf 137998641618964) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 12013723795) (lf 3187075) (lf 9076770951952484466724) (lf 12013723795)) (node (lf 135801968320663) (lf 8264952078723155656732) (lf 135801968320663) (lf 135801968320663)) (node (lf 9002984002601856041108) (lf 9372080991117006307372) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 69826438094895) (lf 828747553519894548) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1302683) (lf 10603749406) (lf 1302683) (lf 1302683)) (node (lf 16980091061) (lf 8855211861385427648542) (lf 16980091061) (lf 16980091061)) (node (lf 2056395) (lf 1080962874132250676) (lf 2056395) (lf 2056395)) (node (lf 69826975260759) (lf 1130538757541249062) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1035923583015338118) (lf 12080930868) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127007083520135) (lf 1135001672419213352) (lf 127007083520135) (lf 127007083520135)) (node (lf 942183) (lf 8855392028460266979400) (lf 942183) (lf 942183)) (node (lf 3187075) (lf 1062977065811017832) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 3375385) (lf 8781316786604770230280) (lf 1138821)) (node (lf 7046897705) (lf 954868679756505152) (lf 7046897705) (lf 7046897705)) (node (lf 119310502125765) (lf 1080962874132037672) (lf 119310502125765) (lf 119310502125765)) (node (lf 1876069) (lf 131955086458956) (lf 1876069) (lf 1876069))) (node (node (lf 13422895238) (lf 3424599) (lf 8559964871516177481748) (lf 13422895238)) (node (lf 8929043885775664726162) (lf 1135039055815114787) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 132506252353741) (lf 8855247897879028072492) (lf 132506252353741) (lf 132506252353741)) (node (lf 15772246187) (lf 1130511267736879112) (lf 15772246187) (lf 15772246187))) (node (node (lf 954848892909928580) (lf 783715955829489692) (lf 8560262128882793775160) (lf 954848892909928580)) (node (lf 12416630964) (lf 112160655638556) (lf 12416630964) (lf 12416630964)) (node (lf 135804250415255) (lf 109962840309806) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507192107241) (lf 1130512368188047382) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14966579343) (lf 327715) (lf 14966579343) (lf 14966579343)) (node (lf 12819292319) (lf 819741998834958366) (lf 12819292319) (lf 12819292319)) (node (lf 14832803997) (lf 8855355989767643299894) (lf 14832803997) (lf 14832803997)) (node (lf 2056315) (lf 972885277557686299) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2483101701) (lf 3309861) (lf 7969741112153366380552) (lf 2483101701)) (node (lf 130304812884133) (lf 13422362691) (lf 130304812884133) (lf 130304812884133)) (node (lf 119311039013001) (lf 1080969471201902632) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906676901) (lf 1144046255204073550) (lf 15906676901) (lf 15906676901))) (node (node (lf 94568470102148) (lf 3162467) (lf 7969822184643240591382) (lf 94568470102148)) (node (lf 101716973625493) (lf 7895918118056491204636) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134419) (lf 900814488709169196) (lf 14430134419) (lf 14430134419)) (node (lf 139104127639725) (lf 1130537656016338952) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 118208171532423) (lf 10469531676) (lf 9076843028238220197958) (lf 118208171532423)) (node (lf 2056381) (lf 9371909845535072895004) (lf 2056381) (lf 2056381)) (node (lf 5973385289) (lf 117659421818926) (lf 5973385289) (lf 5973385289)) (node (lf 16443662515) (lf 891802896575283236) (lf 16443662515) (lf 16443662515))) (node (node (lf 1351843) (lf 954857689941966892) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 1008893184392675358) (lf 1614019) (lf 1614019)) (node (lf 15101321431) (lf 138550679928886) (lf 15101321431) (lf 15101321431)) (node (lf 9335178535360133824700) (lf 1130522267014070342) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1006706695) (lf 3506491) (lf 1044949471886901256) (lf 1006706695)) (node (lf 105015105872015) (lf 116553870327875) (lf 105015105872015) (lf 105015105872015)) (node (lf 1053954476615417994) (lf 117653516173352) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577798375) (lf 139652339056726) (lf 16577798375) (lf 16577798375))) (node (node (lf 783713206178758790) (lf 3482023) (lf 8560118002699601379364) (lf 783713206178758790)) (node (lf 93696104730989123407855654) (lf 94568469331996) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311307530389) (lf 9298113870836938735660) (lf 119311307530389) (lf 119311307530389)) (node (lf 9298226494919463764140) (lf 972862741193359374) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5973155861) (lf 918823944785068062) (lf 5973155861) (lf 5973155861)) (node (lf 4094074925) (lf 954849988058611742) (lf 4094074925) (lf 4094074925)) (node (lf 104576584825608356753915930) (lf 8265006135112823734324) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 134706483601589) (lf 891803996086911014) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1368103) (lf 1008901984982138926) (lf 1368103) (lf 1368103)) (node (lf 8412670172896167502018) (lf 9372080983420424912926) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1843423) (lf 9371909865326282195008) (lf 1843423) (lf 1843423)) (node (lf 17114734785) (lf 138004548681836) (lf 17114734785) (lf 17114734785)))) (node (node (node (lf 13355835527) (lf 3342663) (lf 7969822180245194080270) (lf 13355835527)) (node (lf 532525) (lf 1080981571400237142) (lf 532525) (lf 532525)) (node (lf 14832771277) (lf 15033172008) (lf 14832771277) (lf 14832771277)) (node (lf 13282160193960348811304) (lf 138003205521435) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1220629) (lf 3416479) (lf 8560118003799113007142) (lf 1220629)) (node (lf 9076626847213796245654) (lf 9371756723147742019612) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426915254343) (lf 7084369475098456277038) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507192090799) (lf 1130512368053829652) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1279072873654468628) (lf 1135014319085289502) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1564735) (lf 7527055295275178770462) (lf 1564735) (lf 1564735)) (node (lf 6510321749) (lf 8265096207105371308084) (lf 6510321749) (lf 6510321749)) (node (lf 69826975031351) (lf 114361558589496) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 31338833174565) (lf 864791188510081078) (lf 31338833174565) (lf 31338833174565)) (node (lf 1035937878814244998) (lf 864786790262095912) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 106994141370981130044981282) (lf 131954818023496) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3318163) (lf 1130538761970434152) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138823) (lf 3440925) (lf 6789077433839769534472) (lf 1138823)) (node (lf 11745468587) (lf 1008911876090257472) (lf 11745468587) (lf 11745468587)) (node (lf 128107132035271) (lf 900819985864507432) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047258149) (lf 1080980466318344270) (lf 7047258149) (lf 7047258149))) (node (node (lf 1400971) (lf 3391835) (lf 8781478922788425629716) (lf 1400971)) (node (lf 64325255864341) (lf 16912769148) (lf 64325255864341) (lf 64325255864341)) (node (lf 131956429430988) (lf 7527091331768779194412) (lf 131956429430988) (lf 131956429430988)) (node (lf 68726792478765) (lf 114359612276744) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1237015) (lf 878307490923020316) (lf 936857587298123844) (lf 1237015)) (node (lf 499755) (lf 1080949679992717340) (lf 499755) (lf 499755)) (node (lf 9076798002144061571270) (lf 9298077843139431333934) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132507192074449) (lf 1130531059885998102) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 15101075615) (lf 138546786926627) (lf 15101075615) (lf 15101075615)) (node (lf 17114325151) (lf 7527136360068471586846) (lf 17114325151) (lf 17114325151)) (node (lf 9298167940976408625308) (lf 1008906378532208694) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2089211) (lf 1044942876092203076) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4630814725) (lf 3309863) (lf 7969822176946659196936) (lf 4630814725)) (node (lf 3154468903) (lf 112155421147203) (lf 3154468903) (lf 3154468903)) (node (lf 7969930299079227113608) (lf 918844280247222312) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1892455) (lf 117661971955796) (lf 1892455) (lf 1892455))) (node (node (lf 918828892453683332) (lf 3342691) (lf 8560181045397803286550) (lf 918828892453683332)) (node (lf 6936804533563976614036) (lf 810733698323644444) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 46734814781461) (lf 8855355984270085161004) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507057823917) (lf 698140415144149006) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 963857191810515078) (lf 1144003926019784732) (lf 1062977069367787624) (lf 963857191810515078)) (node (lf 2056383) (lf 9372026939125384740892) (lf 2056383) (lf 2056383)) (node (lf 123709622509769) (lf 123156980039726) (lf 123709622509769) (lf 123709622509769)) (node (lf 9224480056519836713138) (lf 972867689868099620) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1351717) (lf 11543273516) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 1144001175227056158) (lf 1613893) (lf 1613893)) (node (lf 14967038111) (lf 918839882334961728) (lf 14967038111) (lf 14967038111)) (node (lf 14093884496544902529118) (lf 1130533262130511942) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1543626759) (lf 3506497) (lf 9076770936559321677832) (lf 1543626759)) (node (lf 1071952929991475342) (lf 639043) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12249124504285601153092) (lf 138546787237928) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040911047) (lf 139653010145376) (lf 16040911047) (lf 16040911047))) (node (node (lf 95668115988614) (lf 3309941) (lf 9076689887159191650340) (lf 95668115988614)) (node (lf 135802505339063) (lf 8264925057125391384604) (lf 135802505339063) (lf 135802505339063)) (node (lf 121510599237781) (lf 9371909854331165917228) (lf 121510599237781) (lf 121510599237781)) (node (lf 69826572574767) (lf 1062934733740933134) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1261056277933637652) (lf 954849988058832926) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 8389107757) (lf 1134993975837786142) (lf 8389107757) (lf 8389107757)) (node (lf 2056413) (lf 9371810779537410097204) (lf 2056413) (lf 2056413)) (node (lf 134705544077493) (lf 972868789379727398) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 88859811120682653817520134) (lf 13087653934) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670172895966150788) (lf 864785690750451752) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1843421) (lf 9298239982621621616704) (lf 1843421) (lf 1843421)) (node (lf 16980385985) (lf 138005219770486) (lf 16980385985) (lf 16980385985)))) (node (node (node (lf 7305658333200028598407) (lf 3457357) (lf 1044949472289554446) (lf 7305658333200028598407)) (node (lf 7583834153) (lf 1144031966183538774) (lf 7583834153) (lf 7583834153)) (node (lf 15906480325) (lf 1135039055815114792) (lf 15906480325) (lf 15906480325)) (node (lf 1080992019110461640) (lf 698139315229851656) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5704491029) (lf 3539325) (lf 8560262118987189125158) (lf 5704491029)) (node (lf 35737953558581) (lf 100066027552796) (lf 35737953558581) (lf 35737953558581)) (node (lf 47834326425623) (lf 100067235512366) (lf 47834326425623) (lf 47834326425623)) (node (lf 140203773452463) (lf 1130531059751780372) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1548445) (lf 94568939094056) (lf 1548445) (lf 1548445)) (node (lf 8523358271) (lf 8855220868584682405918) (lf 8523358271) (lf 8523358271)) (node (lf 6241820749) (lf 131953475846196) (lf 6241820749) (lf 6241820749)) (node (lf 140204310421687) (lf 1044936279022436408) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 2751782921) (lf 1008906383028650038) (lf 2751782921) (lf 2751782921)) (node (lf 48933166964805) (lf 963865983540641832) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876163) (lf 954875276826361932) (lf 1876163) (lf 1876163)) (node (lf 3449251) (lf 1108015258624950299) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204363) (lf 3359007) (lf 9076473698983914684424) (lf 1204363)) (node (lf 15772016811) (lf 12886237248) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147913) (lf 1008906378532012072) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852564517) (lf 1080981565829988430) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624500363) (lf 3318163) (lf 9076861015148939018260) (lf 13624500363)) (node (lf 93091568025198314593222676) (lf 17046683715) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7718215763) (lf 100067101294636) (lf 7718215763) (lf 7718215763)) (node (lf 68726792429645) (lf 1130522262853320712) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 5838725143) (lf 954852741669879836) (lf 1044949475913433156) (lf 5838725143)) (node (lf 516139) (lf 8265096193911231774748) (lf 516139) (lf 516139)) (node (lf 9076798002144061472918) (lf 1080959575597367342) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16175177937) (lf 1130537656955863062) (lf 16175177937) (lf 16175177937))) (node (node (lf 123158188507292) (lf 878300894926897196) (lf 123158188507292) (lf 123158188507292)) (node (lf 1581247) (lf 7896107270340352737310) (lf 1581247) (lf 1581247)) (node (lf 8523620447) (lf 1144014369366589494) (lf 8523620447) (lf 8523620447)) (node (lf 68727329366109) (lf 1071964473856475204) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 13221568645) (lf 3375413) (lf 7305793433487435923464) (lf 13221568645)) (node (lf 7449468967) (lf 1080976068271767619) (lf 7449468967) (lf 7449468967)) (node (lf 8560262142083443753096) (lf 1080973869248479272) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047274535) (lf 9372026969911710318676) (lf 7047274535) (lf 7047274535))) (node (node (lf 5301723147) (lf 3309929) (lf 9076843001849941131286) (lf 5301723147)) (node (lf 9002857884217955877012) (lf 85767141785628) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 51132995510293) (lf 963864884029276204) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104127590605) (lf 1130494775464869902) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1543675913) (lf 774706001822973982) (lf 9076843038133824847960) (lf 1543675913)) (node (lf 1400987) (lf 774706000279437342) (lf 1400987) (lf 1400987)) (node (lf 123159866687688) (lf 139649654702126) (lf 123159866687688) (lf 123159866687688)) (node (lf 68727329300533) (lf 1062939682415673380) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 99517413499013) (lf 819750800632234030) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115941660810297348) (lf 117658348077086) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401457348696) (lf 954868679756595264) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 115457101795695841518534718) (lf 1130538759688732742) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4764917767) (lf 3195205) (lf 7969660050658608447502) (lf 4764917767)) (node (lf 4362461229) (lf 139646433083459) (lf 4362461229) (lf 4362461229)) (node (lf 1495254456089550916) (lf 1080980466318344232) (lf 1495254456089550916) (lf 1495254456089550916)) (node (lf 15503777959) (lf 9372081028500401651824) (lf 15503777959) (lf 15503777959))) (node (node (lf 1204243) (lf 3252619) (lf 1071971071530221604) (lf 1204243)) (node (lf 100617327796375) (lf 9371729701549977747484) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470204565) (lf 131952938975276) (lf 134704470204565) (lf 134704470204565)) (node (lf 61030076637231) (lf 1130537656418992142) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 237595) (lf 1080950779504255006) (lf 237595) (lf 237595)) (node (lf 12953559197) (lf 7527046288075924013086) (lf 12953559197) (lf 12953559197)) (node (lf 1826971) (lf 8855355988668131672116) (lf 1826971) (lf 1826971)) (node (lf 1103514964915290292) (lf 1062940781927301158) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 127005338427527) (lf 1144021519413788718) (lf 127005338427527) (lf 127005338427527)) (node (lf 98531217821732469624815622) (lf 954857684640038952) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1843409) (lf 1080973869248528456) (lf 1843409) (lf 1843409)) (node (lf 139654889996480) (lf 1130533263338471512) (lf 139654889996480) (lf 139654889996480)))) (node (node (node (lf 335881) (lf 3457359) (lf 8781623034677966864398) (lf 335881)) (node (lf 1466419) (lf 1135030262339436640) (lf 1466419) (lf 1466419)) (node (lf 61028197523471) (lf 1144052852273938472) (lf 61028197523471) (lf 61028197523471)) (node (lf 131957033582792) (lf 738675560167014408) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 99516339626131) (lf 3441023) (lf 936857586492817464) (lf 99516339626131)) (node (lf 3825655849) (lf 7822284264148849655836) (lf 3825655849) (lf 3825655849)) (node (lf 103366625961301253300994070) (lf 7822284274044454305838) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1144046262788374702) (lf 1130537656821645332) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 10551816850382935736334) (lf 112155286634531) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228243487) (lf 7527082316872943042590) (lf 4228243487) (lf 4228243487)) (node (lf 6241755165) (lf 139650057355316) (lf 6241755165) (lf 6241755165)) (node (lf 140204310192311) (lf 1130534360702631992) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 57727112241161) (lf 13087719478) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933166964745) (lf 819754091852234792) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892547) (lf 1135019264605536332) (lf 1892547) (lf 1892547)) (node (lf 3383707) (lf 1130537662861443182) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p36115 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6426d810ea58f177429e52c58bba14fa961c12107bd4b0687084c121214afe0a290a4a57b227c41b52bb8c2219b295cc6030e054ade28485050ad54ad611f81d4a567180c3ac52b1874e187425c83bea55f41a4956c18702714aae0a890d8a483036c93190688a3f0ec420992408a3b14742ad851ea39b01d48e652a9894e146a953c4bb077d4a9631884d9248521661d78858a54700c41de8451027e036c848929fa53e41a2950c041253f05d4935528f85964a3a94ec851118219a294dc3f5081e19b430a90d085e3191c27d83de85df0bbc19882f0a53300e493b52978c4a19f2019c1a700654a3e0d4928ea52b14341f852938022003409a5291801a04da947c63f00ba075a1f5c3b107d54a36219808e858301bc1f742bd85820ca415e51ab80ea46aa09ec50b07d504e609e801902710c0618087628ee318ec30987250cce22e447388d90ee14a2e0d78043038d1d8e1838d528ebb038408646d18ec617d43ae46cd8da217cc36652898c7a19b2943c83310d20754063925aa50b025405752838e561d6a16bc72b0c621d6a16ac2d705aa0d12940c38d05d149fe0708136a4fb1cac938527b82120aea93cc095019d49de04a80b28f171e5c3ca87de8f0f1e1c2fe878a83d719740f55275870e4702939c09501a523fe16888ff1093239442452718caa1f043c2526f8f0a1e0c1738518a4db0b7428c526b812a02c2934c16b02ca02c2933c4a90e6d499643588d391d2234a931c09501a149860d982190051497e16381d6a4bb006c306525b8c9649661d483dca4af0ea403083de91ab233446a525585060d12929c049021d49460d886590c1920f646f883ca49f19ac926c1d524971c0445c483b91ce20ea8fec01923f9492610b8252a48f3e041498efea48b130c478888791ca221a921c3af0852490601f83d4a47f18343cc87310ad548f6326867891db23b43fac7f51146170a91dc3a7077948e64738868a46f0b1c60b41bb834e06ea3d2c7910f4948d60328088a467094c37e52318c9a19da917c799245d1cb637e8217068913463e1856b0e5a13443ac522f8e5a15aa019c2930c2e00cc0de522d8c2a100c336522b81c2043a05cc4430ae2116205ac0b5001e02e2914c16106f604740c1522782c20dfc0648184a44b1d443a5860ca4470d5c35087a888bf22a4455885688b7116c2a3845ea4431fdc41141118222004408a4091835e00f431982b10399023e048800d011d487e02483d08fd7007c00c85b701a11fa600587eb0fd14876345844ea42b01cc90a521b8b8a1ef490cd1551141485e452881191ca20428fdc5db0a1a47ea90ac3b10a2a196c1f95213872a1f12908c627079d483e38586390cdd483630b81baa41706c490551df8762477a905c2d903d1482628583f0a40f06c432981e6a40b0b9c8f2409b8136092406752038ee6178c33652018c4a19e28ffc187026e47f600f80d0a3f7105429f51f985160d128fbc28305d547d602484df022547ce070813a8f8b1e5c3e251f1875e06bc025802891af129c2b548c791ce231a3f7c7ef11ad3b6e76e8edb0ad547be41688baa3db18d402583d2a3d7227c43251e9830e04d400f80ce905b23a441651e7830e03528f2c72b0f11478e20b91e18ca247728efc50d082a0fc2480c0e3068920c60c389008fe71fcc41851a1813a034240fd1a1103d0fb61d883eca3bb0ec41f751db8cae197c12a51cd876247328e2d1c5103d47663698258a3af120c8eac7f910491ffe3ff881ea3a718bc36547a38f221e8a480c0d1003e04d243fc90110fd474634286f8a39f1e5c0f586590cba1f128e6c65f07dd472e32e81e8a393039c09a51c781c204d243dc87b238b23ec45051c3820e040401451c1842e09628dfc58b09c546f632d91bb87620fca8dcd1a30b8946de1d8865f07e546d60d8865f03d546ce25384e8a3631f2c70951af91f621ea462c8df118946b6474885ea357197c0f451a9918a237c43051a79142222e47d888aa34b205445147f98ff221fa3ffc7ff114217128d1d15f1145468647d88ea912322ac448519f8f8e37623fbc7f7111d4676432889f105d453e2f7914f10b9001e00380010c2a0ef4336919b90be23a445d519982ce05ac06851978d0a1b228cac84311ca23c28c9c6550df123e647c88fb107d1a0610b82548cff19fc2f88680a32317f430186f8a31f17c42f986f8a31b1fec47a518b8caa1e128c4c10b079a13aa8b6c35522d9461e3c985a90daa1eda8c2c2f3067209728c1c1b3036a0d128c0c83311ce21728bfc79506d61b143d748af8f2222ba8bec00f01a145ee03580d0a2f3458c1cd517790aa20564778814908323bc420517587660ed42b5517388c615aa8b8c0ef0e7213928b7c07307dd45b62c0869b0f5145ae1419169842e0d8c1a2516782be16040b8516581de055a8b1d15f10a922be2c087a690b318c41ea470191ce20ca37fc6ff0bf61c0206bc0c522b1035606a801701ad1ff63fe88588fcf1f9c45785ee9203233c4805161894e13928afc8ef11d945663c99158a2bb214c8adc8fb103d45662d581610daa0e0c3de818522af240c413c8ab104d2016402915591f623e28a9c363046545462f788b9229f239c457481b8b3a16845d947fb8ff6206a8a6c59d0b89452e0af8575069605c22e4c44908f1171e2e485430b8d4526348833f0ad5) (ReplayFast.packedGroup 6 0x1a41f7413d87ea04f290dc3e1022a0fd48f090da901b01d41f744cb8b3e486a1f0c4cb009a434c1d490db25b24094032806700c6429486290690352192c406864d0c9e437c871824708fe13ec16583e0901b045486d92d9204a434c40690d107ee4a3486c53458732066a955c5ef0e2a1c6c95552d98996434c08a90db07fe0fec86c90d1250e424409f92d92149230e47488c287c3076495e83e09197187426087468997434c08a83f5099643641ff83f7204a4b6c86845cb91be232a265d0db251a409486d811507f643449439091027e429431383f5008a0ebc79a8f3307a60f542c584cb08ce4adc2e5856aa50f189c9435339830e04da989c00f26294b6e01f8088a50f136c96d51e58bba1502425c8fb10960c9208ac11523ca01bc834806901b640928f2c11521b6434c94391e500ce43140319069047a013403290a50c9606a41d4800d002e4a3486c84f107be21ac43688e9113e217c41b81d905860b2c18790e30c9e2034868814321220acc87084b90c3a0ee4988c45126394b7616183a50621479686d8115204a479496cc06b26314aae86f868321b94a8e0d481f725b1479695590c5009a4294869902500fe4b54871864f028e436496e813f212201dc32592870752003400c931302ea4b2408790d125ca4a8c42e91e511ce4ba443492c2a61b1cac3c152aba04a01b498c5287a50e432c03290a5251a4ce2943d0cb204a434c95590cb009a4c44038806b218a41a432581fb25ba0ea40a59091250e239c967885d25c91b2e31186850e1e1b2a972d30d25c94d0e321847f24b14d0616292e8a67f00ec0444115822a4ab4812533d8762194420f83eea67706c48d544eb89ba1502273c4e70aa613aa992c06126494ce60a490d8a66f050c9985335875e0f52999d0d9029e4cc6848932f8076021a996c6790be61bf2985c62525df193c33c52eb8672094a956c039010d20ee41d8832a52b00e4044480d88564c1a0f4c85d11ce203208ad0db03d24bbc865811525d6429494a90d9029a424402092ad26164382956c6190c3a437495690d0a5d74bac0f4532b858a075a994c47707ad49e61d7804524f107a60f490d2a61b136c26e930d21a107a606d906903d243640a8814d028e432c84890a5008205d40c3875d238e0c240cd41e981b641a403f81151e6a3ccc99490cb2626438c92090c50362194c90581e703d24294127824905a604fc1a2909107420aac18953138c1e3cd4799931321a21874870872b2656424409f90a5030e143c16e8138a6570acc26e875ea65305140a590a52122061c020817501c248ac09b853303394c9e16e8310a64b4b34991d2bd24bf06a492f532181b64b7c834531f8d061a9a8a7c683229d4c760ba80b0a637189c33c411580fe045498cc0db20d14c5e0ba819aa52b19441d892948ba7174c26b8540a52b106c94a4115a5be045298ac18701a10456852811521a64bae32883b1028e4bac86c52098bfe18040144115822a482486252d587520b2c17892e9257b4af44365209a412438c920c1a90c8e015406d9069262a21b444f883725d2075416182cb046a47a48524115a412438c0d880551e6a3ccc06d9069012a4c5443588e910be04540158031005a434484883af253e00a423a846701ca15ac0c79240822b194c1d492d50ca606c479a8f332632432c90590a503ce07a409f838d04920b4c8488345008205d497282ab02294c561d482f1214a4b7e0c39262a55b0ec43118045082249e623b83d2a413036c834927921a6482486c92d1028e429428a82dd255949e696f90c524f2436402980db20d2054498b90ca8fd71fac2b55279a5be431496e864b0752014c0d480db262a41a4865931b25d207541628235214a061c93c531b906a23a442f9319828a052c852909101c201040ba92e5021d4c5e98b864b0752014c0d49273046a075441c885110de0f7c278883121494c5e32583a905860b7497490a5107213c4428886f07bd4c5606d9069012a192c02981a90c9e3cd479992dd2626434495191e503aa4b0611a80d2a3cb0ea441a883911d2214442f886f077a0efc1ef845109da4a7c8f292c0a5470ea402982c305ba4ba4852883511d2217c951813f00824242989c3af0c4e109c02283d307aa11d423384cb0ad6141c2e5c5cb0a7d48261d8864f08364822988d2bf21954a7e02080db253d4c3e0ba804101614c3630e90e085cb015496642e185c20b941a2530b82ea0acc3ae486591d222c42f747ef8fde2192468c8d111b3239c46c52d5a1b2054496a53098ca21044983c6270cf94c1626f82b30ebd4c0e0a390d8a60306a4029925f8c92497a97fc2db03d14bf61d38031077d4bee34286fca5f313b4161813aa5eb188c97a52db875e4b6a97bc6230ca64bd638d8678a5674acc36352d5a5aa432a979c21f06894bc601892b0a5df4aac976c65107624bae20d83eea5b7012496d52e98352192c0eb52e78ca6482a400c80101254b9625984db077e434296fd2df214a4b8c16d814521954b8e32992e1836207a296fc65303620b9c0f452dd805600c4016909121a2136c1d7862725b7109c1ea52d9847a075296bc86d257a075296ad20b25a7051c85252d182a2432a967c175008248aa966c3a90c8e13bc1ef528783524a1a94ed29d10714b2e026807100d6431483481a9018e0752964c175001a)) (q (ReplayFast.packedGroup 6 0x437c1f09091077e053c86890cb07aa239c45c866d0cde4aec8f2860f0e0a437487087ad074a1a1436387dd08e6119426843d590664364951811503f20f5485290d307fa06a431e83a907b90f8612792a3022a07e41ea90a500ca434c31e883321b20ff4070924b11ce22e491691e521a2438426f83e087ab0454869883321b20ff4951814302924afc96a90912196184c30a90e321c20f5486851ff8c5a49e2419c24f106621a61fa808e9067093c96190a5249e4a8c0d4811521a618f41d481f9251222e4473883310d207541ef823d09da47fc83452c3a49e4a8c08a90d303f24afe0d4863d07524a2445c88e7106621a496181d6a56b0194043516b871a45aa957c08f049d213e455884ea55700ec953c067010d4a961488112a547093c862929f80ce4ab294dc03f010d493e12781150c26185487092a521a146de03391b69073214441c413d841e04f2460c1fd118149361c981a0a49706a41d4883310d2075c97c83dea48300ec91a521f83f206a4907823f249923a6031808890bf021c00780d28a2b195428a44bf835208fc385924e896f492c33543dd906621a40eb81d507be0b0c11e84ed255d0efe01a922d233647d21dec035075222ec45c88e911ce217c43483bd077e0f7c1ee84bf096e168c22187eb8a9e1fac280521b83fa497c901d24b0cd9472e0d882e7239547fe03291fea2fb45f404351b7836246da442c8ef110947d61d38615254d47a61d49240a04b0e9c1df48e38352075a460c1a90c7e4caa1f0c04507c122fe0d49343048e4b5a406c65525f514563e0878283d701c40d882e703d50f861d781150c7a4a2495d860f26524372127d025022a0844127840907c213b445f90d3243e486c8f490c5028e4294039851521c6053484888c1058620348e348c18c7e06a40eb883910a223044719202a3d30fcc96948bf822a102410883a90c7a01541ef886d113e05440a3814d117e432c852909101c2479487082b3008246ae0ba810c87c30454812824f0812084494d921f2436051c85283f3218a18fc1f0883910a223040a6909101c248b433690d10c26438415991f487e706c48f443e1822a18fc1d8821107c246ac1f9529b822a409412785230cc610f408a928f84221024620524189e20f7a90fd02525a2093a8d5c65f0cae431486f916f83524ad2127d0250102093a1f0c11500ea01bc862916f20d1093e812824f07c2424409f91ab2149486e029921b036243128d5c0732641223e0d882db23551fae44788e511310f8612790d9204a045410883e10a16438c31d8c410fd64a6a86dc3a506250f8686c90db2196093c81281150422487c852807301c204ec16182d905ba431487181a90c7e014c0eb883910a22304620811504220f8290fc1150422141c862921f0cb6195c87190df251e492c907521f81b622c483447eb8fd6103c868521b80a6014486290a523d30b648d5516f8c7e4a8a86dc24f21b2409486d850d257d436e86d824f00e649fc4069024a1b74afc81248b180de46ea3fac6150c7211d6385866a849f093c86c43a18fea2212127d02521a6015408a84010c7a0ea4108824f218a0e84865847509da0f7c436889f106e4b7497444758742432c12790c521a6045481284010422198c86d90a5258a10e423a90e31162479487084d9258d22c602a8115080218f41d482111172239c419886907ba4b2c9204475874a4c9a1eac72b0c624c121d0c24f218a40948698055022a100431e83a90422051485283a10a1e13b4871932307bd0e8681281150cc64b1421c814b11624242127d0250742432c127811521a6409402a916f0cc6045c09f909108ea0f528f2c613251146de32e92fea2df0e84865902521b6093e12790a4a1b7409408a8663027e424496284391163136c96343a18362434c81281150cc622c40a2814b214a424403883a108eb11d421c48b1a1a6045481284010422198c6208439028a4294038814b2122136c024922b24fe065429e46498d0a1f0437c45098d0e15aa1d0c0e10a12015479a8f330ba64adc8ba864900560264014424f85b201c479a8f3301b641a40c391e92392026c127834502ee0e840cd480d830e4c623f5c031022a18541d388bb11d2217c1de8451253d141e03a91b688eb01241d781b11e6a3ccc06d906900da025494f802908ea119c07287ea87ab045486984010c7a0ea410885d3258a13b41ef886d113e22fc283880d005600c486883af09b6487c1ea84770c1e04f486e480d822a434c31e83a9080213b41ef886b11d2217c0d88f351e664b942a080db0b5e41a48ba852100da025402084af0051141e96285d31e6a3ccc283850322ea15ac324803121a2136c233921e8c93045431e83a908024b1427683df10d623a442f92e523c90fbe8cd928887c3045431d929a827b1c343354115a1b60f8432883b1022a0fd409e83ef204904f640681f721b60f8432883b1022a0fd48b7813d101a0b2c98190e283a320e42f78851116d04f61f0921b00de41a408a90db2612434420290d907ea194433e83a70c1e19fc94b90e1101a014c0d4813d047a438c0e886490e4a20d447488b12555133e267856aa2df45bc8525303827a4c0a9a3c3b100e614541f8413da1b60f8432883b1027a0452406d0db07c219441d8811507ea203486248c98dda17bc46488e911614b662c584e487df) (q (ReplayFast.packedGroup 6 0x188491d53818ca24e0230fc61f03794e46380923903aa47a411a91e721814e3e2248690a71b0a0c176538b89764d6292dc05720b2496c1fd804522494e260c390c0a70f061c0359262a6834d048605385829a45029c1c42d0cfd4e0620b82c0a6ff015c03f9058a6fb015c82c8145027e4454157909ea6f7197c0f3525b80ae41641fa83fb24b54d0609f909e80af4d0402b5379a476466c33553778e4219fa149c035052606f29bac067267d4dce31981cca6e300dc1fc81bd23de4a229b7c06726654db62f891dca6d717c40e553698c52072a9b3c82d117619aa9b2c8670fe606f29b1c4bb20494d8601e92b4a6bf429488a405780724ad402b9131268f01a49564057a6ba450402b808ea4b744f4892862707a9015e86084f12102015c1fa9347228618f41ef886f10724d7c87c81f924b54d7e1fa90c109e2420402b9347228618f41ef886b235a019c89e8425224a216c997909ea6bb00e4459535b807a02229acc6210376467481253578ca618a49aad2e103ce07348b581caa6a718d40e65351885e023a9a7c63503954cf6034933ca69b00f40e3534b80d247829a4c2c503ad4d1e218913ca687018c9995341811e10bc89e53378bbe1262952c037204a06f425992a4a66700f404353318c7e07fc0ea532b8f8223ba960c64b00c21c0496081d4a1cf1af439148e584a22392854d0a909e2439a26bc38f05d9133e26b84cea3d3017c8f452058cba4812994c8bb0bc1225639292b10ee6225443153278b861fb4451532385060ada990c65d03cd4c660ba82bca62712cc29e5305843e1832981d19b0bc14bfe0768028a5f322ec33350a38d1a025c110466f8cde428a974d19b0ccd4b9e0fa9324a5cb16f40d052dd89c2044a96bd18f24794b5632686230e1e19e2969c39106894b468b58310a59716f40ce52c780ca49fa460c6572375017602e88c085670acc27052c38b06138a95fc17502214abe19c9280a547185433652798b0a11e2937c10301d93626309866c973f18748124b8b97162e7c08e8d889717048408f8b8aa4cf136c99a525b847a0752927c03f2497189c1e9522785060ae2911c64f0cf9439e27d90e6a153429c27790a8a43f0a14076521d8976480a86bc0670115239e327930c8ce3239c86781f9218519be27884f321ad178633885e10cdd486e45c8666a423184c0eb485989be2162906c5b90321482e7978f310ad546161c69184a407473c30a8035117646b481251f5a2b6060a8f6c63d24b1477e02c823d0c7e07528e7c6150cd5472e32b83f0a33f4af48bf51898c2619c28b6c62d07a545261e984e891f71c5433f48efa3221452473c20f03ea4322472c65903cd238632f83f091bf19749374833808220ca1f0c63f07c104f6308813c919f18fc90f48cd8c7e486a45fc643117d20c60358830916f06c48e748b58f3645221eac3af07a922ce031808685e30ea417848ab80c24d02180c399060122a60d3920c913f1e44911489b8f9e467a44cc58b231105c60af817082ff05840bf418582c206123d5c7910f5506f60d381bc82e7057c0b9416f82be05ba1dcc3a707710eee1d383ba830705840c1418182c206020ecc1a903b10f7e1d483de83ab06a40ea41d38352074a3dcc7930f711efe3c987be8f771e4c3dd47b78f261eda44bc79122d91e9e3c887a68f531e443d447bd8f261ef242dc40311cd024e42d80929053216c414481d90b62072404c85b101121e645588a890a322ac43c47f190a21fc2436c89f10d921de467887690e3233c4384807919e201a421c8e510851fb647787ec864b23bc192480191de200243ac8ef10e9200e47d8802908b23ec42244a5919a129244ac8cd11c1111e46f84468bdf22dc2f74883916a17ba439c8b30bdd153e44c854e909b226c2a74803912a153a3f6c8970a9d129644184a4888f21cc2234325909a0c92049c8030125002e3f6800a8fe31fc4005405b80b64d0a8dac065255945fe03092e885cb0ffc17242c187620b02871c79924cd4386030925aa1bf0ecc90e50dd8b56489a019c209006543661d79210a1a701c490550d180e6477a04dc06d013503b60b480ec8e6f1e6439b4221836608820f3c1b103cd07960d881e4889f0ecc22741cd835e07320e4c1af0391072e0d781ca83c706c40f143d1875e0f421ebc3af07ad1a463cd869087e30ec41f8428f836a0a3a258c3b50961071e0d781c68323059c0c847af8f2a1eba457c359115d0f4e1d783d2879f0ebc1e750cb80e2472a862c65b268d429603892e6a12301d48da5069875e47b2268c59122fd0f5623683d2877f0ce419982ea822b045486983d5049e1344032805b077d3cce2538516822b093c2688065022a0fcc8658f33083a4cca1dfd0692626021a08ad0c5022a07e408a824f255e104c868841d21b20fd4862863f09a201941df93309e6b100c1df41d78c7e06a490181d689a3093c26880671e6a4364852909107a942961278f3521b2134403390a500be434c848c65f083a477279ac24f09a2019c99b90a489a3429486284d121b2050c848805d07aa093c01d8069010d22763838666909f153c192884f11391346127805d09a13cce32f824f00d24772473c03523e920ce0ba810d003e02ba268c3d5097f107404743e183f212fa1eec65723b90f5608a90d3106643641fe92a30c7a3cd479981f9243e) (ReplayFast.packedGroup 6 0x413c1fd9128a7d31a1c22753e7893a149c26347aba1be15aa12dc57d11e61eaa12bc25b0666095a44fc57111da227a9f2c6b908f14f8e0148607089d0efe1df8254a28708548a153e18cba07929efc4af01d94f3e03681e291e34f3c47853dd870616b43de53db8c5e072a9d6c0ef27594f662be87a8a7af1ccc7fc51d981764762423c325108e0b320e4c1c90c6618bc3d747ab8d4215f43d553d58afa227a9e9c44308b94f4634987aea79f221c26353cd83b64a02355c6b70d5618329e5c3770f754ede2d493b6a7930d4c3a087a69123224428053c78b560e0c9db53c58ca619da9e1c6d70f794f0614182ba88af214422b519586a646543d353bf8c620f4a9dec65903c94eee8aa87bca77312ac0764889903a22229dbc6d50f794ed631781cca7670d642c086930f514ec63d68232a75f129c28c53ad8e720aea9d5c44309094ea607782bca74f01b4014539da3aa12129c8d15703094dfe2d4844326714df637387bca6bf03d40b85195a32a0a7299cc7bd10fe121299bc339046549ce1998232a4b70e1c12c44cd899a15aa8a3c76f0f7545168a08458a287073c12a514190ee2062448c8911205214642888f4a27b113c2b548f391e621dc22e4057808e015a898c047038d449608b876505d944564038824a1f3080484f50e98c4a484284fc0370c3e467495850598c960752427c49d109d3fe6071828e8e2f01ac99c405781ca0432016c02d273a1c5c86d911500ae41647fc90e9005e239487c805326fe44f49c0840d082a450c8929141029a427c8988235266220d48d6882d00824d7a898d39d0e2e430603792728e2f44f4898925b00ae41647fc90e9005e4dfc860882b037622e438b9145005a4e7447290f90c96445421691472285430688a9131005a4e7447290f92472192c02b905900a64dfc38081d5046a45fc1ef91e70242430238bd141226244f438b914324b600b49ce88e521f2192c88a805720b23fe4874802f26fe4cdc41588b91152451e139866a8e2f00b48a2911500ae41647fc90e9005e193438b8423224a4cdc42e92b12402451a99bc02d273a239487c864b222a015c82c805326fe4e4292dcff921d2185c8a1802d0c1e484632687150cf145168a2914311f600b28a2c02d273a239487c864b227a4cdc7fc90e90c2e445402b9059005e00b49ce88e521f2014c9bf87050cd622ec45c882d0e0206ec1309330a22b4e74016805720b20fd486d91310802496c8a150db80de0f727fcc02d00ae41649be8ff907ea0f748988401228644f4326862927353fe67fc91430c5200b432686790e2e44f25cfc4c1173d3fe69be805720b200b49ce88e521f2014c9bf8ff9222a45140a5909f262a061c8e39147058648427fcd39d21b60abc84f8ff9273a498c9bed39d00d643048a2937d21b521363fc884ca74318d421083d491cb01b44725145a28a44529cdc7170cf54e6602181ca852718d414953898a1a46ea9c2c04727314a9631092a4a6ab1cbc14753418c6a012c9aa531d83ce45ac9705315808e18cc15a81cca4cf103c93353118c6a012c1eb50df8132437a8a2d0c100ae051482c50818c0617cc3af4ffd81c20abc0894ff785620732149c04b266900b6149914300ae416401683f508021024203913d22624504892804508da0ef41e885f109b643449a0402d805a015c82c804d00a2013c86092df210100b614991431fee43a430b802d2262451402b905901b60f84840913d21f20254037865f262a47748608415028e45027fdc04102ea4b3c3ae84b305224d948124ff780ae41649cd8ff7213e00b4898806f24c63fe602b9059027e4e227fbc02d22623fdc8408043076206bc0378095005203947fe8ff9227a498c04a931d031e11bc8b94ff780ae036c82c43bd881a0f52016c05720b201548a28293228618e49bf8ff71ff600b40228041224a427c30a93110cd6480c25d813f07794c4614991430e164512016c05720b200b49cd44758c2a4e82016c09500ae416423a8031005a449484f931d08da44f223ac09500ae416423a9125227a11b4988931d2282053484f53118842176c236849288eb451414991430c724dfc30a9311235a22ec23a5311812a4c4414991430c2a48ec228931d213e0a4c8a1861500ae416402a91450c724dfc7fb8ffb027e0ef423a53118526450c30a91450c724dfc9c2885b24764c4484f5385a35a22ec916429380ae41649ce913d012a0a4c2169141028e4304419c06b26290a4e02b9059227a4e8c8928031273a4e04898925b26fe20cc021804121d2427c310829326c648ec8a084510bb6124a149c04321d2003404a885d10ce4b043f9829321f120ce02b9059227a4e8c8928031273a4e04898925b228a190c02a809526fe20cc87c823f03aa20d441b91ad10da0f7c276938508a20eec259852722824e962ed853aa70b015c82c931d0926427c2ed9384a6bf188491d81bb08a2088c93b483380ae41649d1912500624e04898925b012a3ff47fc806d26ae43a43108293105e47ac91d845101a249ac0ca84928527188402b9059006206f40dd8291044620cc84f813f05264d7c86053a38c4e108c1ea4859809221621eac04507a94e86812923b0aee127422e8877109945be322916ea73f05d4942539d80ae41649cdc0db21014e663149397855e073230fc2950c3d4e5603991e0a727)))) (q (q (ReplayFast.packedGroup 6 0x3ee47d384711dae526405a802b00863e1c1118f2f0fea47bc4544f49a4d23cfe23884771f153cee00691989e6f0cec2b287ad0e6d3c962288f198c2a48ea783c77f0a413c0e34286570e261bf2780d1b90f513b9e8d187a887df0acc77383ef14de08441018f3a87df3b9c1f78ea114de081473f4ef9842251e2773cee714df010c5374ee787de4bdca174ee39c86386436a8e3a9a1b34347508e8303fa3a1a465c77f05e51fbe3f788ca9a1b34347bb81ff1e91343610981fb1eb529be3178f0287df46d477183ef253e4a34047816502d200ec0878fad0ab21594218842b09c2513408a820114dd0fbe771928d07dd29be0f68f4887df00e47d6855f0aca3b9c783841f0a320fbc77c8a6f00ce08046868f009df3019c2b4855f0ab215941008d0d241529be0338a6f0402343479b4a6f82d605a403381b1005213c40b2816b04f249a405786bd14dd0fbe77c81f507dd3c1e7d680391dce435c0fa862304023c94781c23103953be60fa8f029dcf3c1c77381431ee53b8e7718fad1eee4a7c0fa8f5a9dc73eb494f820f03f23d2276bc47124d13a962608d189a1b08c4a1944178caa1bf21f7cee31ead0ace0b38fcd1a1a0fd476b8f9b1fe63cfc01b8621082e3a94217843108323f747f38fb50c7a0fbc0f982091ebe3deca1e8f1923d221ac8d693631df200ec159543da87a4ad21f7cd0d1f9a105c75284191f6a10c47f38ed71f363fcc79f862107ea0fbc6868fcd082e3a942178fdd1dae3e6c7f98f3f0c4200dc1fa816902ca40949b184b31df200ec087441782ca059c20b8fdd033a176c7e64417a91e343403c84171dae148c21d94431fe63cfc0f882071ebe42947bd54439dae3e6c7f98f3f0c4200dc68683f51ff6512a20bced71f363fcc79f8621006e34341fa8fcd082a105c7ee8fe70416510c77c81471ff63c62a21cfcd1a1a1054a214ff3808634347e68ff31fce10c42168ea51fba51249c2949ea89334347f98fe71f9a10b47ee843128963a927f9ced71a1a3f342ac856528923a94217949b09c2517c7e68d0d28923a942178fdd29363fcc76b8f9b097215942ac84e108323ed431e8615035e0fd40b4816b1df200d49b1885d247247a478c806514ce00a2a4dcd0d1f9a5124752842f1fba02447bd944d029e3be2a26c16902ca0ad40865449835e34347e6816902d651247da83b1082a00a47ee8073291d3fde3198ff6a893343403c86631dae0f64a24843aa897053477c4d0d9a1a3e6c76bd4991f993436a258d0d00ce3a94036949c9a1b512c6868fcd1d4a51340a38f1900d65272686cf5f2936512c7e6833f0abe0cd42b2806300d201947a78ed704a63ed478c8fdd0a3208f42788d0ca93f05447bd549ba9363a941fd8fb5289601bca4ec0db1dad526ea2580691f6a0fdca248fdca93301142369268a897512c94a8ea4a92f0cfc196816502d602c405a80430465512e06d944aa92b0fec92c549382d205ac0d88075005151460b2816728a15246119856902ca15640b580b5015e011423c548f828e3c62a46c5ad0309522e30881ff0cd552260319198a90f3f448b78f52a90b16041ac87a89e43048c3b78f20a90745741cd4f91880e10247c8537b80ea4deaa36c2e903ea0b145f64fd9909622827d8c65928d93eb60b2816729053b8e0a18ee29f2f3e5c7d883f908063eb27cbcf871f2e0ff47c84fb19f620fdc7ec5483874a066aa19c03d286550d619f8335286952063d68eaca8ff188c918c70f246151f68cc8edaa8f73f0c2028f8a833f05940b3819ea8f308347bb467b882e19eaa3bd2090ced50d612a9434a8eb05940b3819ca8e709640f354718ca619e2a37d46f07fe0fec7c8546f9f0e10147d6546d8e264beaa35c7c90f96067a1eec3f507ba51ac20484070802519aa35ce9307f23a32a34ce97080e3e2aa33cf91288a3e1aa2bd1991d713c2e7759457027e3c2aa32c06107c1518e38886550c91518602a83dea8bf05a40b28047021d51763429250a8b7177c0ce5459875e0ec421d42b382d205942ac8565021e0acc08654538c5a514aa2bc16902ce143409b54558c7619b2a29c46b07a551462ee83a5033d48260b4816b2411513e1638bfea89b3d3c7ee544ba3323b5aa24cf4f1f99511e276853ca88b10541ee5443829a3f727a7c16502ce176c0ce40d99d8a03647a754419f4e0ffc7e1543f82d6059c06cc25101b13da67858f69287b0b6494953f18b424fc2a1dc05322dd50e628582eca86f08fc76d543582d6059c06c543382d205ac0e581af0bee00a2a18c375073550bea1781ed04063a0aa17cf2503ee39faa16d19904a550ae1029367a6ce22a2a14c11f03014d0632f80752681509e35486b50c1950961da83b10a31508e2b8817322825022a10c62d0c561382a0fc57322f21ea2a0ec79b0d1615aaa0dc1b30362094aa0cc57526bd505e094812f0051505624686b90b22129c29a83c127e613842e49224a827167c3c9815f0aea1fb2a08c51d0a42129c2a0540f894e14d4271540d843a0962a05c3af076611e2a04c57127a5501e3a687530c19373e2cd859f1b9d50162fe85f10ebd500e21f84370ca246eaa00c57527d94ffe2ba93ed234a170a9fec59d27f715d49f693f9a34a17129fbc0c5030a4fd68e285c69013202445653f38ce60f8c21a53f1830a4fbe8e285c2a7db0d540b953eba23e) (ReplayFast.packedGroup 6 0x11c40ae8e9d07de188c53793a323c61b2c3638e7f1d1a3a4c111803707ee4d6425c948088eb1fcc23a920708ea06c43f9804f01b212fc739815d1d3a0fbc1598ea1101a3aa4121870b0c7222fc74983b129263cbc0208e8d1cee100c90e48bf82d205ac1ec83fd08fe27246848029008a10ea406c4751f620aca23ac7f3009e036425f8e7302ba3a741f782b31d0608f402c84751d26416441b886d1cca3a841fe88bf259a3aa475887131019399602780d90566057474e87f3097e39cc741805908ea3a4c1f7871d27463a341fb88bf1d52193497d44759d063cbc7628e8d1d52399423a8ea09ccb185420183e08fe70acc0068ed6897f0acc8cc800d1dae013c06c8e96849f3e9c7c583f71f85036612783f500720acc76b926901b211dc25f8114849f00e40ae82b302ca05ac76b80af01b247fc111824f241201340348067022a12fc7cb864d0fe512fe0b58165015e088c934845107de12547c5424f856600e48ff824f011112563108e64849f00e493482b302d6059405786b10446093c76b804d00ce018c75a87f282bb125425f815c892b013c7a78e9682bb3d3c0ae804f1d2d05767a78fa707de057424a8f4f00720acc0b2816b1d6e47fc05780b101b23e2c11184511d593ade15983f923fe3e2a24acf4f092a3f220aec49502ba10a421780391f923adc06c82b29d6f0fd41f7816502d602c422880af04463e2c756c615022a399601b8e64905f018445f415d9d6e1254159882f02ba10e2417c04f07ea1084324ce8d056611c41f781651dae02d401580410086088c73b8e7f03764d6441784c123d63ab431587ad0c913ade1598eb70072093a75bc70507ea125402783ef056605947498ea10c7a3a5ca4c8471049e3a3405a8043239e088c73f88bb105a06ea24ac04f092a10cc2168e968c9300dc3109393204a114425992b2892b0acc3118649278a0acca3f8495001a05940b58eb7044602ba75bc2b3092a00340268ed723fe1fce1f782b302ca05ac0578231022a3e2c0dd882b0e02521a0ddc0370c4206ea24ac04f05661fcc01c84951d2d1fce15986490c4651da324c71b0565093e0b2816b015e02de35e80b0809f0acc32480b7049e013c75b946f0fe6510275bc2b3016e093c1fa8f4f23fe3ada127c0b707ea013c9ca80b707ea0acc8ff824f28f63c440a294511edd093e15986491dad02de3248eb9016e093c7d34eb5867e0cd4919424f9e0601bc75a40b785661924127802f00623b0405b8f2a9d830acc32480d982ca05ac06c424f8c920acc76b824f1d823ad40b38ecb80da498a760c33f066a059c12a80d51d69093e159804f0c461a143878ec10d8e1b242388231049e0acc238864d0e1e1a1437e82351d96094475a4ecb856611c4228805507de3d4c79f905923024e4a127c079049d3b06159864902ca05ac05886c5015d3af600e925c9ccb48ec8ce81ba8fe7108ca294649801a013c19f83350fe6194c3248f3b28e5192602787f30ca6005415986230d0a1c3c32492508fe71fcc00980150566013c3118ed3001a50d406d8ebc8fe7003402782b3039e3bac7328ec1286a010406d87f3029a3b3a760c71d0026005431186851d9539960228e651dd60acc027862300f23b0421b92309dd7004c00a82b3009e188c24a8ec11da71a143878ecb8c9a1834324c67b0c923cda760c1cf001a50d475a4495885a125275bcf8b07f63e9a24ac71d08e21252732c00d009e0acc23a92ed00823bc40a68fc28cf71b1c05586c888eb1944311871d0cf5013e03c82b3009e0fd48ff84750802101ca348f911f0e3ae400680411e1511f60d780430051013e027847582ce11d400680db24c63b4a23ac2b31dae3f220aec045016f11dc934404f80f20acc0b2816b009e11d40158031005e3cfc0ae80b71e5e08c41274475809e11f473284751d9639941d883d9292601140208f8b1dd60534a334475809e11f41d883ef1d6e524c022804100863e7c38584749d6f013c23e8e65056605a40b58ec123e23cbc08a8fd11ea6185c75b4ec1a332036c7604f2f8c5a0ef2732c2b31e7e0034934447d809e0acc23e800d00de3b5c75a447d9cca013c23e8ecb9d963c0e8cc8eb49d970acc762c33f066a50b4781447d9cca185423e4eb99dae0aca23ed19901b63af423e8eb780a60f82732c04f1cca01d419f8335233209649bd4e658762524c021804100ea50fc3f98e651d6b036c7654e6587de0acc0b28471288a02d411180db1d724e2c76747f381b63ad223ec5690abe15642b2947c88eb059c7958eeb0c2e3e7c31c866b117620b4019813f1ed105765378f2a809f0574027802b00623d24159404f80f20fbc159816502d6013c0588ed7015e11f4111823110ce11d4127447d88a21fca06cc231015d013e159800d0082036423e8451009e46b43f9cf191e7d03660218041001a0fbc111804f105a22a406d9456809f013c0b4816710d6036c06c863d07be13b48cc81371d6a04fc75b40d9a3323b12027c16b02ce0154029804f01b111f60b280b488eb1fcc454415d856615a42af85590aca036c797815d1db63f4479d8ed682bb18f41f782b302ca1c2c0ae8f3f24d202d401580450086088c795861726cd057631e805507de05740b380310fea185445d88b9235a48e491d925907be114423e847b24d211d400692631cc93cbe1f782b302ca)) (q (ReplayFast.packedGroup 6 0xe94a5e821704a6061c4c48c6d85060ba24c4d4bd042e094c06692ad030e064c0b386811caa533c543949f1312369c3e082ff00fe40f480b82cb205526263cb821706c62624562948718da07043618232950f1f6c5438a832955533e10b83630f621f6c3888233035e29f4a554da7983e09e46d3528d80ca4a32a4cc359293151a61ac858128d1515ea2b8232a99b45547784d019a02099c61654cb9d12083c75154bb8cf20d8ca5d54c98eb20ae2a63c0650269531691e86792987193c3e254c1a2be22baa5ed4bd1a6d52fe1b182bd057606fc9ec54bd84ce31ba3dcd1550f7152ee0e08625057152e632e806d03cd52de3278784a96b12c42b554a78b4e0e0c778812328ed4bde1bf94a698db0d640b692f7231a31b242fc06310bd52ce8b5944902d6013c01486930156525aa52c21704a61a0405d86d3294a5232754c1c11d5152c60ee8254a95f09641298659295b019c97054ab9fba1bbc3788fcd0f324f22a54c01701613fee01b8ffaa94f1b5c9a794a5a2ae4f72a50c3992941521e1ca9486a94352843f254a3a5264ad27eec6b71fb9528695281a302ca085ca50878b22d552860d087df293f0e4c37994812759527609882eca43716b4914476d8ed21db43f3921aa7c34f8484881e300e21472a4dc37105fa0e6aa4cd167115e4f0e07793c2a92b086c1195493869a1e9aa47c77f0f893f9e0b28fe706894f462ac93d1009d522e32a878ca90f1bdc37a93c8a9030e5437b825528ff197490e53bd872a16e48ba860d27ee1bdc12e41eb872e16e49de81eb243951f63d682bca8f71af4119547986963b5a9bec5a926f924168f78904a8ef455c0c151259e5644940c15473836a4f62636cc6d230231228ecd3dd23b25232a34c7a928cf4634741545f902a3a0aa2bc6bd2541514e3cd821b06894d3e2d6934ea8a30f6c241544d86fe0612a25d15f0f5151260b4828522d151162c08359288a05c29fbc0cd27ed21469ea8851283d47ae061837f23d551168c688aea8871234873543f8782503a7f3c363044e3f9a3d5c179015a1eaaa1ec5271c7150d63ac82baa867034c23951a9a3521a9aa17c07103cd041607f8105005150b617e8da8a853162c92754238e7249ee1b2927a8f4b1a4c3d2541f8afa1a849e948b78212068a0f5c1eb116e01b4239530586720cac19f9304a7ef032c0144737850e1cda3f7c7ef173d4f8e15c82bb008e072a585c57d0b022c2a9ecc28500514f261b1916923060a1c30653c78b160f048cc84e09d9f019c76753c594de0afa9e1c739057d47d63be91f4a75b09549b88258a74f11242258220a72b0e5c0d05393843a09723bbc3950f2e1df43bb9304a717011421f5305a3064c141a2528580864a129b8c06d25c14d9e13a826f17c54d8e1ca91c0a6bf0a1c1a25359875e0ec421a534f81860612998c5f50be21e2297dc3452306086c306523186c648c297bcc491dae2b12978d48324514bb60438438a56701141eb52a584ea09a45fc47318e621832946c06308e549a621f843500d246ea933c06703c5497605681a2a49f0f0423c5233818a16ac0c2523184660a861508344a43b16e41cb87c4a41b1d1c46a8882a40b1bdc30651f58eee18328f9c21b271d47c61b89178a3df1ff41cd51eb8b4e06128efc38f068946e610d8690a33b048c2d38182a333158423c51818d324f628a3c58127d9416644b8581231a4fb27f9c73b10c93f9e0ba82b689af0a0c26b4fdd86c607047e8c21704653f3637786f10c19132e3c984ca9ce70fe4739480d881220327dcc63f29153ed61a6941e9f6316749fb4fa787664f8a7cfc35528453e6e31093709f2f0e049e146498c7219227c8c61328a93e2e02a94949f0f169ca144f7b86a24d7a252c03526c5058e1d684a48127058c049480182c62002223c3ab088d3dde1aa8ed69e5716b47954ef186fa3bc2741c3591d051fce03487f29ee700dc9c94f6f80c241627b4c57927913d7e20292f0973f00d45cf4f5b8a1e48127abc04924cd3d4e31481cc9e9f07e48ef42f180be0bc27a4c3b129253cfe025934e9e7710ac92748e180ea238279bd3c724324532797c5710b893cae1c187ba9e230d642c0881522be05c49d688ae9e17045c8fa4f038af203dc1ac81709de316948a34eeb8af64fb276bc57f02e53b4e2cf85c29d9f018c12b4ec58b3615d42e14ec18b4e047c0c14eb98a52171a75bc5a10f26171426588a10da6456c93a80bb03093ad62e18eb1a4321eea756c25504b202549d34ea986c64cdc15c4e838b0205ca73fc4f50fd911ce1cb920c88cb1194239856a9cef18aca2e4e738c7a18549448031117622e48d69239204a399629394608dd71a0c37548bf8b56475c0c0489d80a64cc2406c61525d24bc23f9c41925291b2e8d6882d25491926308889c897f00dc3109024896f01948f9447d97f609a4618447582d205ac23e446b8a161e1a1f7c6570df10f763d683358bb21f6a159c76710c9075600691dc82bb12dc0ea40d988d61b1a027c04f01b23a5c25f815d009e036474e83ef05660cfc0b2833508e21fcc23a825304b21b2c75086491d260ec4a498f2f005601040218e8d07ba39dc73f80b50976088c9ac4649809e03643658ea1056612fc19f833508ea0964389815d1d3a0ff476b80450c911b2e15984bf067e0cd423a82590e261a143f9804f01b2) (q (ReplayFast.packedGroup 6 0x54c2ab4c38d0d0124161bb8904aacf1e641468344aacb180430386f8aac7007c00880b0aac3007c05851d9a2b645548ec555f8e8215e407c9194aabb004493547bf8b4a1efa58fc0f9163d556e1a99180aab354a48c68f68aaaf0c0c7f38f7aaaab1cf443255538be21beaaa8c12111fd553e0628f86aa9b1cac3c2554b8afe4f4aa47c391291d5526328860caa8f1b642425545801a034aaa1d1551f2d52261c79488aa831caca028784a9cb0ce4a72553f86f621148ad82cd02fe073c05d8252895312ac254828e91ff0df43b788ff1de154f60ed8252aa770b7c1295539842e54de119953580863d4aa99d15b22aa449419c91d8aa63085ca2f88fd10424762a97c6250cf217f43ad552d8b023deaa95c65326e154a61a8857b01f605c2a92c4a72a49549e1b8839aa3b30e0c8ec55258eca146aa91cc1f231a46028cec37b23394d4e1be93b69087012c9a9429b902e210c14d55218c4a1d6aa8fc0110032021aa8ec2332a37010c9b94749840a080c81c47458086010415b45e38e92178c3a252058dea4812a8cc00d021d545e1b394ab0f5d48ae91594e8aa2b0aec02382b8aa2705d4a5f551180460054057550f8b5a0e0c0c1550d86ce1d542c687aeaa1700e486b548d87065232a84c3cd021646faa16d4e9007a0ada6c2d42d1b0a0bfc61653938bfe19549c98028aa0f023c81a550587c610f29d4c7392751540e05d94a4aa031b4c05d8256a9ff180c2fd8788a9fb14d425394fb878246faa7bc12d2799329ea7b8ca6a9f318ac36454f784da30b20e2c1c5057953d632e8788a9e701c412b4905920a1ef250cc07f143153963e094e4a9e306cc0d88254a9df076c9e6806b04ad53b62da87c4a9d70d9408494bea7234f741c185ad27213b2e12c8ecb04a9506e068941aa9d30adca5d81caa9cf18bc36447bf8ede1efa979c79b25e5539612582eaa9c7092494054e1894e14d42c583c109c1537e096812700515376a6b807104a5536e1bd92328ff71fec1368c6ea6bf1e649af54d98082010c15e54d784b2094c32c92e091af162c46b54d5a55a00e400b80aea9a74a3404454d1895e15aa0aac2c902a9533e0c987e4a987048444854bfa9764e6415b54bd91d61e9a892c5ad0706456c8aa9124a9770adc31982baa9670e3c17551df8506477aa55c2b90c5e4f8a0a9c8231022054aa54c5910d721ebaa52c5b7032152862d191af111612142a68500a2c7458c457549d85065272a4fc58b08f11fee3fd8cd8a91316dc0988190a8ef196c3c254578cba1e129cad02b2042082481853398aa2138a98cc5630aae138a968c5b922e9459e32694c29fcf45dc1cd4dd38af6459a686d2ad007252a23fdcfe71a1a1fec3ca947525a2374a952c5a9267149362bd834b22cf03dc0b8501f80c6019c1294fe79a1a1fec3ca8fe71ba634349264fe78346407c3d683631fce40f619c82a50465407e2ca83630f5e08c498c4dd39a1a34069528d009a1b0e946864d3581ee4f9a686c7fb0f2a34d4a3a916b18de1fec1b18d35070e1f2c3ea82170f2a34340da82871ba6407c0c9916704a21964970801d00e240f40c8945d0aa24e54119516786c60e1c3ca9449042e49d49d685ff22cd407e69a83870ff60d8c3ea87cb1ba61e546868287042e06742ca901f0cb24b8400e939504661b04a2e5395850e0d8c0e082a528ba1eba6e9c7fb0f2a34340da9449042e0d8c34082531ba645648b3d3f7037e08cc05592a128f945662ff86050df1407e5e292750176395c72991591c4d374e72b8da71789343610b8363068a013c3499497046602ac0e0901f1a1a374c5794d0d8d0248f4686501fa03e019c90492e0a03f085ca4482529a6b34d46374ea1a65e00ec00c810e9d0f16dc09781909a6b1fec3ea8d349ba7194ca5d4d3584ce09e469a4c1f86b23b5a50ac20d042207dc87747fb8ff628541c5939497330d648b34a158fbe0e7c3fdd4bd0ff628545cc8c1f03412e663fd87de94331dbc090901e942b52843fd94bd0d02285450c86f30fc928666e98b98942b52f434094a10ff6285450c816729561f926e9cda71ba52c9e1c185ad28ee4f724aec431011d1fee1d287fb297a25740d8819d02ca3a1c0ed81dd22d61e5c3ed8fdd14fa2c9a743d4bd0ff606744ae8e870cb2077c93192749d0f05940d8821706c64b849d6801d29561f6c3cb94870bea07041198e7726312c9ea5987990f361832579cef91d42083c7434a87827e424a3fdd4bd02ce0d8c4ae81b1183e1f6c7ee87fb050607748b594530f3229f430647fba97a257460f87db0326059c10b8e550ff60964a678a868ff7307c637933b253e06c403693710bfe19743298e57030e063c065821706c601fca65944927ee06fc11994570d261c7c35e8045297e2c2c21c873928221e8c47588f522aa1fec7418af31de22c9a60fc167042e1e5ca40916b263a4dc4038847293130fe4823495d874a52f44c4821704a61a044ae9263003a006c0318c1f0f9e1c54a558d0d18e5307ea5e8681042e094c931801d1caa0d8c3ed87970dea1bdc60f8165290e0704119862b2631307e10b825300d631b4031801d0d02307c81e923d1a1a4f2281ec00d002e0d8c0e082330d8602c260fcb51183e2b14628837b2466517c410495d842e094c34087b11b4e1f6c4ad895d16a21c54a5594891a19369e1c194a49313) (ReplayFast.packedGroup 6 0x5a467f887f51f39462631786332d2218fc7b08f650e1a4622b48c13d1b123fd2b47c5df0fb55a3631e863f1ea15a2eb448ec71d7e519476e5689a4721c047a78f6300b63d42b43cfb31f320fec75156858c2a184c7d156838526122c988405980b207e411e815cad03019c9ad567f8c624582b3ec6992cb5057631f815caa770ce4a9d567b8dae132ab3cc0c32ce959de1ab869b2cb5521e3cb9486aceb16842b995beabab0e34aea5673818a5702b38c0310c364092b37c42f2529495e158951a9077018411f916f107609f2325c64b24ad59b640a8b98ab8f167cae393caacd707bc81645558ac2155427055198b1613829f3c0192a310e862b7859b07424f9ab34c11d06f6575a8b0c5830a664582a10c5810b7e468c4574509a8421b1c3cd8508aaa30a04aa854c3a9863bc2b33d5b710ad59961cc95cca71f0f6424146ad8d5a4e3ab31c6bf0ea21eba9cec0c9273923c67b4874111e159860369206acbf0e0475a565d8afe05ba1eec71f07b92c2e2b98b0aa6fb0e049be541986a2506275bc3831d6d3ab6a788eacacb715cc7805659879249bc0144cef86fa33bab24c34b2c91595e10281ed21e5559e0b49566acab48a46124ea98c4a3aa2b29c38112894eee2cf93bb0b855946298852d1875593e2948cd4ac9b0d5c3d349358ae615d449a564b8b3e16845ac544b869a512ab24cfe702e558463139610ac8f167c2d0859b1785527e26d949eac8b136415d55bb818656eab21d18d27a959061ba8ec0a4ff01c493f544d81865132b1fcce7183e2b42b1ec017001a02baaecd5d90b8958ee32f860cac7313942718757008a0f4ab1bc383099558d62988df28c5b11dc3165633a196145a105c20b03e243ca640cc8120e958c6891960ba086582c82955f7abee414c0fc902e87e317c41f8562f8ac21554272562d86ce1ebaae3d5c712054eee9dd88a0995b0984656562b8b3e4f2ab14c26904de322a072c0e5021d589e0f682032059583e0d7960eac4b16543d7562386ee132ab10d4d924d557f603695fcac3f0ce414193acac3b0044142810329d1586e33e92230ca2504299bc0b1037e4cdc3a2526f895649bab0cc08102b1438e14390e2ac2f101c88e51df82ce477ab0ac6bb2a19532ea65820d04223de2b09c3b50c1217fc3c28516ac23011499a56098f0a1482891d60922460fec896560f836608cab06d6092086582e1fc9048ac1310042039118ac0f15c42b78db8ac0b15c42b78d10ac0715cc2b78a6aac0318bc36755ff8d26013aafed3cf26424e329f8c38327e157eeafd820d041e414aafdd0370422443aafcc6250c520ae2afbc1f7042243daafac76f1b9940f62ba856f158125e61b1903c92ef25dc1378978abe70e943ef55f186ce501c3d74eb58b3e3ad2818c2c71841285650a903103f2083c8155031942a40c40fa9038abdf0a1419e8287296957b61b2947305760ae40d78104abd757ac81781ed204d57ae10181f7218d57a62c98478abcf16843ff8180a4df0a1493755e58ae615d456555e3a196095aaf0c5730aea15c458850e38e9e438a26ac5290a6237aa266c4d509994bee1b192fa964715cc2ba856f1645577e40a8172960736ec6548f771605577640a8f76a567449c8998401209918b631692b2abb701a49ad55d9a38a060aaebc5a127de060aaead1f50f890a8615482a0a5a71e5c14192d2a72b061c07650c9a192575caea81f304164e52aebd0c9042607f49ca55d5a04607fc86150c9a19257540f782072729575687781f12071432686790c903f640a2ae9c531188157463188758ab9f0ce419582beab9b16f40d14c6d80d601b46364bab8ae615c45d555b3ab662f5aae5c5730ae236f2ae4c36502ca4f668c193d90689571e43c85c49903036c8264bd79902099c1308bd6990332041368beea99306bc0da94c8ab8b14b45dc4b6b96d609a413a8b4096d72dac1338b46a993182c2fc94c8ab87457c9ea55c18b420dd4adfc5c5238a0612167c371059d56f62968dcaab770dfc9f855b986e233da701c5730ae215bc701506fa0de036c81b472b85761caca1ad4bb286956de43c85c6ab6b14a42968e36ab6709bc134827517a156c62cd84fcab5f14a46e6425b8d420d5c12d55ad8c1217dc3af55a382ce568c0c855ab8afe3deaabec7392af956a61a282d304a5569e319875aab4b18cc3b055a3ab320d12ad0c2c520cd567e2c784e2ab330b8cacc517d80c645f2aa2c00f2a895676007800d01a1566e0e680190bea0a3a398d1750e6215aaaccc0e72aff1ccc14748ff8b52031cabf4123824623faa9fc11d2a7d565e80f8086ab2b01c48e4559383e6413a3dfc37d0f7d4d3e1c0934e963f03d458f51d5a3aa4eaaac8c5b7255154ce1c69532ab1f456c760558d8032044a0a9c15303050a761a3829cab170e640d05589830e146aac3c34d0f5149de0229276aaf72084077957a846f08dc1665585895e03b419e856aa47f196c91f558386f60e0c6d55581885e4cfaabfc6e727554ae62fe92b8aafb03bc14e557b90820a728cbd1970d0a554aa0dc0210036506aabcc36b0689033e010801b019d55de04e844eaaeb007c00c80d285a30bec16855738b1615ac23384e88e5f1cbc3ad5571868a06dc13f829b86a203d414d8f7aaa470d64a91556f80820432ab6c735095e0a3aab5c36b0d8a54742685531870e))))) (q (q (q (ReplayFast.packedGroup 6 0xf640e8879b0f32157419b85570f2e0cf42b181af005a1d9428b84d909c20b947ca8fe307763bd49c28f75041a31f463489950ede1834610865305d50eee2608b9f10ba48e41788f151ece3182172d377085a00b4434855d07b2158c3b2851709de0b9443591ad20060eec7af814d1ed64e1477643bb90d200b42ae83d926ee10b42b187650a2e18a426c84ef20060b9443591ad03a23e8c7c083bb270a12ec77f5003841a31a21ddc0312ce20eec9c184512d7d3d9e0fb820d1eb242947ba402da6ee10b4434862903a2400c7b395f314de00b2801c3d90f3215743cb85631f4a193c46f90031e993d9e3148f672be7193cb4f500383ee467a7b3c69326ee10b42b185570c52136427088691fca400c25c969f0c9a3d9c38495f2ad3f1c8433c4f678ce6194c62f81f71ecd4e0e2b1855709c215741ec85171fea3e747ef938300595a3e3ca87972d1d13663cc8795262a1362af9c1d11f423f847f890010062186c172886b235a4ac42528fff262a3bf29d0cefb262a3fd24aec23f17e121a64ae862907b215742ab85631d1e1c844348eaf0cfe19e4216864f09c23a7c28b8eb3270712e42778e3690d318a43cc8795262a4e0c26cd3190eb107461fa81d110d24e8426c90692d4257cca36969ead7f1e6c3ca871d0d8d5a7e74c83fb1f1957ce43483f509b241a40e893a12d4251b47d4539b8c9a4e6a26cd3a110d207441fa84d905265a84a3695358ace155caf944d98ace155c26c95352be729bc23c553590d2074426c96a1274251b63ca87970bb61c843ed44d989b24e8443481d1250e11b49d1d6bf1f5113669d0832f0aae1e543cb833d0ac654d4a3693a309b2139415d85dd2be513669d083f50c5219f4326864f0ca621a40e88337067a0ac426c82eb2d7e3efcb4f8f6cad7f3a641ff8fc6a8db4e841fa867f14de159c2ab872108f14e86a36886903a25a1c7518fb307fe5a949d08fcaad535aa474a83f91d1d51b60e8886926b651b474a83fd07f23a7c9d08e8ea8db0744434935b080e10042048f8927423eba9adce9908023ea273acf171eba0cdc19e946d1ef133e67c68fc707ee3ea20e8c3f50102576c0e84cf3a62a5afa678c6830e0e1a9a1f4cf952d0a0f747ce41d183a23a3c1fa8e99059718d41ea41d187621e6c1a085670f320d0c2ae83370aae1e5c19e81af074e5b5c30a84072db658ec91f860d0c6e195c9ad804d00e601bc03483e91cfa0bcc12e8e751d0a3acc75582cb048e06a46798cf119f2076436d876703a14d6eb6b8407035e5b6cb1d83f508064d6c74287990f360ec430686570aba155c2b38343247e3acc74c8e9f066e0cf48fd8e7d05e60b2cb6eceab1d0a0d0419b825503f22fb2b6dd6d70806101c1fa936d8c6618bc2f88615074e0b049b6804d00e601d40348e7d1d0a3a7c7538eaf1cea18fcb618eab0d06091cb6d93031d655b6e0d48725059617bc41c81d8adaf5b64b6b8ea307ea576ab6cc1af0c525522b6bc40507ea0d0419b8fcb1fb64c0c7f791fb1e2e5b5c99d8f5d05965b0c7f5825503ee2fb611f8becadaf4c0c19b833d239a0bcaa1cd33b28722382b6ad2cf1ddd4e2696f8edea5bb155c2b180e127124b72b1dc79b0f320ec4b1d46a391863fcc35156d38e321be2a73c79b0f2a08c4a7356458d2a000c432520f8526136cb2240d98f361e5495d85e10e0a483c7e980d91fe15b4628796c8ad9f466c96056c98f321e5c32e8782ab4b011c7fe4ee5880e3b947ac886d1eca4c0c7b38f91117646b496084b32d9d4c0e3cc87972d913b961d884070f36159c1a1855d0aae06bc7728f67247e18bc3198f611eca1c349818f5e9dcb101c30a80310f321e5431d94551e6a22ec77291ad055e4b0495884b32b4a3d92b67cb9f1dca5b3615792bead970fe45cf56c98cb65b1e2858782a583185420392fc9e9f3d3c8b78fd31f52436c766486d8f321e544364edd80de034a436c2b12b4d0ef691c86351dba4e841de80951fc23eec96091e900d63c7241bcf5d00a63fac8b7883710da191431a93a1077a3f6c7d991e92d823c5ab62c3a50f155b0e3cd8341066e1e5c32b90db04a61c0ab60cf5d06820cdc12a8feb105e479c76a56bf829a3bda8cfc7990f2e1e0c3c284ed0586467ab5ed1fd0e2d5aee0a88fdaad731e543cb96a30fb6177c7e3519fa33e192aaa4c79b0f320ec4aa456b782a2052c77a56b58c6a1e643ca96aaad67053c73c530182a23d6294ed29d26015ac6b228292ad5713643ac4f1b828a3c6a9a4c05311990fbe3cd879707dd3c8e02983b10f361e643cb81af2546183430796ab2d5e3c8c3c6850b2d613c8e9a48f22ad631e642ae87970ac61e1428d56af828a3c5ab56cfdb235a3d7ab55c7990f2e5aac7f78f990f1a10142858fdaad571e643cb8409080e3e947ca850b0f195aa620084071f115a9e0a28ea2ad4b3f6c2008e9ead3f0d0419b82551ea23eec163969ead471e543cb85dd0fb55a86b508e9f1f5e0fec7ca56a1ad423a3c1ff8f88ad430fdc2028e94a96f1e643cb94b6ad375a6c7e3569f847e33dab4ec4dd0eb15a6e2018f8c9eaf18d47ab56999f520fe47c656979eda01847a556959eaa01847d456938be21e0a951c79b0f3206bc1d786350c1946263cd879723123d2c7b5863f0fea473c7bf870507dd46261d8879b0f3206bc8c4860d0c6e195c951920f1f41) (ReplayFast.packedGroup 6 0x1faa02fc4f9027a07440d78633262a017c4078fa51ed63bb44be842f02963a3a4bed2390e021e6c3cc879712fa3114306865d0caa3d347d090e10dce3dba407d3150c6607443cc87950eb212cc81292c1006a203a731ce631ccf3f8c26cc63309b1398e31e84f903a23d94733805fa62a18cc31e84f9027a07443cc87951cc63e0c7b58ee9006a1d64259902510ba48e48698f5b2d923c24276805f07bd434e31e83d903a20cdc3cb833d2d2e3d2c1ef81ff09da3a24801c78710d20ba2731c21303fa398c7b3d31507763acc73c8f5b028239f27b2c1d11f02399c77ec21303fa3abc735c3bb1ec9399e3358705066913e627c85d92d89398e9a88e84931f1e643cb865d05b61e12407d3511cf113e609e802d07b207443cc855d0aae1e5c2b18fdb1f2a3f9431e886d09c23f8c27c880f1dea1e7c2f8878324da1e12407c3d90f32158c3cb855d11be3d640308b9f09822174380923921c2192c27688ef0f0e3f8416181d90dce1b6471f44f990da3f8c7ca8fdb03a2203c27c898f1dea398c74f44f98f3215743cb856309f2237c7ac4e6383a2155c3ca8563262a0abc2708fe3042230766218c3b0e82300a4c7cf9503a2155c2b1803d012246dc2708fe31eb213e477a933f055e563227cc70509f1203e3828f951fb607442ab8563087602448db84e11fc63d641598ef509f313040fc9202856700f4157951f022504f601683d92d1e1c1409e82b309f23f6c7b3843a89f30acc09e968f0e0a191c01683a903a221b4217898f09f23a8c75786150cce22ec45c91ad24725b2c1788e791cfa1e7cad284b31cd513e6b47813d0566263c323802d03a213e43cf82af0c1e203c8e78c1d1175203e3cf860f055e07444078f1705e221ac60ed1ad25fa12cc95f480f90da3fb43cf85f1055e434c60e8f5d10ba0c3c38082c303ee45fa27cd68f027a0acc4c7886d0922191c01681d10aae158c27484f91fda3bdc5cf885d2472511ca3044f98062015443682f50c8e07443c78615239e22ec45c91ad24724bf491d82f128c247b42bb844309f213d41088e632d96399c401880f02ad398e3c78e711dfe200c07c88a10b8230f63fd8c0c931f10bc43684910e0a191c01681d11f323a3cb428667117248e4a3084ed26260744436802d1f325a1432387050cce22e491c82f11e1a10bc747946109da1c0445d88d31f461c9424885570ac61d1c148898f09d214f24c7c79f0be2434c1878f4d058607fc8bf42b3827a5a3c3828647005a07442ab8563056621b44c78f992d0a199c45c923905e23c344348e8f28c23bf4274879f0be2434c7a681ff1881263e436864703a2263c4348c3d0c2a398c25995a523363abc8e788b92472400a8e7c70503a2199a801c6472005466e25986150e0a191c2608667117248e473c9003a8c23bf627693a49cc730f430a8705131e21a44368647075207442ab85631cd61e7c2748e631d5e39e49748b9e9cd718540e885f10c5e434c3a18eaf1fea3d9497e919b1f711d0e30a87250cce22ec8d688d3258240941dc87432c8a3a9a61ec02d131e21a44368647075207442ab85631fda3a8c30e8725183a217461e8e6309d21e7c2f8862f21a63fa47ae81a90fce1a0c38c8fea9cc701fc61d4c3d89661304ad28ef6983b18740e88b9f25fa3bdc25995a4931f15743b2856307b2148496242b3827a5a3c3828765005a0f640e8855d0ac63f6c28b8f671d3e0acc78a84fb042230f2159cf952d1e1c140168fdb027a3d9c74f81d1042215741ec87650ac6145c3238797239e311461e88b90ede1c048bf8c1705b23d6209ed68f0e0a191c3b2802d07b20ea40e8855d0ac604f41598fdb0a2e3dd430a8fd90cce3d6445c923905e23c544c3898f04265a0474f498f9fb61c1433388bb0f2e25ec6228c3d0ece219438f87191fbe1a0c7f04987a6c210ea159d68f0e320acc0168987132e21a475181d1131e265e7bc876507b2157419b833d0ac63c5c29082ed09f60b2460e498f931e5b0403892de931f036c76a4987805a3de4a6581f507763d72159c13d2d1e00b415986150e0a191c0e889871fb2199c45c923905e2265ca6549878c2a074438c94cb1efe519421796811e950ace30a87050c8e0ea40e8878f0f2e473c45d88b9235a48e417882b31cd63c244348e89006251847c592c11e3213e427a85770886200c45085c105ca1d9c38f87190bb23df47bf89870d062192172cc45092231ca159c79718fa191c38281d1239e22ec8d688b924720bc430a8fd905661ecc4cb83a90e3e17644c782e4932f21a480142e583a2473c45d86150f320cbc3c787950f2e0cf47318ea705ca3abc0218633262a073473c94350966480a4c7c6470e0a473c45c9239117646b4a3092c109da4c4a159c7191e3a21a475592c1029612cc9678efc827b3dac0168f991f2a5a3c32383a903a21e5c38f87191f3a3e843088683027a083c45d88b924720bc478688691d1e51844c782b318f90b96341872510ca06ac0d68999130e265c3da82e4a1af1e543cb83a50bbe1f82801c3bb1e093ff617581fb246d3f6603088cc9ecf00f47ca86150c8e07442ab8563012213847f18667117622e48d692392d960bc477a8ffd1e2921a601e842f24691e7e0239396877700f421790d6811b10bc04643358f2a1e5c19a42e58f3e1e847ec85be805b4ddc21688690c52)) (q (ReplayFast.packedGroup 6 0x1e6c2b38799068615742ab81af0c664c54b1d923f0c1a3bcc31b86571fa61c1c4368fd71eaa185419b833d1ee20bac0fe82c7253a305c79a8e99083a3f1a09ec79b0f2a580202dc02d1f525b647e58f8d2a6a0744537804325163f3c0e582910c663f5402d82af1de613045cf813d10c623542f186990d3632e202dc02d1f525b647e58043039618cc7ea85f114de3f3c7c68615074e54d40e8879500b60fa463d87990f2e11ecb638fd688f73e44392863b117211ec5ed89750d2a1f9a23dc6970d4225fc3f343e99faa3e342ab87950ac63f1c27084b9188e2f7c3508c6287bb1e643cb96c6827b18545cf87ef235a179c97c405b841e3dc2016c02d027a3f2c02d8043042207e474c92a71ea904f6314813d00b600b43cd83410f320cdc2ab8563035e0f747e983e90c1a194c7aa8255047e07dc0fa8e991ee24d0c04893851d9a3f5477984e908fe3a921f4c02d07ba04f402d85570ac60fa47b8938524ae3bcc2748fd50982299a1f4c01d06820cdc10681f51d323d549a18259240d0f7638a879b0c9a1e5c37c42f18f360d0419b87970df21bfc32c8252827b00b47c6405b805a3e3409e862907ba186c02d803501de00b4a9a81d1035e0fa423d84b326324094436885d1ee248e40a58e99007a10cc91a92231e260bc47eb447b8f321e543ac43e981de1e6c3cc85570f2a158c2748fd5188213046268c63130a1a64306867318bd04f61ee805b01de00b4a9a81d10aae1e542b1813d0c6613a47e5863d1faa13046318c470d32480a09ec02d1f9618f41ee805b005a07443cc87950e1a04f21eec05b005a54d40e8879b0f321e547e7862f0d8e1c1438d8fcb0c7a04f690184b309821d647ea408d8f321e54319875880bf14e4637405b80b64c541ee8047005a54d419e805f1f964e147a9927b027a3a6406d96211d99017e02d802d07ba54d4259805f1f9e18f498a8fd50c3a011c0e8870d0cd622ec8d692fd011a3a6202fd3151faa074402f8e992d9e47921eec05b07ba4c540168fd50c3a54d41ec81d1035e29bc7e783e90c52310421b85230f361e64b5c8673132a18321f4c3d907521e547e584390c7a1c3461d897b188630dc335873b0d2a45421eec05b005a54d409ec047011b021c00b930e80bf4c547ea861d0f361e5431786c70e363f2c02f87111fa5017e0e8946526de3d5202dcef3005b016c29184d9011a18f402f805b005a0f640e89685027a19b445c923923d23c341ee93611cca3a3a1eec5230ac6155c27081d1130e30ea09ec08d00be016c739863d03a204f425c8eaf26c248b478f88b9247247a209ec05b0a46158c2ab84e100be3182046c05f00b6148c01683d903a215742ab85631f3202342708fed097230ec21d93610a323c5c2788c5a811b00b47cc805f00b6148c1ec81d10f321e54319931526323bdc3b084bb056230ec09e843a80bf016c016805f07ba3a8c679802d07ba3e6402f805b0a460f6421d81d10aae158c270808d1fd90f7602f83dd04223a3a1eec02d00b6148c02f87990f2a532c1ee8633262a0ac498c876087bb016c29185630aae1384016805f07b210ec0e8808d04223aba0ebc2111d4d023625c8de880bf016c29184d900b6148c01685570ac6138402f808d027b04f49b08f16827b05247bc408d85663bdc9b081431e2d017e02d85230ac6155c270803d03a218f4b42805f1f4602348f492b51e3d02360e8886b235a129477f82b3041e3e0202fc05b0a46158c2ab84e107b215749b7808d022e13c428c805f00b607e40a48f4a811b4dbc9b081f91e09017e3ca8e4d1c6e1d0425c84bd1ae20abc776405b83a204f427c805b00be02347ca8f75041e3dd473786130c7a1e3c6c488bb117246b438092392d9615dc77a8e9f03ae4aac7ac43bb8db61b544c58ff318bd075e030805d03ae192c78a82c309da12da046c08d085e016c02f84f9027a00b40e885d90c261e543cb87db0f161c142468399299618f433588bd107a1e543cb8c6f189a31f463d85730b3e227cb2f827c811b017c02d813d03a21e3c3ca87970bb237b46f98df10c2618f41d485730b3e16fc45088a322aa457c3dd87b7062a0c841c087a90e0e1a0c32488b9118e1bb423d88030e4e28b43f3405f827a00b47f78fdb09f21e6419b8797067a017c2f887830f0a143c78b82e9011a0eec751408d828a3de202fc13d005a3fbc27c8f791fb6016c3cd879900be011c1ee865d2da23af478b808d2d4d0f767bc81d11eba0f749a88ea287bb07ec8cf86551fd620bc76a81451e2e143c070871680bf3de47cc87390f361e641978557067a158c0d782bb09d23bdc0e682970982005401e8c090c1a3a8c32e81fb1eb9016e27c813d005a07443cc83370f2a1e5c19e805f1f323f6c7bc8fed1fde18cc98a8ef70eb200d425983dd1fd2186c812885d2472016c1f48f5d03f6192c75184ed20050fa60a58f6680b7017c01684f91fb63fb43ca86330f3204f47f7875907ba3fa4ad393151f3207442598ef7006a186c8128861107a217491c832f067a176419a878b0e321c141cc8feb00b63b54a5f822304fa08d411f94b91eb90f763cb83dc80bf1e5c02f86150c220fa202fc4f9027a07443c78e63117622e48d687012472399c02f8f811ce23e8c77e85771d5e21a478f88ab1cd515de31e803125fa0514a308f8b247612742d184430aee) (q (ReplayFast.packedGroup 6 0x400431d87250cce203445c8fe111b210543b984ed11c102363cd87970cae1c0c37c82350e0a071c10881d11dca014c0ae405b8002000c0038611011a105402d84150cc6074419b833d1efe084c0e990d128720ba478e8f63182e0b2479141d38cbe196c7b19349200102360008003000e074c31f863b0e1a091c8d6808d1eea3d647f2814521963c52123c66300f2532c0e8932883a7198c03c94cb000e07440e991ad11764aea0e9c79b0f2e023409e8fe0811b3d7c0a88f6b1eea3e0442d93151dd1022e01e86d303a20d042ae83372d0223a40458f511d8e097403282471a1206440628b6c8003000c04680590006023431c80070e0e18440e880011d1e084433588b90e02074c7a6865f00ea071c8ee8f6b082a05447ca41d3847e22720e3c55d0ac6197c99d807507e60b6c8ee91bb082a146a000c003011a18e400387070c221a4c0e881c703a6495c75792e9074e18e40e88b9f1cf21e7c13e84b925621d0c0008eb307c2223c742427d9d3e10549b641d383a20ec431c8707067a158c0d7803104221fd445d91ad2ce23c6425984510086495c06d81d31dbe01bc04a92a127124bfa0e9c1d100623c64228880d173e074c77a85db03af105424941d383a21e541578c1d082a4a8476841c7838e074433194cb0fea22f441e88b9118e22ec8d68003011a18e400387070d0618441a083370aae1e543cb8563077259c490181d71cf21bb498a827d0dd6074c20a84e084fb318c61d8c5f0d42124413e83990fbd071e0e8866329961fd445c88c7117646b4001808d0c72001c383868306820cdc0e381d70dd61bb40e984151d3e216c25c8e79262a3aba0ebc235047e4dec74241c783a21fd445c88c7117646b41d38003011a18e400387070d061844016878f0f2e00c478c845308aa036c0e3899918f21bac37487e705ca08d411f859d0906127c9bd8e691099071e0e88003000e1c1c3fa88bb235a00c478c808d01b61154229845111720e9c31c86830c2200b40eb81c70bbe125a0ebc341066e30e40e9c6d30dce473412a8bf0838f1e5424881d30b52120c0e387f918e2229c2e241d3918e1e3c4c186ed18a21f9c11a823f0b3e171424f937b114639a43f641c78b52120c43e87f922be229c7b485c51879023600386d3005a07447c481c70fea22ec45c91ad03a63a54b3884b3011a12cc0e892571f7a2e7cb668eee811b07447b681451e1e02347de8b9f2da9074e0168f89000e18440e881d32cde3ebc0eb885b262a3bba0ebcf891f7a2e7c9978eee83a7018c033968a812300b47c481d10aae158c0488fbd173e3bbc159935109c1071e01681f904223d4494f8e94800f00b40038a6f1f6d001eb6c800714de3fa20e1c0591d45001e3cd8797000e04f632b96d280b74734b614007835e001c02d963b0c5e473420c81d680b707e41088e8500b31064aed400780b6001c02c81d10fea22ec8d6813d038600c43f98ea6838704f40e880430396071c2f886331fea2e7c9588efb1fbe0abc20a90d11efa3c6c9b6413d83a24f6c09e802b1e49016e0e88341066e06bc7ce8fa10c5e58ec7a68255047e233c5f8805308323a3a003c3b103a21e6c2b383430aba155c0d780072d221fd4317963b247e4624800886d1f223ffa003c00700b329bc7f84007917646b40e886390e16001c61f84150832539c7ef8ea710b620349d040078e1618e445d91ad0c2a0ec40e8879b0ace1e641a1855d0aae1e540d780070cb648fc355863303823fd43f98ea7101a4bf47ef84b3082a3072003c8b90e02001c1d883410aba0cdc2b181af26f6197c99d80752c76070c8e691bb1d5a1054095851a800f1c7c7b087f3047e22747534003805a07443cd83410ace1e641a1855d066e155c3ca8797035e54d47d48f8d07625b647e5805b00063f3c31786c70d5658ec91f86370cae3d5412a8fd71fa607e411f87f517fa2fc445c83e30e022fdc3b781d28007016c1118f8d005a3ea4b6c8fcb0c2a0e9c1d881d10f36159c1a1855d0aae06bc34983e91faa01647b880031fa61a0c38386390c9222ec45c88c30d4a1c8c107898b0fce1c9439e8fd7181e070491f4003805a3ea4b6c8fcb0e1a016c0d787990f3600b47d483b10cae18340e181c12db23f2c02c8f71041e0fa47ea8f8d03a2178445d88b9235a2e7c77980030c7e18ec7aa8fd700ea432c7898145265e3a62001cfd51f1a46b45cf8ef31f9618541d385570f2a158c00383dd1f8e138495884b900060ee46318c090d2a5552003cf711f963f547c68615074e1e547eb872508f64cec7aa81a9119a0b1c3f380070d2a308a23dc337067a0bac176807525b901660168fa92db23f2c1f48fd500b6088c7c686151cda07443c780591eaa4cec03a83f305860b6c7898fd70e4a18ec23d8fd311ca3b343868667117223643b984ed09e6472c7e3841d01b63a6223dc63b0e4a18541d386830e0e19243b888bb11721ed43d988c3235a219446c8cf10d4a06ac00181ad0ee6114c22a87a1109e409202cc02d1f520fa47ea8f8d2a6a11ecb6c8fcb0c2a0744386805925423b3223dc47b2db23f2c31f861503a21e5c7798b9f235a22ec33386490e0a463c7e9447badb23f2c31f81a90c2a0e9c1d881d10f36159c3cc83430aba155c0d7923f0f3e18347eb8ef30cae1c945cf914f1fa50fa60168fa92db23f2c1d88f8d03a2) (ReplayFast.packedGroup 6 0x17741d883af094a0d0c2ef824e894b0ec41d785df19f1127e2ea85cd0ad511561fa85ff0bee19da123c24707620ebc22a447b880e262222ad04108a70fdc8234247880a091a164c2c9173110ae1fa8422884f590c7bb4423803a0054044440d835606b419242e586fe59e2157c2e514fa00540b6802314620abc05843f3818a52321f7c3b1003a00541d78491010e10da1f4c35b07c30a0c1848f1085cb0b941eed45f11450b962c082e485970b2c53b43bd8b0229f4741881511460b9617285c4855f122c15743bb902e221c26243b986ee0e6a157c585055d0d0e2e785d722e90b962ce8a58859750941d89613026225ca164d18d29090ace39c80ef28890ac63cb85b122e90abea05827d8d2651a2123c3b1075e0ffc88b4213891a4d620ffc039271507a607c80f51581074e60480f7156d07462539339275d071e1ab869b0ae61ea20aec15d16a9070e27193bf09c905763328bc680c3081403040df8402441a030c201221d015634295530d8d012e01b9024805b012c0008f49268100062b1855d0f321e6c0e88001075e3cfc31a92a302ba01547e380611ee2037c25982932622070c7e5820f038e197c928865d1f523f4ca218fd70a2e1c2c01641c7838e147c0a88e98838f3d541078fa92d2a4c944678fd70caa3f4a0e1c055000201847b8815d1f8e4a8c0e896d90c9e194c7d48fd725ce3d5206fc05500c23dc40ae8fc700024a8c2ae8337067a158c06f8fcb2db2193c329851705d605240a78f1302a23bcc25b8e9881bf01540308f7102ba3f1c06f9315029e3bca06fc05500c23dc400092a30c6e07447ea80df041e362206fc05503a200049518843052205747e38fd50c26037c7e988bb11a61d1c3928fd70cb619747d494651ea901860ae80551f8e00044218291254618d479f81d10aae158c158879f1faa13947799311097a01847e5861301be439c0e140df8cae196432a8fa92d2a037c7eb41c39c76318438581f91fa619647aa406182ba01547e3800110860ac47ea86350f3e3bcc25e85570ac6139414992a30f2e19343398ee31fa501560e381c300c2015498a815d2d6e5aca0e1c0610002210c02a82b1262a3ba40e181c78002109404741c3829a3a22030c00108da015498a815d0002210c1588f7500c241a20d4cb071bda37cc6f8859f2841018621296b71d3d0156000815d00aa18d43cf85570ac61394236931080ab000402a968305264c44246800680ab057400092a310860a440e884b303521094211840d00c23a247bc8f751f023db4309805501be3e0c32a865d1efe233c7a540d9a3d23c22030c0012546070c32e86550352108c21281d12996018441b8ea280c300040d484250846532c95181c30cba195420686370c6a074403080d911721c040e38f5128763eea0e3c001254618dc0e888b900aa1c040ae9689038e0ef47b141c7a2de4c02030ce951d563a1403088ce838700040d4840d08461094421833d24f605742ae87970ac6145ca658ac918fa31a42d2879518f61604197833d1e22177c45185c518dd06a6165800082bb0004421832f067a02340ae8421241d05760d4815d1f9506a6046800110860cbc19e8427250e5ac20aec1a91faa184c0ae41a9ad6a00020aec663011a3dc400092a30c6e210c31a8f3f03a20cbc3ca8797067a1ce415d8f5709b63ea4149931124860ea474c94cb00aa19b445d88b9247249640ae8fd30cb219547aa8fd91fad057633186d30e16510c63b83bb18f104f61f18516824b0d648bc948481bf1c9496692650e8d024675982c72db902362ee96c4811716f43ed405b8ede31f2028c42b011d00b62778c66800f1e5c3ca87da800701a49994001805a000c000800700a2070c7d940518c525b6474a84312736022c7dd40078002000c003802d03a201447c48fb3074e186c314805b270a21b47778fbd173e2174b4f86370c9a193c3298fbb1f7e3d44341872503521f9a02dc02d066e0cf47b6805b0c9e194c7df8f5105d607ec818405b805a3db431480070f361e643cb81af0c1a0834390898d0e121be47dd40599eda0cdc19e864f0ca63efc7fe8f5080a35b6400080591f32000c1d88341066e06bc021805b011a4dec32f933b00ea58ec12c8ead23760b0c8ee863324c6037c276812b082a3fb40bd8f171fb6014409281e91ebd02367bc8feb06820cdc7ae8255047e39d48fd96ba80b7000c000805b2db201647f58f9903a20d0419b886d038e3fb47ae825500a608fc8b78bf1106a1054b56405badb201e4a6581f7038e3d7202cc05b00050006001802d000201647c48fa100b71c641f740598002000c003805b0e1a00b40e885570ac6023402c8e951f763db49a88faf041e178445d91ad10b63bbc98a8fbd09c212e438c8c5e80b31e6c3cb8058811b1e6c3cb808d00b3016409e8eaa811b001c308802d03a23a5404891ad1176199c31d968d236e3efa02dc0010cc6000c01681d100f2016c7dd808d03a621b40ae8fbd0aae158c7d7843b09c212e438c8de683a700b47dd80790cc607447b6821303a610ec38c8c3e83a73eec0aec71906690236386800680b7000400180070c22074402d886d011a3ffc0ae870521ad057601883a70c221e543cb815d1ec606a431f81ff00a63ee440688bb11723f848d68701082a4c0c78c88e31886311480086950ed9057699d82c305b6)))) (q (q (ReplayFast.packedGroup 6 0x51b412c8989122e16742df88a1235e2634321847f1d763b0c4c3822513152636000879705620ebc7d08f431fd60fe431e822508de262e4dd88ff133926261588341066e09647f88ed908fe090c4e4494d8762262238ec3b1129a3b1c38e89899f6e0ec40008f311d8e0ac47dd8341066e09641128243133925364c2894d066a0ed415883b30aba155c76d8643075e3b0c22889878e0a000475d946d1daa0fe4237494d8762261429187950f2e0fbc53e801d075e25345308a5d135a167c2b985bf1146457c0e38a53091a28a4a3692950bc125364c29511066a0ebc158847f1f420074246894d07f64a54755494d818a064c4a6471d87620ac44c28341066e1e5430285f7075e1b2438e848d04b2108c2f08a29018e270a4c2c5230aae1e543cb83ef14fa0ac41d883b3075e25fc23c86931fa63ea44ac8ecd08fe298452e89ad0b3e15cc1ab898292b3007401189592a21260e47687a892ff005401180b2929700041128114922f297451c86a1135923a61a088e891c7031c062894491a7589c08a45e78af2127407c88f08ba3430c0fb902285630ac453e83ef8bba0fba158c5e70562234c40642b18bce0ac436985d10b3e588c26585c51296282448b88a111c652248d780bb27562832158c5d10bce0ac436987d5101a132c1c1883d032625a24bec07f2009234e15887d50bce099436988d292f74f74b2987bc9297588cb1b894a92775a7415b45d185620ebc2e883b112761c5421c801d255925660c980d0927717441588265146a108c158871510c5245e1bb837d13e1238e3c986d31142228c8aa91af0f7a1edc19083771412284c50684431cfe1202469ca4314462a842b8962291570df426548378c6e50623e1c1cd0465179e15883b3075e179c2e887112bd1179e15887c30e32179a3e1c2b104ca1b4c469859f126215d4317c4cb0b8a185618a893a8ba31c64158446f8c2a00dc102937885630ac441b915908de148c3e188e30ba229f445587e50b1a16442e388a3102a245c4bd89591eee18bc8a5497b921a26c407b914a92b309c44954917922e269c7bb8a0891c71e5c8ba81652a211ed62ce85c08563456415887cb10790ac68ac82b108de1ed42a082b102ca1e5c2c791750b6a14fa3dac84f22b20ac43da4837906e45643cb816511c6163c3e1917491c7456423782b10f2e059429e85b511c522f645e895891c70ed43d5484f8bfe17dc1d8801d002a0ebc4714837926220dc0118015016120de427883692eb16f43f2484fa2b21644427946a9277577c45148e9800208ca471c67925d9231e1fa84230bc35aa4b43446f91c6231c2f0915911d211bc42748e987de0672165c3ef14fa167c2d0859b0595238e1f784970bc123863f985c491a72a9c127893a918f18142ff88c70df1233e2cf85a112e523360008341065e08ca463c5e107de1ed63cb84970f861ed245ec9cb05ca29aa455c7c3115517862ff85f707620ebc2f08679086922ae33587e4911f1a747cf488982964232436d64122ba50c2434c5bd2b15218e1d883af10c64fac1fc886588024102431c3b1075e445c23d9128909b170443b88a6901f14a49f796408edb14a408f95d684cb1f1c132857315350996407884d04ca05942c9876d14b259cc4b4426594862034132474387ea1d0a132c26514b11ba61ca86e884cb203c42681650f2e09943b691750f86167454d89692b82171405d80c91146275c8af93d526c626e2132c84d0b1e167440785c5114622b48af87fd02ca1e5c54d8a6727aa3da44dc89eb0c9627fc8b589d704ca2652430c45f0735216eaee88a2909f059c3b6484dacca203a41ec931106f093c54d40df840a037a41ac6d3090920be3e795cc901f1f3c511480d8ae615c452347f38b3a16844aa47ef818e4eaa3f5d1a528311ed60b2859322e91ece1d783b50b1613a23d0c28105351e7e0c292330f1f030c4e4476d8f2e4b422f3c5910bcd131ea948889098d1d0e2a082468e770c0c1cd4727a32a23dc18e91ee8dd31bcc12c46db8d763f42352c3f50a811a6e1d783b52b3d19961ad86648d2b0d9c15d466d875e0ed43aa858d09d119ae3ca81650b2a45d2333d17702e1199614183090575192e1a6949a8c930a0c184838505d118de8d285c68c5f03dc51d461d86ee3ad2308c117027e064405d80dc8bc748642df43ef8bc20fbc2f145e787660ebc9f245e38bfe178c2fb8678856305942c482b08bc70ebc1d885e10bbe10d22f0c247146117562d785168b9b28cc12789188aef258406189d089f325cc06189de89b30e0c06292a4897b08140f690f6896f16bc28c4455870e4922215c2250375091e2158246877b07d48784247875e0ec41de849f048e1c841d783b1077a115424fd12307fe1024202911a877b091c1de8721096e127a25dc5b50ad512de1d883af097612961fb83fd2089091e12384a4893f0ec41d7960a877b0ebc1d883f50bfe17dc1de960d0cee414a1dec5f70bfe0fd41d883bd07ee100c33b904a877b0fd41d79043048e12641d783b12d420ef412384b707ee0ffc746849e897740fc201904a896f0ef412383af07625a8425b8e93093d12de1de8247075e0ec4b50946f093d0ef61d783b12d420ef4252849f87660ed424f44a5a09a0ec41d7911d07f6449a1dec3b1075e51bc74e43438b420decaec42af8d0646a2127c2af077a) (ReplayFast.packedGroup 6 0x435a16ec2dd0ce219b234dc69b0d9234b436a8d328d931b9c36c8e4a8d37389468d86d71c3d19c62b1855d0a2e00041a0832f066e19fc38a871b0e4209541198f550ce21a6c364823f17e22fd41ed8bf68d9300047a182251fe11a6e00081ed022919c6000867103da3ce47a18f4709de08fc642467197ba2f641ed8be08cdb00041a0832f066e3cc47a8867f0e2a1c6c12a8fbb04663edc11f822503da2f4216ec55d0ac652dc33682dd011a1462336c7990f2e193c3c1466b84aa2572304c037235a20b402587410379181603492948bff00043cc832f0f2a0cf4312893b2a4117de19b833d0eca0bac91b45cd860621b223ac4a70a6613820b7c0f702dd0fbe00a838d042e0a0c8b5944902d61d140148c6d2a790ee61c594ec86570ce419582b683d330441818c3083a707a40e943b1802a11d2165c01125210ac69be915721b90abe2de87de842716f43f14015802a288c13a8994804f15d4769845f0039008e1a3873a803b0d2c1dc401587de29f400a801d0f962a6c2b982ae803b005401382b1003a008c165801504260ec21dac3831d8214a49fa43b1951a25a455092f713ad005600a87cb032620f200acaa1002a0ec41f782130fb6009c0c983ef14fa167c0b382b10f2a164449891750aea063c2e292751142550c4eb43b184262a3200ac0150046064c05842af8426009c1f78a7d0562007401180d10fe6171493a88a122b6455415785cd07622584135894487631714450915b07620ed43cf95e706fe0dec08b89c11f0e27342da8f068b9b238c3c78954875f0e141d745bb861247da2bbc59f1f2d13e61c0967a89730e1c34042cb81a249d2132c11d0685084e3ea883d0faa084c1f78a7d04ca064c46785c51142456c8aa82af804e0ac400e802301a249d41578a6113be43744b942af855e25549a789c8855f0fcc9be89448427009c1f78a7d101a02b449a40318b3e1712013c4f90faa009c018890d04e624aa018c3ef14fa009c2ba82cb11462054450915509f20abc9f68031042616e40ce4213937650644cf8575097226b44d893b70cda0c54077817080630fbc53e857504260b2c451881527da22848ad84f900621f2c4dd8497135a16441f9917502ce2502165c3ef14fa13e42e285c70b32148c3e582ca89f3009c41e44b99ba60c541aa89b5135a4edc4dd43af86124e32013c4f907de1f5425c835f09f216542bb87af075e56b401383090506544a013c4f90f9619ac1f78193004d15de2388212804f29f401385230b8e22848ad8a5915420fcc4b444f987de13e41d782130e8628c42468a591372290c4288a9a89f3064c4dc83ef14fa0ebcb0188e11146457c27c8273152513e60e38a8c8973125c10943af875e25fa1d9c3831d81009e2ff86090f0a009a1d7c21307de0ecc24c819302ca00c42c7917507de0ebc25c85bb02ea503a25cc7cb0766064c2c783ef14fa0ebc0ba87b30d361ce429184f9281e171c45088a322b6457c2bb857309721e9c4a089ad062a3ec22bbc96f14ba553c53a44f984260fbc24c43b38326084c1f78a7d04ca1f5424685770a4613e41d945778faa163c2fb8609075e0ed427084e302121d6a27cc5c71146457c25c8aa712de108c52e44b98b1e0ebc1da85732c9a1ce40ba84e8876726ec4a089a9135a0e0c2988fb0804f0ec4013801d026a14742dd42af936a4fb4495424f8ce2080410281ed21dd084e4dc824f055e2a34109852312fe1f541d983af002a008c05795e90d260fbc53e8a9b0ae60d5c77385c688470e0c7d843f98ae64fc2157c705109e093e5188423049e17fc2fb867710c5093ea88897f07660ebcaf4824f08461c6c431424f87de29f4132897f0faa0ecc1d789a9146a28cc2cf857306ae093c48c95e90d263c02123c201022900d62cf93fe806325fc15883ef14fa00d40188247066e155c1d783b308f2084c3cb8a350f2a28a451985730d2626a41ab87a911d645549be89c30682256412c4213876200741d792ad086d00d601882470f2a1e5c1f78a7d042600d424b83af0f2a18142fb82130d92155c228879707de0abc0188a7d076a5164a8880790972064c0ba87f309c622f42b785c51142229c8aa880701ba15dc27c83f90e1225ea25cc95906820cdc1588015254e097201ac9a9146600d451a4213897200c412383ef14fa007401182131352034451493fd03262462109c2af0062084c4bf44b986820cdc1588259055e00c412387950f2e1c7c4a689890972084c48b88c70b9a09844ed48c7937626ac4ce871d88861c1e1c086e7018e4a922e6c6a104c2271a25cc9a904c2270a157c721055d11fe000847e855f1e54157447f9e723cb425c8f44855f1e5c1f787da806b167cb3b8a2a80632614a36897f08fe26143ca86050bee0ec400e83af004600c4364848d01a2108c0c985e10b9900c64bf8451130a0ec41d783f9118e114400082b1075e00c47d08f2d1f321c1c11289b5091a26a2018c00105620ec401a80311f763cc4383863908dd00d630d80011fd63cf43848f73044a0aba018c01d0c7a186c000870d08de00c49bc82112cde3a02018c001006200d474095811dc10fe600082b107620ebc7db8ff11e823e747f4870b040a190c01b862107f24de223fc98507de1c7424b83ef14fa1e5438e880d0c0a17dc36782b1130a148c0008341066e1e5c1d78705129a)) (q (ReplayFast.packedGroup 6 0x1666098c1516860fe46064033807e0f42017c03300aa00043cc832f0f2a0cf436680590f2e37cc02e802f00a601540008799065e157419b833d0ac60ae46ac8297239a237c28b8deb03760bb406c41bb8cc64904a6540d99b161dbc17c8f8281134c8417681e280bb0164620404b81c246aa019c059005e014c02a80331f2a47340008f391eea082430b87990f2a3ebc7cd928905220b1c45d91ad105a012c0dd84b30ec218ac1128fde80670164017805300aa017414a861701b23dac7c482090c7a4a2445d88b9105a48e401991e902a23bb47868e8f007601c404440d9837a3db4102863d0c2e39cc9448f351d1222ec45c8ee9053248e406c41bd8c2e1e642ae87970ac6082484f950b05e239cc7de82c5006e185c3cc8795235a20b402581bb037a12cc14887610c5608947db42f18c2e1e5474a8eaf1f364a2414888bb235a183c02542c59176515446f8fbe8533038401d86ca852b00042b3855d0aae158c796920b0c7a0004794820f1ce63cd474093751dc101768e6802e80b3014c0178059239a3ebc331950b2d49016620483fd239a542c74a402f80a6015404782f10c12016402e802f05323a7c7578403052a3a3a14cc409080e3f8c7ca82958c620f5202ecf7508123a2202cce8508123d62017c001067a0cbc39c82b903fa0cdc0178e811d3e0a541fe82991d2a43141748e7d058a2ffa017c001067a0cbc39c82b903fa10242008f391f5e00bc163861f00b220ac862870100ba3c52178c05500a631040fec00103fa0bc479441fd800208240fe8f2685e308240f98f4a858f3dd414a8fe280b30cf419b82eb1eea3d6402c8fe485333acc0008e811d120cdc19e8e8505d601660f7944e80a7014c02a80010f321e5404782992a420164a3696a30e360b1c17881151ee20a547ea42f180020d04197823305e22f4a163c001058e3a241008e80858f0004101820d1e51016602a87950f320a64a9080590c4e188c33f87150e420b1c8e6847e858f00041a0832f04661e642ae87970ac65a8423f88df058e3db47d78f311f1243e47de42c780024e0c2158f291d02054479c4059802a1e6c3cc805885330054000879b0f320cbc19e82b92bf217fc02cc2992a92183433f86530c9e1c849d1867100b23a5214cc6010cf90a5e00082991e523d1414b8ee08533491c14a82991dd1069e32994ac80a7015404780011e7a3de4100832f067a3a8c01782c705723fb414a861f180620ac3808053034e47342f041a780023cf40468bd3044a1b22029cea300023cf47bc82010f361e5c7ae805324be45bc7f78feb0e7619547d981a71ede1c6411a86fa858f0cd41638fca866b000479e8ea31ef208047d98743066a1b3c7cc862102963bdc2fb8fef1ff6265a2fbd0cb2d5d0cd60008f3d1ef208041a083371eba17dc7f7919f0caa19ac7f542c79d460cdc19e82c7239a1cec17542c79d463de499d873b1eba3fbc16383348e873a8c7d985e107fe18e47ed433580023a8c79e8f7904020d0419b81cf066a1c647f5825517d90cd67bc83352d751cee7bc90c52d5d1b3e0008799065e1e5419e86cd90b218c415b875a8d9347fc7f4405580aa0e942ef878a8c731e643ca86312d55182674c84091f8d1816034929a892b570c42a41a7a6b63f2a02ac05523fe069a237c5812c91069e02a81a7011a0d042ae833708de019c03280631eaa06441298ecd047a0bc464180c516b511be02a92db034d0b762b3855d0aae158c11e9436834f015404681a700020b7423781151f964d6c1028bd888df47fc17842dd834e01548ff82dd05e3252c7e742dda3fe0f640008fcb022a3f3c74c82050c2e00bc38688a9105620b438088bb05ba1cec31d866885bb014c7a7408d865e47fc4744055834e3f2c04680010f361e5408a8f8d0c42081402a8fd30c721c2c17884950fea11bc45d84510d9e18ac16e8fd4892b18147c642f1800204541028f8d006e088c454882d117618143fa40559f1a000408a879b0f2a1e5c38882f11d32101c02a82230d9a465ca7c8451046a3f547b9885d235a1c0445d889d0c11015620387110002045401b879b0f2a1e5c24a88a908a220ac41680550d8e1c0445d82350c5622747ea86099f221cea178d29500c60bc2046c1a700020d0419782330c123cb47ce822519663e64046969a8c133f3c36486090c7618fc39dcfd7131e3d52364c1a71f9518263048605ad32101c3028e988c13000430481148c1f12cc36846098e1a186c01b822528550b763048df0834f0054000879b06821e6419782dd0362194c306867f25ea4a5c31387150e4208cc0d386c88857089465941a79f1a00542ab856708f21e643cd81b10c1a183c4c78fcf1faa3f5c3928fd3000204540d383a70d0619043f3882b0856080c94c8e988d93005416e86530cfe0d0438a833704b20794161920700ce1c848e690a50aba06443cc879b036218343139297131e02341a0833704b21e5c67c8fd3190219b436482031d2a3abc759864309de3a3c01b88948d93000408a466d969231145f882b118710b7616e88fb0cda194404692f5252e4c249a5847f86820cdc12a8001065e08cc7c68fd308fe3f1c2028e9888ff1cec23f82250d9225747b0447f8ac6155c27080011e4e11fc11f8d0a8e77158c2ab84e117b232c4364847e85bb023416e46c983da080c742466d8e42) (q (ReplayFast.packedGroup 6 0x460ca2486850e2219ec363842b05bb02b40ce429384b20b7412940838546020c149823128f90a4e1c3835b01060b1c8b59169042e454c4bc87af008613442ca8090810718c410b840122a6070424f840101061fec10b915300860e1c163916b06b606642ee85df012202942ec901f0aae10f2048d26b0f1e535a041c2170802454c0e082c7070e512402182f1080e1b4c8b4835b12f218c48b582a301220f548348293015a02942ec901f0ff6065c8b0808308e22f2c9ee915707e638c2238cbcf0c7a36ca041c2c722d60e1c10b835b26be51248a9804305e249c40cb916912f20a8c8b081390bba070420386d308e231f40418df288e3065c2388ab127ba240c41383f3163111c609c953128be23f415a8b93177a28645a942b589be4d4c5ca4091870e0d6c10b935f058e45ac20091530382512402182f1080e1fec10b83870332065c2eb85df056a094ca6b80910b921e3a15ac08f04a20ad2200c387042e0d6c9af82c723060a8ca248231057a18ac3a480ad014a02ac23b84710d6217641788401203e155c16e84070c9a10e422a824f08561fec25285dd08a51d261518231057a18ac3188387058e45a436385fb0d0a587a31ece61294e3932318c7d90ff5156636287da89bf09e45a64083abf6020c81a820f0292407224fd471247a12e215aca1509bd0a8e16383872892085c02082f1093e454c0e09211070e085c24f915306b60b1c15183450762155c0b3817528b60ad22abc06f00ea094a15ac217093e454c1ad8387058e0a8c1a283b10ab2155c2b484792592407c15a93d12c1e0fbc0e0804102ea10f499a94750fa218c4a208e968c630e1c10b901f0abe059c2528a151df201c473d93af1715155e1c38217093e454c1ad82c705460d140b58175266d12963188b48893f0b1c349804f22d60e1c0ba82170aae17c436192a10c7a094a229c49f2566114c252903e8c7b1e3c97042118c7a0844107820d2051084631e90cf0422408a31ec2010e9118c66228c432a622af22abc387058e1a4c027821706b64d7c8c1804128920bc411886850802101c048864d08aa093c21584df870e2d546d38c7c858f0d6c19e87950f32000415c82c711d218ac3ac835b067a000415b838706820b1c0ba8745057223a431580ef0e7200bc3cd87990f2a1e5c26e84df02060bc43d980910fb6065c2ef85570c6251144b58da7154518c64848da7126d155e02c863d0c9a10d2163c35b067a000415b82b90f360d043cc8795070e0b1c3ac810b02061f9a163c33d06b6000415c82c70fb2066415b86312bf21d5c3cf42c786b60cf400082b705721e6c1a085670f32155c3ca8797070e05d404480b504b2094c04882c70c6211e438c87da8fe70964a78842a8fcf0224178809104a51ece1a088e90e220bc23cfc02f0f2a1e5cb5187db0bbe3a8421f478f802e00340584777a906060a3b0c57f2c911d0e3c885790fd91cee2d183db090d1ab610f86ac8e030fcc8e2914c8df702040ad46cf8a52170a366c59b0c711b2e00f80190c111b263bd877500b11aae2948ec48d0f1684a2646718ade23b47b4466d86ee008a333c34b0cce0072335c0ef2cd919a61bb83470b02555a331c81522be2e648b887a6898f4e7486e422f9fce374a07dc57b01f6131a114c229045e0d1231fc06f07d918f6342865700b118eeb3a83152cb518e62b785c28c3f031422188be8c2f16bc7994613808a18b41eb86310f5d183e3438099089d005600a95d48c1b0054b2c4609802a57b22ffc01525f517de00a95f08bc30054a3945d9802a4f6226dc0152b91041600a810488ff0054a6f446b802a4812215c01527ed101e00a9486880300549e443f9802a4c1219ac01523e90be600a877685e3005475642dd802a5172163c0151ced0b1600a86aa853300547e64297802a505a14ac0152829089600a942683fb0054a0341bd802a470a06cc01524c1024600a9250811b00549124059802a1832014c015005101568ee85fb089d014e31d86130cd100be19e8797066e01540178059012206f406c805303fa023c9ad808d2d5106f686282e908d502460de80d900aa014c02c82251eaa023c31f81fd00024d6c86d80911ee204547e98fd70c2e1c2c94e4091867a0cdc17580911d11089602a805900a603640fe8225011e3a14203808d1e99089602a805900a6036419e833705d607f414b8295011a089214bc05500b2014c04780d903fa3acc203808d1f490a560fe9030837b01640178341066e094cb518295037a3afc1218f630e323d5214ac05500a601640fe8bfa844b3dac203808f1d1106f611e82dd0e323b320ddc5730b3e260a044c041273d01660de80530cc601540478059011206ec3cb94cb030e19b20dec0530cc601540478059011250bc32c81bb0f2e532c6228bf10ace15742ab856318721b9c75580db1db50226029866300aa023ca6581bb00b2157419b8797067a022403681910cd906eea85805500a6473433194cb26b61784046c08d005e1764291805500020cbc3ca8797067a18e415c81bb052e304c60a8bd3181a167c236889f1809016602a8053005e4734291866300020d041978337067a5a8c04794cb01b24d6c2f085d90e3218e4046878b04b20ae405d8059052e06ee26d854080b31e543cb8059032611b405a40d980aa014c331808f2996310202ec57911e1) (ReplayFast.packedGroup 6 0x6964ec89c5137e0ab44e789430afa0d0a010c203015a008498783a5034908be0d981b50f2e0e2c1a2420384062764252826b1521080e1ae960f0d2651a448784a504d6249a05bc013143e09a44e940b18f2a55e200ec4cb047e090c38f906a8027004c1a5801d02da287c0d884b9057612943cb9564803b0aac1a586070c0206c400d801d09720aec22a87970df2498c0c984a4803b004c1a586070bf206c40d9801b0042244c1b4960f015a1b1c388825704aa0e4c06840138696007400982ab125a0da417a8303036a06bc4f394c902120ada009c01d05ea0e6400981b3035e00840b680b10406454c3cf80b708e1080e18189e6816306bc058401d873206bc101816d003a02c61b586db01610076101816d073200740d142038c0e17e40d881b3055624b41b4960f015a1b1c101871104a9080e30385f9055624b41b4960f015a1b1c1178693071a0e4c24f8203069a2a5a24fc96b129e251c325857d2896215223bc395068911c613d8a90840706c4a18820310aa2924551915f0afa561a101c759286107b62e881ed040640aa200c59f27f108be0d881b3045d0dc61b586da85770e1c26f42ab85561e541a5836b0576460c26f819e85770e7c1b882bb05561f8a1b8c34b06d61aecb0742bb86960dac24f82ab06e20e2c15d437186960dac24f837085770aec0ce4371855606821a5c52512ee09d413689a285571f4c2ab82aa855b250c08e89be85571f5c50f40b180260084058859884e30e3417940b1899a02c2117c3950c6106960da81af06c60ada092c81511461aaa00ec125125a007454b822f055606c40da81af055a06943c68271064e0bac3bf87e684e306bc0d2834b1342280c13887cd13f10d2e1a583712a4e19ac33d42ad860e2642155ca97024a24b42fc8013004a182c3e2422f952e049449685f90026009430587c5152e00743cf892c803b0bd4092892d0bf2004c012860b003a1d6c0869161080208ba00ec01d268908be31e822f14d100764968125003a2a7424f87cd08e1007617a8377003a08bc42a8815152e0bd423b914706c60aac1569161135d1f9e1378ce48c7b0dd41bb837112d62a8c31e8a008c571ce431547c58eb604348b0840088e30d8c238479f86c61e32092c1250f9a155e13d8a888803155c200944481f7127407d466b8e72215433582bc8f1b06d40d782b905660ada0d2c377069616040d2447786ee0d2c0da81af0b0219ec9e18666834b19ec9d48666824b24b41a58601034a182c3c1878d153a0ddc4838a9714e2169423b822f0cd20074092867b10a618648aa87bd27961a0c3b58767241911de0d882f508ee0bba3c6c92d153a1e7c00e885322aa1e323cfc2fd13f51e365388ef113f51d66429915b22aa19ba17bc2f7069a47c43d347498b4248a2342c573292519ee8b1839a893f059c24f422f869608ba337d48d2a024f7231ec38f036206d409888ca8c631bcc12a462f8ae6170a315c0ef22c118262968638893f1e5c1cb91828803100424f89e28baf143c29f459988e2287413989a28a4b0e7c2924565891a493a292c013004202bc292879703262a744b2941b14aa0ac44e94525874606cc0da85250689155e2ab89e68abf431c0fc90e48aaf1d045314525802600840b280ae89bf06cc0da835d2c1e57fc1a244cd8d8a0dacb0744a586ba004c01080b72c1d127e07a891e88ef06c400d8025036a04dca59813a88e309bc13d89b288a705ec0cd41a9824206a2163c377058e3da2200c0f701f224421f7d0a90cde4352168c3512aad0b1e47b87fd00450aee0b2879506da460a151c165070a0d7c8c141a985020b420b9c38d042e05941b4834505120284053802881231bcc3e2408381060b1c1c39449042e0d6c19d874505e20a8c15d82b721d20ec480f8557035e0fbc93e8af32976059c0b980910fa211ac3fd874f18d230845aa8c5518c20dec2928fb08123024463e41738abe159428b85dd28e9024693e816716aa1b4c2af8565164e4f7408b89030a42209c0488f2107e63062048c3f3189d020e16383872892085c1ad918326be45a48b5827f010606a48a989790382010c17886d3080e0a6404880ad014a13442ec817308a6100423b8b368803114c2cf840108e215cc58d80d7156511c64558eb71555114e2ba84530b3e18ba229c57508e2228c229945f1b6511c62e285a1229a2eda229c8a11146456ca2f8bcf29b638d20b9c387042e407c369842b04a6073c32c8071032216642db878d0802114c2ba85c51142228c422881528be05cc18a84cb18fe39446d982ff02420b32229c45308e222ac23bc279159911c613c8ab888a715ccaf28b2d167a286457c4401880215d42b98b348803171445188150802397ca2f8b368803132c18a837d02e62bd2048c217058e45ac1c391690352454c021835b230607049af944905e20a644bc80830b7a0a8c04884970142182480f83d500e220c422a43d587aa4064856814b21150f561ea900b028a424a1eac141027e40d20d4c0830b7a0e1c163821706b64d7c8c182a3289208c415e87390f5a18ac14983d509720bc405380ab007201143ac84010f9e1c7c38d82c51d96183c108865f031e10e426695d308a606a2200c38706b60a8c11882bd0f5a085c9af862b058e45a404185bd05260f54a2482f101561b1c2fd961e87ab08c415e862b0f5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x51e42bf91448f4b16b452f877786ea1d0e2d583a9075603148eb92328c17172402c45ad800a1f4c2b6c3830756295c0628a8b0daa4a9207ec5ad07063b0429380fc89cf169c0b083ad0756149c3a1888c88a71e441d683ab1006204c781892e81fb208c3fb8862800b2a6443e88a910fa00140cc88bf125d0016002817508a5001643e88bf0f2205841d683ab000a289c1c180fd0fda20841f98a0a81fb24542c485dd0afa15e45038a0f09ce50fc475958f1421001643e80050bba05ec2b680fd033515b61ba879102c20eb41d588030fda214c41088cb0ada060a07ec57914ca15f42c4837510fa00142ee80fd104e060c76081170ada232c42991550c1650fc9198a508adb0e9c1d48149028a426c84c8413201903f642b88cb00130c1c4c94005917e1e442ee81610bda002400283ad0bd20eac077856d113a231c410882322b6209c8af87430f8a1fdc42989030afa139c1a683750c961ddc011814f01fa218c40588d90ee64f2c54f44e7922a283c503848b078253ec05684e70ac2269439c942906ae1e9244ec56d117e0e643ec8199113a24a459386d5123915b645f85dd028604fc0a088bd074a050c09f8141023e045c0778a210f2217740b083ad07560d34a18885310aa455440187430ada15f4467860b074e0ea4a1f83c129f6248c88c90430956028c05480690051233e8ad8a6d07e6293a305ca4b147a182c9e548cb869a50c245fc7910bba05841d683ab0b020d6440187ed1026214c47588211732374c7bd87a7245203bc39c88bf118e047c0a09431141e458450848c7aa1e060c1ba8a26917f03bc45f950f13da199450248bf828604fc0a083a5117b0e9c1d4910121fa104c81b488d911a218a43ec87d0b56295a43ec7d10b6217740b083ad07520eac46388cb1416120c45f887d022e047408f874313de284445e8a0e9197031450548c78f9a22e245ec77f255122e613d8a8a915316ac2d68a5e913b24543e88938912b1ce4a70486d8f921f5c5134863875a0ea408f84fe90bb16dc9d7485980fe0c140ad477d86b649522afc55f018e030c5d8455f9a3e03145bb44bd897a157a0f0c227016d025e1c7828306ca05942c78109032a064c42e88592b6649bca2980a7014200a43be806d03c206442ae80968efb0e3c14195b328a60bcc3be878b012f477c04b87570e9e01623bec283109e1df242ec19503260d941418109109e163c1c7816525e61e2c8ef916b012e1d5c3a780590efa21743ef477d8efa1f7a430c65300b1156e2158190844304241b294eb044e0ada04bc097071e0a0c15f8043044e3cfc23f883d09d249bc2f9855b00520884066819090bb487423590a290b3216423f80a7032656ca42cc365050604244278193032a059404b92d30fbd213ea868755278920f61419399057d20b6056844e9057085c19482890466010c014480d8b1e06f42744301860207a234ac2830d291c1e39885470e0d1fd636d91a52b5500c62be80308f8b0eac1d687ec8f57519c457479f8a5a3da402e88f50a9221e4304478d85f60bf46a944bf9ae638e43a08e54806f00dc25f475b8b8a1d662cf85a117991cc61c086e709951b6e2b880308d970a2417846c989e613bc85541fb83f640dc0f890cc83f707bc0fd90268d8f431c10390ec8cd742ac85884ef215d004e00986c882e7004c0b9401580260052306c0130c1917de00985f68c43004c39841058026041223fc01308fd08ee009823a88d7004c235442b802610aa19ac01306690a8600982a0858b004c162429980260a6214bc013052d0a560098294844b004c11241fd802607f20dec01303790236009808c80b3004c02c4029802600a225fc4bf0c424d92100c1f50402408232ec5af237512c6258822e8c7b1684b3b46318ae6453230bc36325a5183e25385330a35182e2d795248c0f0e4c0584601a67658ca0f3c5910f5d06be0df85e081b306bc014821d01b24dac0f345f985124f7a2e8c36d2c4908b6116822705c11736008800d027516ee0c7819c85a70b6416980ec824b0494a0c40df81be04522ccc2b117e5159684a813f206d155e1c6833905160a4a292c17b10d1137e1c894e4899b162c2b24229800208a2252c3470b9905be2bd816e893f0cc4a9d447585f65542238c00126ad11a6299861681230e5404843f980221b2a1a5c3850b750cee2c184748097010402542bb8b22598a156c625250500961998024855711a430741b1836258ea151c6b123e50a860b393bc84830e34ad4423b8cba4e4a117c1650f55080e1b29512836b0cecaf741b38662587a0d2c5a328a1033e3118ea8816f0004150402586820fe2010c17b0b7a068400e87d518aa1f2c63a80d718f900762b98c7a803721842e14013869606cc0da8013016e0d74b078693009e006c1cf80b080370d74b078693009e08bc10180ad0042006c4ec89bd13ba27141a9857d0f5223d443c81990062273a00dc01b05461a4c027822f036206640c980cf004a007453c40258476090475f401d8bf2181c3638267130206c4133801d1335006e30385f90d8e1a4c027822f0362006c0128199032604d406781a50556280c4fa89f707020072155c6070bf21b1c0d88379055a0aac4a78971003a256a156c6070bf21b1c0d88aa3148a29fc00ec57100390aae08e82ab0ae60d0a155c1b11506030c593823f20c5) (ReplayFast.packedGroup 6 0x48542f2c06f08e515e625687368a77487425385b908e614ec28d40098efe0242002c005001229ea262c5b7052e0642004c009125d115e32780fd874e19e2004c00901fa17921d4c0a3015200a21d3c6250c46174207ec4c51532002426283a70af214c451783a9148215c42d2859f0f2617141d683ab114222b440187fd0642058407e43a9852a295c54586d508ae0ea45108881032620a41f989668bd7163c0978297037a21fa2f4c47310ba01bc04e842b01a517962968a64898b13144b38193144209d44c944e7869a15cc393868488bf453422f864a898b16843c8857302c20eac1d68803114218c452b43a78a5229ca191c3e510b903f64b389e90326008c510400981fa24bc1918183001215cc3c984c509ce0e9a209c58f094e104a1d3ca210ae60eb42cf85c3115a1ff41d58793264e0c640dd83211d6a4eec2f685e90c961dcc46d88dd1186172c38485730b86228c43a83a70bd217942f5826904de1bb405c86a68adb1f540d040098646060c49780090c2615b42e388a1235e064c3ea895f1016254a2b6c7d50ad9184e49780090646064c4b683830e85002649781831442184c00485711481002619181830b3e0022309c0ad144209bc4db45a5894e163c27287552a1a04248ff84e8864703f449783230af32a6454f87cb14421f1c45c454f8b6a129c1cb8297243a0644ac8853b8a4214d486d44e58b2a129c3aa8109082714d4272432394e62a7c0c1841306462884273c19312cd0c8e0c1857312ce0c8c4f4853b09cd0c8e19182f505fa27f41cb877f29390c8e191853b8b3a295a28fc0910fc90ea61d483ab0b3a1202262c3ad075605842d09326898712bc09480ff243d104e2d08412891300140d144538b3a120a209c16107560eb43c885730fda228c31740fd81fa24ba191c573069a130a07ec0fd0306104c22984c514420c8c2b98a65022e166c00283a90756147c3ef84730176122452d451f8242147c13d8a9f0f8e2a2a28fc37713fa025c4f4966700450c8e2cd80098b8622b43fe83ad07560c8c993832106320022191c32306360026004839a89cf0d1c18184c2898b060c2098453000a0682261c3ad0756006c1908323264d114e08f81930b36114c4a880ad127e09b449e4453874e0eac2b88452891315e42e344138306166c1d483ad09fe1fdc45285c681fb03f40c143f186da165430940fd81fa169425984ed000a0e9c1d4856f09120fc47c78f850a7610742618e8a87e303f4244856f0b4a12cc27680050752104c29d8fab07e2130c74d441381fa12242b785a50752104c261c5c3074e0eb41d488a11146222c44284ff027e1312209c4131f5610a47484413881e104c74d43f180d20fc428f44898ade16943c983ad07564c9a229c84d08b103f607e8005075a0ea41d58453124a24e4485859b0a9e1b343b288a1243a46bc44586d309fe045c23980bb09122472229c4530986139c4b3457990f6120a2a7c3ad075256c48d386cc89cf064c2bc87a5074e0eb427384c5110a228c366800513ca00143fd44e78306166c31c85790f220eb41d483ab114222b444588030ffa13fc190831902820e6c51044c3800a0eb41d483ab15022a944b6859b0c7222848d7888b09fe13f408b876508e6487405d86d30912296a229c1830b3613b42b784b3000a0e9c1d683ab0c7214f445088a3110a130c39c85d10c5a3e4c7c788028307001453d40fd800a0eb41d5816108a6169c08f886309ce224c3fb882901fa060c191854f0ade2a1450b87cb150100160028a210c561f64545462b8fa22a7c0cb896701ae295a307c13305dd14be2d7860e87771d542684005917200143bb817b145e1f340ca867b153e1f4c54c886d0b0229cc31583bb0a5e29923bbc9670eee295a1f6c3eb07da17c400683d28f5723443a3474392da1d0c52d47a5874e0eb47b48741248916b63b284fc8aff17cc22743bb877624ba229c5a710c64884b2040058f4a001424884530b5a122c51f857f032a24a2229c7a5000a122c2d68453146e15fc0ca891c88a71e942d6845708a61eac3e4819512711eae2d680050922122c43e44538b5a00142458453110e1eac48d4887832a1e92229c5ad0f4a15fc443834d0afa114a22bc37708ad221e0ca893290ff0f24a07487d8afe09ec51f44c982621dfcac84005800a2a642d687d311710eee53283a7075a15ec07b83bb2499001600288bd0a72148c43e8a6488af4edc43f880a88a70e9c1d5869908ae4602002c0050cf616b444e85ad0b0222a42d78453000a0e9c1d68967153e299407b924d102e2054443885509921d044f4839704d2192c4ea89fd0efe523c14194890262094417948a9800a19ec53988a914ca149c43e48a98b5a227613e87ab8afe290213ec7ab0e7209f49e3445388a6001433d886d8b4a21b2229ca73113a22a445e815f02da299422985a914ad22f6002867a915300142c08579124206544ab489d800a22742c0867a913b16b4002862b0cf7259c0ca892e8c5700241bb834d0cce18ac33d45ad8b5a1f44510488d8e721ea434993c690fb16041d383ad01ee0eec78145ad8b5a065c3d2c00512cd16b63d28005144a289c4a48a0b0b5a16a4436c581075a0eac3c8815f1006204c741480b8b520ea41d586d509011e963eb8a208b5b065448a4005800a16b443680050f921e922bfc3a70756)) (q (ReplayFast.packedGroup 6 0xa3c037806310ba148429a84dd05aa22e624983d483af129c2db80cd08560dc4144825508e25534391959103ae1482146c5bd034222e42b785711c0637dc2de8707051a34422bfcc13060e15fa470c0a1052d23668e690db0d011876290861d0a31233e2db80cb11d210aa462c0a1005122e62de87df118a56f42de81a1051a233c4528811114246bc46888b9117e216407c88e0918b16f40d088e3060223641bb827507360d1c462461d8a461d9430e48ed803e23a6257913c91c716f414687de91b3215c43c8633a29a23622bfc37704ea0e6c1a3834d18250a3610b83930b6e05943ca859511aa18cc0589355051a007c257875f0afe15aa470cdbf0e0e33fa44ec0a1113918ce1b48165042e0e3425a87e30d760dc42e886330ebd237e2968e4291bb14b470c48db851202c246cc6db1bf923562e886bb0fc523466db873119f5233e2cf86db0b8614b46dc48cb9a7a1c1c71848c98e0e35a2462cc1517d61c1c60346718b3a19c245fcc2911fe2fba45ccd4919d21c746a547a58b7a08ac0ce47178d460a143eb8e4704561a8c14287cb0e2e2cac66a93fb0b3e393a38bc6a3074a1c5c04182850f961f5c1158e47165615d43d288a3102a3dec6b84717850a1c5c351487b86564ec415e47178faa21ea115c28504561f5435142f180320034089422b8d46066472386a3074a0a141b0822b0ba221f443d8083115108ae35183a5073e0a143e588c502ca0d843ca887d10f6028436080a7045622e41a282890aae0bc4014871700da518c17748b9815a08acb2388bf1142456c5df91d91171231e90b8858917f22fc2e285711c1123160c986a28f6f56d472346a3850a1a8c3e987b684e3077413848c3891622f61e08539086d1d1e0ed918481cf039c12946a39c8e1d1c3518dcc8e8f068c0d088bd0f6e0a1435d85d10e8e0dc407f951a8e8f1d1c69748bf8db6381245ec7b7050a1f1c72748b9a4523692454c2172a3922760538028912711cc051847e8f6f1edc6e6488d80fe0c140ac48838d821abc02c48818b3a031c36c93aa90fb21f45f0827318cd21f613c826d19a521ee43d8bf704f234b243dc26b04ce319a414c875283d1ffe170873329e91eae30c87aa8fef468c8a64031983e469401843ad983e20541d647ab90f64c7a0e6c2170e321c7c9d682330be207323b9c5730b8a468c9ea47478e0e3882394c5a10ffe1a1a142c2851c991bb62458539278d0a16142869b0d4709bc13a8be085a31bb42e58872850b191c34d86a3050a0b440568399033602b439487b70fe609d4605866918d51ca613a8ac28c5b1d1c46a8862896b1e648fc42858d360a1432386a307321edc0cd82d1096a085c0b28369177e1ca442988cb004620a4727862d1ae11ca68ad9233110238941c691d8896b0ddc1ba8bc285a31f343db42858d36191c3fb87cd032a09d4595887d189e393c70285a90b020b440af879128f21d84221881310322074a3482fd22aa46bc401887711ee1a7c14293cb0e5211644578773096a1eaa43ec3771c9d21ee46288728d4721ec34d4005800a1a8a005c00500151fc600287f090e7001443945ef800a17ba431c00511051fa600287e890530bf46d147f78f6e1a6e32388631b9a1f64323887d0d3639243e8819720b220a43fb8b6290532efca988e4e8fef41643fb80d719ad1a6e43e8647032e03543e886ff0d362efc414888d10420e942ee881520e241fc0a78b98911b523469990dd1c49221e03f80dc9103220490d83f31b2922066d294db1c4921f632387d91652191c4408aaf162a035c43e4881832e191a43ec7d1165d1fce1c981670d7a0d8c10b8fdd26be2334055829928921fca431c64703323732414c0c3018a346a393d48d222a0372323ce471c9a218c3938647105209bc43d827519aa15cc1b480ff0f121e9445687fd10fa0ddc635487f851210aa3d2d14d0f4921f60118c0a8f13085c1c981670f2e16e404886f329020d14340873305c21e2243dc2691a5d20a632387b784f63922323c8291b990a1637087b70c8e120207fc21706d20e4c0b38fdd26be029c14c82590fe603fca2482850ac64e52436c3b708b1218e41481a290b70dcc16848299052391a3fbc7f71629213666a84271c0920a6726872703262cac71083dd0c61202e1e0853f2c5d1fde70f9059197d1f161a9967c8f4b17142cf8e248eef090c06e47278e4e06823a1c2fd25e11cde44687a6899700141ab83830ae6171426588a11146456c8aa915f07e63cacb2687a90e4a190430c869711911c9e3938e4904f231a2393c7270f9e393a393ce470e4e067439b8217070e02b43a18bbf23b2228401886311bf11d0e0568387042e2f0470391d911421b6a39bc7430eee1cdc450915b269e34ba3bbc7430ae62dcc3988bac8e872f0469882b11c451cde3188e208e4f33541368c688d9b0ebc93f834a8d4f0b14415462f8dce4dfa11bc82110460c944248236819316ac36c80c923aa4372073c0e70c5d19ee18982ee8c73039c22a849f0c5f01c409d462d842e0e348b58da726be23340ee82c48bdb216c797448982f606721d5c65b0bd9060e009854e800b00140c1816d0911060e1d58a99000a060c2ba815f0f22295c2ce87c5075b228c31843ab87560eb2315c77f075d0eb63e58a9e8757060c2cf80050aea0eb41d594130c27228c2e245eda376) (q (ReplayFast.packedGroup 6 0x201c050872f02ea08bc262948f0176073c18680dd150e42b2191c5bd03420154048854f0ce216542da879702ca02b4476868b06451abe066889c8ce31abc84085d08647015419185bd00aa02443e3854f015a125caba83130ce1153e2de854f03411a2e2da80a70e5e0cca2a7c5bd00aa02443e380ad092e153a338c72f02ea227494683d48a9f130c319872f02ea2274946831107a90b3e3459576812316f404881a0839f19c4167409186d201542da8091072e073c0b28797094e163c2b580a7015a0c8c04e854f089e1dfc2f9945325064f5c209914886471cbc23942cf8f1a361a0e7c16500aa1e5c2da84a70b1e15ac05383690b7a02b445b81a101420e5c191882d0a6a0aac2f9945307a625e427440918b7a068402a8975072e0b3c0e795bd015a380c29185b50f2e0da40b288dd0b3a453445091af0d62085c37980910dd20d14053872f291e02ec21593d702f212bcac2851908824e3a358c2690a5a349a167c1cf2b7a02b4701897500aa16f40d080ff0c662374167914c8d4b09ec1348d388ce31e3433845fd826604ac01441cf8b7a06842fe86b10602073a338c3031a85073e2fe827b0d621b4402a85b50f6216f43f281cf0586523c3bf87190e2a0c4c886910b220a441c3528770839f16f402a85fd0fca16d40e780910b8e0b3e13488ad0ffa1b0a0e7c0550d6217f41cb879706d205943b285c7114222b442287fd04d21f0436182170d020d140e7827f059e36846cd8d430ce236ba361ccf70c9634f2358c5fd12ea03fc3cf4633872e16d4a47877f291204c42ffc8e509b917f62fe8d531bb2075c6e545fd92ea03fc2fdcd050ab7099c6184503851e17f497043238b1e130c45b872f0646227226ec28305e50dbe36186b100b10a967a9884308750156056805483c309d41338d0680ab16f40d084dd054a16dc2ad80550986029c19981e1055e23540c8836f2912028401481750bfe17ec7fb850307ca01a445c45038a3a1d9431988dd11be1c1cb0285028c67171c450863310ba1ee22fdc1a10b6e0644198948906d217ea2ffc5bd0342137415285b70ab6015426180a70666078415788d50e9a5224050802902ea17fc28e876528ae01dc36580792b7a237c06e88052c5517fe1f2806909264174802814d20e9078615285bd0342015426180a1014e00a42db855b066613740b280bb031a01bc031806d0a3a14642b184ad055e0fc446a87530bfe1e14327843b092605d40b2886503c20f522ffc2830f0217fa432c7850d960c4432790c908765942152c5bd0342015426180a70b6e156c19984dd054a06441b785230b8e22848aa86cb0c66167c3de885d84861d7e3cf8d048d97171c4538807114246bc06e86cb0ebe1e7e13a847c8ebf581c468807f117d1b2e365807f186918ce31986cb84ea09a45fe46339b8e031c68345fb86220ada152c0550b7a06840b2818d055e23542fd8227054a02c22fdc2af00aa16f446a87530e9a13741f887950342130c05080a7005201b4031818d0a820f940ba836902ca17ec24b842d0d7625e443d87190bfe0c443c086608bf710e43a9874d0f2a16f43f187ad0ce625e42ff45038a06167c75886328ab716f439781a088f74fac23d8865222d140e1bb838119dd13762de80550b4a1f7a226c5730ae2384a191c4a7064658e202ac0ad0b7a01543ef43338726156a16ac2fd0606351a0ebc0f90f3d0626421937309c1015622681d700aa16f40d081650b6e1e542ca88d521020c4ca02818906d21eb405080a7089e4dcc2b5922f0a0601641d3951d06720ccc176819126e2093c63e40558b7a068422681890b2a1e542db8165094e029c29a856b11aa124c26e874b0142113c2fd821b05aa00a402a80ed0512582216ac5bd034216dc1b481650d961484aa682d52912018c1ea46cb80d201bca44830d07a906262ca879506d205940988129025e062495b88c5001e113c301828f28a511362ca879503ae16f40d085b702ca05d405080a7052e235422683f121020c4c227856b245e12bc3af88c5074e1b2c28e95412912018c21d88b88d97237c2de83e500d201bc2498c80889b028405382970b2a1e542db836902ca129cac8885d0ea21d2c226822f0cb601643c28393042e1b2ca29444d8f2a16dc253959110ba1d2c2b5865b0f0a0234a44844d1db91cc602a856a83af02b40eb461da83a0a8a146c3cb2a31075e2de81a10e5e18742b88573051a167c2de81a103ae358c6de834706060ddc1cd885310ae455443c87bb0b8e1d94291959083af16f40d085b703ae0644a448165051a163c25387950ad6235418687312a9a17ec050844e8e630cc405384a70b6e16f4ac885210a6a137424980ed0142233c014461d8b7a068430e872f814e238230ec2af02ca0a342c785bd034216dc253872f03220cdc2b583930662522418688d50e9618746e187311a091876253861d11c651dc28d48e3814e129c2de853509ba124c07680a11f4e233e03483d48e5f16f40d0818d051a129c2db81d70e5e430442e85210c3a148c3b2965f1a091cbe053858f094e16dc1b48165042e0334065842b037a559c076833d0512233c2f985fb02ca163c253833d0ad606f43c2872f0a42104c02a41d78b7a06840c6828d014e163c25385b706d205943ca856b013a113c30185fb0d5e086ca29941d0ba21f8c0eb957501a6) (ReplayFast.packedGroup 6 0x34c0fb83a526f65984afe809c81a705e402a802107e2035402a819323ce0e9442f95452aea079404a80d300de10f421b81d12635079629a882c83a30f8c327851c82f316f422b8055073e0e94271819d015a01541d283a708ae00841cf85bd28ea07948da807909c606743e7817902ea074429184330b8e202406f88a10d8e08c48aa87230da64f7439741d1a55a01a4033807900aa1f3c010835d045a15741de872703a23cec06f823109c90ef61de910489cb037c21a822710864c441a28979082508b628e87030a321c5433a86730e3615842b191b90c41086e39795bb045907961ae891903ee083c48b86750ce61c6ca1781e5119a086c3be953689c716dca4481910c3a04bc0f181f688af01541d383f18f9e133a1d3c5bd074e01541cf861d033a02b42de8055074a0e7c1d380cf0c3a067403c8021007246d4956806909c6148c22b86ff07e21f6a22bc07909c6148c22b44e39202202222bc06900ce14743bf84e287e3147422b80df0a0a10d49da84e507e1138e13c84e28e07037c9998069121e242a30ec5b7236a06421d3c055074a16f406788e90b7a24640fb820f122e481c32994710f1e07942f983a70dfa1f6c2e9c5b5291d13ae06d907a819f01542de88e9019e246c3e584ce819f033c267cc5518fa1c1c5fd40cf83261f2c06743ad887a10dc313923c819f315463d8ac9075a313204ec3a50872210c1084021813a16f424c80550f9e008406a85b7011e02ec1d291e711da19c4ae980cf021f020440440cf98722fc43838c44813b16f401080d50b6e01548f388ed074a059c047802f06ba07dcae980cf0e1a0f542a085d309d6133c3d784d1013a4fa2067c0550042035404785bd0b6e479c1d2870b03265514aba87db07aa043408780cf2c35043eaa280d52aea043c25385bd0b6e059c3ba90e70b16187486d87030caa50423bad54524d51c2e2de802101aa16dc02a91e711da064c1d29545011e1f3c3e5867f142a574c38695d30b8e228c40a88a1235e19fc2de8541064614ec3ba877b0f8222e43c6836f07961c2c23d8c3e917322e4385916d08f630e45f88881186d23b69bd94b9282122e663b8ac7183e312a386d04d220a143e0a290b88043023c01045058e16157c83b820f20d908b66908701122505769bd93e1045a1472010c0550b7a00844748492804301541d28919004207dc10789170ca619f43148246804316f402a88e900421f543e783a5003a574c0ae819d11da233c45c8b4082bb16f402a88e92ba632042a084a700421f3c3ea94750e0a0e7c017835d0732088c2db81932912064409780990e1a078c28684d3010211ec81690470e2a20ec828402180aa0e7c1d2802f06ba16f433f8919122e083c0ae87db0042059c2db819111d2574c64085410a0a163404cc5b7013215ac007804305565254227415d80aa1f2c0ae83a5123219fc48b820f005e16f4a3a88e91236574c2398c810b8e143c2a088a1077246bc86f92b709a611ec61c8c37187e22045f8415d91e20152010c91d122a00840ae48f1874a246433f8917041e16f4ae98c810a1a23c248ecc3f04d62fc248dc01d1229246683680db2069245e82780db20ed24565fd872916a9244e5e687291a7d244644187da9013171c40480dc91a31e041774785895a1e12271c55f11a241b201dc03f0076138a487c06500d24eba176c133120d02662db80990ad5086e19c821b05da1de63bc80588d9711ec451890f102a1b2a487c8151d062c1a486c3e500ed242e988843491d302ac4744909ab4622fc28b4907a912067447ec89d02ea17e609585f891e3233c47e48e9814a02b447848e389f233b2103d2930f1e081a393d5c511ba237c0628726916f237cae283f311b91cb639682328d8f1b1c06188b68d8f2edc0638b7c8413007c0089575098907de0fb820d11d1081eab0813483f71e641b788cc83e304540fd903503e243aa0fdc2072cd507ce47181fb0d8d07be08a81f3041207bc87941f3a20e07cc875409981321312480c2790abd23fe0c3819c8e1b2af461b8c450062310a385c70d226e1c2c89d470d8e121c3489c48fd833a0e7ca5248fb82d22402478c19d073e131245cc117117123b6b2585c1114246bcadd8b4d169623fc5ac48e983ea40b2471c1fb205d23860a680db20b923462af8dad2b4241aa467c17507a907e681681f9209d231e0a5905e918b407c95648bf8ac655b41a248b98b421714450915b2bce543c45bc0c51a4921ee06380c3176521961a983511609217607c852d118e1702201c40908064102416c10f07a9201621a803f087911c612b84710e45154e2a991988d1704cc095868a8f1b1f043c6428d8eae0a323dcc5910bed1e3615180128907167422184828ee31dfc17742b3a9c20acca7e40098b6a0022397cbb3179a1c1c5bc450b9afe390ca948b3a8647142c1914607842e181a396c04324d51ba61348f6919d91b2e6ee8b092b56356a358c16929a1015602a95cc8d17029401444778f2e085c23b41f7a06a07dc87546718e4228522a7d4d307a913262f885f50be60a3c39644078b4256fa191d21d21b611ca048c6f5080e1bdc36085f680ab16f40d0805501220c8c05685a50f8e16f424b854f0a4613240e7830d0e5e05d485681432125153e02a80910f8e0c8c05685bd092e0e5c3cb85b5094e169405385c7114e)))) (q (q (ReplayFast.packedGroup 6 0x228c40a88a122aa15c49be84f9162e3ddc66147278eb61c9c69d475b84c209ac670472d95aa3ddc64147279a4a2b7c4478c8a819315c440d85c51142456c8aa872d0e4e03245bc93dd1a7d03262b884f9179a0324719468f8d1e0d12396cbc71c56437469c47278e5a1c9c6908f371a7d1cb627c86d91c6516ee2dd8d268e4f2dc436a8b7c8e1b59a46cf470ba1ea08f483c47038f96140a317c3810c5d1b2e1b3884e8a1b0e9410843238a1a0c8a353c59d2ced1a6e3ce869a86030e641804221867208822f3c3850ef9149e29385e68d430b7caca4677868e2192338c0110e2d0a863cb82a0866f0cdc3d940058c32001231dc5a10c750e8629483a08c3b2334918460f8b4e203a301c36b0d761eba2f4c573069a006a2f1c77327aa1a842a588f28b7738ec27c8e428b2f14b45904559998a38c42138b188a9f03dc6a6453b8bc64df2290ccfd04d63702282ccad1a0d140e00895b28097085c02544e5ab36535a04cc5b5291e1dfc04c44e38a6a4aa2269c1310efe14ea267d6570229132601f83d68077243c01d8086897722740ba93de88af1b6472e44259c5634e43738e5c882b38547308c1f16750b5e16b940e87e30b1446642ed8a62343a118c7850a3907ce43d8d21018a2de206cc59d275501561c284b48097076c06c83b1068900862da87c10a41004602a80210b7a012c00881e3119a02b40f980ab070e085c1ae947511d2067443f834483e7004402a80210b7a012c0f180ab042e0d741198387074a23a404181f3046209447a981cd21cd08c600880550042085c2de804b03c602b41c3835d046602ac1d288e9010606740668187119a10ac47d81f309721c6499983d483e7085cab587da80230154010815d042e0d741c38011096a012c2de81f305da08c41288eca846316f402a80210022057410b835d070e12d41768231009607cc0ce83a509721c640ba9263203e04cc1ea42ed88aa076c48342318042012c008815d00aa16f410b835d070e12d40f9819d0fb61e540b980b10512125c1d28ecb05da05d493182e3203e0f520b9c45503b605ca0f9c3a50326522409883a703620b1448841b183ba2342008c05500420e1c10b80111d9600440108055074a020c0ae804b042e0d742de81f3036256748fe828f0bea464438887c2836316f402a8021009605740f98011033a0e9422a959504621c640ba81b0846311540ae81f32b2a020c24b91911ff206c694f83d4802301541ae802102ba085c1c383a5010622fc02585bd0b6e064c1189275097203340c381b124d6004428143a7842e0d7439641b1870e085c1ae80b1068a1f6c3cc88cd0d6e515c0d88520846301540c9835d0042057410b83a50106012c2de83a703e608c4388872c8463464411841f3870e085c05881f30de21f6a1d3c0550b6e0e9c01041f3870e085c1ae92f3068a1be438888cc8097015401085bd0b6a012c1f8948f0efe0e940f982dc87e3012c2de82dd00aa0d742de94750042085c1c383a5010622fc2da819329020e9c0c393ad0b6a1f04290853b0a36236420a841d02220f521d3c387042e064409794d6809701542da802106ba16f40ae84770096523c3bf828905db0e940f9819d113a076c30741f3a91204c404cc25105dd012e02a835d0042057423b85b50f2e0e1c10b85bd074a020c45f804b033a02648fe957f045e0ee204cc22f24e9012e02a835d0042057410b8387074a020c45f84770f9e16f424b87cb0326520404c804b0196061c0f985350b2e082422786030463557414741f386ba057410b8387010622fc2da851b0f824eb2025c2172902064c1ae8387010622fc2da927508aa064486f804b0412165c29a94ad123232040a8814f2015026602a802106ba05741c383a5010611dc3e785bd092e16d404c88d9030e5044abf93d70022153a04cc0550f96064c010821729020d740ae8387074a020c45f87cf0b7a125c2da879724ea11540c891cd01321e3c09489090b2e134c94a84c90a4619dc36585c683c71af42ac415d809e1a4ca4b40d98516077435340cf83b6115204ec0c7169900860678055073e0e9404e80210b7a51d406c8721091a08c40f181f3033a129c29a858f02ba1094956940f09c2019c98a824e82bb14d438f88cd0e420e94338821127c20bb40ae423181aa55140c9926a83e7015406c87d5004202743e780cf073e0e940f1848d1c061d6c450915b116e086a0f1c5b72912064409791b503c619c206cc5bd28ea015404e8021092e036425394fd0b1607cc10487db0f2a15ac47481750b7508263cb84ba83e7118c24b40d9813a16f424b80cf00aa00840f987db0462125c268839f074a08241d394890262551442f83f12cc201b4afe821101b255aa1f8c2ef261628521d3c497074a23a48f3885f279e28542169381261614720f9c09d0b7a125c02a81f30463035447441f380aa1f2c2da809d0b7a125c067839f074a00840c988e910be07cc9e788e5291d07ce05d8b230b6a285421691670cf218a40f988dd229a229c4038886845b09e41338d3883cb15c42b78e0082f3459c33c862903e5033e26780cf01aa16dc0b391e72a8a55d404e802100aa16f43cb87cf092e05e425385350b1617a42b5417980aa1f2c06780d50326034c2e388a3102a31ec5648f0318c1034e2968c60813b05e402a80d510be0e2401083a523ce) (ReplayFast.packedGroup 6 0x2c62078c59f0a5215c42df88a7100e228c43a88151142222c8aa85bd1dae59743fa816f062a03c407987bd0f761b4c3209275092e02ec06580cd074e0374349807f010201ec09f940908ba116c2a68445006e13fc08a9259035e21ac4f087e88b771e34393859f0a5215c42df88a122aa3bc42dd8dad09f233da2ddc78d0e4e1e3c2cf85290ae216fc45091af22aa228c2dd8b3309f2120456a45bb8b3e14a42b885bf11462054b2e87f502de03bc2dd88e31aed16ee18486950eaa16ea3c7c08b0e4f1f543c687270b3e14a42b885bf114245547788af71142455477880311b5d1c9e1ae92cb02ce002c393821700aa1e3c35b82c50532077425c478f910e085c1ae838902ce23341d382330f1e558c1a292750482010c9568639021a1c641ea47278f1a15c43d9859f0a5216fc45091550e4e2b6a3d9c03111951e3600587168ec7533445047438eaa4f02240c79308861b548c393b7090213d419087ec8e5f57d46c3453b8ae214ea393d37d16311bae1c1876c8d3b1a745e643e98ae21bac35588a3102a3ddc45c8b0307d2338a375c84d1c991a7669f8e4f01930dfc3b6400b802203240058648801300243f2464984de32e21baccb906922ea46c885a106ea1d0a064c0c9001636ea281c8fb0219117e7bd8d48823701fc17f81588193140c0c9800b0192046c707801108be37f42ce8cb927f61a9c3d9411b8236140a2f6d3ed196d140e0058ba9001603242f68e0f0b42004465c96770a0517b60058ba90016032470780d71bf9178e5af8eeb06aa05c45d180ef0eaa1992265caad1ef62dfa22fc00b1c2910065878f7b1ac103263e7800b1c2a032408dc1930b3e00440058cb927f62c3a064c7cf0016385400587d50b3e046c450915b00221c14064823508be2ea4914840088bf228400580c911e62ea2200cd9313e6132c64b411b90f61712005c00b04de117c005801104f6337a005c45f023615c400587cb0802370c2ce8f2f114621d49e9869d1ba910063e584008017178c22f800b0b7a533a2f1c01108be16f408d81a30f9615662ac8acf0bc6167479788a3102a307c67145e3998e548c66145598ab216743b985ed1671117e08d80c90f8e00242f1826f002215c46628ce308be327a2f1c6490bc6226a324c7cf0801046e08d80110c8709bc31dc27517c9046e08d863b0016064c109463b823618ec3218b3b0a9715c49fd8f770a96206443b845d0d3a3972321c59f0db64fec451887516661a74a048b188c77046c0088ce50022337c56786db11462054450915500223b5c18a93b71989174e0b394890262172e2f382490c91046e08d800b0326004418fc5cb1951046e08d80110ae21f5418f411b8022174c2ce859f0235174e2b885c5114620542e987731eee2ce22e9c72f2c7d172e1368c3088030044654411b8236332218fcddb08022c0a08dcb1d084e38d203ec6d30ba5002e2de81a100fa002c3e5811b0bc62f2a08dc01116d201f62de81a10016004408d82730022002c08d85a10ae2171445091af00fa1f2c2d085710b8a22848ad92290e4e328431d80c5193101f62e986d300fa331208dc7cf0ae216842e288a1235e22fc2e987cb0da601f466187731c5901f606280d88017002c44788f08017002c45188750ae201f408d869d27a62eca08dc01100162da203ec763178e002e2de81a10ec60044064878d0ae208d400588a310ea01f4136869d27a6316203ec27917d1002e2d088a7100e228c43a88a1235e456c2b88e2f152a110c91980c52756120c18f818101ba190c22e88010236046403e86eb0b96002a3c6c8a1019223cc450915b0b4248a445f857111a11d8e2b8878d0b7a068448088a322be1f5400887629217167c5b4889f179524062de8901034124261c6925492031f54451915f002224044724907a65e50b2480c0c91142456c1f9915b0b4248a400883a52a6636743b98c9891e70e94a99478d9e5e16843c648f18ae21e32476c1df04ad1e363c685c491d30004025483d9b8a075c6df46b38f2a05941b6838d05060d1410e92f30b2a07740ed85f703fa0414359883c91cb39849ea8ce48ec72f2c9ea8b6883d307a4182876291b34d4c5a248d19b623cdc6cd48bf9142456c3be48b99ef63ddc64848b7a35e4eaa2f6c5ed19c5223e2d08f2e910f0c24041487f8d6200a2433c7f110cd18be7418f7719cd0326064862f1a2921ee2b98e1290cb15d4587484f82620eba3d9c7cb162118be064801104c232e2281d1b11c29032606485030c5e34f42f1c5710bc518be28180111911140e28180c90c5e09843d9482d84c6396a3d9c01119c615c439487b31037064c5b4480f8a5a33323d9cacf2a46337a317c7b30a060324008862f0f9e350464588511a491ece064862f002215c42cf85c51146457c69e93d519111cbe567803119c518be281862f032600443d9859d1e5e22848ad90dd0f9e1cba3d9c5710e5209845b0462f8a061f3c00880c90c5e031c2ac462f8ab21674797862f082b228c40a84148f1b16742cf8bb68f0b2f249ea8b668efb48a46d64775acd23672396ce2d27aa330a385c5311741090e385823f848608fc835468f8d1e113a0e2c75702160712393c6990d3a3282381c103021600a2064c7030a061f5406485030faa1c0c008857103261c9c2cf85c511461dd440a872d0ef72b6c9fe8c888eeb)) (q (ReplayFast.packedGroup 6 0x43ac0798d031aa236b412281a882b316f433885290f8e15c42cd81670f2e056422e916b0a7a372c7e08fc5093a4c9c221852082b31f1c1b585b9072e059c3cb81590da6070410b84770dee1bd425a8289110601642e88751096107062b8867102df14a42cd85c1114246bc0798dc10fde340a0acc6710a521f1c1b585710b36170445091af0b720e5c0b38797243a3754079821708ee568c14486ae81e734144408dc2817301ec06c8031001625d4ae683690f1217ea05bc2671a0901ee01887cb01b2064c1ae803101b201ec2de800b0f12125c2b886710a52166c2e088a51022229c40388a310ea20542dc8397016e0b9c2b885290b3602e42e040b7842e059cb2e8c1f2b5605bc3088d7d01060bd430e80b72c320564349811500fe00dc22d40b996662ce4451915f2ab62baa049c35d012501ee06c8193090613d403d8adb0ae219c4294859b0b8222848d784fe80f719c4180831b0a52166c221857106324c9c25184a1062e17044518815183e01ec69e409383820c24991407b8ae214a42cd85c1114621d405c94090c362054b2e80f3183e110c4538807114246bc45688810fde031c54786df0dca1ddc04985ef00f61fc2180c5710ce214a42cd85c11146205445091af1dae0c0427fc881166513de1ae81c10612489a27acb190ce2166c2b885290b82228c40a8c1f1c6103662de81a100621f2c06c423f80161e9206cc23f090615c400582850a52166c2e088a322be03643c2831584e62da206cc5710a52166c2e088a322be22848ad876d2a9e0c54396827301b1120e3e78030847f00c43e584ff047e0b9e1d28082847f002c01887cf0ae219c4294859b0b8222848d785bd092e14ec11f8bb5179222045bd423f8ae219c4294859b0b8222848d78791176608fc4408b78847f110c06a859b0ae2157c5bb8ec92756120c99384f709ea08fc833907d05ce04e229dc5710a52166c2e088a122b647ac3b68f872a9e0c542af967d1a4513fe018853b0f9e13fc5e585710ce214a42cd85c11146457c5e3955b170d13fe01892cb0f9e15c433885290b361704450915b0f2e3e1c8ce954f017605cc6d684ff0ee914ee3e786710ae214a42cd85c1114246bc8ad853b17662de44408bc68a7747ac7c380c51a4113fe2b885290b361704451915f10ea556cb3e8699062a4f4c3b68b808903045c27b84730176120a22ec28302121b2a0abc0ef020e04040ab811706650e468af8815293107063cb836323be08641c8828302ce514c0e081bf066a11fc90e85ff08e50c0656e967d15b10b5616a83012a4e09bc651404b843a2422018c03104ea012c63e44158b1e21b4274430186920d1c64a404b801600c402583010c8609d42b883990d46571c3b78c2104ea09a41578795069b05948b58bfa855f0e641574301acca00c206cd67d198d012e02580310db622b43fe866d04f609d4607404b80621b6c45687fd0cda09bc06c8c910db622b43fe866d00160e6435185712b8e1dbc6a186bb0db622b43fe866d11462054a3c800b07321a8c2b8860f06022bac5c3804b19d90c0636d88ad0ffa19b446440d980621b6c45687fd0cda03641a6857e81b300c42b8800b07321a8c29483770b3e0c0400d40318062376c01880d9063d0fa6654889f1bb10d7e02584b50d6e0b1414c94b08097085c1c7836902ca08cc46680a100960d1412980cd1055036601885bd0fc60364005803106be373c97280ff07d21a8a1afc00b006203646e785bd06be235435d800b06d21a8c45483e98a52341429d8dc286bf00c415740d9ab9a00c601880d906be105463c827317d1036606c800b04560d7c3ea83e8882b09b467243e98ae214a42cd85c11146457c472435f801603642b8835f07d210540c9822b0a52120220ac00b08ba08aa1f4c35f0016036411585710b3614a42e188a5102211146d8800b110e064c34e435f8016036411583e90ae2166c2948e5d1afe1f14730879506bd0fa62b883e9082a11740c985290ae212065ac966918491176443819317fa03245ac441587d2166c29485c3114a204422284151b611116090811a882b221c0c9891287d31f542cd85290b86228c8af8e611afe0d4c3d48693119a0d7e1af8db12cd2064c5e6435f8b3614a42e188a122b6064c5e6869d1f0e02ec0b940d9801603641af8b3b0a9633921afc35f165e2b442cd877307d10d7e1af87d50c5d0fa63ea8b3c86bf205445186ab1c9d036606c8c7d04f2397206cc7d50ae219c4294859b082a1702018c0310326036210dcb69035f09b45aa40d981b2002c2b8822b0dd62f1c13c8b5481b31f5406c40f18ede224206cc1930ae2002c11586eb0a52242c0c9808b001608ac2b8859f0a52170c45091551de21bac0788b95110e085c1c388a322be22848d7835f0ae22f2c5c383530f521a4c4668233014205cc02580bb09721b4c06c8bb281e315c41158529043500c6018878d01e20fa429487d50ae2167c2e188a1235e45540d788a287d315c42cf85290b8622848aa8ef127f6327c29485710b3e170c9fd88a307d22054b2e80ef0fea0d846488ccd06121d0a1f4c81502dd00c63c680f1001600c40788b390b3e1dcc56740318ae2167c29485c311424554778803127f60fa465040f18f1a167c29485710b7e22848aa91af11461e3c39392cb0712059c2dd8217016203c40d7cb330902) (q (ReplayFast.packedGroup 6 0x36ba11ccb3d2802339a11bc5310b8d05fe0b0811d046e05fc11e8239108d1176826840388060c021fed04f25660ff4823404980920f4a20bc073026d105620a8417029e05448074417a13a052c82a4415a222425c0a6903a880350f43db431b8b1a0c6a046c08d29510d2e18482832bf219e4a38864f06950fae2d488b687d31d54a7043e1843e464a1c8c5912c5a1ee43a986f700290bce97582f286eb0ce41438292835b1eb4a5541ab835606b4425435f8a664eba06cc0d923390d361ac866284ef09dc1f5431b86d61ebca86951c863325e4a8e431786d61b0431287ae8603447c8998405209d0bd61898909062109de31f8276855f085c1c688da84ef195c8e6825684530f8c21d41c1804e07040f280230f8e09dc6dd41e5845207060118e130b7a002c3238023038207946c88573006222b43fe864b1b7507960f28193004607042de800b0c8e0abc29495e100622294408844518990abeaf08031114620541a641e58b7a002c32381c1004614a45d48d9110f659a20e0c023038210046dd41c18382064c0f241c1a5ca009c3e5802317520abc011802703ca070475c88a122b63b041bf8f870176228c8af87971c26383c68a81c702e632e2157c7cf004d0796013802303ca1f1c15782779c1e09dc62642af8f9636ea114c7cb004d0796ae695e10046002c14280311146079458782c306310796af0800b00460c041424027804e008c70a40f18a52167c1be876f01e2151475a402783ca009c10941e583ca064c005802304523814294859f055e15142ba80f115e10abe0118031114245547788d9084531e340f282af004e064c01188650046383c1c4816706c21e5401888a11146455440a857706020c2414191df04520bd47008cb91dd62c3a17ac023110e3452114d50d0eaa1a2415c822923a508fe2c687552a2d0796011800b03ca381401185290b3e08fc2a2841701e22e3211fc6eb00621d8c5c641e5855e08fc17a831b0a52008c0f2845d082a0c5a18dc6eb062f008c5d442f587d208fe1578027004608fc18b886505ea1bac01888a11146455440a857709962dbc44385e2862f2e9c58685750dd50abe0118027062e15cc70882af04f6572a157c317055e578218bc0270b7a1f8418b82af83260aba18bc00b0046009c1578285006222848aa8ef11146457c294831b1c260c5c6c1835f1b1d0c5e8af881502ce383c2bb81c706be2bec18b8cfb194a0a0c8b5836300020e4218dc00b00460a1401888a122aa3bc4451881506360d365788e831b250c6e011802700160a1401888a3102a22848aa831b162238447bd834d0aee358c4438d168637008c01888a322be22848aa831b0aee071c01888a306020d6c18482831972020c7888ad28637205458685ed1ef60d741f08d5e855f008c013800b055e15cc5d58e111c0e047c59386d51bfd0abe0118027055e1bac18d8ba686bf0ddcac3870927750c6e375802304f22d2a157c00b04565784011878d0dd62ea2013c0231c2a0abc0f2802706be0dd40c9802300160abc11585290636117c23a96150c9111d66b084751b21117e2a285431b061cbca61431b804e0dd4011800b04560c6c04b8d6108b719b4226c85710f23ae21bac02706be0abc0058023045607943ea8dbb089a1174b0a8374889b2ea42528d60882f529c6c84415823e0ecc4118d61189a204444640f19de20484078435f889a0abe0118e15004e0abc011835f080309d4626435f8046002c1af831b80460c6a1afc22b0dd61f545cb42af855e0d7a1f4c00b04550d7e0118e15004e008c005822b0dd62ea418dc1931b75009e005802306362c3c7028e150a52009c1838c4c8637008c18d85752bc21f5457d434da7da32ea18dc0230f1a0c6c3ea8dba86370c046dd831b161d0c8610e8028863700c445188a122aa3854778831986b6384c1f08d90862f117c57d43018062228c40a840085eb2c4c3758aac85430e3c1b48167042e0d7a06cc82712061efa03dc47f066500c62cd86ce804700c403d80d90045091613d822f84de337a06cc27b0f8e09d463a40b9a9de0412011c07b0ae2002c01182850b3614a42e188a322be4f5413a8c7a8047008c31d807a804701ec1cc85bd0fca03642b881c10a5201ec2cd85c3115a1ff405c83690062002c3c482690d86002c018807b0172070406c826906d21e242b885290b36170c45088ad0ffa229440888a322be21d48d787971a4234f422187910d0a09d439c834d19da1ba418180231a4e0c843f6849b0902459420a41c180160a120d4c36323bd03ce1b980228173599403dc03100f602e400586a32b5e03cc3e3816f9baa05661398ca881e7166c1f440b981b2064c01887cb00621f3c03d85588123105c37e8659069501ee2de800b006201ec05c87c701b2059c24b95cd0b2a05bc079921d0da602440e040f3817200c406c807b0b7a002c3e384972b9a05bc05381590b2a0dac1cb81670f2e4cc4a7f80f3042e11dca24935f0ffe0a82079c5710ce2166c29485c1114201ec05c80310f8e46bc0798dd482df05642de86710a521f1c1b585b902ce1e5c18681cf220a14f40d486d302de11dc254822e82df15c40b741a986d615c433885290b3617044528811114e201c2dc839702ce48748848765035211dc0ab95992126184485641a98ae219c4294859b0b82228442291af03d6) (ReplayFast.packedGroup 6 0x204408d826d04f23272127c5bd09320fa426187950f9619c4241835b03260a4401084190ba60e941274419901e23749fe8596849f16dc1488021019a16f424c80cb106616ec2e388a3102a1694afd890708324ccc143851d28ae093a2ddc1d123c608c611885188907064c2de849907d2148c2e384830b5b228c40a8e1916323bac66245a9942a169681e835586aa2b22241c523090616942e388a3102a0d549fe827919bd0d561aa80f718c11696564826d159d0d56564817106aa2f922c7c2532322463c32b80248aff0c44a74457780e607aa261c291004216f4351800b0986068a2a6c4a72a11130e1c984c3015210ac05184c4872f222480d402180420e5c13280350aee153211ec23d1cc115de294837f27ea3b022b8c8a10b8d157e5ca80f117990af60e582bc8a9b157c3e7826b178d152e3ea8284804711440114021806a1e94010854c8a8720b4671423985663782045c5730b42575c2e18117114618ac8af81c72cd23662010c39704ca00d401082650f9e022c00587d500221684a26882122b6205445087290ae608dc2a182b11bea13d411c454388ea378c27ac10929f9022e13287d50f9e152c2d0944d22b622842a195ba804313d4010808a89eb16f40ce85a5004216842b885470ade13d42bb86d9098d15de97b8e1c8ae356ec46e870111bd098ea7e82a729c10086008800b0b7a0674a3a85b507161e5c1bf85a106b6098c25388d7021211249d384672ae64d7c8df87570a46004c02c85c70772195c4508f0b0041098e3e582e500220dfc2d080c3030a456c45086091c7a098c667454d872e099401a85710a990d6600585232b8a0d64385457184ca00d43e7855f979a156e3838bb289f315d427c454d802215345b44559838e2d5a2a6c263178d15162a28e1a8a9715cc2b784e90a8b0ac4722453b812a00a227bc2b11bb513d670b82b11c7d13a62b9856f1c3513463b4862c877714a41dd426584ca33b21ddc3bb2a9d099601a8265072d0eee8e287b484cb16f40ce83bb0faa2de469e857304ca322433887cf0dd634fa132c7d51a7a15cc2d0826519ee0a0c18484d1114223ac304964d2846349a268c385224a1f3c69f42658ae609921ddc1c125960eec5bc8d391a7a1684b3b84cb815a3222250c5730ade34a21ddcd3916f21f2c69f83ab81ae34821cbc03525c90d662c583c1094e53849f9828d0e9e08943054035806a33b41ac80350756009c1d58397099612840c9867109960d6c2e388a3110a34fc56d80f10aea33dc14183091e2234f426883bb0e7234d469344cb8a5234ba250c1930b8e228c40a84a115b50eae2de87cb072e191c0c984cb0ae60eaa265c7cb1a791286a008c88875700c4451945f15b50e5e0c9801115b632249fe8d2086b300d43af43358ede350a10cc735051d00d61cb80350942086419a83590ce21f2c1d588a3102a35f47418aea875700c4355857315d90e5e01a83ab1922098c1cb43ab84320eac41744a5a7fa35a21d5c19306b300d42508d52866b064c6a94219806a128419a821906b235fc6bb84f90aea2baa1acc2190ce235fc6a987050a521f546be835915d50cd601a83351192325457793fd1ad90e5e1308c8e866b00d425082198326352c3838d5683d70eac460921c834b0f6c39d81a50da615342d6921c82432ccc1318ace81271584274409182164c8a01ac035094a1f2c3e783a50a76064c1ad83970f2e059c09082830c2e024c27b809128a6086490e83350eae4f9c9679432824307ac3388529002216e41cb84f5243a1d9499894c509fe007401888a111462b24a2f8c771846315c09086d9099513d60f586710b720e5c27a84ff003a00c44518ac928be31ea274c58b101613a22a1d14d11b914ee3e7826104d6337a290c75729b202ba048c0910d1a179a27fca15049e4a3499944f5a2ce4cb2265c0c729411296250855a881b21e43da438184c233921acc3810aea3ad49dd87670ed61b741ac4035806a1284252840d09961c1c58c44cb832612966ed84478e0e370a206c193167500d62508035004e103438384470faa376a223c70704c2111c294867119c9111e37f8575229a22848d78707018e16443ca859d02ce16f4223875b0022134429e874d08ae121483f84412aea063ca5a44478e0e1d54268875a881b15d48a688a30e0e517c7304035806a009a1acc59f0aea170c451881527fe307c2064035894200d41ac87d51b850d6671984510b7a0d6429486710c8e0984663852d0a6213d465e435987021c142ba93bb2cbe1b7437184a50ce20d620b1c86310e6058c223932686b3167c2ba85c31146457c40a816d27fe11d41ac87a70e4a1032252c57507024eec37186dd2cbe1d9c2cf870527fe38c4206c59f0aea170c451915f27761e4c0af835903761e9c20687aa806b15d47198035094a14b429485310a421d5438b94e11bc100d62ba8e330b7a132c01a852d0a5214c432384ff0a4313e470b44ff8aea13e471682b31bbd132e2ba8e330b7a129429685290a6219c432384cb198e13d61598cae894b0e042ba93bb0dae1292265c4f91995060e1e683cb030512c60118d6288cb16443aa950d094e11948d944a9824e49ba22bc4571c6512963738e2a89430e643cf449d8ae615d457644838aea15bc5904481998a451c58c4475998e500458d445f99c6500459c423d81e2))))) (q (q (q (ReplayFast.packedGroup 6 0x40c09d8179050604b494041798b7a068c3ea83a5027b13b43c395b50b7a14f485c913506aa13ec1de933b224d04ee14880210b7a068c1d280150faa022427695b50a7a1fcc094c48d0e4204a2096c4d703ba1e0c98685f527c504a61aa808f2bf5040e00a85bd03460e9414880210fe6022427685bd03460d6c14880210726040a093c0a909b5046e074917280c3141c2c78256802b07042de80610fc616e43f28367000e059c14880210236049c18882f5043e09341c886bf0029049e06680cb034602a405685e10405046e14880210b7a01843f187e506ce001c04484ed02ce11cc08d831105ea049c096821d005202a40d1411b8b7a1f8c2398393034602a4056889301ce080a030c3a50522008408d823f02ce16f400385cb00c249bc215819306b602241c98083031e04ec3e58229038a531427f81fd027a1aac09488a2827b0ce4143846b04a904ee08d82910042020c0b385bd000e08fc2e5806124de10ac0c980890fb61d5444c852304c604ec5f24061811213b4ada85bd0a7a0a44010811b00c216e43e5822903260e94041813d09fe0ef40bc867e80c30e9404484ed0f0e16f43ed95b50a7a0a44010811b019a08fc1ad859b0726020c0c9818f0b8e228445185ad235e20542d281b50a0e4dc432995fb266601841f741b58b2202ec276824f067206d412a84411069093e48392852bd508fe0c3811a8277166c13993ff1665046e1d2811b06b60a4401083930b7a020c09d84730fb608fca8682bb06e904ee14880210106046c1ad81670b7a04ec141823f0fb64b4c26f95e3243904ee04484ed05220084041835b0236587409d81932c7908eeafc94c4825304a40fecacb158e2afc3538ab482532054146411b874a0224276829100420e4c2de8083023611cc0c887db0aa21574094828325020ebca8b81dd261904a6148802106b60e4c094819305220084041839303fa0ce4b1e94d683fb064c041835b0726059c1a2821d015d04a600694d706721d1208dc0890522008404184ed06b60e4c0c9810382060a0c12741038b9a48ac073c33901cd022626181fd0a96002c04482910042046c06580cd0206130c0478129030e49bc1d2842b02160f52094c00b0522008408d80cb0112033408181670b6e00bc23188d68237002c044858b098607f43ea8291004200441ad81930b6e0e4c0b394a529120e940948117005e235c22584c5021615341e691b30a461ce43ab874f0532496c19c85c7114a2044451832307b208ec2b9811b15f108ee8af881504750f66452881111462054a008f1102363282191c81515920a36a008f1117cd08ee22f964d159d07461d28a150a1a4cec79f843881130a4401084c303fa0044146823b032610643ea85bd06aa02242a0808f209a0e9410691048113022419183a5030e0ef40e8937086470334191867308664b8494288d28647033406fc3a501be4ccc79f8483085902263ea835b05060c2442780890e5508ee2618011032607f400584190faa16f424687210a82023c1aa83a52bf507f63c687170ce2130c14880210b7a064c0fe823b07b20fa406580cd0206129c3ed863303060c8c047867f045211ec2168c43157a30fc82c8bd8864716dc19182c10cb65622216c3a503ed060e25381670b160824224818287d3064c131813c87b307f4261835b052200842de828d02521f6c2c584a7072652940b3820908961314085854d079a46cc2eb87570e9e11ac90e428d898619c4148802107265294097948906b6064c1d283e8847707f42618671052200842de84530196033424c81030475098e13c826d19bd040e29a94fd0a9a040a11dc1930522008420c85bd0fb618cc24c85b7027a08a411d83a502f30e4c27f843102f108ee216842f074a2852114c25128fe4dc209ec4190b8e228c40a822907b22b24a008f0317cd04a62538393294a04a409785b702ce14d413194e10a9a0a34979874f00b208ec09e43558b8e228c40a8b2306a9114e26181fd06b6064c2db8671052200841c981670b7a0e943ed879708a6118446b854d08961312230c29100420e4ca52812f29120fa2229c5bd09320a440108393294a04bca4484c306b6064c29a8671052200841f4d4d70672093a1eccc6318be1a9c5ef4229890211d20e8c1d107c610f440288b283fb059c2db82910042130c338822908c2032c06684650f2a174c3e581930832171c45088a30b5a46bc40a83e9030e0e940fe85a923c21474327823083fb061c2ce81670b6e0a4401080cb019a119405d85910f2a16a40e8823107b2121c22986d308821ab435881fd29b210aa2d4d1052266083c2d243e982ce16dc1488021098619c423080cb019a11942de83e90a8111963ca870308c9040e081802887d3148c1488021098619c41148461019a1e542e9819307d2171c4518815074a16942d484332a5607da2d4c5a501be4ccc79f85a909074cec21c44618f2a0a440108393294a04bc2e9835b03260e94148802129ae0ce411f824f8e8a48aa114c5bd0932093c261829100420e4ca52812f0f2a174c3e5822925ae4b8c12b42298ce2130c1ad8193052200843ca85d3049e0e942308393294a04bc1f4859129ae0ce410f9517120e48ac0fe83c50451118614880210726093ca52811709861e542e98591032619c40b38523256e1184a8685c7114620542d285c7114a) (ReplayFast.packedGroup 6 0xdc2de8015033a0424148802103420d6ca3a8007074a01843ed80130e2e14a41488021006e16f400a81a128ea0674084800706b60e9403087db00261c5c2cd80a9011200742e388a122b609b407e813a8027162c25385b5041255cc22487570e9e004c23583b880c302a4084875505760af201bc5bd002a067405481a106b60e94a3a803705220084044809b00c1022614192d329d2087426f80b880c3005401b85bd03421f2c07380890e2e00742cd85c7114222948ad881101fa0054222813c803b166c00e85c31142228c8ad915f00c2047c06c40898b7a00540ce80a903420e943e5835b052200841ca85b50116022445995fb22ce4da49b895ea811304b405480a3011204a2096c08f0cfe57ea044c5b5072a4cec09f92a701121474afd81df0f8206cc11d41298b6a0e5412b82530f820ce4a74823b020a57ec1f294a30a39039e01b85bd002a06843e5853d0116039c2d085c71142456c07ec2790ef9039e2de8015006e14f40d087cb011609e41368b668117005400e85c71142228c8ad915f00c2168406c808b030a0dec6d68bd5038e308a045c0c502fa2f740458c5681b316841a18c19018a0602030cb530ab22cfa01bc0150b7a0684148802100c216f400394750bce0874141838706b64bcc00a819d01521f6c2c88309025a53a40c580370d9a4cac12b4061874a16f43ed812d0e2e005409c95b50a7a0a44010838706b6067405480370112018406c812903be03f407384991901036600a82910042095c12980770da64b5c8c78339285a072c9f180ef097a1ce41d08b4f18360364632413f80e21a848e394e8825b04b40bc8037852200842de800702ca02a400a91fd01a6026c01b40d3870e0d6c1848c6d0642242204dc0d304da203a01bc0a911660a440108387002a00dc04d93710be2194c0e5850d2c96171c4509155027e063c5a6413fa2b64764b2a4037815222cc1488021070e00541d2813f006e09520c7cb5911b22d4a09fc0bb0da6093496b8a150b8e22848d7964b027e12142a38c7d23b222ac5a2418b835a53a42fb81df020905e600a92ca827f171c450915522b638642b7813f0cde1c3209fcbb711562e3a09ecdad04e62d72096c5bd0fb60a44010838706b604b40f386bf06ea0e94a55412d8b7a005409682830612080c0ce412d874a04b209dc27916cd04b62de87db0e9a1d4c1488021070e00540ce80a9039604b4044813d0276233c01b94ae827b496c12b81df004904ee2de829100420e1ca3a87db0e9a1d4c003835b002a49c491e849907ca1474291842f08422434286824b068a3154153813b101203145aa413b827604f409f814b81b6416a09ec0db20c904ee0a581452112423c8438f9b210504b62de8015052200841c3819d006e5372093c2831212000415c411ba0ae406c27d9048820700949d640ed80e24b82073c43b08da10f200ac0150381037e85c84fb224d025e37888ec8113535c01bc339040500560768037012e16f40d180ed006e12a404b8283002a0a4401087f3011213b41c981670b7a0d6c1d292f329ee037c07387450855037e1ad82830522008406f802f0bce08743a2802881cf0a0c29f848d01ce53a4014844b281a1c44a4f40e785060714a8a874f00b2077408d40df891a0f04a6a9402806f03b400a808909da0a4401083930b7a00dc0c980e70f160c4405180cd0442049a01bc5bd034603b42c584b3002a0a4401087f3011213b41c9835b0f9e1f541d287872c3a438c08180cd030e10ac08583cd038a0a6409d8037237e4a1401c87450ac20caca0181b308f2476c26a871b027900de27685bd0a7e00dc38d812c806f13b42de853f0522008414c87870faa1c8c349822502f2141c21c933307ea037c08a8037222e448427d90b282f3148c2768787074a0d6c2cd866104aa107419c81d127c6007439c85c3114620548af87a308bd04ee1e68291004216f4246872109aa14fc13b808f2bf6171c44c963111461ce462194c11579040e3c390e3074a0a4401085bd020604ec29f8277011e05e426a813c82f30d6c38a925b04ae0ce410f86532bf2016209ed5fb2566310209dc58b0782046c283812908721c6c33a812d8ce6182a094c0672666535c997832a8237095c1298299043a1482081c7d506b60a4401085bd091a1c8438c84d50a7e023c92d85c72bf60ce419188a281db0a440108103019a032c04484ed2b6a16f429e80150726059c0c3811b06ca02a4082819308561784076878b25e6158426d812d049204a426e92ad027604f43ef82f90d6a1c8c31395e8827b1f1c35c94a911ce1c8a09dc48d0e4211b413b96312bee3102094c2910042040c06680cb023602a40c9801506ca178408287f30afd046e08181870522008404484ed02ce16f40d183a502360a0c2e592812d92135a08dc2910042040c2de81a3074a00543ea87cf030e02243f984ed2b6a16f429e81290279040e08182910042022427685bd002a039e05180a906ca1fcc1c9819301ce11cc3ef94a90ea61d3414c825904ae0ce401286b303be0c4408294e881cf064c3c580a30152164c1b2839302ce062c23f80e725e6046c096825700e2041401480e90ad60aac3918471214a0ada096c6f30de21c443dc87de8237028c05485930e32095c038811b0051040e00a829100421fcc04484ed0b7a068c1ad87cf074a)) (q (ReplayFast.packedGroup 6 0x2e400480d904de333206cc1c101d60a441a981d7018e0c0c2dc857302ca1e5c2de84a711ae112c06c85230a6a175c23980cd027e1ce43d382f711ea10346cd40eb85220d4c0eb80c702ca03ac1348d2681d70c0c2dc835303821e5c25384d311ae03ac225839b01b2215c29195b6818f16e42b981c10b26059401087971b96129c26988d71b86073c22586310306228c452915f10221e9c39c94e1236613846da80ef0a461bea049c07d0b7206940eb83530ae601ec0e0829100421e5c2de86a30b3614a401888a1114622948d7888b22be20443d487a70d261ce40638303043203f405c8765012609bc0568ccc8127164c0b28157012615ac24d84ab0a02045c054833281fb09bc26540c78042070435185290b7216f46e580c701721d946e180fd02ae040408381cf0856224a07ec0210d46166c2c981650f2e16f40568093195215ac07e849b099a13f41ed8db4818f008468286a30a52166c0e085bd1b86031c6da826b1baa13340ba8092834b01ec0108dd9038202b41378ce2827f129c0c1880c81b3059c2da879711ae060c2aa80d9237d03ae1b995b881b303bc39c84e6818f031c0d2407d80424b9203dd5cd004300143e5802100f6004414285290b8e228c0f28d7d015a517c575407b8f96036400280210f9e064c03d807d19221a9c82c8ae481b31f2c010813f01d600143e780d9192104fe01087cf000a35da075c0051af9036631e813e80fb00146b38ae927fa323a03dc00515da324c9fe8d6a80431f2c03e81e5032600842dc816705220e2c3cb80d906ba19c410b8477024a14a42e388a322be083c2b9835303ae1e9c59087390156029403d80eb0a0655ca03dc28900f5083e0c9820e81b307943e780d9050a08fc1268b330496167458c423f967205560aa8ce281b3166c0928b3301b259dc56740d98a52171c451881508bd0266a448131074a026203ec7cb00fa19c409281e501b215cc01888a3015a08fc1dd8b1881b301f4338812503ca02b459c407d8f9e01f412780d90c7a09e45f2424f99c609b463d407da5961f3c1278285178e16d40b281e50f9e1e5c2d082630ae6075c2e28e2b1c76228406280e711ae46bc1bd8441090a01f46d642638f9e396a127c5290b8e1f3c5e3811f0a522294408888d18e9092eb3b824d159d08fe5e5945f1561048610b8eca80431f2c0f287cf004200d40c9823f049619c4142824d02422b6a126c1d72832205440e88a311ee08dc1268897106e203c1598cb2849b38ec1598dee8497008401a81930f9e0494599826b15b508fe0108193006a2ce42ba9419102a228c8a68e30841f049459c4021841e09940108d7d0ae61ca45c3420f847e004414281e5049602b4107424b80220a1429485c71142456c5e586871a7908fe3e7824b049a08fc353863d176509362b98d39178e0dfc0738e2a84971f3c2a18d3c847f2da41728c88841f15cc092820e847b205c40888588477019409b41b98e7206e2114c2cf0ad506e61a781b9060a0a7a110c21f0a9d07160e28dda843f03d407c8afe84330c0c1b985e8841f2ac40648ada84132ac41d98b3a840713dc6e141fd8d760c6a0efc38d077d07461ad834a838f0ce418c41c589da1cba0dac5ab098d06ceb148504835b56d4200418f8a46100a0b4c169055d062e0b3860682fb0994675402185220082075c0eb043105e619c84e482e315bc42e416b865e0cda0adccc50e0233920aad3fd1c6104fe5c28b810d4e2e2209ec48d0e6d04ee9fc8170825b42ec89a84f1225504a666893fd1c390426012869082074d4c5d940fd9baa59dc6ec40e7818a101a06ccbb317962da43538bc681a701aca79408b81162f92025c16b009502e62dc851e8117500456440618ae615d459c4015841e08348274005802a16f40d0800505220b9c0104005800a0702029c5bd0ad900de1c681db09b9001e0ee84dc800b00dc00380610ae605e400285290a6208ac3e7805311be13d4b1a4053802a014c045810929fa1c046f0408b8e022372029c70b091a0d62002c17900c215cc0038291004200142d085c31142228c8af8053061254cc3e78ce52c9a1ce40ba866480a70184002800700a615ccb3487cf1b61014e2b996690e02366a002c179000a0a0c18494eb000e1f3c00a8bcd000e0a44010800506120a0c0bc80a902ca01842b9835b002a16f42cf85c31146457c5b4964d0e72199409383f90682087401480d3279a53bc2fe92c70e3214f46404005800e00540298005096601842b98291002a167c2e188a322be2da44b18b9506ae59341be81bb17664eec75a86190d2e1b842684005800e005400280538f9e2f32002c0610ae6001c148802108a21c1400a87b10b3e170c45188a7114a457c43888110abe2ee45b48963177e2e541ab964d06fa06ec39c93bb1d6a1a4c34b86d30c821d9400285791176022c5d0808101721304205826d00a502e60aa815a81170e1c24687230cea19cc0814061800e1f540bc80610a5214b4044822b09ea3902030c00700c205e404582910042171c18487cf0faa2284a998e6081171f3c3ea808b1c82042411e822b29fa0224a7e80b90e92456c6f888a1046d02e66d984231b39022e2b7852d0faa59a46d987011c6102262988df080c3001c3ea8015179500de2de80150341001e00381c0803b172437c401398aa31f406b8b54800f) (q (ReplayFast.packedGroup 6 0x14c2cf83770cda2414429885510ae45548af887927961824320808d0ae63ed4a4986310d06186439e8a4d05a102360048027002202b400d80530b3e19b442b88790c123902029c00900a6075c1378cd080a700241378ce68037002401380110036167c336885310ae455443c93cb0eca014c054808d045603ac05182972b22148c2e3408d8022116c00d40538022002401380ad00a609bc40740538022040400dc009004e039c00883990b7a023400d82952c6a02f40d0401b8012009c073836d29521ce4029801111be006c05ec5c70012009c073808d06da52a439c800b015a00441a38303114622b442087fd073602f418e9489053a033407780f280370c0c0048bbb0eb203e400d408d86da002401380e729521ce400580ad00220e642de822b0a52031c05482bb0e960a64356808d0342028c2e3800b07260d1c18188a3115a21043fe839b017a0c7423f81dd053a095c12a80ef08560ce49dc40c78012031c72140fd8b6e17ac27140eb90d20042073c011073203aa06cc27b18f102f6002800905a902361b6808c80a71494008c01100fa002401380ad020d00460048027002215cc02980ad02b61c041368c5480230044049c009004e01f43ea80ad049d008e2cf85c3114245548ad8793004605841c18fb1291a543c9ee8f2b035602f408c86410d06058a008c0110a5219c40498cdf04da31d2049c0d900fa0044294822b032619c402980e70a62002401380930e162e545b482fb0502040c1a788f90191024e004802701ae366c66280931bc1039e06c801100fa002401385290456064c338853100a6002c18a80d701fa33146f08c55107e53f4a7080ef0371004603e81930022014c5e383831f6238aa008c0110b8e22848aa807d00a6064c15a85c71142456c06b87491b35004606c80e700160024013805300fa171c45080fd0022041e0c981af103503f68aa915b291a543c9ee8f2b0176045c369876501461d1c0de80f38bf20ea2073c05300fa00240138193045602b41da821a81b303642968e3b00fa064c29680532b8a035c70c40d980fa064c06c80531772167c0b88b5481b3014c1c18fb11c32167c0b88c54819353f4abe94e080fb002401380ad063d014e03e805301b21a6c0c9800903ae03245e683530ae600240138e330c620314451915f0f4e1ce4a708df32c6a043a06cc5730012064c5e683bb1c6501f603e805300121f547304093a9c253f41a782fb05021d2439c957a80fb002472e800904f231f203dc217071a12d414c8035842e0e3425a868103ba23a41628232801701ec03e8d21001619c43bd400b801600d403e807b024a2b6a03dc00b032601f4005803501b203cc3368855102a506456d80d900f603cc00580350cda215c43c859f00fa024c2e2407b81b2167c03d80eb0012009c03e800b006a19c43518bd70cda215c43c86091a4e0a5417685c681b301f406c407b80f6039c005803508b62f5a079c07d1a09039e0048027015a06ca03ec0e70e0e01f407e87d501e6041c29482850ce214c4004802708322c6411c8e30820f03cc00580e70e0e00d42cf8b19024a4ffc3388cc481fb039c0798707163213e471540f38016064c03ec0e70e0e002c01a80f300fa370a079c0eb01ce1c1c0048027001600d407980fd0a4614a4298822b020e370c1a3866d10aa457c7188de10ae604f2083c2951bc103f6073800b006a03f4080d6670cd903f622380e681e7039c38388dd01ce1c1c2cf800b006a03f427480f30b8503f607580e70e0e0024013859f001600d41b694a90e7203f433881010c12331412f8dbe8203002c01a80e70e0e03f433888ad0ffa19b45eb40fd818e3862079c8a1115a45543fe937d0cda20f2073c00b006a002401380f30f3a075c07380fd0ce20a14080810728320acc40a88a3046e18c46f24107801209845684101801204a459240fd8012049459d40e78016064c07340f38012002c01a80e7032603f43ea8b3d024a19c407940fd8016039c0c98035001203f4338838081fb0024092826b166d03ce67393fd1c69039e079800901cd03ce005803500a6113407940eb8012084a073c671036503260048e42818f03e41d040538012376a005c05300162de2029c00b0ab603ac005d2cb00a6002c06383831a7a15cc0738d20818f002c06c40938ae634f2005c0c70ce208ac343915b114220848af800b00a6024c00480c9056208dc07e857302b6593444a8de081fb1a1c8ad88a101920ac471840c9801203243188e328193002473040c780f6014c064857304c2338a049c053018e024c25087011a3209940eb8d228127014c0638707012603f42b988dd2b7503f6004854481271a1c8ad88a10125031e00480c704ca35040eb8d2a818f0024343915b1142024c72286311c39014e02980c716f203f4063855a81fb031c075c0091799031e0638d3901d6031c1d540eb818e03660048d3e818f031c38392f71c55031e0048e5d0d0e20943fc80c30b421ca42a395471c6600260028008804309bc64840098042002413a8c10817317f428d4021804200246a940938b42182203ecb191a4215d442d4009804216f40d181c100121f1c03e80ad045e09ec03ec0090f8e00846ea815900f702b40e0401b8ade0d1c304801b11460c74420829c80130a4403d81a506a6075c03e8093018e00842de801101d6) (ReplayFast.packedGroup 6 0x43fc1fd9034839f14cc2349599275d07060be8269038103de07b81ce85770d2424a839a84072e741018d0485730c1c6ea42b7a15a40d40a3910484170454105959320590ad61fe92b308120ffc894429d853a30c2159c4dd0cf50abe15f828306210aae3649102854f13bc27890be837f161c18b409186c606fc048429f860e0bfc6c3429d860e0bf46104297a61201cca01423d9a421b5469f4113894e12bc089414f808a492a078c0f5047a2e62075c01b03260552036c06d072e05440a7900680db405c857814d210900768e8801c809f013c349833f065a05940b383871f5a06742ef87d90fa2039c006806d04aa03ac8c780830f8503ae0b2963c81cf0ec419f832d009e1a4ca48400981e2039c004885101d50a56079871d020d0a361ae947a850f04a417d80fc830b456c2a4818484cb002c0de411f823e058a003c38d0f02001a002c005163d098e00284be80bf001402f425f800a560a127c0051b0909360028d00849700146434245800a2dd211fc0051ca908e60028dfa846f0014705422f800a33d2115c0051b19086e0028daa8433001471c4213800a2e92107c005172108260028b8283cb001464641d7800a35720e7c0051add07060028d4e837b00146b941bb800a35d20dcc005193506ce0028cda835f00145b241ab800a33020d2c0051969063e0028cd8830700146064171800a2fe20b7c00517c5058e0028b5082b700146164159800a31c20abc00515cd05560028b30827f0014639413d800a317209dc005158904be0028c48825300146cb4125800a314208cc0051a25045e0028ad6821f001468e4107800a34da081c0051ca504060028bae81fb00146b240f3800a389a078c0051c1903ae0028e5881cf001466e40cf800a37b2064d26907ca10d2063c47f22f502f61bb846e80f71a4c35b804f00f502e63bf80b881530a64012c02504b1028e3cc879b00b1026e31486788127001472b408b848a05ba044c00526cd01f622e818f2c2e0c02030c0051ba100c60028ca6804f001463740238e3654da010c70f2a6d006e0028bc4802300146d4400b800a1fea004ce29000b00140108023094a00240108c908013009c030800900220084018801b00161f5424e867109621bac07886bd1712014c6a24009804e00c400d87d5004200240308d80804f004401080310036002c3ea849d0ce2002457780270dd603c435e8aa915c2014e46680288037008403e859f00a6022400d93fb191d006e04480530036008482c8c908113014c030801a80a70084008805315d101f600d8021002200245778d7b20b23254030c6710a52039a00dc021003635e413c8c128037006c2cf8023004201849fd8c9080c300c400d859f004615d40108011001616f433881c1011a14a419a85c30c2a3ad200dc0210035014e13c8ab6804700840088aea80430084011852300a615d4030859f038214a433882850136162c2538155069a184a030c0530012237cb1a852903820a141598e6080a7148c0088597018e14a42cf867103822b3c1a78061167214c4b3b8b071666123458c87f70e6d0086018802300421f54029857500fa167c9fc941880fb0d4400488df2c6a14a40e0867100f9014e0088597018e14a433881c116562b3c1a78531160e2bdc14082fb019e20fc064402180620d843ca80230a4602242cf80530ce2022c0e085910126026c15d802081274fecb27408b80a600c41b087950046148c00885970b1a070415d8b2b0043129c0108167026216dc2b592a908921e043bc40898046002404988df2c6a028c1a88529038201f603e859d1c6501f62ba807d29fa03bc09d407d80124fec66b40538a52008e054859f011202a402980bd011601f42cf80eb0ae6170c45181c106a6457c3d38739050a538439e873f114a20440dd800b00620e1c259801115ee008c58382fb2c32045ca81810e80fb02f404580a901d615cc2cf85c311424554008807c81d7004459c408b906e022a073c67107ba3b12045c0e70ae600c4049859f0b86228c008835303761a4c450915b01d62b3c40a826d0115008e2cf85c31142456c00880090412008c55840eb8012009c008800b0ce22334014820881cf004405e8b38818f002459d40bd8152167c05e8031011200443ea80c70ae2033e1be859f22aa1ef459986d51631031e0088af6817b02a42cf808900621f5401880bd00222ccc0088273159d02f600580110b7a02340e040a9906e024a051c1250ce1024e0048011167502363ca819d0053059c1c6821706ba0d1405580a5051210ac067802880fb3bc457b405380a6167c03e80898aea1fac2e1407d8b8e229440880111642004407c88591591014e31b80110012142a018c0112b99008696580118062002401380ad0022001401040318062064c03e4031800a00445c385bd2b16004400280310112024c02940898ae61c046b44053806200440028b87002200146bb80d71ad100c60088005003700246bf40118012009c008830300a603ac051808d0b3e0ddc336885310aa215c8aa915f10f24f2c3b2801b0ae617a4a4980310a461ce41159591094e04bc0de92d880370044046866d10ae21e42cf885322aa4f2c3b28009004e03ac05180530036116c11580fd0112171a046c009004e02b400880090fcd014e00d800b0012009c07380ad0e0a00441a38303046a)))) (q (q (ReplayFast.packedGroup 6 0xc409e815b02b2085c13d81fd0205067e2ef807c82870f241e0926a8217160c16b9160800f04c40039489019603342db85830a664ebc0a182c10c1a10ac085940e82f330c405b805b04f605e4018818d8442040a0bcc26f016e016c15a838f02ce06345f28217032a2b243348179182106363e68c7c82f345ac1b1935f025b0904466411b832a033a02dc05b0bbe025a06fc8772a95033e55d82791601025e00580310346029c01881a306d209340d08097031a016c05681cd092d025e1268031042e016c005819f0342068c1c9834306d2535c12c855d0b720d1400c800d02f20a3c11987132321016e02d824d0062085c04b824f0341025e02d829f26ba016c00583471062033c1ea405b8622016a04ac11b20e9018e09680df09e613bc85a405b80b602dc0e285af012a14dc0fa8325255a018c032809700d208c20e2c5af03ea4ab404582e1042e018c1a18321038907d604a83350a6e0c4415b81f4866b0c4402dc32500b50ade41882b680b71a8c14a805a864b0c441a68349072a0c9410b834f039e1a8c0fa829521fe4e1c85684f106690d3e1a681f5012a14dc1889387056d0d361928349072a085c9ae94ae86931f3417041c586220a54836405b8f0e443402d827503890cfe0ba806c812b025414f834901020a54a834095811e0d240fa833f012a4c3c2ee8311106201b21a4c5df06910d2e6e5827518c10d26249833f867e0d1e92e8030867f0cfc15a4343872653740c8433f852a023c2478311010240d219ac5dd22090ad615a8c7504ea375215ac27b04f230c2127c393056a0644a5785b30016093c185891883eb0c4414a8918816f11f413a80b6823741cc278906681ef07d407b811a86430c8413d827506690c8619b80c506422e6a19bcc2904f2370219acc53018a2d4a199cacf04da04ea196cc0104f61f4c6bb43298fa60c62192c7cd01150b8635282e0864730bc61486d51869016e02d8c20864309e45a34319863209ec13a8c5e8633372413c8c2a819f05d40674317832e035218ac17527cd0aae33582ab220213ec88942ab89e20aaa186d17d295d070e2c181c285c30c34170826b17dd0c361708c2e86130fd4812430187ea0f7a04cc40501310bfe295809885ef0ffc04c42bf87f6026215cc3f701310a9e15382f6839f476c15f40b98b6a02e20e3c5af039d062619481c68137194c04d417f86f205fa0bcc33102f1015e0518620808f011c02b8188856f0ae415b42f984c2095429b8533079d0a9e15390bd09f644fa17bd0b7225a13cc89742e78d1e15aa061c5df04c10276061809d1681030e06180c517e902060408098828704ac937406d80da050a0a0c65f00ea1972036c14100d90b8613a82e084d302640f48313011e09a2170c27904ce340a11ec29522d607a20a3c23d0dae115a0a1c06d0aca050c0a3900885730b840a8850e8293197c329825480fb01f421f8098828b0ae463a4141828205240a2900c85c341340a49018857f141c458825285370f6c04c427384e609e40b742938faa0afc13681b280a705b40ce87d504ca014c083823f2a5a204c8aa80f326fa1f3c049427f8f9e027a086c7cf00a6027a02ac8cd2ae208ca029c16706ba0e1413280f5001605b410b87d500aa0b540298241119a08cc0868345036e01fc13f829b0b020562120c2170d6e01ec0658292821b085c1ae88cd04660e9c686956300860904086900880a71af402941bb8f9e06ea15dc39323b60bdc13b82c11d0d0ad61c9883129b90a7e005830c853b004417d81bc852b0a7c14e42918e2a095a042c0850131098621e82b50131095621c847b0131055e1cf83a30689033eab1956e8133026412a8db48133033c04c87d91bdd026606780990fae37c204cc0cf0132065c5d04099813237cc06792f71a1e0984a98815684c3033c659905902ad026604c8def019e1f4413d8db482af066458340f7a06613cc80a4005800a03dc0ab425584ea31020dac443036909261bb82ba822f0f4cb3f83d081331f340674029871612240c7835d0036059c2dc8029022e092404c84770c720642014c1030f2e548c0838029046d09461ae953925aa188c17c408d811a52220e4c7d904c5070609d8267022d06be0d78261048903fe11f81c90206068c01881a104a2070407f81bc8383002c0e042518522165430180a704a24dcc1b84251815a1f1c04f40c9887e0324956409f846e0a540494089813e0d12018c0890061079e0d78193159d072608187d5047d06c6410882310920b348a18324816b0dec0b0884b042a54fa046c3610faa013c1c688ff074a0b8425a80b5011a0e9c44181b103ba094412a40b586c223fc1d282e10faa02d43ea88ff074a0d84027879505c224240e481e685c30ce4a7141c986c24d340e491310b22125c1ea41e7a9aa143401340b5871a4b5c12a81dd28e2480431181e70169092604c87cf0f2e059c47f83a50746094490e8249255e0b9a124c24905c10946128932b05dd0bf6221845885f351c425c42d185a231ea17bd1db23b90bce2fa969285db094c1f0825685cf0e1c12a80550a290b969ea818e85ab06f4182802685a331843a08c10859f024c3e78102857f05640b7813b084e04ba150c38d05e5088615081a2843f088410f8ae2857b0af415f90a1028e408a15fc14902a2404a15ed0a7219a05148134269a1f6) (ReplayFast.packedGroup 6 0x14c08187db00aa001418d8217011902f6135810280a700ac0c9815500a60186013826d031d0156015819302aa1a4c02a8061017a0b2202ac05501bf09cc08140558d26002c015819302aa014c08181e3032609e402a408d84f205c2002c0d90346064c0aa800b04ca001406f80ef011a1c5c0d680fb04310236074808d047d03be074800b04c6064c0888005011a06b429e83a505aa4252046c1030f96064c046826b020d03a603080d902aa002c00280df8f3a098ca2240dd815a0242044c08905cd03660c98006817b02f40aa40cf864e49ca04cc099223a410417b91168133033c04c82bf224d033e82382b9209903162f880c5002e4772066c2af0625032e2d7933b0c0212da044c0890ad503162f983cb089d03066268c7b18fa2f941248c30817b03d413240b58aee17940f540918012124a030c70501fd01560978125030604ec0e295aa806b0574585815504ca3dec0798819053a21dc02a86932a9608da004c0610e3212342488009034606740ae8035021a02441494035866607041ae9275019600d2004c719091a124405a87d5017a064c0b687cf001203041c180c504da06cc0d581a52466207c17240c582de05640978851024902f6066827e816b124404fc0070341025e1c6812080c301842488399012d0186248809f0e0a03fc38c848d00c202f405a81290456110c062822f019a096c0dc40c5892202d4094809f00c2064c107848d045606d437387cf043502d604f806103261244005870501fe1c6424680b501fa075c10480c50b56536c410882510ea1fe4a0f93ab03ca03340be86e7037502d605e809f00c2064c0b684910e0a03fc3c88719091a0d4c14082fb016a033c06c838701ba084c0f3844304b503760b0811d29b60dec0d840d98f2206bca6d817f10420464414824a819f018438c809f019a124417d82810e0a03fc1a981930f22006c0bf8106819b064c06c40b5891a124417d82810e0a03fc1a980bd013e01840c9800b0f2208e408080cd021e15f41c380b5297902f624880cf017a03ca067c491002102f6248800b037a027c030819309221c1407f879d017a0a1400d82fb0502048c16740c18182033c06cc387024102f624882fb0e0a03fc04f80610f3a02f2067c16304da079a05ec73903261244005801b0392009c2d5811d06f6104c03f80ef02a501862488060813f12440d180cf071205ec248848d0f9e1c1407f871f017a027a067c491033903363c8812901fa0a1c140835302fd0306122826702c502fe00d8093046e03cc22184d8817b2c2c0ae800b04ca0a74075809106ba085c02a409181e608dc428818e808f03a4a634039871a085c80f40318c860c7a003c03104ea09b4654803100fe09d40158007096602dc02d838f02ce065401c80cf0fa604b4582916b02222b8c10f87410fa612cc3688217118a404201cc03104f209d401580b7008e024405e8dd70b0e062c1b58038817b1f4c6ec4091808e00ac05b8195006209d40b3805b01221f4c0968dc522d6071c33b8d5481231a4c023803104f209d405b816700b6375c3ca86c522d6383c6bb95ab1032037c19b4047816e001c0b3805b1e06207447b8091008e45aa048c007006209d4aac8d52808f4ecc466403983121eba018cc3104de2f9413d802b016e059c02d8217032a00c4141861722d6062c0968c77158e051405e80d8806300ac0ca827b000e12cc0e98031158e35dc2bd83032ab231dc3e4866701b100c60ca87cd0fa600c45658acd058e2ada018cc110fa6556463d402b806202dc02d802b02b609ec0c6402b84ea0182003c17904ea01841a580b703ba085c0c385b302f2016c00382bb005604c41af402b80b602dc015808f00fe065413a86a305fe073457e80f11a9500ae0b3802f22d5001e0bc807f0b0602dc0ca81870f3a016c29c802b291204c42978007019a042c0f48313265e011c0a182bd0676081415690388057016c05b818703ba14e40bc807f0b06085c3c885b304f209d41c781670d46073c0fa85a30122286c08d815f0b0200ac01c827d1c1e307c22194691026206440e88030d2621dc47b849b119a0bf4457856b076e1ce42aa40398b02057c29c8583032a1e743c885b3071e059c2458e0f183e110c40988191006201c43b849b01ba0bf428480bb076e23340c892c322d61d72015c58102be168c3c8802b0072122c7078c1f0886204c40c8803100e21dc25180dd2a960bf406080bf0d3e219c1844039879214e401c8436812314e40ca8217071e12440fe809103d205ac1e480ab1a1a10da0b5d597117a49ac48c412d871e0cbc3cc812c8123059c254916b012205aa0fec217071e059c189861d06c64d7c12041f584ea370a0eec17904da09d465441cd853609dc82385db2091061e0bc826d04ea061c04587d31955061e0bc8275030e37620e3c6930d7a36f476b81c5a282552a0c3c0b7042e016c1c781670f2a0ca43e9818b0f920dac18d916b05160bd436088830aae07748ed81870d02071c47782ee82f302dc02d816702f207140e68c2b18661e540ca8abb03ea085c3e9818b0f9245ac18d956b186a0cb43608c2706a2155c76b80bb10260cdc19183ea83eb1f4c04541cd82f207140e687d318f5073613d81c502f202dc0b3808b063231dc10b81950f2a1f2418d8ac7047a036436283770ec2383a0e2c179016e)) (q (ReplayFast.packedGroup 6 0xe9402a408d81be1f7405a819a80934d1c016803501220232016c071006a024405580a50c0a103c1e1841108ce00b40018507041500b6061950507ca028c43f4003806a01c400080c9078a3cfc23380a50006030c1f2887e8007032479f8227006a036c001884305520f141e1802d0002039c04c88b101da02b402440ed8142115404b86fe81cf029405683e7241217641ce804980920c42064c03501b6024406483e700be4ccc03e40c9806a024406d805f0191035e03880d681b702440388651082218a402c80d794de1722001c03500be000c048807d005a285204cc0590546072a01ac05f01ae0264047803481af194433e862900a64cf48e688d281334c2430291cd00a602140fc408d80be01f2036c4370131015618a806c808f376c06b8dc2808302846e1827518a900be06180bf005e107c28b851d0126011a017c0bf018600bc21b80c70a2e12bc00d92530142025c37f808d082900be06d80bf0186015428d801b00da0104017405581260f942088055017a471ca07405581260f9407380a12122194404f80ed0036471c94981352392007c05781fb02ae089c195800b2a5e0152076c0930036081a06ec4ad01b903a68e0940d0165002603e800904c1038e11280dc818b02640a7826081071e1c32a87830e660ba2027c0d506ba0e1c02782171d96020c96a95388107085c1c3808325aa187202ac111013a074c1689060809306a40cd4033871a0bb2017c4a701c9003e004924b04c10026007800923c1003e01983ed005e129c06180bd00aa15ac06283d3009200340074033a1b20f3c01983d10be2075413040e1814219fa06ec05905320422007c0bd01ba01540078730800b1bb400240df837e001206ec1c30009036e18b800481a3050400240cba4f20012063c4690009030e2d78004817f14dc00240bd8b06001205dc7d3000902c63e68004814f16cc00240a18fb2001204fc7d70009025e3e880048127065c00240918916001203dc5cf000901e62c4800480e3161400240239162141c12b401d800a1614326801c804317540024019800a05940ca821706d2006c010801900e24ab401180ad014e227403c838d05120d142b182d303d200147748e89029a17747ba4079800a4b8418581390be20cfc2ed814907a614e41eb4071800a008403380710036076c18581950bba01aa00cc0050042006c0ca8019015a029c953807900f6076c038830b00d614dc2ed811704d101ee0028079113a23f425792e1019617c432985db05f101e699d807511f9006600280210032003403a807105e2044c29984b68033227400c80e301c212ea035d31700d90086010801b00b5018600285af0b12059425b80eb0ad501768d0825680571a8c09c8787055500860108169071a059410b80b100562274035849e8057008400d831302d2227401c80050bba0cfa010c005071a006c1b48217032a029c050831300ba1a0403d802104a608cc9ae80d1018e210c19f806f0055017600d83130142029c3ee805d0bfa1dc202ec00506d2008c0b281950036029c18987dd08ee085c1c684b500ba0bbc02f806d1166145412e405f8bba001202ec005051216c495a841705c6484c2ef85dd075a19fc13040538bbe001201ac19f000900a600285dd01860012013c8c30009008e002801b032a4c5a00dc1990009004695e8300801707b4106820080130034925400580c2009c04f87cf00120014013809f28ea06740058011020e099c029816280230e141ae8097042e05cc37884b507e1002e04f8009000a06741c2947506ba002c01380ad01aa56740488097042e1bc425a88b324c60b1414c806f2a7208cc31a82548013009c04f800b061e1f3c014819d00120a741ae8035002201741c3821700360484011830d023a1bc450a80ed202d01761338106806b00d401482dc806b004404f80270e0a002c01481bd05020a7411183990036024c079823704be047490d861f104602fc424883b059900a604f800b053a009c38280ff0f220d740c9838904ca05541a8952d02be1604049801110261e841be8281036e212c10a828d0069009e0818279004d00260cc802900fe02f4142800b030605640c9816300be169c06d81811042457c02e808100f20374004810304e6556c056812e80f34e1c1d2805d00f20cfa02fc199005201fc05e82850326047a02ec1990052020403f80bd050a002c0c1815900be149c09e402980ba066405e800b01d200a413186d109d5017606f80e90332064c05e85230176002c16a807f02c6060c0ac813d01f2557c7b4805d063a06144754029833200a2074c0df0a6a020206fc0df02ea4e1c07440eb80de468206fc0df033203740ba85f901d204cc1d4809081d301e41d2806c81bf037c4188199001601e4187833e81bf01e41d280df02ea036c463906e81bf0e940ba814d02a2052a06ec079190205d447040918122125a014c027005209e406e8102805303a401480de81d305b407540bd8fae1f5408187cb02da03ac07980d7012502360a3842480ab3f0c7e4928f1d2d00ae2ed825480530664014802b1042024c1f980f280571f5411f8091102a00ac0304053824a0ac409f402b815a3a0c0aa40298f9a05ec3e781a0800b001401587cf005202f40834029800a00ac0c981550f9608d43e78103047e4164014400580a6040c1398053017a) (q (ReplayFast.packedGroup 6 0x27c72d4011812e003e0cd800d8002002400d8dd48013003400d8b9d001e00443cb800d003609ac682800900b50046000800d0036022a007c00d0036011a006c19b012e09e4009400982ca0022005c00107e60ac44108d39102a54c48a38cde801345ac00c4005800231d2001c0411c5500060508001000e066a000c01d0002023c001800500be00340298009001e01b48e6806f05210016000808f003a014c02f800923c20312000c05b02ee005c00f82df0006002c0028011002a04ac289807907c602fc061838d017600740b280b100a64ab4044879906820004051867500fa08441e395d1024e22740f480c0803f000c00580050022005405f80d9255a01aa00bc003001600140088015017e0e3406c8017242a14449408339067a018412940178006002c0028011002a030c1c6801d00f2059417582b303be0cf42898229093d005628391bd1182077a008c0050016000c058807307ce01d41f2802300b60e3404182b2800b002c00e8165000602c41888313071a0d9414192f3000a005c03983e707ca00dc2278024800b000c06c801d00160c441898365002202fc1c69263002a087402582530ac60b6416d8004802b0364931800b00060074188831306ca00441f18079071a059414192f300a60414227805f00f623f4059804303fe007c0664011871a0054008401f8cea48bc0544015ad7a0b2c09b82d904a6007c10b80b28017002c00e80d90006014c010805f004e01b4130838d0e2a00a4022801503b601dcab49276802b000c06c801d0016017c013838d00a60084130871500da03a48fe801480535af416580e88043017c00180210e2a3b3c956402181b2002c013951f047645f400e80030162014c40292a7010e005c01086ef0de2113c150802580f60092013c0b10051009603c816505e6015a010cecf0005002e02980bf004209840058434804302fc06180d900f2059400186730cea1c6c38a80a3004a15ac28c802101a6432c02e400b817e030c00e80b1001600fc2648087256a17c41188003007200c2012c56101b9007605680308007000c04980b6801702f4253803a800707cc016802b01aa017c058802700064ae400e80a1008201240058024805b028423e402b816231f405880a103c1009e058802718fa009c020802b00821c745fd402b8b322d2a013c0a10162009c36981f316d64e440f0402780be028400e80b1009203540298025004e1b1c836907906220b0c956804d00ce01a4032906b20e60254322830110de20e412181d8804f009402f80a1003a02c402480d5008207cc005c05320da41e418886e70dc20b0c956804d00ce01a4032906b20e60254005402581aa014c0f9897c803b0354029808f003a02140f99004803b035404e8053011e02048024015808a14ea008c38d237646f40e7833904e1002e00881d8800b141c068851a8007000c002805f003a002c012809100da098431383ad28e2005418882e12ad2022a012c053000a017c00182610cfe002e001805f00a600140368261001600943278027018e5842013c05f0016000c00280410e2e0a6c01382ff2091009e0058084804b014c130930700d9002e002805f0006014c130867300da189c23380e3078a009c00e80bb0e2a574404c8025062607a40059661123100a614a83110055009602c822500e21c5403d8691013222d4ae7817501c9007604980a100520094002805f0006024403683c5003a01b431392ef28e200b41d287170556083407b402d80da189ca38813903a20a940464029804a001402f8003012201b41e2801d0c4e00b404983a525de0eb4a38800b1e7e013c93a868b005d0096070801d800a000c014401580fe0244002801d03ee005404d8246803b00140489034800b017c002803d10be029c0128191071e499c19383310126547c04780d9003a000c01980bb006a0c4421a83c124a650d442181ee804b0074047803d000a4ad41e280930006017c21a802505c101261838202807b017c0478003003a00cc01a8805254e10d4050819b015a3cfc2674035803a01440124033800a08b2012c6730cea0122002c005004a00fc001801d011e4a9c04388b308520f0c12b8065053211ac0198257078611ac14c80030a3a0bb41c6918a8067095c35180630066522a002c025007e000c002801d070e023c9538087116610a41e180a108aa095c03281cb08d60bb428e8115040a0a9c43e4025803a023c001800500be10d2002c01d00a2001200ec091011d001601a800500aa4d7412b81a70ca60e340124005a6ba4ab40338257011e19d4002801c806b00d410b803d0c4602ac0679596807b015415188610079015614c846b003900f69ae8256806b00f431480d700b2193432988b304ad00b6977851c800b025c0454003800a00c49a3802d00061432016c005006a024499e8651082200b402486250c4619d4065844b0036024c1d280af01d6536413c8d77060a2462024c071009100b601a84110ca200140488071005a012602c85c90d5219e2016c675011500160018035012201c405580a5005a0124328841b06de032c2a985c90ad2159c02c867501be0014283807526764dec98e80b904a21f72002c41b0122154c99e800500aa02361d2800a80ab037c33a80a5015602443ee80b9062207c2002c625000a19d420d8091267a02b414b9403011a) (ReplayFast.packedGroup 1 0x404980068003000413d800104ea0012000c0010012003c5e3800d1666000c0088e5d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36115 : (runProg 6 (evenMask 217) (s36115,get4 s36115 0) p36115).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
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
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [12] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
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
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h24 h40 h60 h64 h70 h72 h76 h80 h84 h103 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36115 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3363,Z6696,(R u1 Z3 1)⟩,⟨(R u24 Z1000 24),Z4506,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1828,(R Z5341 u84 84),Z1828,Z1828⟩,⟨(R u113 Z2514 113),(R (R Z5799 u60 60) u124 124),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u12 (R u8 Z159 8) 12),Z3688,Z7165,(R u12 (R u8 Z159 8) 12)⟩,⟨(R u29 Z1255 29),Z4703,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z1998 u40 40),Z5420,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R (R Z2680 u84 84) u124 124),Z5976,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z492,Z3884,Z7698,Z492⟩,⟨Z1424,Z5144,Z1424,Z1424⟩,⟨Z2212,Z5537,Z2212,Z2212⟩,⟨(R Z2838 u103 103),Z6238,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4278 u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1568 29),(R Z5239 u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2339 45),Z5652,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3045,Z6524,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3462,Z6793,(R u65 Z29 65)⟩,⟨Z1091,(R (R Z4543 u60 60) u124 124),Z1091,Z1091⟩,⟨Z1855,(R (R (R Z5360 u60 60) u84 84) u124 124),Z1855,Z1855⟩,⟨(R u49 Z2532 49),(R (R (R Z5825 u60 60) u103 103) u124 124),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u70 Z281 70),Z3758,Z7309,(R u70 Z281 70)⟩,⟨Z1335,(R (R Z4728 u60 60) u124 124),Z1335,Z1335⟩,⟨(R u45 Z2095 45),Z5452,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2754,Z6006,Z2754,Z2754⟩⟩,⟨⟨(R u12 Z522 12),Z4163,(R Z7746 u40 40),(R u12 Z522 12)⟩,⟨(R u29 Z1475 29),(R (R Z5175 u60 60) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2241,(R (R (R Z5563 u60 60) u103 103) u124 124),Z2241,Z2241⟩,⟨(R u128 Z2883 128),Z6286,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4322,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u80 Z1644 80),(R (R Z5274 u60 60) u124 124),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u45 Z2386 45),(R (R Z5690 u60 60) u124 124),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3176,Z6556,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3564,(R Z6840 u40 40),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u24 Z1156 24),(R (R Z4611 u60 60) u124 124),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z1871,(R (R (R Z5379 u60 60) u84 84) u124 124),Z1871,Z1871⟩,⟨(R u49 Z2586 49),(R (R Z5850 u60 60) u124 124),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u8 Z307 8),Z3800,Z7390,(R u8 Z307 8)⟩,⟨Z1359,(R Z5081 u84 84),Z1359,Z1359⟩,⟨Z2156,(R Z5483 u103 103),Z2156,Z2156⟩,⟨Z2778,Z6130,Z2778,Z2778⟩⟩,⟨⟨(R u12 Z568 12),Z4196,Z7825,(R u12 Z568 12)⟩,⟨(R u93 Z1497 93),(R Z5194 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2294 u76 76) u124 124),Z5586,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z2965,Z6384,Z2965,Z2965⟩⟩,⟨⟨Z927,Z4376,Z927,Z927⟩,⟨Z1749,Z5301,Z1749,Z1749⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z5728 u103 103),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R u128 Z3242 128),(R Z6601 u40 40),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3635,Z7050,(R u1 Z104 1)⟩,⟨(R u24 (R u8 Z1204 8) 24),(R Z4648 u103 103),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z1953,(R (R (R Z5400 u60 60) u84 84) u124 124),Z1953,Z1953⟩,⟨Z2626,(R (R Z5872 u60 60) u124 124),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z434 65),Z3855,(R Z7543 u40 40),(R u65 Z434 65)⟩,⟨Z1401,Z5115,Z1401,Z1401⟩,⟨Z2183,Z5505,Z2183,Z2183⟩,⟨Z2804,Z6180,Z2804,Z2804⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4240,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1530 93),(R Z5214 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2322 109),(R (R Z5622 u60 60) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2997,Z6432,Z2997,Z2997⟩⟩,⟨⟨Z982,(R Z4437 u103 103),Z982,Z982⟩,⟨Z1791,(R Z5321 u84 84),Z1791,Z1791⟩,⟨(R u49 Z2490 49),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u128 Z3314 128),Z6640,(R u128 Z3314 128),(R u128 Z3314 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3399,Z6753,(R u1 Z16 1)⟩,⟨Z1004,Z4520,Z1004,Z1004⟩,⟨Z1838,(R Z5345 u84 84),Z1838,Z1838⟩,⟨(R u113 Z2518 113),Z5806,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3715,Z7179,(R (R Z189 u72 72) u76 76)⟩,⟨(R u93 Z1292 93),(R (R Z4710 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2003,(R (R Z5428 u60 60) u124 124),Z2003,Z2003⟩,⟨(R u113 Z2714 113),Z5988,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z504,Z4122,(R Z7708 u40 40),Z504⟩,⟨Z1440,Z5155,Z1440,Z1440⟩,⟨Z2222,(R Z5543 u103 103),Z2222,Z2222⟩,⟨(R u24 Z2844 24),Z6252,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u80 Z756 80),(R Z4296 u84 84),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1582 93),Z5245,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2359 109),Z5666,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3049 u124 124),Z6536,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3467,Z6800,(R u65 Z34 65)⟩,⟨Z1128,(R Z4560 u103 103),Z1128,Z1128⟩,⟨Z1859,(R (R Z5365 u84 84) u103 103),Z1859,Z1859⟩,⟨(R u113 Z2552 113),(R Z5831 u103 103),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u70 Z291 70),Z3762,Z7318,(R u70 Z291 70)⟩,⟨Z1344,Z5060,Z1344,Z1344⟩,⟨(R u109 Z2115 109),(R (R Z5461 u60 60) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2763,Z6014,Z2763,Z2763⟩⟩,⟨⟨Z551,Z4175,(R Z7770 u40 40),Z551⟩,⟨(R u93 Z1485 93),Z5179,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u12 Z2249 12),Z5570,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u49 Z2907 49),Z6360,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4332,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5282 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2396 45),(R (R Z5699 u60 60) u124 124),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R Z3182 u64 64),(R Z6572 u40 40),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3575,Z6849,(R u65 Z70 65)⟩,⟨Z1186,Z4618,Z1186,Z1186⟩,⟨(R u109 Z1905 109),(R Z5385 u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2590 49),(R (R Z5857 u60 60) u124 124),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z320,Z3820,Z7495,Z320⟩,⟨Z1370,(R (R (R Z5085 u60 60) u84 84) u124 124),Z1370,Z1370⟩,⟨Z2161,(R Z5487 u103 103),Z2161,Z2161⟩,⟨Z2782,(R Z6137 u40 40),Z2782,Z2782⟩⟩,⟨⟨(R u12 Z575 12),Z4211,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1502 29),(R Z5198 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2302 45),Z5599,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z2972 u60 60),Z6406,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z931 u84 84),(R Z4392 u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1753,Z5308,Z1753,Z1753⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z5734,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨(R u128 Z3293 128),(R Z6606 u40 40),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3642,(R Z7087 u40 40),(R u65 Z118 65)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z4666,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R u70 Z1960 70),(R (R (R Z5405 u60 60) u84 84) u124 124),(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R Z2650 u60 60),Z5902,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u65 Z447 65),Z3868,Z7559,(R u65 Z447 65)⟩,⟨Z1407,Z5123,Z1407,Z1407⟩,⟨Z2187,Z5510,Z2187,Z2187⟩,⟨Z2808,Z6192,Z2808,Z2808⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4244 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1534 93),(R (R Z5219 u60 60) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2326 109),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3012,Z6494,Z3012,Z3012⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z4459 u60 60) u124 124),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1811,(R Z5326 u84 84),Z1811,Z1811⟩,⟨(R u49 Z2497 49),(R (R Z5771 u60 60) u124 124),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3319,Z6656,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3434,Z6761,(R u65 Z21 65)⟩,⟨(R u24 Z1008 24),Z4531,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1847,(R (R (R Z5349 u60 60) u84 84) u124 124),Z1847,Z1847⟩,⟨(R u49 Z2523 49),Z5812,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3722,(R Z7207 u40 40),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1307,Z4714,Z1307,Z1307⟩,⟨Z2073,(R (R Z5440 u60 60) u124 124),Z2073,Z2073⟩,⟨Z2731,Z5993,Z2731,Z2731⟩⟩,⟨⟨(R Z508 u76 76),Z4138,Z7714,(R Z508 u76 76)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z5163,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨Z2229,Z5552,Z2229,Z2229⟩,⟨(R u128 Z2868 128),(R Z6262 u40 40),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z776,(R (R (R Z4302 u60 60) u84 84) u124 124),Z776,Z776⟩,⟨(R u93 Z1592 93),Z5253,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2363 109),(R (R Z5677 u60 60) u124 124),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6542,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3496,Z6812,(R u1 Z39 1)⟩,⟨(R u70 Z1140 70),(R (R Z4580 u60 60) u124 124),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1863,(R (R (R Z5370 u60 60) u84 84) u124 124),Z1863,Z1863⟩,⟨(R u113 Z2556 113),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R u70 Z295 70) u72 72),Z3767,Z7351,(R (R u70 Z295 70) u72 72)⟩,⟨Z1348,(R (R Z5070 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2133,Z5466,Z2133,Z2133⟩,⟨Z2770,Z6022,Z2770,Z2770⟩⟩,⟨⟨Z557,(R (R Z4180 u60 60) u124 124),Z7789,Z557⟩,⟨(R u93 Z1489 93),(R (R Z5184 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u12 Z2260 12),Z5575,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u113 Z2933 113),Z6368,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4344,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5288 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2411 109),(R (R Z5706 u60 60) u124 124),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3211,Z6578,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3613,(R Z6859 u40 40),(R u1 Z90 1)⟩,⟨Z1193,(R Z4627 u103 103),Z1193,Z1193⟩,⟨Z1924,(R (R Z5392 u84 84) u103 103),Z1924,Z1924⟩,⟨(R u113 Z2604 113),Z5862,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3842,(R Z7523 u40 40),(R (R Z348 u72 72) u103 103)⟩,⟨Z1383,Z5101,Z1383,Z1383⟩,⟨Z2170,Z5493,Z2170,Z2170⟩,⟨Z2786,Z6144,Z2786,Z2786⟩⟩,⟨⟨(R u12 Z585 12),Z4219,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1506 29),(R Z5203 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2313 109),Z5604,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2989,Z6416,Z2989,Z2989⟩⟩,⟨⟨Z957,Z4408,Z957,Z957⟩,⟨Z1760,(R Z5313 u84 84),Z1760,Z1760⟩,⟨(R u128 Z2473 128),(R (R Z5744 u60 60) u124 124),(R u128 Z2473 128),(R u128 Z2473 128)⟩,⟨(R u128 Z3300 128),(R Z6614 u40 40),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3656,Z7124,(R u65 Z128 65)⟩,⟨(R u24 Z1216 24),(R (R Z4682 u60 60) u124 124),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u70 Z1966 70),(R Z5410 u84 84),(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨(R Z2654 u60 60),Z5942,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u12 Z460 12),Z3876,(R Z7605 u40 40),(R u12 Z460 12)⟩,⟨Z1411,Z5129,Z1411,Z1411⟩,⟨Z2198,(R Z5524 u103 103),Z2198,Z2198⟩,⟨Z2820,(R Z6202 u40 40),Z2820,Z2820⟩⟩,⟨⟨(R Z694 u16 16),Z4250,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1554 29),(R Z5227 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2331 45),(R (R Z5640 u60 60) u124 124),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3021 u60 60),(R Z6504 u40 40),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z992,Z4472,Z992,Z992⟩,⟨Z1815,(R Z5330 u84 84),Z1815,Z1815⟩,⟨(R u113 Z2506 113),(R (R Z5786 u60 60) u124 124),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3327,Z6676,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3455,(R Z6771 u40 40),(R u65 Z25 65)⟩,⟨(R u93 Z1076 93),Z4536,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1851,(R (R Z5355 u84 84) u103 103),Z1851,Z1851⟩,⟨(R u49 Z2527 49),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3737,Z7250,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1327,(R (R Z4723 u60 60) u124 124),Z1327,Z1327⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5446 u103 103),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2748,(R Z6000 u40 40),Z2748,Z2748⟩⟩,⟨⟨(R u12 Z513 12),Z4152,Z7734,(R u12 Z513 12)⟩,⟨(R u29 Z1471 29),(R (R (R Z5169 u60 60) u103 103) u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2237,(R Z5559 u103 103),Z2237,Z2237⟩,⟨(R u128 Z2874 128),Z6274,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u80 Z819 80),(R Z4309 u84 84),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1606,Z5263,Z1606,Z1606⟩,⟨Z2382,(R Z5683 u103 103),Z2382,Z2382⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6548,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3506,Z6833,(R u70 (R u65 Z62 65) 70)⟩,⟨(R u24 Z1151 24),(R Z4592 u103 103),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1867,(R (R Z5374 u84 84) u103 103),Z1867,Z1867⟩,⟨(R u49 Z2576 49),(R (R Z5844 u60 60) u124 124),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R u70 Z299 70) u72 72),Z3793,(R Z7370 u40 40),(R (R u70 Z299 70) u72 72)⟩,⟨Z1355,(R Z5076 u84 84),Z1355,Z1355⟩,⟨Z2150,(R (R Z5478 u60 60) u124 124),Z2150,Z2150⟩,⟨Z2774,Z6114,Z2774,Z2774⟩⟩,⟨⟨(R Z561 u76 76),Z4187,(R Z7804 u40 40),(R Z561 u76 76)⟩,⟨(R u93 Z1493 93),(R (R Z5190 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2279,(R (R Z5581 u60 60) u124 124),Z2279,Z2279⟩,⟨Z2946,Z6376,Z2946,Z2946⟩⟩,⟨⟨Z894,(R (R Z4360 u60 60) u124 124),Z894,Z894⟩,⟨Z1733,(R (R Z5295 u60 60) u124 124),Z1733,Z1733⟩,⟨(R u109 Z2424 109),Z5718,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3233 u64 64),Z6586,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3619,Z6876,(R u1 Z100 1)⟩,⟨(R Z1198 u88 88),(R (R (R Z4640 u60 60) u103 103) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R Z1946 u6 6) u40 40),(R (R Z5396 u84 84) u103 103),(R (R Z1946 u6 6) u40 40),(R (R Z1946 u6 6) u40 40)⟩,⟨(R u113 Z2614 113),Z5868,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3850,(R Z7539 u40 40),(R Z352 u103 103)⟩,⟨Z1394,Z5111,Z1394,Z1394⟩,⟨Z2176,(R (R Z5500 u60 60) u124 124),Z2176,Z2176⟩,⟨Z2797,Z6152,Z2797,Z2797⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4228,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1510 29),(R Z5207 u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2317 109),(R (R Z5614 u60 60) u124 124),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z2993 u124 124),Z6424,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z962,Z4414,Z962,Z962⟩,⟨Z1765,(R Z5317 u84 84),Z1765,Z1765⟩,⟨(R u128 Z2478 128),(R (R Z5750 u60 60) u124 124),(R u128 Z2478 128),(R u128 Z2478 128)⟩,⟨(R u128 Z3310 128),Z6630,(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩⟩,⟨⟨⟨Z141,Z3677,(R Z7148 u40 40),Z141⟩,⟨(R u24 (R u8 Z1220 8) 24),(R (R Z4698 u60 60) u124 124),(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z1971,(R Z5414 u84 84),Z1971,Z1971⟩,⟨(R (R Z2676 u84 84) u124 124),Z5964,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u12 Z475 12),Z3880,Z7625,(R u12 Z475 12)⟩,⟨Z1415,Z5136,Z1415,Z1415⟩,⟨Z2206,Z5531,Z2206,Z2206⟩,⟨(R Z2834 u103 103),Z6214,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u80 (R u70 Z712 70) 80),(R Z4270 u84 84),(R u80 (R u70 Z712 70) 80),(R u80 (R u70 Z712 70) 80)⟩,⟨(R u29 Z1564 29),(R (R Z5232 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2335 45),Z5648,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3041,Z6512,Z3041,Z3041⟩⟩,⟨⟨(R u24 Z996 24),Z4498,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1821,(R Z5335 u84 84),Z1821,Z1821⟩,⟨(R u113 Z2510 113),(R Z5790 u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3335,Z6682,Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3370,Z6704,(R u1 Z6 1)⟩,⟨(R u24 Z1001 24),Z4510,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1832,(R Z5342 u84 84),Z1832,Z1832⟩,⟨(R u113 Z2515 113),Z5800,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u8 Z160 8),Z3703,Z7174,(R u8 Z160 8)⟩,⟨(R u93 Z1281 93),Z4706,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z1999 u40 40),(R Z5423 u103 103),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u49 Z2682 49),Z5978,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z495,Z3885,Z7703,Z495⟩,⟨(R u12 Z1425 12),(R (R Z5145 u60 60) u124 124),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2218,Z5538,Z2218,Z2218⟩,⟨(R Z2839 u103 103),Z6242,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4281 u84 84) u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1569 29),Z5242,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2356 109),Z5654,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3046 u124 124),Z6528,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3463,Z6795,(R u65 Z30 65)⟩,⟨Z1095,(R (R Z4544 u60 60) u124 124),Z1095,Z1095⟩,⟨Z1856,(R Z5361 u84 84),Z1856,Z1856⟩,⟨(R u113 Z2549 113),(R Z5826 u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u70 Z282 70),Z3759,Z7311,(R u70 Z282 70)⟩,⟨Z1341,Z4730,Z1341,Z1341⟩,⟨(R u45 Z2096 45),Z5453,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2755,Z6008,Z2755,Z2755⟩⟩,⟨⟨Z531,Z4167,Z7748,Z531⟩,⟨(R u29 Z1476 29),Z5176,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2242,(R Z5564 u103 103),Z2242,Z2242⟩,⟨(R Z2889 u88 88),Z6288,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4326,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5278,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u45 Z2393 45),(R (R Z5695 u60 60) u124 124),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R Z3179 u64 64),Z6560,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3566,Z6841,(R u70 (R u65 Z67 65) 70)⟩,⟨(R u24 Z1158 24),(R (R Z4612 u60 60) u124 124),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u45 Z1873 45),(R Z5380 u84 84),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2587 49),(R (R Z5851 u60 60) u124 124),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3811,Z7490,(R u8 Z308 8)⟩,⟨Z1360,(R Z5082 u84 84),Z1360,Z1360⟩,⟨Z2157,(R Z5484 u103 103),Z2157,Z2157⟩,⟨Z2779,Z6132,Z2779,Z2779⟩⟩,⟨⟨(R u12 Z569 12),Z4198,Z7835,(R u12 Z569 12)⟩,⟨(R u93 Z1498 93),(R Z5195 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2297 45),(R (R Z5595 u60 60) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z2967 u60 60),Z6388,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z928,Z4384,Z928,Z928⟩,⟨Z1750,Z5302,Z1750,Z1750⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z5729 u60 60) u103 103) u124 124),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u128 Z3245 128),(R Z6602 u40 40),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3637,Z7055,(R u65 Z115 65)⟩,⟨(R u24 Z1205 24),(R (R Z4662 u60 60) u124 124),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u70 Z1954 70),(R Z5401 u84 84),(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨Z2628,Z5874,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z440 65),Z3857,(R Z7544 u40 40),(R u65 Z440 65)⟩,⟨Z1402,Z5116,Z1402,Z1402⟩,⟨Z2184,(R (R Z5506 u60 60) u124 124),Z2184,Z2184⟩,⟨Z2805,Z6182,Z2805,Z2805⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4241 u60 60) u124 124),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1531 93),Z5216,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2323 109),Z5623,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z2998 u124 124),Z6436,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z983 u84 84),Z4442,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1799,(R Z5322 u84 84),Z1799,Z1799⟩,⟨(R u49 Z2492 49),(R Z5766 u103 103),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u128 (R Z3315 u124 124) 128),Z6644,(R u128 (R Z3315 u124 124) 128),(R u128 (R Z3315 u124 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3412,(R Z6756 u40 40),(R u1 Z18 1)⟩,⟨Z1005,(R Z4523 u103 103),Z1005,Z1005⟩,⟨(R Z1844 u40 40),(R Z5346 u84 84),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2519 113),(R (R Z5808 u60 60) u124 124),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3716,(R Z7180 u40 40),(R (R Z190 u72 72) u84 84)⟩,⟨(R u93 Z1293 93),(R (R Z4711 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2067,Z5430,Z2067,Z2067⟩,⟨(R u113 Z2719 113),Z5989,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z505,Z4123,(R Z7709 u40 40),Z505⟩,⟨(R (R Z1460 u76 76) u84 84),Z5160,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2223,Z5544,Z2223,Z2223⟩,⟨(R u24 Z2847 24),Z6254,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u80 Z757 80),(R Z4297 u84 84),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1583 93),Z5248,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2360 109),(R (R Z5669 u60 60) u124 124),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3050 u124 124),(R Z6538 u40 40),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z3488,Z6807,Z35⟩,⟨(R u70 Z1131 70),Z4576,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1860,(R Z5366 u84 84),Z1860,Z1860⟩,⟨(R u113 Z2553 113),(R (R (R Z5832 u60 60) u103 103) u124 124),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u70 Z292 70),Z3763,Z7344,(R u70 Z292 70)⟩,⟨Z1345,Z5061,Z1345,Z1345⟩,⟨(R u109 Z2116 109),Z5462,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2764,Z6016,Z2764,Z2764⟩⟩,⟨⟨Z554,Z4176,(R Z7774 u40 40),Z554⟩,⟨(R u93 Z1486 93),(R (R Z5180 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u12 Z2251 12),Z5571,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u113 Z2921 113),Z6362,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4336,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5283,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2397 45),Z5701,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3183,Z6573,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3589,Z6850,(R u65 Z71 65)⟩,⟨Z1187,Z4619,Z1187,Z1187⟩,⟨(R u109 Z1906 109),(R Z5386 u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2591 49),Z5859,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z340,Z3821,(R Z7514 u40 40),Z340⟩,⟨Z1380,(R Z5086 u84 84),Z1380,Z1380⟩,⟨Z2164,Z5490,Z2164,Z2164⟩,⟨Z2783,(R Z6138 u40 40),Z2783,Z2783⟩⟩,⟨⟨(R u12 Z579 12),Z4212,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1503 29),(R Z5199 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2303 45),(R Z5600 u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2978,Z6408,Z2978,Z2978⟩⟩,⟨⟨(R Z932 u84 84),Z4396,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1755,(R (R Z5310 u60 60) u124 124),Z1755,Z1755⟩,⟨(R u80 Z2468 80),(R (R Z5735 u60 60) u124 124),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R u128 Z3294 128),(R Z6608 u40 40),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3644,(R Z7099 u40 40),(R u65 Z125 65)⟩,⟨(R u24 (R u8 Z1211 8) 24),Z4668,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z1962,(R Z5407 u84 84),Z1962,Z1962⟩,⟨Z2651,Z5910,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z452 65),Z3873,(R Z7580 u40 40),(R u65 Z452 65)⟩,⟨Z1408,(R (R Z5124 u60 60) u124 124),Z1408,Z1408⟩,⟨Z2188,Z5516,Z2188,Z2188⟩,⟨Z2809,Z6194,Z2809,Z2809⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4246,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1535 93),Z5224,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2328 109),(R Z5630 u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3016,Z6496,Z3016,Z3016⟩⟩,⟨⟨Z988,(R (R Z4460 u60 60) u124 124),Z988,Z988⟩,⟨(R Z1812 u103 103),(R Z5327 u84 84),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2500 49),(R (R Z5776 u60 60) u124 124),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3320,Z6660,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3451,Z6765,(R u65 Z22 65)⟩,⟨Z1009,Z4532,Z1009,Z1009⟩,⟨Z1848,(R Z5350 u84 84),Z1848,Z1848⟩,⟨(R u49 Z2524 49),(R (R Z5814 u60 60) u124 124),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z218 u6 6),Z3724,(R Z7240 u40 40),(R Z218 u6 6)⟩,⟨Z1321,Z4716,Z1321,Z1321⟩,⟨(R (R Z2078 u72 72) u103 103),Z5441,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2734,Z5994,Z2734,Z2734⟩⟩,⟨⟨(R Z509 u76 76),Z4146,Z7716,(R Z509 u76 76)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),Z5164,(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨Z2230,Z5554,Z2230,Z2230⟩,⟨Z2869,(R Z6264 u40 40),Z2869,Z2869⟩⟩,⟨⟨(R u80 Z806 80),(R (R (R Z4303 u60 60) u84 84) u124 124),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1593 93),Z5254,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2364 109),Z5678,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6543,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3498,Z6816,(R u1 Z43 1)⟩,⟨(R Z1143 u88 88),Z4584,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1864,(R Z5371 u84 84),Z1864,Z1864⟩,⟨(R u113 Z2557 113),(R (R (R Z5836 u60 60) u103 103) u124 124),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3769,(R Z7354 u40 40),(R (R u70 Z296 70) u72 72)⟩,⟨Z1349,Z5071,Z1349,Z1349⟩,⟨Z2136,(R (R Z5470 u60 60) u124 124),Z2136,Z2136⟩,⟨Z2771,Z6024,Z2771,Z2771⟩⟩,⟨⟨Z558,Z4183,(R Z7797 u40 40),Z558⟩,⟨(R u93 Z1490 93),(R (R Z5187 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2269,Z5576,Z2269,Z2269⟩,⟨(R u113 Z2934 113),(R Z6370 u40 40),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4354,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5289 u60 60) u103 103) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2412 109),Z5707,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3228,Z6580,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3614,Z6863,(R u1 Z91 1)⟩,⟨(R Z1195 u88 88),(R Z4636 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1930,(R (R Z5393 u84 84) u103 103),Z1930,Z1930⟩,⟨(R u113 Z2605 113),(R (R Z5863 u60 60) u124 124),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3843,(R Z7531 u40 40),(R (R Z349 u72 72) u103 103)⟩,⟨Z1388,Z5106,Z1388,Z1388⟩,⟨Z2173,Z5495,Z2173,Z2173⟩,⟨Z2787,Z6146,Z2787,Z2787⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4223 u103 103),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1507 29),(R Z5204 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2314 109),(R (R Z5605 u60 60) u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2990,(R Z6418 u40 40),Z2990,Z2990⟩⟩,⟨⟨Z958,(R (R Z4410 u60 60) u124 124),Z958,Z958⟩,⟨Z1761,(R Z5314 u84 84),Z1761,Z1761⟩,⟨(R u80 Z2474 80),Z5746,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R u128 Z3304 128),(R Z6616 u40 40),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3665,(R Z7137 u40 40),(R u65 Z129 65)⟩,⟨(R u24 (R u8 Z1217 8) 24),(R (R Z4683 u60 60) u124 124),(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z1967,(R Z5411 u84 84),Z1967,Z1967⟩,⟨Z2660,Z5958,Z2660,Z2660⟩⟩,⟨⟨(R u12 Z470 12),Z3877,(R Z7606 u40 40),(R u12 Z470 12)⟩,⟨Z1412,Z5133,Z1412,Z1412⟩,⟨Z2199,Z5526,Z2199,Z2199⟩,⟨Z2822,(R Z6204 u40 40),Z2822,Z2822⟩⟩,⟨⟨(R (R Z695 u6 6) u16 16),Z4252,(R (R Z695 u6 6) u16 16),(R (R Z695 u6 6) u16 16)⟩,⟨(R u29 Z1555 29),Z5229,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2332 45),(R (R Z5644 u60 60) u124 124),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3023 u60 60),Z6506,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z993,Z4477,Z993,Z993⟩,⟨(R Z1817 u103 103),(R Z5331 u84 84),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2507 113),(R (R Z5787 u60 60) u124 124),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3328,Z6678,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3456,Z6772,(R u65 Z26 65)⟩,⟨(R u93 Z1077 93),Z4537,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1852,(R Z5356 u84 84),Z1852,Z1852⟩,⟨(R u49 Z2528 49),(R Z5821 u103 103),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3738,Z7258,(R u65 Z232 65)⟩,⟨Z1328,(R (R Z4724 u60 60) u124 124),Z1328,Z1328⟩,⟨Z2083,Z5449,Z2083,Z2083⟩,⟨Z2749,Z6001,Z2749,Z2749⟩⟩,⟨⟨(R u12 Z517 12),Z4155,Z7735,(R u12 Z517 12)⟩,⟨(R u29 Z1472 29),(R Z5170 u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2238,(R Z5560 u103 103),Z2238,Z2238⟩,⟨(R u128 Z2877 128),Z6276,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R Z4310 u84 84),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5264,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2383 45),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6550,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3545,Z6835,(R u65 Z63 65)⟩,⟨(R u24 Z1153 24),Z4596,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1868,(R Z5375 u84 84),Z1868,Z1868⟩,⟨(R u49 Z2577 49),(R (R Z5847 u60 60) u124 124),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z300,Z3794,(R Z7375 u40 40),Z300⟩,⟨Z1356,(R Z5077 u84 84),Z1356,Z1356⟩,⟨Z2151,Z5479,Z2151,Z2151⟩,⟨Z2775,Z6116,Z2775,Z2775⟩⟩,⟨⟨(R Z562 u76 76),Z4188,(R Z7808 u40 40),(R Z562 u76 76)⟩,⟨(R u93 Z1494 93),(R (R Z5191 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2290 u76 76),Z5583,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z2952,Z6378,Z2952,Z2952⟩⟩,⟨⟨Z906,Z4368,Z906,Z906⟩,⟨Z1734,Z5297,Z1734,Z1734⟩,⟨(R Z2433 u103 103),(R (R Z5722 u60 60) u124 124),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R Z3234 u64 64),Z6588,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3620,Z7042,(R u1 Z101 1)⟩,⟨(R Z1199 u88 88),(R Z4643 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z1947 u6 6) u40 40),(R Z5397 u84 84),(R (R Z1947 u6 6) u40 40),(R (R Z1947 u6 6) u40 40)⟩,⟨(R u113 Z2615 113),(R (R Z5869 u60 60) u124 124),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z3852,(R Z7540 u40 40),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1395,(R (R Z5112 u60 60) u124 124),Z1395,Z1395⟩,⟨Z2177,Z5501,Z2177,Z2177⟩,⟨Z2801,Z6154,Z2801,Z2801⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4234,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1527 93),Z5208,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2318 109),Z5615,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z2994 u124 124),Z6426,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z979,Z4416,Z979,Z979⟩,⟨Z1770,(R Z5318 u84 84),Z1770,Z1770⟩,⟨(R u80 Z2479 80),(R (R Z5751 u60 60) u124 124),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R u128 (R Z3311 u124 124) 128),Z6632,(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3680,(R Z7149 u40 40),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u24 (R u8 Z1221 8) 24),(R (R Z4699 u60 60) u124 124),(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z1989,(R (R (R Z5415 u60 60) u84 84) u124 124),Z1989,Z1989⟩,⟨(R Z2677 u84 84),Z5966,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z478,Z3881,(R Z7689 u40 40),Z478⟩,⟨(R u12 Z1416 12),Z5139,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2209,Z5533,Z2209,Z2209⟩,⟨Z2835,Z6216,Z2835,Z2835⟩⟩,⟨⟨Z724,(R Z4273 u84 84),Z724,Z724⟩,⟨(R u29 Z1565 29),Z5233,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2336 45),Z5649,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3042,Z6514,Z3042,Z3042⟩⟩,⟨⟨Z997,(R (R Z4502 u60 60) u124 124),Z997,Z997⟩,⟨Z1822,(R (R (R Z5337 u60 60) u84 84) u124 124),Z1822,Z1822⟩,⟨(R u113 Z2511 113),(R Z5791 u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3337,Z6683,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3392,(R Z6740 u40 40),(R u1 Z7 1)⟩,⟨(R u24 Z1002 24),Z4511,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1833,(R Z5343 u84 84),Z1833,Z1833⟩,⟨(R u113 Z2516 113),(R (R Z5804 u60 60) u124 124),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u12 Z161 12),Z3708,Z7177,(R u12 Z161 12)⟩,⟨(R u93 Z1286 93),Z4707,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2001 u40 40),Z5425,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2708 113),Z5980,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z502,Z3886,(R Z7705 u40 40),Z502⟩,⟨(R u12 Z1427 12),Z5146,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2219,(R (R Z5539 u60 60) u124 124),Z2219,Z2219⟩,⟨Z2840,Z6244,Z2840,Z2840⟩⟩,⟨⟨(R Z748 u16 16),(R Z4288 u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1580 93),Z5243,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2357 109),Z5658,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3047 u124 124),Z6533,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3464,(R Z6798 u40 40),(R u65 Z31 65)⟩,⟨(R u24 Z1108 24),Z4547,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1857,(R Z5362 u84 84),Z1857,Z1857⟩,⟨(R u113 Z2550 113),(R Z5827 u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u70 Z283 70),Z3760,(R Z7312 u40 40),(R u70 Z283 70)⟩,⟨Z1342,Z4731,Z1342,Z1342⟩,⟨Z2107,Z5455,Z2107,Z2107⟩,⟨Z2756,Z6010,Z2756,Z2756⟩⟩,⟨⟨Z538,Z4171,Z7761,Z538⟩,⟨(R u29 Z1483 29),Z5177,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2243,(R Z5565 u103 103),Z2243,Z2243⟩,⟨(R u49 Z2895 49),Z6350,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z830,Z4327,Z830,Z830⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5280,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u45 Z2394 45),Z5697,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3180 u64 64),Z6564,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3572,Z6842,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1166,Z4614,Z1166,Z1166⟩,⟨(R u45 Z1880 45),(R Z5381 u84 84),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2588 49),Z5852,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z309 8),Z3813,(R Z7493 u40 40),(R u8 Z309 8)⟩,⟨Z1368,(R Z5083 u84 84),Z1368,Z1368⟩,⟨Z2158,(R (R (R Z5485 u60 60) u103 103) u124 124),Z2158,Z2158⟩,⟨Z2780,Z6134,Z2780,Z2780⟩⟩,⟨⟨(R u12 Z573 12),Z4200,Z7844,(R u12 Z573 12)⟩,⟨(R u93 Z1499 93),(R Z5196 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2298 45),Z5596,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z2969 u60 60),Z6392,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z929,Z4386,Z929,Z929⟩,⟨Z1751,(R (R Z5304 u60 60) u124 124),Z1751,Z1751⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z5730 u103 103),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3263,(R Z6603 u40 40),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3639,Z7057,(R u65 Z116 65)⟩,⟨(R u24 Z1206 24),(R (R Z4663 u60 60) u124 124),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1956,(R Z5402 u84 84),Z1956,Z1956⟩,⟨Z2647,Z5883,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z441 65),Z3861,Z7546,(R u65 Z441 65)⟩,⟨Z1404,(R Z5119 u103 103),Z1404,Z1404⟩,⟨Z2185,(R (R Z5507 u60 60) u124 124),Z2185,Z2185⟩,⟨Z2806,Z6184,Z2806,Z2806⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4242 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1532 93),Z5217,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2324 109),(R Z5627 u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2999,Z6440,Z2999,Z2999⟩⟩,⟨⟨(R Z984 u84 84),Z4451,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1800,(R (R (R Z5324 u60 60) u84 84) u124 124),Z1800,Z1800⟩,⟨(R u49 Z2493 49),(R Z5767 u103 103),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u128 (R Z3316 u124 124) 128),Z6648,(R u128 (R Z3316 u124 124) 128),(R u128 (R Z3316 u124 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3422,Z6757,(R u65 Z19 65)⟩,⟨(R u24 Z1006 24),(R Z4524 u103 103),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1845,(R Z5347 u84 84),Z1845,Z1845⟩,⟨(R u113 Z2521 113),Z5810,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3718,Z7181,(R (R Z191 u76 76) u84 84)⟩,⟨(R u93 Z1299 93),(R (R Z4712 u60 60) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2068,Z5438,Z2068,Z2068⟩,⟨(R u113 Z2720 113),Z5990,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z506 u76 76),Z4132,(R Z7710 u40 40),(R Z506 u76 76)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5161,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2224,Z5545,Z2224,Z2224⟩,⟨(R u24 Z2853 24),Z6256,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4300 u84 84),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1590 93),Z5249,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2361 109),Z5675,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3051,(R Z6540 u40 40),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3489,(R Z6810 u40 40),(R u1 Z37 1)⟩,⟨(R u70 Z1138 70),(R (R Z4577 u60 60) u124 124),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1861,(R Z5368 u84 84),Z1861,Z1861⟩,⟨(R u113 Z2554 113),(R Z5833 u103 103),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u70 Z293 70),Z3764,(R Z7345 u40 40),(R u70 Z293 70)⟩,⟨Z1346,Z5064,Z1346,Z1346⟩,⟨(R u109 Z2121 109),Z5463,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2768,Z6018,Z2768,Z2768⟩⟩,⟨⟨Z555,(R (R Z4178 u60 60) u124 124),Z7776,Z555⟩,⟨(R u93 Z1487 93),Z5181,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u12 Z2255 12),Z5573,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u113 Z2927 113),Z6364,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4340 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5286 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2398 45),(R (R Z5702 u60 60) u124 124),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u128 Z3195 128),Z6574,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨Z88,Z3591,(R Z6856 u40 40),Z88⟩,⟨Z1190,(R Z4621 u103 103),Z1190,Z1190⟩,⟨(R u109 Z1917 109),(R (R (R Z5387 u60 60) u84 84) u124 124),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2602 113),(R (R Z5860 u60 60) u124 124),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z343,Z3823,Z7515,Z343⟩,⟨Z1381,(R Z5087 u84 84),Z1381,Z1381⟩,⟨Z2165,(R (R Z5491 u60 60) u124 124),Z2165,Z2165⟩,⟨Z2784,(R Z6140 u40 40),Z2784,Z2784⟩⟩,⟨⟨(R u12 Z580 12),Z4216,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1504 29),(R (R Z5200 u84 84) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2306 45),Z5601,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2979,Z6412,Z2979,Z2979⟩⟩,⟨⟨(R Z933 u84 84),Z4400,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1756,(R (R Z5311 u60 60) u124 124),Z1756,Z1756⟩,⟨(R u80 Z2470 80),(R (R Z5740 u60 60) u124 124),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u128 Z3298 128),(R Z6610 u40 40),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3649,(R Z7120 u40 40),(R u65 Z126 65)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z4671,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R u70 Z1963 70),(R Z5408 u84 84),(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨(R Z2652 u60 60),(R Z5922 u40 40),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z455,Z3874,Z7581,Z455⟩,⟨Z1409,Z5125,Z1409,Z1409⟩,⟨Z2189,(R (R Z5518 u60 60) u124 124),Z2189,Z2189⟩,⟨Z2810,Z6196,Z2810,Z2810⟩⟩,⟨⟨Z671,Z4247,Z671,Z671⟩,⟨(R u93 Z1536 93),Z5225,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2329,(R Z5631 u103 103),Z2329,Z2329⟩,⟨Z3017,Z6500,Z3017,Z3017⟩⟩,⟨⟨(R u24 Z990 24),Z4467,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1813 u103 103),(R Z5328 u84 84),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2502 49),(R (R Z5780 u60 60) u124 124),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3321,Z6664,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3452,Z6766,(R u65 Z23 65)⟩,⟨Z1042,Z4534,Z1042,Z1042⟩,⟨Z1849,(R Z5351 u84 84),Z1849,Z1849⟩,⟨(R u49 Z2525 49),(R (R Z5815 u60 60) u124 124),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3733,Z7241,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1322,Z4717,Z1322,Z1322⟩,⟨(R (R Z2079 u72 72) u103 103),Z5442,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2742,Z5996,Z2742,Z2742⟩⟩,⟨⟨(R Z511 u76 76),Z4147,Z7725,(R Z511 u76 76)⟩,⟨(R u29 Z1468 29),(R Z5166 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2235,(R (R Z5556 u60 60) u124 124),Z2235,Z2235⟩,⟨(R u128 Z2871 128),Z6268,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u80 Z807 80),(R (R (R Z4304 u60 60) u84 84) u124 124),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1594 93),(R (R Z5255 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2365 109),(R Z5681 u103 103),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6544,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3500,(R Z6831 u40 40),(R u1 Z44 1)⟩,⟨Z1148,Z4588,Z1148,Z1148⟩,⟨Z1865,(R Z5372 u84 84),Z1865,Z1865⟩,⟨(R u113 Z2558 113),(R Z5837 u103 103),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R u70 Z297 70) u72 72),Z3771,(R Z7362 u40 40),(R (R u70 Z297 70) u72 72)⟩,⟨Z1353,(R Z5073 u84 84),Z1353,Z1353⟩,⟨Z2144,Z5476,Z2144,Z2144⟩,⟨Z2772,Z6102,Z2772,Z2772⟩⟩,⟨⟨(R Z559 u76 76),Z4184,(R Z7801 u40 40),(R Z559 u76 76)⟩,⟨(R u93 Z1491 93),Z5188,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2270,Z5577,Z2270,Z2270⟩,⟨(R u113 Z2939 113),(R Z6372 u40 40),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4356,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5290 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2420 109),(R (R Z5714 u60 60) u124 124),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3229,Z6582,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3615,Z6865,(R u1 Z92 1)⟩,⟨(R Z1196 u88 88),(R (R (R Z4638 u60 60) u103 103) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1941,(R (R (R (R Z5394 u60 60) u84 84) u103 103) u124 124),Z1941,Z1941⟩,⟨(R u113 Z2612 113),(R (R Z5866 u60 60) u124 124),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3847,Z7532,(R (R Z350 u72 72) u103 103)⟩,⟨Z1390,(R Z5107 u103 103),Z1390,Z1390⟩,⟨Z2174,(R (R Z5496 u60 60) u124 124),Z2174,Z2174⟩,⟨Z2795,Z6148,Z2795,Z2795⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4224 u103 103),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1508 29),(R (R (R Z5205 u60 60) u84 84) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2315 109),Z5606,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2991,(R Z6420 u40 40),Z2991,Z2991⟩⟩,⟨⟨Z959,(R (R Z4411 u60 60) u124 124),Z959,Z959⟩,⟨Z1762,(R Z5315 u84 84),Z1762,Z1762⟩,⟨(R u80 Z2476 80),(R (R Z5747 u60 60) u124 124),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u128 Z3305 128),(R Z6620 u40 40),(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3672,(R Z7145 u40 40),(R u65 Z130 65)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z4688,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R u70 Z1968 70),(R (R (R Z5412 u60 60) u84 84) u124 124),(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨Z2666,Z5960,Z2666,Z2666⟩⟩,⟨⟨(R u12 Z471 12),Z3878,(R Z7608 u40 40),(R u12 Z471 12)⟩,⟨Z1413,Z5134,Z1413,Z1413⟩,⟨Z2203,Z5527,Z2203,Z2203⟩,⟨Z2828,Z6208,Z2828,Z2828⟩⟩,⟨⟨(R u80 (R u70 Z708 70) 80),(R Z4253 u84 84),(R u80 (R u70 Z708 70) 80),(R u80 (R u70 Z708 70) 80)⟩,⟨(R u29 Z1556 29),Z5230,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2333 45),Z5646,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3037,Z6508,Z3037,Z3037⟩⟩,⟨⟨(R u24 Z994 24),Z4478,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1818,(R (R Z5332 u84 84) u103 103),Z1818,Z1818⟩,⟨(R u113 Z2508 113),Z5788,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3331,Z6680,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3458,Z6773,(R u65 Z27 65)⟩,⟨(R u93 Z1082 93),Z4538,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1853,(R Z5357 u84 84),Z1853,Z1853⟩,⟨(R u49 Z2530 49),(R Z5822 u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3739,Z7274,(R u65 Z233 65)⟩,⟨Z1330,(R (R Z4726 u60 60) u124 124),Z1330,Z1330⟩,⟨(R u45 Z2084 45),Z5450,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2750,Z6002,Z2750,Z2750⟩⟩,⟨⟨(R u12 Z518 12),(R Z4159 u103 103),(R Z7741 u40 40),(R u12 Z518 12)⟩,⟨(R u29 Z1473 29),(R Z5171 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2239,(R Z5561 u103 103),Z2239,Z2239⟩,⟨Z2878,Z6280,Z2878,Z2878⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4316,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u80 Z1638 80),(R (R Z5265 u60 60) u124 124),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u45 Z2384 45),(R Z5685 u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3158,Z6552,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3547,Z6837,(R u65 Z64 65)⟩,⟨(R u24 Z1154 24),Z4599,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1869,(R Z5376 u84 84),Z1869,Z1869⟩,⟨(R u49 Z2578 49),Z5848,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u8 Z302 8),Z3795,Z7377,(R u8 Z302 8)⟩,⟨Z1357,(R Z5078 u84 84),Z1357,Z1357⟩,⟨Z2152,(R Z5481 u103 103),Z2152,Z2152⟩,⟨Z2776,Z6118,Z2776,Z2776⟩⟩,⟨⟨(R Z563 u76 76),(R Z4191 u84 84),(R Z7810 u40 40),(R Z563 u76 76)⟩,⟨(R u93 Z1495 93),Z5192,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R Z5584 u60 60) u124 124),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z2953,Z6380,Z2953,Z2953⟩⟩,⟨⟨Z907,Z4370,Z907,Z907⟩,⟨Z1735,Z5299,Z1735,Z1735⟩,⟨Z2435,Z5723,Z2435,Z2435⟩,⟨(R Z3235 u64 64),Z6592,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3632,(R Z7045 u40 40),(R u1 Z102 1)⟩,⟨Z1200,(R Z4644 u103 103),Z1200,Z1200⟩,⟨(R (R Z1948 u6 6) u40 40),(R Z5398 u84 84),(R (R Z1948 u6 6) u40 40),(R (R Z1948 u6 6) u40 40)⟩,⟨(R u113 Z2616 113),(R (R Z5870 u60 60) u124 124),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R (R u8 (R Z375 u6 6) 8) u16 16) u40 40),Z3853,(R Z7541 u40 40),(R (R (R u8 (R Z375 u6 6) 8) u16 16) u40 40)⟩,⟨Z1396,Z5113,Z1396,Z1396⟩,⟨Z2178,Z5502,Z2178,Z2178⟩,⟨Z2802,Z6156,Z2802,Z2802⟩⟩,⟨⟨Z618,Z4236,Z618,Z618⟩,⟨(R u93 Z1528 93),Z5210,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2320 109),Z5620,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z2995 u124 124),Z6428,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z980,Z4418,Z980,Z980⟩,⟨Z1788,(R (R Z5319 u84 84) u103 103),Z1788,Z1788⟩,⟨(R u128 (R u80 Z2480 80) 128),Z5759,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨(R u128 (R Z3312 u124 124) 128),Z6634,(R u128 (R Z3312 u124 124) 128),(R u128 (R Z3312 u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3682,(R Z7150 u40 40),(R u12 (R u8 Z152 8) 12)⟩,⟨(R u24 Z1223 24),(R (R Z4700 u60 60) u124 124),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z1994,(R (R (R Z5416 u60 60) u84 84) u124 124),Z1994,Z1994⟩,⟨(R (R Z2678 u84 84) u124 124),Z5968,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z484,Z3882,Z7690,Z484⟩,⟨(R u12 Z1419 12),(R Z5140 u103 103),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2210,(R Z5534 u103 103),Z2210,Z2210⟩,⟨(R Z2836 u103 103),Z6220,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z741,(R Z4276 u84 84),Z741,Z741⟩,⟨(R u29 Z1566 29),Z5234,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2337 45),(R (R Z5650 u60 60) u124 124),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3043,Z6516,Z3043,Z3043⟩⟩,⟨⟨Z998,(R (R Z4503 u60 60) u124 124),Z998,Z998⟩,⟨Z1826,(R Z5339 u84 84),Z1826,Z1826⟩,⟨(R u113 Z2512 113),(R (R (R Z5793 u60 60) u103 103) u124 124),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3339,Z6684,Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3395,Z6748,(R u1 Z11 1)⟩,⟨Z1003,Z4519,Z1003,Z1003⟩,⟨Z1834,(R (R Z5344 u84 84) u103 103),Z1834,Z1834⟩,⟨(R u113 Z2517 113),Z5805,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3710,Z7178,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1287 93),Z4708,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2002 u40 40),Z5426,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2713 113),Z5986,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z503,(R (R Z3963 u60 60) u124 124),(R Z7706 u40 40),Z503⟩,⟨(R u12 Z1430 12),(R (R Z5154 u60 60) u124 124),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2221,Z5541,Z2221,Z2221⟩,⟨Z2841,Z6250,Z2841,Z2841⟩⟩,⟨⟨(R u80 Z755 80),(R Z4293 u84 84),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1581 93),(R (R Z5244 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2358 109),(R (R Z5660 u60 60) u124 124),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3048 u124 124),Z6534,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3465,Z6799,(R u65 Z32 65)⟩,⟨(R u70 Z1127 70),Z4551,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1858,(R Z5364 u84 84),Z1858,Z1858⟩,⟨(R u113 Z2551 113),(R (R (R Z5829 u60 60) u103 103) u124 124),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u70 Z290 70),Z3761,Z7313,(R u70 Z290 70)⟩,⟨Z1343,Z4732,Z1343,Z1343⟩,⟨(R u109 Z2110 109),Z5459,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2757,Z6012,Z2757,Z2757⟩⟩,⟨⟨Z550,Z4174,(R Z7769 u40 40),Z550⟩,⟨(R u93 Z1484 93),Z5178,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u12 Z2246 12),(R (R Z5569 u60 60) u124 124),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u49 Z2901 49),Z6352,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4328,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5281,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2395 45),Z5698,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3181 u64 64),(R Z6570 u40 40),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3574,(R Z6848 u40 40),(R u65 Z69 65)⟩,⟨Z1167,Z4616,Z1167,Z1167⟩,⟨Z1894,(R Z5383 u84 84),Z1894,Z1894⟩,⟨(R u49 Z2589 49),(R (R Z5854 u60 60) u124 124),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u8 Z310 8),Z3818,Z7494,(R u8 Z310 8)⟩,⟨Z1369,(R Z5084 u84 84),Z1369,Z1369⟩,⟨Z2159,(R Z5486 u103 103),Z2159,Z2159⟩,⟨Z2781,Z6136,Z2781,Z2781⟩⟩,⟨⟨(R u12 Z574 12),Z4206,Z7846,(R u12 Z574 12)⟩,⟨(R u29 Z1501 29),(R Z5197 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2299 45),Z5597,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2970 u60 60),Z6396,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z930 u84 84),Z4388,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1752,(R (R Z5307 u60 60) u124 124),Z1752,Z1752⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z5731 u103 103),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨(R u128 Z3292 128),(R Z6604 u40 40),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3641,(R Z7060 u40 40),(R u65 Z117 65)⟩,⟨(R u24 (R u8 Z1207 8) 24),(R (R Z4664 u60 60) u124 124),(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R u70 Z1957 70),(R Z5404 u84 84),(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R Z2649 u60 60),Z5886,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u65 Z446 65),Z3866,Z7550,(R u65 Z446 65)⟩,⟨Z1406,Z5122,Z1406,Z1406⟩,⟨Z2186,Z5508,Z2186,Z2186⟩,⟨Z2807,Z6190,Z2807,Z2807⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4243 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1533 93),Z5218,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2325 109),(R Z5628 u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3011,Z6444,Z3011,Z3011⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4458 u60 60) u124 124),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1801,(R Z5325 u84 84),Z1801,Z1801⟩,⟨(R u49 Z2496 49),Z5770,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3318,Z6654,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3432,Z6760,(R u65 Z20 65)⟩,⟨(R u24 Z1007 24),Z4527,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1846,(R Z5348 u84 84),Z1846,Z1846⟩,⟨Z2522,(R (R Z5811 u60 60) u124 124),Z2522,Z2522⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3719,Z7182,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1304,Z4713,Z1304,Z1304⟩,⟨Z2070,Z5439,Z2070,Z2070⟩,⟨(R u113 Z2726 113),Z5992,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z507 u76 76),Z4134,Z7712,(R Z507 u76 76)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R Z5162 u60 60) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨Z2225,(R (R Z5548 u60 60) u124 124),Z2225,Z2225⟩,⟨Z2867,Z6260,Z2867,Z2867⟩⟩,⟨⟨(R u80 Z759 80),(R (R (R Z4301 u60 60) u84 84) u124 124),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1591 93),(R Z5250 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2362 109),Z5676,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3105,Z6541,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3495,Z6811,(R u1 Z38 1)⟩,⟨Z1139,(R (R Z4579 u60 60) u124 124),Z1139,Z1139⟩,⟨Z1862,(R Z5369 u84 84),Z1862,Z1862⟩,⟨(R u113 Z2555 113),(R Z5834 u103 103),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R u70 Z294 70) u72 72),Z3765,Z7346,(R (R u70 Z294 70) u72 72)⟩,⟨Z1347,Z5067,Z1347,Z1347⟩,⟨(R u109 Z2122 109),(R Z5465 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2769,Z6020,Z2769,Z2769⟩⟩,⟨⟨Z556,(R (R Z4179 u60 60) u124 124),Z7785,Z556⟩,⟨(R u93 Z1488 93),Z5182,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u12 Z2257 12),(R (R Z5574 u60 60) u124 124),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u113 Z2928 113),Z6366,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4342,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5287 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2409 109),(R (R Z5705 u60 60) u124 124),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3209,Z6576,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3595,(R Z6857 u40 40),(R u1 Z89 1)⟩,⟨Z1191,(R Z4623 u103 103),Z1191,Z1191⟩,⟨(R Z1920 u103 103),(R (R Z5391 u84 84) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2603 113),(R (R Z5861 u60 60) u124 124),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3830,Z7516,(R Z347 u72 72)⟩,⟨Z1382,(R (R Z5099 u60 60) u124 124),Z1382,Z1382⟩,⟨Z2166,Z5492,Z2166,Z2166⟩,⟨Z2785,Z6142,Z2785,Z2785⟩⟩,⟨⟨(R u12 Z581 12),Z4218,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1505 29),(R Z5201 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2312 45),Z5603,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2982,Z6414,Z2982,Z2982⟩⟩,⟨⟨Z936,Z4402,Z936,Z936⟩,⟨Z1759,Z5312,Z1759,Z1759⟩,⟨(R u128 (R u80 Z2471 80) 128),Z5742,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨(R u128 Z3299 128),(R Z6612 u40 40),(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3651,Z7121,(R u65 Z127 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z4680,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R u70 Z1965 70),(R (R (R Z5409 u60 60) u84 84) u124 124),(R u70 Z1965 70),(R u70 Z1965 70)⟩,⟨(R Z2653 u60 60),Z5926,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z459,Z3875,Z7582,Z459⟩,⟨Z1410,Z5126,Z1410,Z1410⟩,⟨Z2197,Z5521,Z2197,Z2197⟩,⟨Z2817,Z6200,Z2817,Z2817⟩⟩,⟨⟨(R (R Z693 u6 6) u16 16),Z4248,(R (R Z693 u6 6) u16 16),(R (R Z693 u6 6) u16 16)⟩,⟨Z1553,Z5226,Z1553,Z1553⟩,⟨(R u45 Z2330 45),Z5633,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3018,(R Z6502 u40 40),Z3018,Z3018⟩⟩,⟨⟨Z991,Z4471,Z991,Z991⟩,⟨(R Z1814 u103 103),(R Z5329 u84 84),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2505 49),(R (R Z5783 u60 60) u124 124),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3326,Z6668,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3454,Z6768,(R u65 Z24 65)⟩,⟨(R u93 Z1070 93),Z4535,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1850,(R Z5353 u84 84),Z1850,Z1850⟩,⟨(R u49 Z2526 49),(R Z5819 u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3735,Z7244,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1323,(R (R Z4722 u60 60) u124 124),Z1323,Z1323⟩,⟨(R (R Z2080 u72 72) u103 103),Z5445,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2743,(R Z5998 u40 40),Z2743,Z2743⟩⟩,⟨⟨Z512,Z4148,(R Z7733 u40 40),Z512⟩,⟨(R u29 Z1470 29),(R Z5168 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2236,Z5557,Z2236,Z2236⟩,⟨Z2872,Z6272,Z2872,Z2872⟩⟩,⟨⟨(R u80 Z813 80),(R Z4305 u84 84),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1595 93),Z5259,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2381,(R Z5682 u103 103),Z2381,Z2381⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6546,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3505,Z6832,(R u1 Z45 1)⟩,⟨(R u24 Z1149 24),(R Z4591 u103 103),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1866,(R Z5373 u84 84),Z1866,Z1866⟩,⟨Z2575,(R (R Z5840 u60 60) u124 124),Z2575,Z2575⟩⟩,⟨⟨(R u70 Z298 70),Z3774,Z7364,(R u70 Z298 70)⟩,⟨Z1354,(R Z5075 u84 84),Z1354,Z1354⟩,⟨Z2145,Z5477,Z2145,Z2145⟩,⟨Z2773,Z6106,Z2773,Z2773⟩⟩,⟨⟨(R Z560 u76 76),Z4186,(R Z7803 u40 40),(R Z560 u76 76)⟩,⟨(R u93 Z1492 93),Z5189,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2273,(R (R Z5578 u60 60) u124 124),Z2273,Z2273⟩,⟨Z2942,Z6374,Z2942,Z2942⟩⟩,⟨⟨Z883,(R (R Z4359 u60 60) u124 124),Z883,Z883⟩,⟨Z1712,(R Z5291 u103 103),Z1712,Z1712⟩,⟨(R u109 Z2421 109),(R Z5717 u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3232 u64 64),Z6584,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3618,Z6867,(R u1 Z99 1)⟩,⟨(R Z1197 u88 88),(R (R (R Z4639 u60 60) u103 103) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1945 u40 40),(R (R Z5395 u84 84) u103 103),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2613 113),(R (R Z5867 u60 60) u124 124),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3848,Z7537,(R (R Z351 u72 72) u103 103)⟩,⟨Z1393,Z5110,Z1393,Z1393⟩,⟨Z2175,Z5498,Z2175,Z2175⟩,⟨Z2796,Z6150,Z2796,Z2796⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4227,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1509 29),(R Z5206 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2316 109),Z5607,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2992,Z6422,Z2992,Z2992⟩⟩,⟨⟨Z960,(R (R Z4412 u60 60) u124 124),Z960,Z960⟩,⟨Z1763,(R Z5316 u84 84),Z1763,Z1763⟩,⟨(R u128 (R u80 Z2477 80) 128),Z5748,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨(R u128 Z3306 128),(R Z6624 u40 40),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨Z139,Z3675,(R Z7146 u40 40),Z139⟩,⟨(R u24 Z1219 24),Z4692,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u70 Z1969 70),(R Z5413 u84 84),(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨(R Z2675 u124 124),Z5962,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u12 Z472 12),Z3879,Z7612,(R u12 Z472 12)⟩,⟨Z1414,(R (R Z5135 u60 60) u124 124),Z1414,Z1414⟩,⟨Z2204,(R (R Z5529 u60 60) u124 124),Z2204,Z2204⟩,⟨Z2831,Z6212,Z2831,Z2831⟩⟩,⟨⟨(R u80 (R u70 Z711 70) 80),(R Z4254 u84 84),(R u80 (R u70 Z711 70) 80),(R u80 (R u70 Z711 70) 80)⟩,⟨(R u29 Z1557 29),Z5231,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2334 45),(R (R Z5647 u60 60) u124 124),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3038,Z6510,Z3038,Z3038⟩⟩,⟨⟨(R u24 Z995 24),Z4494,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1820,(R Z5334 u84 84),Z1820,Z1820⟩,⟨(R u113 Z2509 113),(R Z5789 u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3333,Z6681,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3460,Z6777,(R u65 Z28 65)⟩,⟨(R u93 Z1083 93),(R (R Z4542 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1854,(R Z5358 u84 84),Z1854,Z1854⟩,⟨(R u49 Z2531 49),(R Z5824 u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3756,Z7285,(R u65 Z239 65)⟩,⟨Z1333,(R (R Z4727 u60 60) u124 124),Z1333,Z1333⟩,⟨(R u45 Z2089 45),(R (R Z5451 u60 60) u124 124),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2751,Z6004,Z2751,Z2751⟩⟩,⟨⟨(R u12 Z519 12),Z4162,(R Z7742 u40 40),(R u12 Z519 12)⟩,⟨(R u29 Z1474 29),Z5173,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2240,(R Z5562 u103 103),Z2240,Z2240⟩,⟨(R u128 Z2880 128),Z6284,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4320,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5271,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u45 Z2385 45),(R Z5686 u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3175,Z6554,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3563,Z6839,(R u65 Z65 65)⟩,⟨(R u24 Z1155 24),Z4607,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1870,(R Z5378 u84 84),Z1870,Z1870⟩,⟨(R u49 Z2579 49),Z5849,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z304 8),Z3799,Z7386,(R u8 Z304 8)⟩,⟨Z1358,(R (R Z5080 u84 84) u103 103),Z1358,Z1358⟩,⟨Z2154,(R Z5482 u103 103),Z2154,Z2154⟩,⟨Z2777,Z6120,Z2777,Z2777⟩⟩,⟨⟨(R u12 Z567 12),Z4195,Z7821,(R u12 Z567 12)⟩,⟨(R u93 Z1496 93),(R Z5193 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2293 u76 76) u124 124),(R (R Z5585 u60 60) u124 124),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z2964,Z6382,Z2964,Z2964⟩⟩,⟨⟨Z926,Z4374,Z926,Z926⟩,⟨Z1736,(R (R Z5300 u60 60) u124 124),Z1736,Z1736⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z5725 u103 103),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3237,Z6596,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3633,Z7046,(R u1 Z103 1)⟩,⟨(R u24 Z1203 24),(R Z4647 u103 103),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R (R Z1950 u6 6) u40 40),(R Z5399 u84 84),(R (R Z1950 u6 6) u40 40),(R (R Z1950 u6 6) u40 40)⟩,⟨(R u113 Z2617 113),Z5871,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z406,Z3854,(R Z7542 u40 40),Z406⟩,⟨Z1400,Z5114,Z1400,Z1400⟩,⟨Z2182,(R (R Z5503 u60 60) u124 124),Z2182,Z2182⟩,⟨Z2803,Z6160,Z2803,Z2803⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4239,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1529 93),Z5213,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2321 109),Z5621,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z2996 u124 124),Z6430,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z981,Z4420,Z981,Z981⟩,⟨Z1789,(R Z5320 u84 84),Z1789,Z1789⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z5764 u103 103),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨(R u128 (R Z3313 u124 124) 128),Z6636,(R u128 (R Z3313 u124 124) 128),(R u128 (R Z3313 u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3684,Z7154,(R u12 (R u8 Z158 8) 12)⟩,⟨Z1254,Z4702,Z1254,Z1254⟩,⟨Z1996,(R Z5417 u84 84),Z1996,Z1996⟩,⟨(R (R Z2679 u84 84) u124 124),Z5974,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z491,Z3883,(R Z7697 u40 40),Z491⟩,⟨(R u12 Z1421 12),Z5141,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2211,Z5535,Z2211,Z2211⟩,⟨(R Z2837 u103 103),Z6224,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4277 u84 84),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1567 29),Z5238,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2338 45),(R (R Z5651 u60 60) u124 124),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3044,Z6520,Z3044,Z3044⟩⟩,⟨⟨Z999,(R (R Z4504 u60 60) u124 124),Z999,Z999⟩,⟨Z1827,(R Z5340 u84 84),Z1827,Z1827⟩,⟨(R u113 Z2513 113),(R Z5794 u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3341,Z6692,Z3341,Z3341⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36115 ok36115)
