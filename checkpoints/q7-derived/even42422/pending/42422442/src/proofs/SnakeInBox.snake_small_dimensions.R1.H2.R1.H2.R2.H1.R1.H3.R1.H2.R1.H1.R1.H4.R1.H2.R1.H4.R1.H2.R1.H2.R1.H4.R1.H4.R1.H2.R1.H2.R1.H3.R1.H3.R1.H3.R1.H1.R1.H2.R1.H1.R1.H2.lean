import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s19736 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819749701120606252) (lf 57349) (lf 57349)) (node (lf 26941189316623) (lf 918844286421270600) (lf 26941189316623) (lf 26941189316623)) (node (lf 14295916691) (lf 9002749775282748817420) (lf 14295916691) (lf 14295916691)) (lf 8121131065)) (node (node (lf 11342520453) (lf 1117009263874179139) (lf 11342520453) (lf 11342520453)) (node (lf 65424767508503) (lf 100067638165556) (lf 65424767508503) (lf 65424767508503)) (node (lf 6241755165) (lf 8707655926492527198244) (lf 6241755165) (lf 6241755165)) (lf 3326217)) (node (node (lf 14295408773) (lf 13422362640) (lf 14295408773) (lf 14295408773)) (node (lf 2056363) (lf 738675560167014408) (lf 2056363) (lf 2056363)) (lf 16577798375) (lf 3342661)) (node (node (lf 127005875364007) (lf 95668786282526) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912455598217) (lf 16845684774) (lf 114912455598217) (lf 114912455598217)) (lf 68727329415221) (lf 109955994902544))) (node (node (node (lf 1335435) (lf 1144008871808360492) (lf 1335435) (lf 1335435)) (node (lf 131403384938639) (lf 95669054717996) (lf 131403384938639) (lf 131403384938639)) (node (lf 9003002017000365523092) (lf 91268994875406) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1024123)) (node (node (lf 42334217707533) (lf 17046986878) (lf 42334217707533) (lf 42334217707533)) (node (lf 135801968320663) (lf 9150548930943806783542) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321745) (lf 8707655927592038826022) (lf 6510321745) (lf 6510321745)) (lf 3490077)) (node (node (lf 1515671) (lf 16643981328) (lf 1515671) (lf 1515671)) (node (lf 4228309039) (lf 936833944040112140) (lf 4228309039) (lf 4228309039)) (lf 136904835670185) (lf 3211609)) (node (node (lf 101716705222821) (lf 1135001672419213342) (lf 101716705222821) (lf 101716705222821)) (node (lf 44535388921925) (lf 16845832248) (lf 44535388921925) (lf 44535388921925)) (lf 136905641074869) (lf 138546787147792))) (node (node (node (lf 10000343173) (lf 819754099167117364) (lf 10000343173) (lf 10000343173)) (node (lf 3691421747) (lf 9298077842039919706156) (lf 3691421747) (lf 3691421747)) (node (lf 8120967255) (lf 8707800029585975410702) (lf 8120967255) (lf 8120967255)) (lf 8523800687)) (node (node (lf 25840603750411) (lf 94569274638352) (lf 25840603750411) (lf 25840603750411)) (node (lf 1515703) (lf 13690994764) (lf 1515703) (lf 1515703)) (node (lf 1990891) (lf 114361021104176) (lf 1990891) (lf 1990891)) (lf 3326247)) (node (node (lf 303139) (lf 116559507521564) (lf 303139) (lf 303139)) (node (lf 1515697) (lf 1062934733740933134) (lf 1515697) (lf 1515697)) (lf 13429720636300764741676) (lf 3309933)) (node (node (lf 3154468875) (lf 6443089950) (lf 3154468875) (lf 3154468875)) (node (lf 130305886822541) (lf 15570526312) (lf 130305886822541) (lf 130305886822541)) (lf 69826975031351) (lf 136350381572124))) (node (node (node (lf 9597689991) (lf 954873077803057187) (lf 9597689991) (lf 9597689991)) (node (lf 93091568025196665124454420) (lf 7896107279136445759534) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1827027) (lf 91269531746326) (lf 1827027) (lf 1827027)) (lf 3252619)) (node (node (lf 44533509398541) (lf 900815587817930768) (lf 44533509398541) (lf 44533509398541)) (node (lf 516123) (lf 138552693194836) (lf 516123) (lf 516123)) (lf 15638241477) (lf 3424567)) (node (node (lf 6641602578041397330052) (lf 1135017065582231580) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412670172896167502018) (lf 1130531059885998102) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 13503584176538450182190) (lf 3539325)) (node (node (lf 90673421238059478307651596) (lf 783720904437121068) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 53331750412365) (lf 6493884492663606050824) (lf 53331750412365) (lf 53331750412365)) (lf 140204310323383) (lf 139646432993310)))) (node (node (node (node (lf 548871) (lf 94568939372588) (lf 548871) (lf 548871)) (node (lf 91276186993368266130636814) (lf 1376334) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5704933445) (lf 8707655913298387664908) (lf 5704933445) (lf 5704933445)) (lf 991337)) (node (node (lf 900812293645844612) (lf 1117010363385823299) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 93696104730989123407855638) (lf 116560312827956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353229) (lf 8707691955289546227748) (lf 16980353229) (lf 16980353229)) (lf 3408145)) (node (node (lf 47832447049751) (lf 117653516173328) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094074909) (lf 936833943771676680) (lf 4094074909) (lf 4094074909)) (lf 16577781927) (lf 3539277)) (node (node (lf 8486322021408760414342) (lf 11275075614) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114362699776136) (lf 1071947981182058534) (lf 114362699776136) (lf 114362699776136)) (lf 112434676557187077582389332) (lf 112163272884240))) (node (node (node (lf 7158066364012550996100) (lf 95668451000366) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8781505959233624260750) (lf 7822230229749414133804) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6376054807) (lf 7674638246268285353998) (lf 6376054807) (lf 6376054807)) (lf 2056435)) (node (node (lf 112711552835723) (lf 1135043453861691459) (lf 112711552835723) (lf 112711552835723)) (node (lf 9076626847213796245654) (lf 139650191573046) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 827427) (lf 114360350015526) (lf 827427) (lf 827427)) (lf 3440927)) (node (node (lf 101165137297544) (lf 94560953024540) (lf 101165137297544) (lf 101165137297544)) (node (lf 8523341871) (lf 1071941932861472780) (lf 8523341871) (lf 8523341871)) (lf 9150634525732254580904) (lf 3473755)) (node (node (lf 128105521160357) (lf 963865983540641822) (lf 128105521160357) (lf 128105521160357)) (node (lf 59928820162573) (lf 1130537659237564472) (lf 59928820162573) (lf 59928820162573)) (lf 9298276040563618513108) (lf 11275624476))) (node (node (node (lf 11074117765) (lf 1135006073083625524) (lf 11074117765) (lf 11074117765)) (node (lf 12282388627) (lf 117659287601196) (lf 12282388627) (lf 12282388627)) (node (lf 1549304248956256328) (lf 90169885884436) (lf 1549304248956256328) (lf 1549304248956256328)) (lf 1148555360443547838)) (node (node (lf 9597698182) (lf 112161460944912) (lf 9597698182) (lf 9597698182)) (node (lf 16711622839) (lf 9298276018015710412876) (lf 16711622839) (lf 16711622839)) (node (lf 1990819) (lf 135251742343216) (lf 1990819) (lf 1990819)) (lf 3359023)) (node (node (lf 1351843) (lf 139649252048924) (lf 1351843) (lf 1351843)) (node (lf 680003) (lf 738675560972320788) (lf 680003) (lf 680003)) (lf 139104127590605) (lf 3482023)) (node (node (lf 15772000427) (lf 139646433083422) (lf 15772000427) (lf 15772000427)) (node (lf 8707854107422429315212) (lf 15973179502) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 140204444672243) (lf 95668450738206))) (node (node (node (lf 11208351879) (lf 13423370312) (lf 11208351879) (lf 11208351879)) (node (lf 134702859460773) (lf 95663954706478) (lf 134702859460773) (lf 134702859460773)) (node (lf 1728715) (lf 9076590800270807924758) (lf 1728715) (lf 1728715)) (lf 3350935)) (node (node (lf 10035389090457605750792) (lf 11677319184) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1548467) (lf 136353804124246) (lf 1548467) (lf 1548467)) (lf 15906676901) (lf 3227961)) (node (node (lf 8412526040113556504708) (lf 639004) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 11006148635) (lf 1646665) (lf 1646665)) (lf 1144045712696983726) (lf 3244417)) (node (node (lf 103915728511141) (lf 954857690277511212) (lf 103915728511141) (lf 103915728511141)) (node (lf 53331750412305) (lf 7674638242969750470664) (lf 53331750412305) (lf 53331750412305)) (lf 9372063017957968232630) (lf 107214062026798)))) (node (node (node (node (lf 1204357) (lf 11544059948) (lf 1204357) (lf 1204357)) (node (lf 105015240155303) (lf 136350717116512) (lf 105015240155303) (lf 105015240155303)) (node (lf 64327135043605) (lf 9002947933666353479692) (lf 64327135043605) (lf 64327135043605)) (lf 136905775554793)) (node (node (lf 11476787339) (lf 138549404860512) (lf 11476787339) (lf 11476787339)) (node (lf 135802102669491) (lf 138550545711156) (lf 135802102669491) (lf 135802102669491)) (node (lf 8523620447) (lf 127554355527716) (lf 8523620447) (lf 8523620447)) (lf 3277077)) (node (node (lf 14429642899) (lf 139646433083408) (lf 14429642899) (lf 14429642899)) (node (lf 8389107741) (lf 698140415009931276) (lf 8389107741) (lf 8389107741)) (lf 1621353597059760200) (lf 3457359)) (node (node (lf 92919941079177) (lf 810742494416699422) (lf 92919941079177) (lf 92919941079177)) (node (lf 1044949476249731208) (lf 16845766704) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 139104664576213) (lf 6442999824))) (node (node (node (lf 4630585349) (lf 11677491246) (lf 4630585349) (lf 4630585349)) (node (lf 1369121227842879504) (lf 100067101294636) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 135804653068439) (lf 9002839848374808018958) (lf 135804653068439) (lf 135804653068439)) (lf 114852565098911132447113276)) (node (node (lf 918828891447050372) (lf 1144052852273938499) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 171527639580724) (lf 138551887888456) (lf 171527639580724) (lf 171527639580724)) (node (lf 1925349) (lf 134151559610406) (lf 1925349) (lf 1925349)) (lf 3178789)) (node (node (lf 1269899) (lf 117653515780124) (lf 1269899) (lf 1269899)) (node (lf 2089151) (lf 747682759824424974) (lf 2089151) (lf 2089151)) (lf 7449960523) (lf 3162467)) (node (node (lf 6789194545579406164104) (lf 1135002771930857502) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 100344827885064449117683724) (lf 936856485035114564) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 9298262528114529304756) (lf 107214061027356))) (node (node (node (lf 13221798021) (lf 963870381587324982) (lf 13221798021) (lf 13221798021)) (node (lf 31339638579221) (lf 139649520484396) (lf 31339638579221) (lf 31339638579221)) (node (lf 778315) (lf 8707655917696434176020) (lf 778315) (lf 778315)) (lf 8523849825)) (node (node (lf 9346855575561) (lf 1376272) (lf 9346855575561) (lf 9346855575561)) (node (lf 16711622837) (lf 1117010363385823310) (lf 16711622837) (lf 16711622837)) (node (lf 7047258181) (lf 114361557975096) (lf 7047258181) (lf 7047258181)) (lf 3178801)) (node (node (lf 1351717) (lf 954858784151683100) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 10403086356) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1135037413930598604) (lf 3252619)) (node (node (lf 26941055131661) (lf 1144030862041055262) (lf 26941055131661) (lf 26941055131661)) (node (lf 61028331806735) (lf 16510050422) (lf 61028331806735) (lf 61028331806735)) (lf 140204444672215) (lf 109964249595934))) (node (node (node (lf 1188959098322862084) (lf 1117004865827602499) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 9002857885867424759956) (lf 116559910174766) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1663131) (lf 127553416003606) (lf 1663131) (lf 1663131)) (lf 3514795)) (node (node (lf 29139004465171) (lf 98962489376784) (lf 29139004465171) (lf 29139004465171)) (node (lf 1564851) (lf 16912449632) (lf 1564851) (lf 1564851)) (lf 1892455) (lf 3506491)) (node (node (lf 10846928735012479320070) (lf 14362001436) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7047028805) (lf 1044925283906158628) (lf 7047028805) (lf 7047028805)) (lf 1144045712696983726) (lf 13087604752)) (node (node (lf 130304007577741) (lf 1116988376374771758) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027423944) (lf 7674485122781442850828) (lf 14027423944) (lf 14027423944)) (lf 2039929) (lf 1376419)))) (node (node (node (node (lf 1204359) (lf 1116987273641484332) (lf 1204359) (lf 1204359)) (node (lf 131403519221903) (lf 1135043456814514296) (lf 131403519221903) (lf 131403519221903)) (node (lf 1098999269653364932) (lf 82472901722126) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 136905708437688)) (node (node (lf 15944059559947) (lf 16644595832) (lf 15944059559947) (lf 15944059559947)) (node (lf 100617327796375) (lf 109963377180726) (lf 100617327796375) (lf 100617327796375)) (node (lf 8523603999) (lf 135250937036836) (lf 8523603999) (lf 8523603999)) (lf 3375389)) (node (node (lf 963870385950048390) (lf 14362001424) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12685058221) (lf 828747552983023628) (lf 12685058221) (lf 12685058221)) (lf 136904835915977) (lf 3359063)) (node (node (lf 128104984289447) (lf 954857684640038942) (lf 128104984289447) (lf 128104984289447)) (node (lf 99740291179273090748661770) (lf 1062946279485440048) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 139104933028053) (lf 548880))) (node (node (node (lf 2483200005) (lf 1135002771931029550) (lf 2483200005) (lf 2483200005)) (node (lf 11879702697) (lf 918828887218683948) (lf 11879702697) (lf 11879702697)) (node (lf 135254830145686) (lf 129751902421006) (lf 135254830145686) (lf 135254830145686)) (lf 1139548161054703804)) (node (node (lf 1171471) (lf 112155286552592) (lf 1171471) (lf 1171471)) (node (lf 12416639157) (lf 1144026463994495052) (lf 12416639157) (lf 12416639157)) (node (lf 1925351) (lf 8707691961886615994416) (lf 1925351) (lf 1925351)) (lf 3326245)) (node (node (lf 10551816850382935736334) (lf 94569274638364) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564857) (lf 10403037198) (lf 1564857) (lf 1564857)) (lf 9224444023324234301610) (lf 3260777)) (node (node (lf 8560118009301034123400) (lf 112155421147166) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 121510062301381) (lf 1130537660042870852) (lf 121510062301381) (lf 121510062301381)) (lf 66528440279095) (lf 112163272884252))) (node (node (node (lf 2617319431) (lf 1116992774085738550) (lf 2617319431) (lf 2617319431)) (node (lf 64325255864341) (lf 7822239238048180518958) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810643) (lf 90170020102166) (lf 1810643) (lf 1810643)) (lf 3162371)) (node (node (lf 44531361898505) (lf 918828887084204048) (lf 44531361898505) (lf 44531361898505)) (node (lf 16711622825) (lf 17046683726) (lf 16711622825) (lf 16711622825)) (node (lf 7852564549) (lf 127556503011396) (lf 7852564549) (lf 7852564549)) (lf 3375413)) (node (node (lf 95119098552453) (lf 12080021532) (lf 95119098552453) (lf 95119098552453)) (node (lf 117111747322053) (lf 738675561106538518) (lf 117111747322053) (lf 117111747322053)) (lf 9298226494919463764140) (lf 3375485)) (node (node (lf 59926672416781) (lf 139646433230878) (lf 59926672416781) (lf 59926672416781)) (node (lf 12322920488879407095822) (lf 1071984265065775208) (lf 12322920488879407095822) (lf 12322920488879407095822)) (lf 136905775308983) (lf 548894))) (node (node (node (lf 1188989885118226438) (lf 136347495546947) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1499191) (lf 11677728814) (lf 1499191) (lf 1499191)) (node (lf 6510321693) (lf 91270471270436) (lf 6510321693) (lf 6510321693)) (lf 3211529)) (node (node (lf 10182981046450943836164) (lf 12214255632) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1466539) (lf 139654889193596) (lf 1466539) (lf 1466539)) (lf 7986864231) (lf 3195205)) (node (node (lf 100617059377319) (lf 16912449564) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436416009) (lf 1130500274633703462) (lf 5436416009) (lf 5436416009)) (lf 16443662515) (lf 107214061027344)) (node (node (lf 8707709976289488486564) (lf 900819992307105846) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1728595) (lf 8707538819708075819020) (lf 1728595) (lf 1728595)) (lf 8121147497) (lf 139649252352126))))) (node (node (node (node (node (lf 90119) (lf 900827139401121836) (lf 90119) (lf 90119)) (node (lf 61026184060967) (lf 109962437705800) (lf 61026184060967) (lf 61026184060967)) (node (lf 16309215443) (lf 8707610877302113878028) (lf 16309215443) (lf 16309215443)) (lf 8121131113)) (node (node (lf 13490004101) (lf 1135023667417153620) (lf 13490004101) (lf 13490004101)) (node (lf 30239992635415) (lf 7822320306140008218676) (lf 30239992635415) (lf 30239992635415)) (node (lf 8389369885) (lf 9002803831672416895012) (lf 8389369885) (lf 8389369885)) (lf 3195149)) (node (node (lf 14295670933) (lf 13690830864) (lf 14295670933) (lf 14295670933)) (node (lf 9224227824150015983770) (lf 882790748243132424) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 15638257831) (lf 3162443)) (node (node (lf 6715398561535624495238) (lf 100066832859166) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 128106595131529) (lf 936839992360697894) (lf 128106595131529) (lf 128106595131529)) (lf 66528305913909) (lf 109962102112272))) (node (node (node (lf 1597579) (lf 810743601377476654) (lf 1597579) (lf 1597579)) (node (lf 7010555477762724118670) (lf 9297942734051098345516) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1098999269653250196) (lf 7674593210272011567118) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 1040507)) (node (node (lf 42334217805837) (lf 17046683715) (lf 42334217805837) (lf 42334217805837)) (node (lf 7010591510958326464662) (lf 12214599734) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794705) (lf 9076590809066900946982) (lf 794705) (lf 794705)) (lf 3522845)) (node (node (lf 1220745) (lf 16912449552) (lf 1220745) (lf 1220745)) (node (lf 4228309023) (lf 936825696562053132) (lf 4228309023) (lf 4228309023)) (lf 1117020816129425608) (lf 3342681)) (node (node (lf 97318121808009) (lf 1144008871808172062) (lf 97318121808009) (lf 97318121808009)) (node (lf 42336231399437) (lf 1044936279022436408) (lf 42336231399437) (lf 42336231399437)) (lf 139104664461525) (lf 139648916504592))) (node (node (node (lf 11074084997) (lf 900827139937992756) (lf 11074084997) (lf 11074084997)) (node (lf 12282405043) (lf 9371864818334892130348) (lf 12282405043) (lf 12282405043)) (node (lf 6510256201) (lf 8781587005880947834894) (lf 6510256201) (lf 6510256201)) (lf 140204310257855)) (node (node (lf 43433863667727) (lf 95668786282512) (lf 43433863667727) (lf 43433863667727)) (node (lf 16711622839) (lf 136353133035596) (lf 16711622839) (lf 16711622839)) (node (lf 1925315) (lf 127555160834096) (lf 1925315) (lf 1925315)) (lf 3375405)) (node (node (lf 319523) (lf 117659019165724) (lf 319523) (lf 319523)) (node (lf 104466222612656) (lf 1071941932995690510) (lf 104466222612656) (lf 104466222612656)) (lf 139104127639757) (lf 3162479)) (node (node (lf 7181033515) (lf 639006) (lf 7181033515) (lf 7181033515)) (node (lf 8707854109071898132676) (lf 16846225512) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 65427854778423) (lf 11275624478))) (node (node (node (lf 10134560903) (lf 954873085252239432) (lf 10134560903) (lf 10134560903)) (node (lf 134702322573477) (lf 109962840309806) (lf 134702322573477) (lf 134702322573477)) (node (lf 1827019) (lf 6789194535126662774806) (lf 1827019) (lf 1827019)) (lf 3285391)) (node (node (lf 44533509398537) (lf 918829986595848208) (lf 44533509398537) (lf 44533509398537)) (node (lf 1007679) (lf 139652204838996) (lf 1007679) (lf 1007679)) (lf 15638241445) (lf 3506487)) (node (node (lf 8412526040113757855906) (lf 1144024264971190300) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8412634141899923931268) (lf 747687708499165220) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 140203773485231) (lf 3383707)) (node (node (lf 97318390292645) (lf 810742502201393196) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535523155985) (lf 7674476113383164837896) (lf 44535523155985) (lf 44535523155985)) (lf 140204310192311) (lf 94569275613228)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107213927071788) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 91277957943850287122169870) (lf 14228455508) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7852433477) (lf 9002803818478277361676) (lf 7852433477) (lf 7852433477)) (lf 8121032761)) (node (node (lf 1006739467) (lf 1335392) (lf 1006739467) (lf 1006739467)) (node (lf 93696104703966975552176150) (lf 117659824472116) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1826911) (lf 9076626836764408348708) (lf 1826911) (lf 1826911)) (lf 3457297)) (node (node (lf 10256632915856606773254) (lf 6443089936) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8389107765) (lf 1071941932593037320) (lf 8389107765) (lf 8389107765)) (lf 1908841) (lf 3359055)) (node (node (lf 8486322024707295297670) (lf 1376286) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1044949476249731208) (lf 1130504673351368752) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 139104933028083) (lf 10939383824))) (node (node (node (lf 1089541) (lf 954858789453594670) (lf 1089541) (lf 1089541)) (node (lf 1450033) (lf 98967589650476) (lf 1450033) (lf 1450033)) (node (lf 7986667543) (lf 101164599672846) (lf 7986667543) (lf 7986667543)) (lf 2056427)) (node (node (lf 112711552835717) (lf 1144050655733727352) (lf 112711552835717) (lf 112711552835717)) (node (lf 9076653869361651826838) (lf 13422411848) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942183) (lf 127554489745446) (lf 942183) (lf 942183)) (lf 3473695)) (node (node (lf 237595) (lf 95660598870044) (lf 237595) (lf 237595)) (node (lf 8523341855) (lf 1107970729880502284) (lf 8523341855) (lf 8523341855)) (lf 1117020816129196200) (lf 3539291)) (node (node (lf 128104447385737) (lf 95663954444318) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928551661581) (lf 1130538758749208632) (lf 59928551661581) (lf 59928551661581)) (lf 9298276040563618513076) (lf 94568939094044))) (node (node (node (lf 13221601413) (lf 1144013272338382900) (lf 13221601413) (lf 13221601413)) (node (lf 16308953267) (lf 11543511084) (lf 16308953267) (lf 16308953267)) (node (lf 778333) (lf 91269397528596) (lf 778333) (lf 778333)) (lf 1148555359906676926)) (node (node (lf 11678113930) (lf 11274928144) (lf 11678113930) (lf 11678113930)) (node (lf 12416622761) (lf 14227767374) (lf 12416622761) (lf 12416622761)) (node (lf 8929278100447367282850) (lf 8781587024572645507120) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408175)) (node (node (lf 1368227) (lf 918828887084204060) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 747682760227078164) (lf 1614019) (lf 1614019)) (lf 139104127590573) (lf 3277173)) (node (node (lf 15772016811) (lf 963886874261880862) (lf 15772016811) (lf 15772016811)) (node (lf 61028331806795) (lf 16846274670) (lf 61028331806795) (lf 61028331806795)) (lf 136905775538391) (lf 98966985670686))) (node (node (node (lf 11208417415) (lf 13691543628) (lf 11208417415) (lf 11208417415)) (node (lf 134702322458773) (lf 11677581358) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056403) (lf 101165136543766) (lf 2056403) (lf 2056403)) (lf 3416479)) (node (node (lf 1543675923) (lf 1135002771930857488) (lf 1543675923) (lf 1543675923)) (node (lf 1548459) (lf 138552827412566) (lf 1548459) (lf 1548459)) (lf 16443547845) (lf 3277113)) (node (node (lf 1368103) (lf 139646433083420) (lf 1368103) (lf 1368103)) (node (lf 5436416069) (lf 11007123492) (lf 5436416069) (lf 5436416069)) (lf 131407344877742) (lf 10938974224)) (node (node (lf 97318390243469) (lf 11544100908) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750395921) (lf 107761266884616) (lf 53331750395921) (lf 53331750395921)) (lf 9150697582724241866934) (lf 109964250382408)))) (node (node (node (node (lf 1335429) (lf 11543273516) (lf 1335429) (lf 1335429)) (node (lf 97318524477583) (lf 16644374648) (lf 97318524477583) (lf 97318524477583)) (node (lf 102762974726246480931749908) (lf 6493920524759159963662) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 136905775456441)) (node (node (lf 13624270987) (lf 139648916504672) (lf 13624270987) (lf 13624270987)) (node (lf 101717107859607) (lf 139650057355316) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510338079) (lf 129753378816036) (lf 6510338079) (lf 6510338079)) (lf 3162391)) (node (node (lf 12282159239) (lf 14227767312) (lf 12282159239) (lf 12282159239)) (node (lf 1548469) (lf 738675560435449868) (lf 1548469) (lf 1548469)) (lf 13282196222757368004680) (lf 3539279)) (node (node (lf 128104447402149) (lf 900814488306286622) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663051) (lf 936845489918836784) (lf 1663051) (lf 1663051)) (lf 139104664576181) (lf 13087014928))) (node (node (node (lf 1409392645) (lf 13087653934) (lf 1409392645) (lf 1409392645)) (node (lf 167129056116752) (lf 7527172396562072010796) (lf 167129056116752) (lf 167129056116752)) (node (lf 135254830145746) (lf 107761669537806) (lf 135254830145746) (lf 135254830145746)) (lf 139104664527069)) (node (node (lf 112161729912970) (lf 11274518544) (lf 112161729912970) (lf 112161729912970)) (node (lf 1405189058262908980) (lf 139651399532616) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1990885) (lf 135251071254566) (lf 1990885) (lf 1990885)) (lf 3195173)) (node (node (lf 10478020865789331144716) (lf 245788) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12819292335) (lf 792718756098211854) (lf 12819292335) (lf 12819292335)) (lf 16040960235) (lf 3309923)) (node (node (lf 8560118009301034123428) (lf 12080021534) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 100344827939109294114947084) (lf 1044942876092203076) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 9298276040562678857908) (lf 98966985670684))) (node (node (node (lf 1105927) (lf 100066497658934) (lf 1105927) (lf 1105927)) (node (lf 29140480991253) (lf 9372062976718496792620) (lf 29140480991253) (lf 29140480991253)) (node (lf 680011) (lf 107762072190996) (lf 680011) (lf 680011)) (lf 8523817057)) (node (node (lf 26939175854093) (lf 136350717116432) (lf 26939175854093) (lf 26939175854093)) (node (lf 1515689) (lf 786510) (lf 1515689) (lf 1515689)) (node (lf 7047258149) (lf 8560226100085774745656) (lf 7047258149) (lf 7047258149)) (lf 3211569)) (node (node (lf 10773348923200854310916) (lf 963865983540641820) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 97926681079912863791333380) (lf 16845537300) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1135037413930598572) (lf 3449251)) (node (node (lf 59926403964941) (lf 14362001438) (lf 59926403964941) (lf 59926403964941)) (node (lf 12322920488879407095882) (lf 16846340214) (lf 12322920488879407095882) (lf 12322920488879407095882)) (lf 140204444672183) (lf 10939383838))) (node (node (node (lf 9740205138888510980100) (lf 639043) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 9002839869819446395028) (lf 117659421818926) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9224371956932425629850) (lf 129752439291926) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3547567)) (node (node (lf 46731190509587) (lf 12080021520) (lf 46731190509587) (lf 46731190509587)) (node (lf 1564843) (lf 17046683744) (lf 1564843) (lf 1564843)) (lf 7449944167) (lf 3350935)) (node (node (lf 10847144907794593103878) (lf 786460) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4899512329) (lf 1062939682415673380) (lf 4899512329) (lf 4899512329)) (lf 1990771) (lf 94568939094032)) (node (node (lf 130303739076749) (lf 12080971828) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027423944) (lf 6051198665889813790732) (lf 14027423944) (lf 14027423944)) (lf 8121147509) (lf 1597608)))) (node (node (node (node (lf 1335431) (lf 1135001675037114412) (lf 1335431) (lf 1335431)) (node (lf 96218744414351) (lf 1144050656069271672) (lf 96218744414351) (lf 96218744414351)) (node (lf 990909030104334484) (lf 6493992582353198022670) (lf 990909030104334484) (lf 990909030104334484)) (lf 1121531563521933496)) (node (node (lf 24740957888523) (lf 16912769148) (lf 24740957888523) (lf 24740957888523)) (node (lf 135801968418983) (lf 12214452278) (lf 135801968418983) (lf 135801968418983)) (node (lf 17114587351) (lf 6789194543922755797030) (lf 17114587351) (lf 17114587351)) (lf 3391773)) (node (node (lf 1237141) (lf 1117010363385823248) (lf 1237141) (lf 1237141)) (node (lf 16980091061) (lf 882790748511567884) (lf 16980091061) (lf 16980091061)) (lf 136904835915945) (lf 3424599)) (node (node (lf 101716168335497) (lf 94564442800158) (lf 101716168335497) (lf 101716168335497)) (node (lf 15772262603) (lf 1071953478740197424) (lf 15772262603) (lf 15772262603)) (lf 139104933028021) (lf 1597456))) (node (node (node (lf 4630683653) (lf 1135014320159031342) (lf 4630683653) (lf 4630683653)) (node (lf 11879686313) (lf 7822338316140471222316) (lf 11879686313) (lf 11879686313)) (node (lf 1108007568553951382) (lf 130851414065166) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1139548161054572732)) (node (node (lf 25840603766799) (lf 245776) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416639157) (lf 954875277631717452) (lf 12416639157) (lf 12416639157)) (node (lf 1990887) (lf 9076626843361478115376) (lf 1990887) (lf 1990887)) (lf 3162407)) (node (node (lf 10551960965571011592206) (lf 109962437656604) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564849) (lf 16845488142) (lf 1564849) (lf 1564849)) (lf 1941613) (lf 3309929)) (node (node (lf 8560118009301034107016) (lf 13690830878) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 130306155323589) (lf 1107993270875504708) (lf 130306155323589) (lf 130306155323589)) (lf 66528440148023) (lf 1335324))) (node (node (node (lf 1543626759) (lf 1135007172595253302) (lf 1543626759) (lf 1543626759)) (node (lf 64324987297813) (lf 100067235512366) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810635) (lf 8707601875600417259542) (lf 1810635) (lf 1810635)) (lf 3187075)) (node (node (lf 44533509398543) (lf 11543085072) (lf 44533509398543) (lf 44533509398543)) (node (lf 516157) (lf 117661971955796) (lf 516157) (lf 516157)) (node (lf 6778560549) (lf 127557308317776) (lf 6778560549) (lf 6778560549)) (lf 3424565)) (node (node (lf 125905692598437) (lf 1144013269854748700) (lf 125905692598437) (lf 125905692598437)) (node (lf 125907840344261) (lf 1130500273559961622) (lf 125907840344261) (lf 125907840344261)) (lf 1135037413527748780) (lf 3391869)) (node (node (lf 59926403915789) (lf 16643981342) (lf 59926403915789) (lf 59926403915789)) (node (lf 12322920488879339945998) (lf 1130534363923857512) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 140204310421719) (lf 1597470))) (node (node (node (lf 1188989885118226436) (lf 138546787237955) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 65425170178103) (lf 136351119769646) (lf 65425170178103) (lf 65425170178103)) (node (lf 6241820749) (lf 8707610890496253411364) (lf 6241820749) (lf 6241820749)) (lf 3227913)) (node (node (lf 10182981059645083369476) (lf 1144014369366392848) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1466523) (lf 698134917183275016) (lf 1466523) (lf 1466523)) (lf 7449927719) (lf 3227973)) (node (node (lf 96218610196615) (lf 17046683676) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729796874249) (lf 828753601303609382) (lf 57729796874249) (lf 57729796874249)) (lf 16577880243) (lf 98966985670672)) (node (node (lf 8707655931444491223180) (lf 100066833055798) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5839167571) (lf 6789140486433576091660) (lf 5839167571) (lf 5839167571)) (lf 66528440295481) (lf 783720904101576748))))) (node (node (node (node (node (lf 155655) (lf 918828892922937388) (lf 155655) (lf 155655)) (node (lf 61026184060943) (lf 954873083440300104) (lf 61026184060943) (lf 61026184060943)) (node (lf 14430134419) (lf 6789194529629104635916) (lf 14430134419) (lf 14430134419)) (lf 66528306077753)) (node (node (lf 110512261111941) (lf 14362632278) (lf 110512261111941) (lf 110512261111941)) (node (lf 65424633159703) (lf 9371846808334429126708) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832804045) (lf 101166076067876) (lf 14832804045) (lf 14832804045)) (lf 3244301)) (node (node (lf 954862087049461892) (lf 1117004865827602448) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1548349) (lf 10402988040) (lf 1548349) (lf 1548349)) (lf 16577847527) (lf 3375437)) (node (node (lf 8486322024707362447522) (lf 112161460944926) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 128107132035209) (lf 1044926383417786406) (lf 128107132035209) (lf 128107132035209)) (lf 68727329300533) (lf 109955995164688))) (node (node (node (lf 1335443) (lf 819750800632234030) (lf 1335443) (lf 1335443)) (node (lf 8781505959783715651750) (lf 7379508371979579588652) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1761367) (lf 6789194530728616263694) (lf 1761367) (lf 1761367)) (lf 2072827)) (node (node (lf 81000834017446539126980612) (lf 17047249022) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9076653869361651925158) (lf 136351656640566) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 843877) (lf 101166210285606) (lf 843877) (lf 843877)) (lf 3359007)) (node (node (lf 12416360585) (lf 17046683664) (lf 12416360585) (lf 12416360585)) (node (lf 8523341879) (lf 1044920335097200652) (lf 8523341879) (lf 8523341879)) (lf 1117020816129425576) (lf 3359067)) (node (node (lf 128104984289445) (lf 95662746484766) (lf 128104984289445) (lf 128104984289445)) (node (lf 59928820162629) (lf 1130531062167699512) (lf 59928820162629) (lf 59928820162629)) (lf 139104664461493) (lf 139646432993296))) (node (node (node (lf 13221568645) (lf 12080144436) (lf 13221568645) (lf 13221568645)) (node (lf 12148170899) (lf 11543363628) (lf 12148170899) (lf 12148170899)) (node (lf 8120967253) (lf 9002947934765865107470) (lf 8120967253) (lf 8120967253)) (lf 1148555360443678942)) (node (node (lf 81605370723237347941498886) (lf 100066832859152) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12416639145) (lf 138552156323916) (lf 12416639145) (lf 12416639145)) (node (lf 1925283) (lf 129754184122416) (lf 1925283) (lf 1925283)) (lf 3391789)) (node (node (lf 352291) (lf 11275075612) (lf 352291) (lf 352291)) (node (lf 565315) (lf 1130534357884059662) (lf 565315) (lf 565315)) (lf 139104127639725) (lf 3244399)) (node (node (lf 11745468587) (lf 136347495546910) (lf 11745468587) (lf 11745468587)) (node (lf 8117504253868195217548) (lf 15838961772) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 113039213253971786519593046) (lf 94568939094046))) (node (node (node (lf 11208302727) (lf 963880282359513160) (lf 11208302727) (lf 11208302727)) (node (lf 101716973625493) (lf 112161863598126) (lf 101716973625493) (lf 101716973625493)) (node (lf 2056415) (lf 96767089967126) (lf 2056415) (lf 2056415)) (lf 3293443)) (node (node (lf 10035389073414974177288) (lf 95662746484752) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 94905178124558540946620442) (lf 14362083414) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 16443613413) (lf 3178809)) (node (node (lf 8412490009117514285188) (lf 13690830876) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412670170696942895236) (lf 792723704772952100) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 140203773452463) (lf 3178881)) (node (node (lf 97318390292621) (lf 900814494748966956) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750412361) (lf 6493893499862860808200) (lf 53331750412361) (lf 53331750412361)) (lf 9372063017957968363734) (lf 107213927809068)))) (node (node (node (node (lf 1106053) (lf 954857689941966892) (lf 1106053) (lf 1106053)) (node (lf 97318524510375) (lf 14362673238) (lf 97318524510375) (lf 97318524510375)) (node (lf 5704818709) (lf 8707691942095406694412) (lf 5704818709) (lf 5704818709)) (lf 991289)) (node (node (lf 5033287691) (lf 1597536) (lf 5033287691) (lf 5033287691)) (node (lf 93696104730988573316399126) (lf 12080382004) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510338135) (lf 107763145932836) (lf 6510338135) (lf 6510338135)) (lf 3522833)) (node (node (lf 10256777044238822162438) (lf 638992) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4094009373) (lf 698136016963354636) (lf 4094009373) (lf 4094009373)) (lf 13282196222757368004680) (lf 3408207)) (node (node (lf 97318121824421) (lf 136350717116446) (lf 97318121824421) (lf 97318121824421)) (node (lf 127556839309448) (lf 882802294390292528) (lf 127556839309448) (lf 127556839309448)) (lf 136905641320661) (lf 116559171977232))) (node (node (node (lf 872488965) (lf 95668451147822) (lf 872488965) (lf 872488965)) (node (lf 26941189365777) (lf 7527091331768779194412) (lf 26941189365777) (lf 26941189365777)) (node (lf 12618104422856248672278) (lf 7674674275065304383502) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2072701)) (node (node (lf 94567463469188) (lf 1144050653250650179) (lf 94567463469188) (lf 94567463469188)) (node (lf 1515577) (lf 9371900862525073948744) (lf 1515577) (lf 1515577)) (node (lf 106994141370981130044981282) (lf 129753513033766) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490079)) (node (node (lf 253979) (lf 112155286552604) (lf 253979) (lf 253979)) (node (lf 1564855) (lf 698139315632504846) (lf 1564855) (lf 1564855)) (lf 1117020815994978472) (lf 3318163)) (node (node (lf 128104984289417) (lf 11677319198) (lf 128104984289417) (lf 128104984289417)) (node (lf 100344827939109294114947140) (lf 13154607172) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 9298276040563618382004) (lf 107213926793244))) (node (node (node (lf 11074183301) (lf 900827140072210486) (lf 11074183301) (lf 11074183301)) (node (lf 8929043885775664726162) (lf 136350985551916) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 761931) (lf 96766955749396) (lf 761931) (lf 761931)) (lf 9408965512754617893054)) (node (node (lf 11678113926) (lf 116559507521552) (lf 11678113926) (lf 11678113926)) (node (lf 1515701) (lf 117654187327566) (lf 1515701) (lf 1515701)) (node (lf 7315726437) (lf 9076734929752535203888) (lf 7315726437) (lf 7315726437)) (lf 3457327)) (node (node (lf 1400995) (lf 11543085084) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 828747553519894548) (lf 1613893) (lf 1613893)) (lf 130307497500845) (lf 3162487)) (node (node (lf 1417261) (lf 14227767326) (lf 1417261) (lf 1417261)) (node (lf 44535523139599) (lf 16375832692) (lf 44535523139599) (lf 44535523139599)) (lf 136905775538359) (lf 100066497314846))) (node (node (node (lf 1122313) (lf 13690830915) (lf 1122313) (lf 1122313)) (node (lf 6936804533563976614036) (lf 1116988373153202222) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728667) (lf 107762206408726) (lf 1728667) (lf 1728667)) (lf 3449251)) (node (node (lf 7748434236364146507923) (lf 1144009971319816208) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548443) (lf 139652339056726) (lf 1548443) (lf 1548443)) (lf 16443547813) (lf 3359035)) (node (node (lf 30239724199943) (lf 116554675683356) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729796874309) (lf 11006861348) (lf 57729796874309) (lf 57729796874309)) (lf 139654017663150) (lf 10938990608)) (node (node (lf 130304007577765) (lf 95668786692142) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750363153) (lf 114358336749576) (lf 53331750363153) (lf 53331750363153)) (lf 9372063017957162926262) (lf 112161461657676)))) (node (node (node (node (lf 1597573) (lf 13087637548) (lf 1597573) (lf 1597573)) (node (lf 131403519221927) (lf 16912810108) (lf 131403519221927) (lf 131403519221927)) (node (lf 134704470319301) (lf 81373390077966) (lf 134704470319301) (lf 134704470319301)) (lf 136905641238713)) (node (node (lf 7453250302387237781643) (lf 16644333688) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135802102669479) (lf 900819986267308086) (lf 135802102669479) (lf 135802102669479)) (node (lf 6376054815) (lf 130852890460196) (lf 6376054815) (lf 6376054815)) (lf 3277079)) (node (node (lf 14429642887) (lf 1117009263874179088) (lf 14429642887) (lf 14429642887)) (node (lf 1548461) (lf 747682759690207244) (lf 1548461) (lf 1548461)) (lf 1621361843598311496) (lf 3244369)) (node (node (lf 101716705222823) (lf 918828887084204062) (lf 101716705222823) (lf 101716705222823)) (node (lf 5302231115) (lf 1044931880975925296) (lf 5302231115) (lf 5302231115)) (lf 134706483601589) (lf 286736))) (node (node (node (lf 2483134469) (lf 1116988376039227438) (lf 2483134469) (lf 2483134469)) (node (lf 97318524526761) (lf 109962706092076) (lf 97318524526761) (lf 97318524526761)) (node (lf 122060220809366) (lf 114358739402766) (lf 122060220809366) (lf 122060220809366)) (lf 139104664527037)) (node (node (lf 918828891447050372) (lf 229392) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 171531867463734) (lf 13690847308) (lf 171531867463734) (lf 171531867463734)) (node (lf 1876163) (lf 8781587019075087368230) (lf 1876163) (lf 1876163)) (lf 3227941)) (node (node (lf 10478164998020038606868) (lf 138546786844700) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 17114325175) (lf 828747553117241358) (lf 17114325175) (lf 17114325175)) (lf 15906726059) (lf 3178857)) (node (node (lf 8560081976655523119240) (lf 12214255646) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 100344827939109294114897932) (lf 1071964473856475204) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 2023543) (lf 100066497314844))) (node (node (node (lf 1006706695) (lf 12215148598) (lf 1006706695) (lf 1006706695)) (node (lf 31339638464533) (lf 98967723868206) (lf 31339638464533) (lf 31339638464533)) (node (lf 104576584825608356753915930) (lf 114359142055956) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 8389599329)) (node (node (lf 44531361898509) (lf 783720896249823248) (lf 44531361898509) (lf 44531361898509)) (node (lf 16711622825) (lf 16643981390) (lf 16711622825) (lf 16711622825)) (node (lf 7315693637) (lf 9002947957855609290808) (lf 7315693637) (lf 7315693637)) (lf 3244337)) (node (node (lf 10773348927598900822020) (lf 11677319196) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97926681115941660810297348) (lf 1044920335634071572) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1067481769849749676) (lf 3187075)) (node (node (lf 26941055082509) (lf 1117010363385823262) (lf 26941055082509) (lf 26941055082509)) (node (lf 12322848423588720623630) (lf 1044949473161969744) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 136905775440087) (lf 10939531294))) (node (node (node (lf 9740205138888510980100) (lf 1597518) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 9002857884217955877012) (lf 9150548926545760272430) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510321741) (lf 130851950936086) (lf 6510321741) (lf 6510321741)) (lf 3383707)) (node (node (lf 29139004465157) (lf 900819985864507408) (lf 29139004465157) (lf 29139004465157)) (node (lf 1564827) (lf 138555109113976) (lf 1564827) (lf 1564827)) (lf 7986815079) (lf 3547567)) (node (node (lf 10847144912192639614982) (lf 139646433230876) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259970569) (lf 1098968479434702884) (lf 57729259970569) (lf 57729259970569)) (lf 7986913395) (lf 107213926793232)) (node (node (lf 130304812884109) (lf 1116991674909655092) (lf 130304812884109) (lf 130304812884109)) (node (lf 1712332) (lf 6493920523659648335884) (lf 1712332) (lf 1712332)) (lf 8121147497) (lf 136350717468792)))) (node (node (node (node (lf 1597575) (lf 1135001672419401772) (lf 1597575) (lf 1597575)) (node (lf 131403384971431) (lf 7527055302971760164908) (lf 131403384971431) (lf 131403384971431)) (node (lf 1098999269653364884) (lf 90169483231246) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 136905708339384)) (node (node (lf 24740957921293) (lf 16912449603) (lf 24740957921293) (lf 24740957921293)) (node (lf 105015642742935) (lf 116560447045686) (lf 105015642742935) (lf 105015642742935)) (node (lf 17047478486) (lf 96768163708966) (lf 17047478486) (lf 17047478486)) (lf 3440925)) (node (node (lf 10134659209) (lf 786448) (lf 10134659209) (lf 10134659209)) (node (lf 16980091053) (lf 10403020812) (lf 16980091053) (lf 16980091053)) (lf 136904835899593) (lf 3490135)) (node (node (lf 128105521160359) (lf 11543085086) (lf 128105521160359) (lf 128105521160359)) (node (lf 13758980235) (lf 882806692436803640) (lf 13758980235) (lf 13758980235)) (lf 136905641205973) (lf 136350381572112))) (node (node (node (lf 4630814725) (lf 1144009973803499566) (lf 4630814725) (lf 4630814725)) (node (lf 97318457409704) (lf 112161729380396) (lf 97318457409704) (lf 97318457409704)) (node (lf 6510272597) (lf 135249460641806) (lf 6510272597) (lf 6510272597)) (lf 1139548160517701820)) (node (node (lf 43432789811215) (lf 138546786844688) (lf 43432789811215) (lf 43432789811215)) (node (lf 136901614297269) (lf 116561923440716) (lf 136901614297269) (lf 136901614297269)) (node (lf 1892547) (lf 107763951239216) (lf 1892547) (lf 1892547)) (lf 3260711)) (node (node (lf 10551960982613777399830) (lf 112161460944924) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548473) (lf 936833944174329870) (lf 1548473) (lf 1548473)) (lf 68726792233005) (lf 3342697)) (node (node (lf 1400875) (lf 1117004865827602462) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 13959913552) (lf 114912724033677) (lf 114912724033677)) (lf 69826975260727) (lf 548892))) (node (node (node (lf 2617368583) (lf 1144014371850010678) (lf 2617368583) (lf 2617368583)) (node (lf 93091568025198314593337380) (lf 9297978763947629002798) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 2056413) (lf 9076536757075279380502) (lf 2056413) (lf 2056413)) (lf 3195139)) (node (node (lf 26939175837705) (lf 1116987273641295888) (lf 26939175837705) (lf 26939175837705)) (node (lf 516147) (lf 14227865684) (lf 516147) (lf 516147)) (node (lf 15906709733) (lf 130855843250256) (lf 15906709733) (lf 15906709733)) (lf 3522869)) (node (node (lf 99517145063557) (lf 12214255644) (lf 99517145063557) (lf 99517145063557)) (node (lf 112713432342661) (lf 10403102742) (lf 112713432342661) (lf 112713432342661)) (lf 1957999) (lf 3416479)) (node (node (lf 90671650296583557193433100) (lf 16912449566) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1712209) (lf 1071986464089030764) (lf 1712209) (lf 1712209)) (lf 140204310421687) (lf 138546787147806))) (node (node (node (lf 11342520455) (lf 963886874261880899) (lf 11342520455) (lf 11342520455)) (node (lf 31339772698647) (lf 138550143057966) (lf 31339772698647) (lf 31339772698647)) (node (lf 6241820701) (lf 6789194542823244169252) (lf 6241820701) (lf 6241820701)) (lf 3260681)) (node (node (lf 12147925139) (lf 109956397858832) (lf 12147925139) (lf 12147925139)) (node (lf 2056371) (lf 698136016694919176) (lf 2056371) (lf 2056371)) (lf 7986798631) (lf 3260741)) (node (node (lf 127005338443943) (lf 1144052852273938460) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047028745) (lf 882796796832153638) (lf 7047028745) (lf 7047028745)) (lf 9224480056519836713138) (lf 100066497314832)) (node (node (lf 8707709976289488486540) (lf 12215189558) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14430150867) (lf 90169349013516) (lf 14430150867) (lf 14430150867)) (lf 8121147449) (lf 878297596391964716))))) (node (node (node (node (node (lf 286727) (lf 918841537910636588) (lf 286727) (lf 286727)) (node (lf 61026049777679) (lf 13423149128) (lf 61026049777679) (lf 61026049777679)) (node (lf 1744981) (lf 7674638245168773726220) (lf 1744981) (lf 1744981)) (lf 8121131065)) (node (node (lf 13490266249) (lf 14362001475) (lf 13490266249) (lf 13490266249)) (node (lf 93694038668630720082395158) (lf 12080234548) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16980353237) (lf 8560118002699601379364) (lf 16980353237) (lf 16980353237)) (lf 3162383)) (node (node (lf 1237015) (lf 116553870327824) (lf 1237015) (lf 1237015)) (node (lf 4094074925) (lf 16845438984) (lf 4094074925) (lf 4094074925)) (lf 16040911015) (lf 3457357)) (node (node (lf 8486285992611741450374) (lf 11274928158) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127557309112516) (lf 1130531060959739942) (lf 127557309112516) (lf 127557309112516)) (lf 68727329169461) (lf 109964249595920))) (node (node (node (lf 1597587) (lf 918841538044854318) (lf 1597587) (lf 1597587)) (node (lf 8781505959783715651726) (lf 7527082324569524437036) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5839151127) (lf 96766553096206) (lf 5839151127) (lf 5839151127)) (lf 2089211)) (node (node (lf 81000834017453136196747268) (lf 1135043456478969976) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 9076653869361651925142) (lf 138550679928886) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942181) (lf 107763280150566) (lf 942181) (lf 942181)) (lf 3408159)) (node (node (lf 1515657) (lf 11274534940) (lf 1515657) (lf 1515657)) (node (lf 4228243487) (lf 1062934733606715404) (lf 4228243487) (lf 4228243487)) (lf 1049465172316979368) (lf 3391835)) (node (node (lf 101716168319113) (lf 954858784151683102) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535388872717) (lf 1130534360702631992) (lf 44535388872717) (lf 44535388872717)) (lf 139104664330421) (lf 10938990620))) (node (node (node (lf 10000375941) (lf 1116991671687995444) (lf 10000375941) (lf 10000375941)) (node (lf 16308936883) (lf 116559775957036) (lf 16308936883) (lf 16308936883)) (node (lf 1549304248285167688) (lf 9076734911060837531662) (lf 1549304248285167688) (lf 1549304248285167688)) (lf 1148555360443678910)) (node (node (lf 95667109314694) (lf 109962437656592) (lf 95667109314694) (lf 95667109314694)) (node (lf 136901614297257) (lf 139651667968076) (lf 136901614297257) (lf 136901614297257)) (node (lf 1990851) (lf 130853695766576) (lf 1990851) (lf 1990851)) (lf 3457325)) (node (node (lf 417827) (lf 1376284) (lf 417827) (lf 417827)) (node (lf 614467) (lf 698140415546802196) (lf 614467) (lf 614467)) (lf 130307900154029) (lf 3285391)) (node (node (lf 11611234443) (lf 138546787237918) (lf 11611234443) (lf 11611234443)) (node (lf 8707854109071898132620) (lf 16846258284) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 113038991888536552793096246) (lf 107213926793246))) (node (node (node (lf 10134610055) (lf 963880284506996808) (lf 10134610055) (lf 10134610055)) (node (lf 134702591025317) (lf 963865983540903982) (lf 134702591025317) (lf 134702591025317)) (node (lf 1826971) (lf 8707655918795945803798) (lf 1826971) (lf 1826971)) (lf 3318163)) (node (node (lf 10035389090457605750796) (lf 954858784151683088) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1564861) (lf 1144031961552781398) (lf 1564861) (lf 1564861)) (lf 15906676933) (lf 3211577)) (node (node (lf 8412526037914533249156) (lf 1117004865827602460) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670172895966150788) (lf 882795697320525860) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 139654017663206) (lf 3211649)) (node (node (lf 130304007577771) (lf 918828893258481708) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535523123217) (lf 7674485120582419595272) (lf 44535523123217) (lf 44535523123217)) (lf 9372063017957968363702) (lf 95668787241006)))) (node (node (node (node (lf 1138821) (lf 94568939520044) (lf 1138821) (lf 1138821)) (node (lf 97318524510351) (lf 1376352) (lf 97318524510351) (lf 97318524510351)) (node (lf 7852433429) (lf 8560226075896518934540) (lf 7852433429) (lf 7852433429)) (lf 8121032761)) (node (node (lf 9597722763) (lf 136350381572192) (lf 9597722763) (lf 9597722763)) (node (lf 101717107957927) (lf 136351522422836) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510338127) (lf 114360215797796) (lf 6510338127) (lf 6510338127)) (lf 3195157)) (node (node (lf 12282159251) (lf 136347495546896) (lf 12282159251) (lf 12282159251)) (node (lf 8389107757) (lf 698139315498287116) (lf 8389107757) (lf 8389107757)) (lf 1621361843598311524) (lf 3440975)) (node (node (lf 101716168335525) (lf 783720896249823262) (lf 101716168335525) (lf 101716168335525)) (node (lf 127557309112456) (lf 11812429872) (lf 127557309112456) (lf 127557309112456)) (lf 136905641320629) (lf 10939531280))) (node (node (node (lf 2483101701) (lf 11678277678) (lf 2483101701) (lf 2483101701)) (node (lf 1369121227842879504) (lf 7822239236948668891180) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 135804116164759) (lf 8560117990604973473806) (lf 135804116164759) (lf 135804116164759)) (lf 8389566573)) (node (node (lf 112159649513604) (lf 1144052854756982908) (lf 112159649513604) (lf 112159649513604)) (node (lf 66524279136309) (lf 136352864600136) (lf 66524279136309) (lf 66524279136309)) (node (lf 1892581) (lf 130853024677926) (lf 1892581) (lf 1892581)) (lf 3522847)) (node (node (lf 1269907) (lf 5234737180) (lf 1269907) (lf 1269907)) (node (lf 1564847) (lf 738675560569667598) (lf 1564847) (lf 1564847)) (lf 7449976939) (lf 3514795)) (node (node (lf 128105521160329) (lf 1116988373152940062) (lf 128105521160329) (lf 128105521160329)) (node (lf 100344237589254090412032012) (lf 16845930564) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 9150688575524852891828) (lf 95668450738204))) (node (node (node (lf 13221666949) (lf 100060793167926) (lf 13221666949) (lf 13221666949)) (node (lf 1482805) (lf 138550008840236) (lf 1482805) (lf 1482805)) (node (lf 1007709) (lf 7674638249566820237332) (lf 1007709) (lf 1007709)) (lf 8523849849)) (node (node (lf 95667109314694) (lf 11275075600) (lf 95667109314694) (lf 95667109314694)) (node (lf 16711622837) (lf 14362001486) (lf 16711622837) (lf 16711622837)) (node (lf 7852597349) (lf 107764488110136) (lf 7852597349) (lf 7852597349)) (lf 3506479)) (node (node (lf 1466531) (lf 1116987273641295900) (lf 1466531) (lf 1466531)) (node (lf 46734412161093) (lf 882790749048438804) (lf 46734412161093) (lf 46734412161093)) (lf 139104127393965) (lf 3228023)) (node (node (lf 26941055131685) (lf 1117009263874179102) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232238784527) (lf 16846323828) (lf 52232238784527) (lf 52232238784527)) (lf 140204444672231) (lf 100060054863902))) (node (node (node (lf 40133315338247) (lf 13691805772) (lf 40133315338247) (lf 40133315338247)) (node (lf 9002857885867424759972) (lf 7896161322331974303790) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056395) (lf 114359276273686) (lf 2056395) (lf 2056395)) (lf 3482023)) (node (node (lf 1220629) (lf 98961281417232) (lf 1220629) (lf 1220629)) (node (lf 2056381) (lf 16643981408) (lf 2056381) (lf 2056381)) (lf 15369543845) (lf 3391803)) (node (node (lf 56628540203047) (lf 14227767324) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120437257) (lf 16845668388) (lf 44535120437257) (lf 44535120437257)) (lf 139654017630382) (lf 11275624464)) (node (node (lf 103915728511117) (lf 11678318638) (lf 103915728511117) (lf 103915728511117)) (node (lf 12396644407632368042000) (lf 6493893502061884063756) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 9372058511608756486326) (lf 11275624544)))) (node (node (node (node (lf 1138823) (lf 1116987276527599660) (lf 1138823) (lf 1138823)) (node (lf 105015240155279) (lf 17047027838) (lf 105015240155279) (lf 105015240155279)) (node (lf 134704470204565) (lf 6493929531958414721038) (lf 134704470204565) (lf 134704470204565)) (lf 1121531563521933496)) (node (node (lf 1155085) (lf 16643981379) (lf 1155085) (lf 1155085)) (node (lf 135802102669463) (lf 7896107283534492270646) (lf 135802102669463) (lf 135802102669463)) (node (lf 6375989279) (lf 134151425392676) (lf 6375989279) (lf 6375989279)) (lf 3326231)) (node (node (lf 14429905047) (lf 117654187327504) (lf 14429905047) (lf 14429905047)) (node (lf 2072765) (lf 792718755963994124) (lf 2072765) (lf 2072765)) (lf 1621361843598295112) (lf 3539285)) (node (node (lf 97318121824393) (lf 94563234840606) (lf 97318121824393) (lf 97318121824393)) (node (lf 7181295691) (lf 1130531061630828592) (lf 7181295691) (lf 7181295691)) (lf 139104933028069) (lf 1335312))) (node (node (node (lf 4630618117) (lf 1135002774548742190) (lf 4630618117) (lf 4630618117)) (node (lf 11879702701) (lf 9371846803936382615596) (lf 11879702701) (lf 11879702701)) (node (lf 135254360342678) (lf 127552879132686) (lf 135254360342678) (lf 135254360342678)) (lf 1139548161054703836)) (node (node (lf 112161729912964) (lf 136347495137296) (lf 112161729912964) (lf 112161729912964)) (node (lf 171531867463732) (lf 1117004865827618892) (lf 171531867463732) (lf 171531867463732)) (node (lf 1876131) (lf 101166881374256) (lf 1876131) (lf 1876131)) (lf 3309861)) (node (node (lf 10478164998020038606860) (lf 139646432690204) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 17114325167) (lf 882790748645785614) (lf 17114325167) (lf 17114325167)) (lf 16040943787) (lf 3211625)) (node (node (lf 8560118005452542083208) (lf 13422362654) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 112713566560397) (lf 1098986071620747332) (lf 112713566560397) (lf 112713566560397)) (lf 69827109511223) (lf 109964249595932))) (node (node (node (lf 1543577607) (lf 12214362166) (lf 1543577607) (lf 1543577607)) (node (lf 64325255864357) (lf 9297969756748374245422) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827037) (lf 6789140491931134230550) (lf 1827037) (lf 1827037)) (lf 211114689265784)) (node (node (lf 26939175854089) (lf 900814488306286608) (lf 26939175854089) (lf 26939175854089)) (node (lf 2039993) (lf 16912449614) (lf 2039993) (lf 2039993)) (node (lf 7315693605) (lf 114362363281476) (lf 7315693605) (lf 7315693605)) (lf 3309873)) (node (node (lf 99517413531813) (lf 1135002771930857500) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681115943859833552900) (lf 1098963531162615828) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1135037413930401964) (lf 3219847)) (node (node (lf 59926672416805) (lf 786462) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644900102929465358) (lf 1071971070926241872) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 136905775440055) (lf 1335326))) (node (node (node (lf 1188989884648439812) (lf 136347495546915) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 9002857885867424645268) (lf 9298122879135705120814) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8389402717) (lf 135249997512726) (lf 8389402717) (lf 8389402717)) (lf 3178761)) (node (node (lf 46732801187861) (lf 100062001020944) (lf 46732801187861) (lf 46732801187861)) (node (lf 2056383) (lf 139654620758136) (lf 2056383) (lf 2056383)) (lf 7047274535) (lf 3178821)) (node (node (lf 88859811120685952352403462) (lf 16643981340) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7047094345) (lf 792724804284579878) (lf 7047094345) (lf 7047094345)) (lf 16577896691) (lf 95668450738192)) (node (node (lf 6936768500368374268044) (lf 1144013272673927220) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1712328) (lf 8707529812508821061644) (lf 1712328) (lf 1712328)) (lf 991351) (lf 138549740724348)))) (node (node (node (node (lf 1204363) (lf 1144008874291871788) (lf 1204363) (lf 1204363)) (node (lf 105015105872015) (lf 7822203208151649861676) (lf 105015105872015) (lf 105015105872015)) (node (lf 1098995421161226388) (lf 6494001589552452780046) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 136905574121656)) (node (node (lf 42333143965709) (lf 16913031292) (lf 42333143965709) (lf 42333143965709)) (node (lf 135802505322663) (lf 117659958689846) (lf 135802505322663) (lf 135802505322663)) (node (lf 794719) (lf 7674638259462424887334) (lf 794719) (lf 794719)) (lf 3473693)) (node (node (lf 1237129) (lf 136347495694352) (lf 1237129) (lf 1237129)) (node (lf 1564735) (lf 16845471756) (lf 1564735) (lf 1564735)) (lf 136904835899561) (lf 3178841)) (node (node (lf 128104447402121) (lf 1116987273641295902) (lf 128104447402121) (lf 128104447402121)) (node (lf 1679437) (lf 12349300792) (lf 1679437) (lf 1679437)) (lf 136905641205941) (lf 138549404860432))) (node (node (node (lf 9463472261) (lf 1144009971319988270) (lf 9463472261) (lf 9463472261)) (node (lf 1466419) (lf 9150503889449974857772) (lf 1466419) (lf 1466419)) (node (lf 6510272585) (lf 8560226076996030562318) (lf 6510272585) (lf 6510272585)) (lf 9335178535360133824700)) (node (node (lf 43433863553039) (lf 139646432690192) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416639145) (lf 117661435084876) (lf 12416639145) (lf 12416639145)) (node (lf 1892515) (lf 7674728336952530599984) (lf 1892515) (lf 1892515)) (lf 3309863)) (node (node (lf 10551960982613777399822) (lf 11274928156) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1548465) (lf 1044920335231418382) (lf 1548465) (lf 1548465)) (lf 13429788191944845590604) (lf 3244397)) (node (node (lf 3154485291) (lf 117653516173342) (lf 3154485291) (lf 3154485291)) (node (lf 130306155323533) (lf 16846028880) (lf 130306155323533) (lf 130306155323533)) (lf 65428660084791) (lf 1597468))) (node (node (node (lf 2617434119) (lf 918844280247222307) (lf 2617434119) (lf 2617434119)) (node (lf 93091568025198314593337364) (lf 900815588220796974) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1810587) (lf 6494001593950499291158) (lf 1810587) (lf 1810587)) (lf 3219847)) (node (node (lf 44531361882121) (lf 1135001672419213328) (lf 44531361882121) (lf 44531361882121)) (node (lf 516139) (lf 136353669906516) (lf 516139) (lf 516139)) (node (lf 16443580645) (lf 9003056057440805912656) (lf 16443580645) (lf 16443580645)) (lf 3359031)) (node (node (lf 125906229502117) (lf 109957605818396) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747289221) (lf 16845553686) (lf 117111747289221) (lf 117111747289221)) (lf 69826438094895) (lf 3506557)) (node (node (lf 90673421238059478307651620) (lf 17046683678) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535523156041) (lf 5239505895649074839560) (lf 44535523156041) (lf 44535523156041)) (lf 140204310323415) (lf 139648916504606))) (node (node (node (lf 13490004103) (lf 14227767363) (lf 13490004103) (lf 13490004103)) (node (lf 65424767508519) (lf 139649654702126) (lf 65424767508519) (lf 65424767508519)) (node (lf 8389369933) (lf 96768029491236) (lf 8389369933) (lf 8389369933)) (lf 3293449)) (node (node (lf 14295408787) (lf 954873077803057168) (lf 14295408787) (lf 14295408787)) (node (lf 1400987) (lf 698139315229851656) (lf 1400987) (lf 1400987)) (lf 16040927463) (lf 3293509)) (node (node (lf 127005875314855) (lf 94569274638366) (lf 127005875314855) (lf 127005875314855)) (node (lf 128107132035269) (lf 11141341222) (lf 128107132035269) (lf 128107132035269)) (lf 2007157) (lf 100060054863888)) (node (node (lf 1433647) (lf 1116992774421282870) (lf 1433647) (lf 1433647)) (node (lf 16309199059) (lf 8707601870102859120652) (lf 16309199059) (lf 16309199059)) (lf 991349) (lf 810742501865848876))))))
set_option maxRecDepth 524288 in
private def p19736 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3bc20683f905160d0c18a899513320b76242841a85170c8c16e82ad05ae0b4c14585f71319199e16983428caf0c8c190831f125612ae3308927095624a22e1c09d064624ca053c0a706460c842e186568cc308dc11c897e8caf269429fc31f130e14fc4cb44ab85a612aa2e1c09d014e0c8c49745b993360c541a18237047627b22c4c6f90eae1b9a29fc2d3047212ae18a834288a30abc684444b8df60e8e3a88684872713cc67e43258e8e1a4212ec7510e7d029e053825c84f715dc2d442618db61a3a12ec32313ad095e312863c83bf1d5c37c40a7814e183406f805501ba0b6c12b844b014e00041d1806f001211141a886f70cb61d0c2fb86ff0cce1adc37e86630d220e5c2288321064a0b7402b8059000e0014145825d03bd095e00083a300de0024053844506a21bf43318691000a03e430681df80aa037c0538001074601bc004844506a21bdc32d87430bee1bec330873f0d0a0e5c2288321064a0b7406e805700b20a2c36f86e10cea19b438783d90caa17fc2b08d11094a14fa053c589072e0e8c2298451089a0e4c16d80dd01be01bc04b8055014e112c0ef82610cae0b8416d85c304ae04d2130c009000213542a083530e7e1d4437d41df80aa0b6c22582e100de002400086730cea1a6436c8135081a0d4425586fb0b86198426a873f0a81029e362827b0746114c2288323064a0c7c16e82db01be01bc00480030002277c32b81df09aa0d4c37c86fb0dfa197c33086630dce1a1434882b7014e076c317805700aa001400085b91a0603e4216826119ee1c622dcc627081a10f413086d90cea1c2c1ec855d0b72192a32bc39708a20c8419282dd05b601bc38e86568d8b16241d1845107260d34191832501be025c02b805900aa344a2dcc49b126116262c4860d00aa037c2c48001074601bc004844506a21bdc32d87430bee037416d86c508961bfc33386b70dfa198c348839708a20c8419282dd00ae016400380050b720a2c12ec0fb0dbe1b8433a866d0db21c3c1ec85ff0ac2097425281528dbb19bc38846c580020e8c03780090b1211141a886fd0cc61a4400280f90c1a16e22f9c75d0d8916e600083a300de00242c4844506a21bec33086850dee196c3a1853b05ba037402b80590b720a2c36f86750bfe34422dcc39708a20c8419280dd01be01bc02a85f30b7234442b086718cea1c2c1ec45898a760e5c1d1845308a2113417082db01be01bc2c482570b8604d40ef45c385c60b6c02b8009000a000420683511a061bf4331869101f6170c13d8259085a18c438c87630eb1170e17182dd05b6015c02c86730cea1d6431884d90b85095e17182db00ae1a6435086750ce21c64339875f04f61b8a0efc3a308a611442268323064a0c7c17182df05b6037406f806f00ae0154004800300021b7413d89df0c4e1ba41ec855d0c96126c498843d085a0d4438c86f90df619d432f86610d861d6437386850c620adc053825703bd1ba617182db00de015c385870f0cea19b43ac871b0dc718c4216840b1a051b761cb83a308a6114422682e305be0b7416d80dd01be01bc02b80590012000c00086730cea1b0c3ac8631081613641a88d030df6198434280a703be34242e1c58119c2170c14586e3085919ce190832505ba015c02c80550dbe1c2c14583d90b8b002400084f90ac21d0c3a2865b0cc21bdc3a7835306a2129c21e85c48b13037c22883a3072e1c74190832505ba0b6c03785890caf195c02a800900021d943b387690cb6197c33087430df21ba41a98351056e129426d840d04c2158436e867307b11c76192806f0012000420583510df2197c3b386568b7f19b438d45898a760e8c192806f0012000432b87670b12197c20686f906a116261d1832505ba0374037805700b2002400087650ece196c32f874d0d061be4688835306a219d425284a7087a1b7c2e2828a89570b74037805700b200240008d0f081613641a88d030dfa198c3a58589095616fc686828b0dc71c7439786e29a1f0d3416e82db00de015c02c80550012001c00280011a1e0c8c19282e105b604d4689c9371a26115c1e4892c9a27189c18f82dd0c92192c2da855d05160f6437087530e1d344636c86c30d320e8c22682e105be0b7416d8003000204d412f80a71a12077a687c40d06a21bf437f86630cce1a4435b80fb01f2097422584db02a534360378057081613646818ce10b7e10b2685c2390685342600480070002136c1a981551a0f1bfc39686b69a0b0c546794d03801200041a884471a031be436dc7570e411a7636d87530d393386004800700020d4c2568ce10ded33fe16a85210c39191e313864699fb002400084d106a6144c67dc6f90eae1cda346c1310191112e04e890501ce112c226868d0ce60f5267cc5330aa533de3b186d88a5b0714112452b8a5612bc2964cf585f208a2389c14d029e0c0a339c6730e2533ce0e281fc99e319bc34580e68d371d7434d478782ae0c640fb47838f0e1e0c0144cef848633b60e28319060533ae0958483026915be3aa86ba8adb15b425c856e8197032c00b80cc99d3196c39884ac8d9b1d2436646c98ec61b22673c3fd08391d6e3ae875a8d4b1d8c35246ad8e5e1ab2672c2e90549338e256873519c31d5439849058256027409b868981ce1a6c3ae868891bb241451f809f11b9241604e80a31209) (ReplayFast.packedGroup 6 0x59a0b0c315062605843208c7f04aa27da049c05302fa024c06e81210c1a32da049c053012605f610980cc8123024410d80c68127109405380dd00de046c0908117189a0e5c65e80cb043e086c11080530192024c00783f1198e32dc6268b91171e052c0298cc30b2a31fc277817d13fe06240b281670a1233b4131861a82fb13bc6638cc309e632dc5c88b8f084a052c0be85bd077210c466482b50dca1bac32d86630e9a1ce42e384a70a2516f61a5840307fa132c2de83668c9b007c064423582ce08d40b4426984860a920f4c4eb00a207a413481688b1307a40b240fb8b8a1b9a002c005000203ec159400989b60024000840d04aa0d542c482b2885f23744b380a1129d0986313864c83f71d1c37540a784f2037406f806f00ae016402a8053000e000405381fb18de30646368c6518c2084c0a5818b030612bc25c84f10a12140c0c6819518ee31c462c8c6b09a617ec28987370cbe1acc0a981cd03b6198463941fb84f2037406f806f00b2015402981fb186a330465482130296062c0c185070a0606340ca811b19ba336c6478cd10b2a31520fdc05900aa07ec61080cb01ba01640fd8c9d014e098465343d986960524028802884c3016402a8c21043232bc0ff827900de014c0648121003e329408c8261086232cc2fe866d195a0f6465583f186fe0fda130c27900a6016402a8c210192007c08c8121194a003c0498219195e07fc1a58b8116fe01bc1f88cab0c1e0ee421783fd19660f643348cac842f016402a8c21041e085c11a826087e30d2c1bf84e107e20d941fe847284c301646528b8116fe01bc0368cab036e183c2778169049e09842078cb104c609a418141fb814e09e406e806f00aa014c0038001029607ec0c58183095e12e427885090a06032c6198c27187a30dc0c68195183a30ac26985fb0a261cdc32f86b302a607340ed8c390cc30eec2aa41fb814e037402a81fb1866309c0ff8055042a198461d466f80de0154028804f183a165460a4661829609e4037805500a6046c0908c15185619ac0c484af097214242818c3d186e17f41ec8c39077615540f686608cd701bc02a8199031a30dc330cc1d0b2b09542ca41fb8426088410d81ff03f503ee07d86610dcd16f61dd85388b2b001c00084f30c1e134c2de41fb81ba048465b811b189a029c65e834b198e2e440a5827900de025c02980c90126003c00f81190cd60dfc270850307e20d8c1b2818907760ff420e8193198a14e463f81fb099609540ed8595144919ae0908cb717222e3c661860f0cd60ee42188cc907b23314336c3bb07e90ee61dc84728cd70d2c21783fd19920f64662866989ce0eec1b343b987720fd21f8c3b907e10986002800104c119863ab868e8caf2d145a184728b7b144c0aa85618b8a1cda27cc4ef00a20d8a1ecc4f90012001c266852f0a261cd432d87310e8612b42de856087271cb437f40a7814e09e406e806f00ae016402983d918ca31840a5818b030614242838503031a065463b8c7518e231641c98c6a87b3046c09080cb07b10e5e206800500020e5a130c0fb04c2111a2e2c7570d650e4e2fd839287b301bc02c805500a6308460a8c2b0296062c20685070a0630ec1ec8c36872713cc268800700020e4c28980a10e7a054c2e1c6690d7116e6037805500a6052c10a821318763054615840d07b230dc2818199031112ae098809487f310341ec42118422083418143d98012000426884f30c1e144c67d8354872f111c68187210eae027c34780f8869b027c050894c8127024c06440a781be03740538057072e0d3419783d900ae0e5c1fc84ab062e292c29fc651149d12ae1cb8450869b015c1cb832f069a0f6618a83f906850d361cb8cc1072e015c1fc83f713d60d3402b805900aa01b40298c9d184e32dc1c683d90c1a14845294451865e0d0a1fcc12118c90e5e11b823913d50a2e36e86aa814f029c06e80df00de0274050828b07f20cbc1cb893b12be0b4c3288343062e25821cbc05507f2309c029805907f2032400f8c9d07f2251c02b8c6505a60d3413c806d00a6046c08c8425196e31341c6840d0326340c2288c7e8517015402b832f05160164029805500ae09e41fc82d3193a0cbc0ff853f025a04e435486ab0cda19bc3708711072e309c1ecc32f04f2032400f84aa872f015c02c805512d625d424783d507b20e5c1a18317062625f44ad865504821714146453f80aa24dc61380530192007c197805700b2014c64e84ab8442319408c849b08a7189c32543f98472251a145c927128a252409684930272189c35486ab127e19b4337871b0e220f541ec84530aba191c32585b5093610b44a140a781ba037c037805700da029c14542e38a120622170c14b03150a2e2e1832306420c7c145898f13020b6e18a823b0ccd0a2e2e18323063e025c255809f0646198418f8cbd05160c5467982db0cce261216dc3bb19810a2e1918661063e26544c9897f06b60d641ae8c6505a6266408d828b06260d0a145c7c5132205a407b81bb06fe313a080c0ff020200a2053c0a70b860c8c19089a5064614fa053c05500b2015c06f80a70b860c8c1908657013e0b6c4d5898f130208ec14542db86460c8418f86610516262416985b885170d34191831f05c60b8416d848f08f20f54385870d0e1e19d4335866d0d321c9c370813508aa)) (q (ReplayFast.packedGroup 6 0xc403b4355868a0d520bac14302e91bae0a184f70dd51d1e06880748d7b050c35e46d189ee1b423a2c4d109e6144214ac509052919be33786808e871334288473f81ae01c213bc05f04ed1cf627f85268e7306b42934731808a1c8e0cf8088872f09fc1cb807a8d0f1d54343471d83b213541d585408e3716541184719835a0222376c7630dda0b92388c62f14811b460a186d08e1f15dc2f2470b89ba01e237fc4c10ad51be618d826c8d2f017c27e827688471764154441f883e11642114447862a07da086c0eb081a043422386970de61c8a1b2c34b06c91aee339833305f2088a2cac5950d7514a61c185288d271d5434946eb84fa05d2371c34b00961b8a03dc14300f5150629785408dd312f425f80288dcf016403b46e58cf201da371c3c106c51b8602380ae8dbf14cc2b386358b92132a14fc29b053e0c0a0f3c5510aaa18d40f3418982960622294c4e10a5101ce2e380728cbf050c02c807b89fa197a03cc5330aa9000603c800100f50a5614a81888db714cc2b546d989fe15aa36ac69b0d4d171e2e386f88da308040b946c783fe033a360c6090a2519fe33f86c08d2b13dc13e860f0d2a16e436241ef8d021bcc39e851083cb07bc0f283028d8b133428946bd840605ca21cc34509b2102c1aa4437886e118421c44eb8aee13ac26546b9881a0d52359c2850d2919fe379873d0a1d0aae396867e85530aa417882aa8d2b050c27b805f02e909de0a180eb04fa05d408686bd0e8e1a52139c27705d209ca348c37f09c2148a2d9c45d08ae0cd432445ad8ba602422adc5b3096616b22abc55b0962155a347c7490d8d1a1627781688ceb15dc2d5467386660a8a303c4c9005117b62f686070bda334a303c60719bd19be379873c82a7050401a81db02a517b6307860319a917a62f484bb0bd9062e0a585090315086619782188cdb1d4c370466b811e02ba334c131015d198e04780c88cc305340e380288cbf09fc0ba465d8036132a32dc2430605193617682ff03ed192e0a58507099518f62b786768bef01d42fac6b30b8f1d5c33c45bf8ea21b522dec51102e616e62b787348b2b1d54368458980321932253c1c50445113627f8524886324641f48ace86a70d141a9440788be11c41e243f984fe27e21f8c14102a50ee6111856a876b0d14268836d06a50ec62b581c50605079e0f38302875f13441b88512872f0acc171c6bb0eaa1b92150c5a70c7502de1ca8475075d02ce059800f016d0a5e1f580e684c7189c24d85e30c9108d60968327018604fa10fc6270b92192210dc5a30b22132a10cc1c5046e089a10bc3b1089a0ed2107c6270662192a0f4c5bf0d51078e577864f15e50656244863c82fb189431d863d0aee139426541198292010c2768267034e059a066c6790127002c32f865c80df189c2e4864908c215f202bc33704c100262708360800f134c0a9400581ba015c02c805500a6001460c8c6518c2084c0a5809318e2002463a8507030e0654635860b000a015c029805918c2037463280551832084c0498c710296002463a8507030e063462c84d30002001c2b5853318e6076c0a986b30cbe1cdc03785168013001402b805300b2318406e8c6500aa3064109809318e2002406681950c1631aa066c09318e2052c0c385090bea31da004c00500ae014c02c8c6101ba319402a8c190426024c63884f30aba052c00481870306142463b86410122286c053c2c90c39024619a86468013001402b805300b2318406e8c6500aa3064109809318e2029c037818d032a31642038c6a800b037406f805900aa014c0028c35198205f4654400581ba016402a8091193a30840028caf0432032a002c05901220464002860d194a0a5c2fb8cb2800b016402a80911842014c0668059012200140908ca4800b037402c8091193a0464053806f00b20154610805301920084007833300b22e045bf811b18960014655800918f20694271821a8013008c00780590012095410f8ca6800b0084007805907f216546538c7909de08d402c80551842083c1998b8116fe093c12180050606103c0f48cb0823301640488121194a078c306811883c7014c02a8059012203346104119855a016402a80911842037464e80a700de014c064800f003e008408d8119189610941cb8ca713fa10941f882168123037402a80530296024461381e31876085428380930316061c61b8293054230ac61e84f50bf610c20f1c1e300aa02441318293054230ac2fe8c3c84c7078c06e80550122309c0a5805500a6046c0908c15185617f433582e31879078e06e80550122309c0a5805304c6024c61b84f30862061c0c184af05260a7414c8c2b00aa2cec59c806f023630541fc83b90b2a30cc1818c1d0cde078c0b2443180aa014c06e8c27012630dc053806f031a065460e8c2b080f134c28987390cc61bac15a426380aa024459d8b3901ba309c1318299067e08421dcc06f00aa0fe42ca8c33183a19bc277858884c7037402a8091184e029c0a5806f00aa014c08d8121182a16e4615866b186627e44ff818906fe142430e409180a605f404840938296140c0cc8186812303740498090843f00141bf84e1080e0d920b0c4f30a2902460908cb7023631345c88b8f00a602440a580cb0192088410f800f003e331c08c82a1053205e466483030c8e058210dc16519de) (ReplayFast.packedGroup 6 0x3065fe80eb16de2db45b48b6b04f2043428b8427053e0c14060839f074a02cc0fa8c92818300ec206835101821bf4250832508aa03e435181368017016c3ca800a832f3124646840d0c1a14a448789070c22107a04ac0950066323c63f80db010e23420bbc1cb0995025602e8065191e065c3958723024e05dc647890d01aa017403281970e5600cc1b4811f16d62dbc6488387192a31645fe804509e6190c64c8509030e0624199829b03ca02cc056835b0782025464985730b9a1334362852f10f221dc67146438b6a10ac30e8ad08a53316428b890888970814472444989aa022c01b81d9014a112c1a943e789fe1374292405d80ba18340938c8482ef18243068c8680bb017460e40c1889234041a8405d98f200cc02e8383191a0da4647811f18b2049c0918c85189209f4060405d983a31e40938c910066047c642805d0e6a0f9a02ec05d0ade1bac62c410b80be1baa060c0eb00761034294834500ba050c390871f03be024c349856f06aa042c25280c102ed002e01d808b074e002a2dcc6f10d31002e1a280eb081a002c275c6f706a110e62dc86d087cf0da427e43b7806e1ce2114c04509c20d8a019cc1d07ce0edc019803f023e048c093849d0451105601d84388453323c62c8c8518f209f420a864309d632541038723152a297c19982288c87321462484e109be323420f82730e5a325a20acc8518b231e413e8c7f01b6080447a86bb11c10f9e60e83e700ca0edc019803f0112065c20a44fd8c1e145220acc8f18fe036c48043e7824e0edc019811f0246321462c8c791922312430786950ea61cba1dbcc8f0e4e30746478033007e1c94270836306ca12141db811f052a127420a83e707da2b4a114c767045112760cf8065011110566478127190a048c24e86970e1e1c9420a84730eba13f439187d30c851a5e6428c59189231e464c85170d2d12766478127190a048c24e870f84e61c3c1f288f11892096464b470f921210fc485449d882a127423944fd8a021844387449d89fa1c9462c849d0c861d7415484a30ec9190e39287190a02050430885770c8614e42f5876785f20a8a3b2c8f70212245a3b1c8f9021224623afc4a506a500ce60e8c8f00661c9c08f812318b2016c6478c8d17fa31241a2803701160e9c075840d06a21bdc005885f10c2121420d846907891cc620688fe8a2f10ac64c403380663072255c6af08a900ce01984e1008a0d941b18123024e12ac08f8c8f18b22ff464280d511fa1c8c275851718f21d7c13e82a9193210ac54b451780ca1cc2019c127024612ac08f8c8f18b232445fe8c851892016c06a808b0c1e03ac01987850f02002c39a85158a2e129428a472387a23252294c4a3089112ae60e84ab00fa1d8c270811f0e7a323c5fe80d50246049c3b287190a021844294471998b2325464c83d108562422255c0450ec61c8c25544fd8f160f943c744ab808a02242558763008a13841b18365023e323c0d7812309fa1c643afc48509c20d2c27f875d083a11a41ff83c70a661b6c2b384cb066e0534111475d89fe13843ae44fd98b20aa45fe8c4918f2326406a80eb09fa1d7a38ccc8f0e321d96642827317fa312464a8c9701aa0f4412c88ee8e33138438c85010ebb18442914719991e31641548bfd1892325463c80d5011603ac01984fb0eb912ae3b180450e310e761ce84aa88e72dac5b784728ec71c94647475f811600cc3aec05d0ebe1d7462b828519151d7e02e875d04fa09fc62e475d82861dfc0ba86650d7d1d661d383528eaf1374293475599f61d3a2dcc5b90e9d1d4e14a8c928da30174368475189ee05ca3a7c4d10a211d2667283428e730e9c1da47338c3e15dc30e472d881a0964541472b842a1ca628381868e4f0dac646472586ee324204ac1310129079e27281e68deb0c34482418189ee0602379c4f70a290e5e02c83968dc70d2c37144eb89fe1ce20a0c34b09d5001e0a080068543189415040b787c202da09ac12b026904e60968138827f04b409f46318c4218c20aac14102a904de0958136826704ac0994351868a0d421abc34506ad04f6096813c827704b409d4177828605da0b8c14302e105ce0a181728b7b0dc42de46af8dea1aba351c6f50d451a0637986808ccb1cb433247078e921c1a345c7490d151bbe3ae86ee8cb31d7432c46f18ec61bc238ac7510e291a0e3ab868287331d541cc400b8eaa002a256c7330959115639584548e071ca422a46f18e4a1152377c72708a90e66381839885cb1bc417246598dde0b92005c65900151996332800a8d0b0524342415389ae054a0cac625032908d624b823480130d2c00440ed825e03b22bec6290af9191631386448c93189c32441878296061a0c2c14b030905a60a4816882cf05240b341638292058a0b2c14902c9060e0a5818286cf0d2c1b345398c5614e231dc6250c7518e631286388c6f189431b424d829e093231fc6250c7d0d8e1a5836286c30d2c1b04263866a098a27cc34b09f11cbe63c8c8d075f13dc1d746e3877a0d8a35cc2f905e60a92350c029097a061a1d7c371075d16f601d86b8852b139c37142138d420b9439786f0833701940cd82948303050c10185bc812b0e741a5814b030208541068213099602541e085388e9b141429984ca875f00ec1d78cfb0d710a560a582948d730d1426886b88e97))) (q (q (ReplayFast.packedGroup 6 0x7f4238845f078e323c1d488d88e831d041c98352900f0324113435786ae01440228b0086af2c0c0218b6684670bfc17a82330d1a089a119c35704661ee6238846708be11b42394233963a1ee41ab8bc911ea04c40a986b50b7e1f1c11980c715f908ce58e835711ea054c35a85bf01ba08ca3dcc2ed05fe07f40da8357179223d43dc8809161a081404089e08f73117c23881b5008a0f2417682ff03fa0d5c5e488f502621ee40a986b504ba16fc38e87c7018e2cda3e3c20501a608c23dcc04502622d9c1d58a1d040a031c5974657819e195a1abc1b505da0bfc0fe8471025e117c09883d900860f241ab8bb516522c2c1d581d901ba23621abc45f08e204c409783d9079206d4021802b05da0bfc0fe83570f8e2c6c57d84d50f722c540c384f10a0623c459247c7826207643e383ab143a201c0678906900f287423382f5030e14241308a430abe28e23e3c1d9160603744604357809a010c098812f07b200ac0ae87c703b20d5c58180dd100e2df410184fb00b208c42ca8172900f04c409783d903262ecc279837d0e8619be337851686af07641d584d50e3a28744a58a270e82080c1c9835306ae03dc5a58aff03260dd45aa47c7808604c409783d900562c6c57d84d50f722c540c98b2509e623c23dcc131040613ec02c81730d7e0aac06786cb161906d617682ff03fa11c4097845f026206d40a483d90f7200a41e488fd178906d640382ed05fe07f409782f5026206d441d88f50f8e08940a5881500511f1e47a81310ffa1f1c5ee8205018e2d023e3c7fd0262033c0978131120e052c014834b0f8d23d648488f5164d20ee0da880705da0bfc0fe8471025e0bd422f813107920d2c014814b044a202448387fd121220ec593490983aa07645b94907920e08141008b88920f11c4233845f08da2cc41018656901304c406741b5900e0bb417f81fd08e204bc17a845f02622e6458b8b9b16ca06d40ed83c9069600a40a5822516ee1ff410380cf1665201e4048b8e836b2d940ed812f026220141d483ab17262e341a58029029612dc1b1838106fe06d43f147b9962e2e6417682ff03fa11c4097845f026205241ec802907922e341d588070f7202743c448ff96fa080459b483b962a2c34589820103ae1ff2405c12f0262202a404cbc505da0bfc0fe88ff025e04c440481d703b22c4c0a4802903b204c409781d716260f6422f847107922c5417f82f50d1a088c586883b040214f4413483b962a0bfc17682f508be088c586820104ae20ea405c165029212d4014480985da0bfc0fe88ff178a241c22f847107921a344044805825e04c440288070051202617f812f05ea04c411187fd0f8e00a440487c5121220123e3c80b100e1f1c484c0c3166e0eac5864907826204bc1a58029098a12fc17a868d10be15aa482c2ff05ea15ac346822291ff04bc098814b00522f1422f847106960f2447ecb1d03b2201c3d688f7813e1dd23fec12f02621ff43fd802891eb075c58948f1826204bc1ec8b1b0056010c57d83750a2223be39d82ab10ef04c436580c916190a86243831b0541218605181368f2b05e416281b88e3f0f8423a80a3026e1c7c3ca485f829a052c111426b8922188c09584790ddd05a613581688f2b11d41d947858b26169426544bb897612bc2d7478188f21da6186809d026d05a627681688ecf17443a9c49b0c91178e2f187528ecb138c0b4475d866e114a3acc50903091d5618b82568ea7045c15347478936083a39fc4e902c91b3e367820a8e73174c32446cf8d5a1b3a1d9c395076519962cd863a895b1994256472f88c60f1a396c10308391cae33686a88e5307dc27481668e4b055c137472387fa10d21ebc39507ad1c8614583d68b83170408482888e3f1c1c34f471982f2088a387c4e302c50a5e05080bb045a04fc14b86ff8d161aaa37ec4db06091bae27186e380860592365c0550e7d17d601d85f500011b1618280dd0bed145e28b80768d831b2c105405d80d2017235ec4bb0dfd13ae27784ea87df128c1f743cf809a0f3a35dc19302cd15e62bc824c852701ac14981888d2f0134276826b02cd1a56304851489a7134c182469389de01441b3464385561cec28a45738b7e08c20f7c4d303dd14c626084b10b5d03ae26984f301d60c12294c02d00aa1d1a28bc005000113ae028836483df07bc03a44a1840e1d4221cc73b05560002214c04b0dc5109e27d86bc879f06a427183cd84ca059a1d0c4db06a50c9627d802d01a20c921cdc4db0eb10e661bf852686b7040c1384355873614e2192c20700ea18f40b942e384aa09f40ba82e305610c1601a81d507e100ee01d825502a905d602f827d02e90a6e1218333054d08760818ce681db044407641f589c605920f2c03d09b6079412a87010b8605520f2c40d06a9065e2778166821b13bc0b240f983d60592075c5c50e6e1b02060c39f07e5025627b8438811b246c48f843d12290176110872880b71d541db400b80163072019c58b0995002e02e80950066323c0918127023e002c06a80db033e0194281818904f2061c1c18369191a31246428c5918fe0d1401d840d0c1a016c395820d021a1c8c64a8429018214c404683a1073213aa005c11f024e048c019805d012a067c03285030312061c1c18369191e32346248c8518b2016c0cb83cd079e1c8c10e800b0c1a) (ReplayFast.packedGroup 6 0x61a117cb2103aa323a110c305163500d63468034810b11c4233845f08da2c740ea8472806b0bb417f822f03ee00d40008b8f00060bd41118b1d010a241c11083a903aa0f6426986b707260f7c1db88fe87bf03843b9835c87b32cfc1008b8487532d8c1008b2e844314cc36c4085971e2c7417a82ff04460bb411781f7010a1fec0ea8b6a810b00d45c78b1d01c20bd417f8223000211c4097845f02620d741e28221010a00a21aec12f02620d2c0228028810b11c422f8045078a238c47288c307be02144704351810a22cc46480a311810c160ea8b66845f00d40008471025e117c098814907b2010c1e2802904432e3c58e8bad01c203ce1d38788806b2c845c7803501a61a3459e409b825e04c43f187e50051024e0fb8554806b1a345c18b2100022e3c17f812f05da0bd40988223167a08043bc87770052010c0fb8c8f03aa2352000c035177a00040498bad074e2c72049c001160a03cc04d83df171e00d42c3839f060a2f04001847105fe04bc176846708be11b409883d903ee1c2c58e84731792075404986d705560ea2079c12f0262190c1ec816281372e3c01a8b050b0e2432000cb05006a01ec000409382621f1c11886c71671000658e8b8f005a024c1108bad006a00045c7809305da0bfc0a881f70b0e23641a582ed05fe05440fb812f0262026c408802881370bb417f815103ee2e3c01a858706ba235a049c47108ce117c2368473000200b45c780350b0e000c1828bc108e204bc22f813107b20f1404d819316fe016403a86790cee19ec341856f0b7e01c42138092813704c409783d901e5024e0c980930a6613fc2b581ff045d024e23882ff08ce0bd422f846d0262089432b4001800219dc2b78679171e0754016803500060c145e0835103be07540e68471025e117c0988b6b07b20f145d6870b068a0d4c5e484a909b2109c5e68b7f02d2064c5a8893d0136024a1a8c035060a2f04238812f08be04c402c8b7f16d60f640c983c501e70e245004001971e00d42c380008127077c04980f306a108861b7822089af162c2be440f80ea18f4213439b8b1618ea110c6fd1a0e0e6a01ac305006a2f020b1c02d00622c6a01ac035160a1a345c7851705fe0bd411382ed11d2241c2818187033a0d0a01acb8f000614cc26b840f0b5e137403c8553073e181c0b1822115f62c0458181d50dfa00d435a83a300e223c457e4221800614cc26e85530c0e058c20786430b320882321c02f005a2c4a30ac7390acd058e27f819302c5088600184dd00f20e7c299855309fe103c5c78bad163a0884380835309b62dac0b181931209088606e8681044214a44048b388b5f0c145e04169809a05a20b1c14905da117c4058163002a1e1431d44d7860a2f042d784d70005184e27f856689af119c27f853305ea135a2d7c4ff00060bb417f81f709d216bc29281930a66181e27f89048b5f0bb417a8613068516661b98bac860b0c141be8b04844300b42948075167201641108b7e881f139c207458781c60374590451781ae037458644d78c92159a182cb8f025e04c418284d715f62c0c1ec8b0109a6171439b869489af182428b84d7163515de016866e8a2f2e3c097813107b2135c589802f11de145226bc64307dd103e1dd807887df00b428b43a98002145c0718b20860b2e3c30485150e760aac58280310a2e21da13ac5330c95096e097813110ca219c014423389ce05720dac12f0262131c303415d87760d8a0a9c5990c75033e04e876e818304bc09886e88007000c5c740a581c20e9c46c4003978a06d417682ff03fa11c422f846d163a000c022804300820f2420d8bad03b20eac51d88d9014a034c3468b2c814b252c17682fb01ee289c039c12704d901c604580d30149000e58280031639002638a83ee800706d4001802b01ba07645e080090cf21b4c11881ff10121b2c59c4009899a11c4097846708be11b409881df0b8a054c23983d9175a0eac1ba83528007002426b83050d6e0aac11981b5005604c400186c50a520164027cb39019e2dfa001c00305da076417f81fd179a0544176845f05f611b41b98bad009e09d45a8841d04b6103c514400389ae0c1435b82ab0d6a0e8c06e81d9005601cc052800300e101ee1bc8bbc80e701cc1d48bbd09fe0bb417a86910c2a0d0a039c3ab1759002611980dd03b206d401582ed05fe07f4238812f08be11b409880c111ea00241ec804d09c605740d483c900e6161c1d58b9d16fa016403886770ade01ec5dd85770c22106c2d7458785da117c12b894b144e117c236858701ee106c51d4587944e0bd417d8b4f169a161c51f85ab055e15dc1528a2c8b0f14841b98a3280e7117c23883c905da11b431f842100e6289c4a58a411476161c07b8b5680e70eac5ce8bb7169e0964515400983b201b401582ed05fe07f422f846d16c606c402c80730c7e2dd4388839f075623f45b38521009e1074004471189fe11c422f883b0e220f2416c8690907711c422f83c70e2101ce06e81d909be185447e883b09fe1a442918b6706d21354039835291fb13fc1d583a916ce1a4464748f583b20bb417f81fd13d5030606e81d905da0bfc0fe88c10466064c06088f18262033e11080ce818303740ec81b500562cbc41d808b11e219e434180a507562d9c1bf80c091e300ac36544498756112241dc2ed05fe)) (q (ReplayFast.packedGroup 6 0x73405a42318cd206061df83c1176103165e2802b006200bc052c47108ce117c236813108e602945d6407380e62e3a052c3c1011707cc05a407396fe01045e48059178a04c4213818100e61afc26881cd055601d401580b500cf0f045d64041800201040348b7f00020104034806709b2022c052802d163902960008053006a01d433b856f0ea22f241018b8e811700040298035172a2c945c28bd9005a103a033c4d900822f14299800100ce01a4029803517822c745bf8b5d005a01d433b856f0ea21acc0ff835717a101060008053006a2f1427d8bc1171e2ce458e808b046214a433b856f0d0e1b445bf80a5018a07fc102804117910c96176845f02f705f423382f50c91029659c8b8f163a2f1411885290cee15bc3688b7f0cf616fc274800100a6003401a817b014908c61bd85951779029658e8b39178a2f240528bbd0b2a0c941188b7e8b2b0da41ba84a9175908c61028bc509d214a433d82ab0b7e1cec1188515039a05940c7860f173d05ee29985070ad607fc0bd8165039a08c22c3c4d106a5145e0bd856a89f7000402980350c86136403a86790b8a2f045c78085000e2daa26cc37d1781134e27d842702e6081c59944a9877613e2206cb8304022cf20c2c2ff05ea01a41138184872701241c9435180a20d421efc507042a1b6a1dbc5030ead0e4e27481f302c90e061c3808886bb0efc33443578a0a15aa1a8c1ed0e7d0d3e01e830587421c042e183f084b7012c1de8668845f0bfc1768131015e02cc02481f88443136c01e85f707e106d602c807482bb099420e415b893204fa079cb9317ae109c5c140eb88ce0bd422940cf967202961e88bc88137237445b407980f2026c06880d51611026e57d80d9164101e657e8b0d01be2cf2039c2030e36109a020c5070db500d658e8b8f01ba2c145c7800100c22c740698b38800726a405f89be800300d400080410006011404380728083000c0008035008a01cc17682ff008207dc0ac80c102b605240da80790a8e132c0d381ab0322055c23382f505f611b408f812305ba024c151843510c61edc3e88843109a096c07b8109168d01060018001006a0114039812f026201040a48043032206ac0d380290136119c17a82fb08da047c04982a3086a200c3db87d1109a096c04e81091621026e022812f0262024c3c140418006000401a804500e62e3c0978131014a010411087730eea0c12020cb1d006e2e3c000803500060114052807900821ee41cf86fd03aa1ad41d1807101350106097846d02621e0c46b80410442075416e87311691029658e8b8f01a61a3459c409b800200d400180450d1a2cdc093811f0246000c0008035008a11b403c82dd16a210340498003000200d40228073171e0bd417d819f05462d740428b9f16fe09f451740798006000401a804500e6020403c4093975a0dc45e04079825e04c403c84b5096e00a203cc003000200d4022807305fe04bc1768131013600a426180790356024a03ccb1d026204bc04d80290006000401a804500e62e3c0528079019e064404287ad11ee2012067c2ff05ea089440489070f621ff40518826814b2c740018001006a01140398b8f05fe0bb40e681f703222f0417f82f5014a08944048b7f16722f2436885950f8d029606082ff05ea1a3411186da8137000c17f82ed02921314049404589ce01141c0815c80e72e3c17f82ed00e605240fb87e301360754346814b162a0bd442f8b0d04021f9a04dc7a90292033c589407385da0bfc00080a5008607dc04d8b8f01d601040158073161e2d3c0ea84d306e2230449c86b7013e0e4c1d0407388da117c020841b008601cc1108371081a020c502407385da0bec4f4893901ee01cc4f140eb8082010c036845f08da0d5c5898b49083610344f48941013a2332052c12f02621fcc014409b8002026c1ae80ea813702945928b8f05fe0bb40a4801303ee2dc40ea809a81d702945d98b25171e00043468b3f01a6117c236812308362d542068912814b00d40008b8f00060bfc17a84dd070a149c27f8503044a202448389ee806b000401a814b01d62c840528b8f025e04c4079805d167a034c11780430ee200a2117c0eb16422e3c01a80a501e6017459e80d30002052c1ae8bb1000614cc238845f078a0bfc176846d03ee08bc04d89e700820d444f2834f0aaa27a4272842081e7000401a814b06ba000c052853308e2117c1e282ff025e0bb4098819103ee020401484b50aa903ae000803502960d745c78b1d01d6067c0c880f2860b020401440f3978211c4233845f08da2eb41db87010b86134c23940eb800200d40a5835d01d603cc1b68bac81e700d4000814b06ba2eb4098812f006a052c1828029171e2c74070847108be00041ae83c501e50c165c780eb006a11c422f800102960d741e28b1d01c20bfc176804303ee0c141db87010b86134c5b54305808608841a889e481d7000c01a80a50a0e06245e085070a66119c17a861507cd02965c78001006a0c140c8808508e22e3c000803508be052c1ae83c507be0c1417682ff032207dc0528b2117622f5c5ea8c8f06e203aa182cbbd000200d417f82f5026212a402180c1060912a65c78001006a12a40a5835d05fe0bb40fb847108be0f14052cb1d014a2eb2254c1cd010a010c40543df800200d417f82f50262067c2818305900e) (q (ReplayFast.packedGroup 6 0x61602880ac83030e1424e417b89ee1d0a0b1c30d0e3d016e1b6805a812b0db404a4131866a178a097c0d30891043618c872481e713841cc40e980b21282042c30d0109014e18d8052809f0c4402740cf83320eda062c051021903060d586ea814b0e0c114409380a21a12045c331041e1d3432440858902218203ec1790ce501ee23e8768808b120402240758b421072039c13f0dfe03a2034c3330e31019e1ca847b08a9015622b84610b421cb2029c59b0c71013e2418136808f153c0ca4045813e04da020c5cf0c6900fe2728274807b01643a8402f86b20e42005c6030a25001e003800b160900ae16981b0801700fc5e2812f0262002c1b4802b00020d7433480ad02c60e7c1e081cd007a01140a58029005e1a340cf80410ee1011601580010cc600ac000803f178a058c00583690cd20f0401e8131015a07341cf835d05fe04bc17a8223008201141d487770ef200a2022c00b06d22f1401f802b000219a41e080688083013c0398046805701fc005cb8f0016000401a82f500ca0bfc0308223008200ac5e283d9008a01f44634045812601141bb8054808301f4461402b8016000417a806505fe01841118035178a06045c78907005606ac461402b8002018417a806505fe088c48380850081002e01f8bc508ce11b4098835d015a058c14a81cd00ce0304029806500c2018c21a800b00d2024c27f802b171d01a609880ad039a19a41cf80731759019e5e2803f052a0d740338069005f19a45e28131015a151c0e6839f02c6024c01e802f16e22ecc039c4db069d01a601f8669178a04c40568547039a058c1ae805300ca018404981ef005600f2033cbc5007e19a409880ad0a9a149c0d782ed05ea0d0a01fc00d007e0002017c131015e0e7c05681cd025e0304017802900ce13441a7879b0d1a011a033c79b0d1a013a017c68d005d00f65b28b8d007a0312017c14b05ea217c0f7802f10521e2c3e9890701762cca02ac40d1725010601a82ff05da235446181ab03ed00ae5e48bc5026202b40f9890705fe0bd41128041008e013c01586b10ade109c07980db1661013e5d880db166d011e64780db165d00ae01e84db07e1002609781310fce1fa40144007978a001c01580090b32011c03d404181962394017c0cf177900265e28007005600240458047171e13745d68067000200d400e801b00a601d433c867703be15bc017806916fe109c5e4853309fe159c2b5821f03fe15440528172805f119c22f847108da2f14003802b0012011c5d68067163a2e3c04580350002014c03a86790b8a1bf4239867d03f619dc2b784dd033a2f242698b7f0a06064c35d81850a4a093c13c82bd0be20acc5cf4009971e00ac0038bc500122ef4071807304662dac017804f179205ec5d6804100a601543318b3882f7052c5e2812f02620d2c1e08029016a014c03481cd00ea2ce433d82050ae5013e5e28007001201cc1198b6b0a06052c5c7802b09ba14cc0278bad06960f04265817b0aa1013e5de80e3009e0102039c009178a001c17682f500e60e4c0d4834280e72dfc02c8b8f177a038c004802b178a2dac0208073175907be17f82f50771010601780750cf2077c098822100820e82004c02b171e000401a8bbd0012014c00d801d178a001c26e8b1d005a01d433b856f04b601a45bf8427179214cc27f81ee84b700d417f82f5167206745e480cf044e112a004c39f0002014c01a8b1d005a01d4004867a83df159c10f855082c704c40f7408b805e00c4098804702c62d9c1df808a8467064c1c94231803a19720bdc4ff0a66131c264817a843f14cc192419d89fe14cc17f82f50772000400d84dd09fe007429984cb05f611b40ce83e7043e15f42c7858b0d7619342a9421f8036137427f801d0dbd067627f85330a2e00020c0c01b003a137429984ff0996148c2b3846705ea087a062cbc5026202bc056839f039a07cc5b284db0609011e1bf823280830e7c207402b971e00340008049008e012c0038bc505fe0bd40158503008203140c08227030e06745d68b5116d62ce45cf84db01ae17d20c0c00d0cc60002020c0070056140c0068001178a1374299804080572dfc00680010096001c5e280590b32060401586770ade109c5e4402b805601da0c0c00d0002137429984ff008301042998013002a05ee176845f02f6159a062c00d0002012c1b480c5175a0dbc5de40c5877e0fca020c5510156154a01dc4db0075001e003837d000e01045e28369052a0dcc5d940a5873e1d7a003c007178101ce1e0866880cf0d745e24007808201b45e28073171e001c0158031005e02941ee8067026202d40f9825b16cd02961188bc4800f2f1409880c5000e02bc1ae80ad030207340f98701014a323a0c0c39f0b0e0602003c0c501c6001c33c8075009f014c0274007978a11c4233845f08da04c40ef85c508722eb41da839f016a07340f9800688730f740368bc504b70e3c14a41ef83e602b2062c00d009607bc059839f018a077c2c38bac83df0124006847108ce117c23681cd018a1714003c00708e50316372804f8262016402a804e814b170c0034073808201cc5c780e3178a2f245de83bf06ba096c059802b00922eb40e68b6b0e8a15840034073808201cc0a580c5179213cc05284390e8902965e2812f02622eb41a5804b0052029402981ee881f) (ReplayFast.packedGroup 6 0x1141848a8c837b16545798339026629e40ee8973061206f426d89d7060a0fc435341bd84760c5416a834305e6113c1f98add090a2bc41f98add09b6275c18286a70eb60c243118483009e33ac0de809701de167c0fe8ce70a7615fc31841bd8eb60c242418ceb037a09641d4459f89b6275c18286a90cda2a8c57282410b81113e26d86990d4a113a023c31d008d16760ac8081037509460a4814b036506f6095830b0d36013c675809704a206f2153c2c30685054e243815284bf03dc12f41dd84760c540ee424984920a9a1d0c021002602b215fc489057d04ce09983a1062e283c27dc32f0472199a279c53b0ea912661978239092b0b541a1447f85a61382099c13314950bd618b863a857f15242cb8636806712240ca863b0a86152401941dd865a0afc1a1413383ba04cc4b941dd89e629e2099c0cd151a29e423f8133064e275a099c2f5037e04cc0ee86a70aba275c107848b027d11fe57981bf09b604cc353844f860a275a129c2e9054d07760df86c10267027434d8133089e1da2099c30d02561a6c2f986590266094c0ee43a195e20e844b943b5865a174c3a443a194960ed4507847f066a033415f8263074229e40bc823906860ba4175807d07b201a4089811f019206c4007876487430e844eb447f941e07cc23f869887b30f6403e447f89f6275c53c82bf06661a9411c834305d20bac03e8069020e02e409d815b092a045c57341cf839e1bb20b3c4e302cd083610686b888fb176408b8436837b07f40de865888f716742c682108897167430f43f3861211f407b813484430c8c11041978a0217ba028c051032d0a26084849505121cac09e425f8d3a097a19cc0cd15190a5e2ce84ca8453120c188847b009d08560108013015d08462b1829682a3141c2b340cd859a0332058c017001a02c2066c0cd02a20c6c50781e3865e342a0b2c499065604f20adc32b02b5054657880cd07e608e422582b906260ccc12183390452292c0f18973061e189c04e81f30d3e1a3c0a88467041e192410a856308fe046c0b28271002a004c14a415185720c4c1998243045608440a8811b08fd08a606683f308960ae4199859f13ae0ce4579832b0451167e2298599842a16b2225caf106720ed64eb8aa308960ed22cac1e315e108a624c83b50daa08a21f9c2cd07e5163e26084b90bd515ce1fe856186b20b7229ec5090bd5098624d82608a5332e463e81db1809145e064885e82cb09b41388164895b13a42a9445187fa12141ac841888971a64352818915a50fce0668227862611420c4c3230565037e11382230a0e062206cc31b0cc9035606a80df01a2036460340cd859a03321c8c4e904dd0bee19a873884e309b4276827085cb0c1409cc6ad05c904c62ae86ce819b25cc19c8a7902620c6c06682a10c7218ec29d848914960c3404e822d037e04e40f0c39103c105be0b582a482db05bc0b684ac8417174c15340cd8262033453c82fb13ae0cc40df822d0b4e0c4c05d820b12e61b0c34c830d013a04e40f0853b0329082e19386a50d9204fc105848b08950bee53c85a70672136c4eb897315e60c14353869b07e504e6186807b05f504c606689d714f2145c5788139048604c44b983a183e61a6435283a082730ce42798973061e188419380bb037e07cc34c81391545033619c8a4a80ef033403b451786722bc427dca4b09b6275c4b981f30d321a941828af289e708b4525447b8d4611ea270c3310685136e193832913b1136622b841a89a711ac22e841a86cf02745f7404b86ce1a4c02581f689430cbc11b8342893b12f4261856689030c642d2854b0c7111a61888044867311a41978338877f0c44675433988d20ce4234832d05e60bc418c8481093a283c0ab8787021a07e413684e502ae12842a383bf0782048c0dd83890a060b84291858f04611286370801705c2048c28181ba893b120423482f1141e0c640ab81b1092f048c1364481867611a2236c46d08ce10d223fc243054511a6166846888f71d843184473823e06c2234c46906320d0a06fcbe517de037c61440d597ca2f8406a8be888e3149422685010c8d11a611d8a0e88a7090c2e982a48897157422944498e560a320c1c1bb036601940c5406b8eb2060c035843684e7168408182728873174c2d9863a82a309b41818151037a077220fc0bd0765103e3048c2e881b1b5402243f3949601ec56e43f18d36011456043e78a42187a1ecc11f0f29045608a84368793116423483c88773115c39743b78c5607241814139825a1a9436481390dd90c1624c8304876b292c0f9897282bf057c2cf8272876733c435543a98a7618c21d0c25b046a2b321ccc327027d096e05d832704b50e46347869e830f01ac0c343838b5209c213cc47f0a7a09e217fc2f905d60bfc0bb436f848e15f21aec88d1116132a1a7c2470b1e01ba114cad30452275a141c235064e1b3a09cc209050604e214ac5e105290c9619b86270bc217740bbc71302ee0c0a182c0bb027d0bee4b6804515750bd617a8a69017a26aa17ac0bb017e2702159c0bd092e04fa14bc56509950a562ee84ca84f302841f183b284eb07241aa425b892a04fa119c56306a908a605e813e81f3072429c4049809203e2110c109092a04f210fc103083d07ce241876883df0d6420f419d8b9a175c265419982ae06ea0c9c327052d))))) (q (q (q (ReplayFast.packedGroup 6 0x2e44030862b0c4e03740318745179605c40a8839f1702161c2e381b480c7002c1c98b1f00c215da02cc1911722002c1c98b1f09d2018431586290292018c58380dd00b22e04281879b0995016606e862b0c4e01640da86770ade109c3098bca80c72e44030800b06020bdc021838503021cf45c080631795063e3178882831b18ac18082f70c4e159c2b6850704450616021866a82f70e9455a41738c56189427481ed0ab105c6315862508fd059e01b81a282c313b434b826709a616c20aec2a507f1013602683cc82171fcc26540e98816282a06dcaab0abe2aca031c225034d0186030836900c613ac0b84093801611bc22e83c507260f0a031c09300c6002c026810302cd024e0318369001614ac030800b00ea01440b8407588ba11ac03a4063978605cc030c00b008601840b3805102c22f0a030c36902ea0184074809309f101860ba80e9021605d42b882f7060201840328223177e2cec5c08063172208045e180db11ca13fc1e88bca80c7042c0318b5f00ca2e040308b3b00160bdc17e815d055a09f415188c5130602f44fd415d86d211742358161174213ac08c815c82eb0da41fb410b86d2002c2ff40e9975e0dac5df4093801611bc22e83510cde0f1a047c27f13fd002e005818d031e03a202fc60f175100f631486270a121792005cb8100be2c1c01e856f0e6a1afc155818509ee023c0d086290c4a002c04981a50351002e005810b0d0201640bd81750c062ee20bdc4f70a1d042e31486250127099c2f185f106fa1bca005c6290c4a002c0d282670bc617c41be8514801713dc31486250016099c08585e2801713dc04984a9179e0da4005409381260da40bd8bc6812713bc18082ef08ba11ac2758429083a07f404941a9977e0dec28841a5899e2f3a01ec08f03422e4401e8059084e2f2a01ec185007a07fc341409384ca024a0c2c08f03522f0a047c08f17860694074c2ef05ee0d0a047c05f160e023c5d780e906ea13440188b810a261cec155827681d3182c5d0408f80be2c1c02f850b0372023c0c88bc6811f13345d0805f0a1606e42b884f117020eac5e985051796105c39a873b0ade0aac0748b3b06fa0fbc58f81eb011e061220bc37d02f50eae2fd867f0cbd09de1be86e6834f080c53141a387560d4a0c8c62b0c4a07b4256417586ea1d2a0b9c37d160d05c65d78373160d017e0c881a3034e047c02f82fd05ee0a8c180862908ca189c23584350bde14141128ba117222e045af8bcb04fa080c52d410b8be2143a02fc11f0216017c0d3819103561194235843b0d0a0bf417b82a306d205842758ba117022d7c5e9817104fa10ac13b8aa116a6105c30d41718bf2183c5d5416186e22eba085c1ab1785017e0d581910346069c0858b9702c215bc5d28b8700be047c5b0405f8c56189c02f817504fa109c278817109fa2f6a085c1610ade069c0d181910c56189c085811f0d0e13dc5af805f02ea1acc0b98427174e2eac0ff85688d0f06445c0410b96f215bc5c5810b023e2d6a0b0c735034e06440d58161178515c6315862902920d2c27784ca89fb07fc2b8416182c213f4342874f175d1a1627b8b808ad314142b446838c4e15b227ec62b0c5205241a584ef0996141427e8bab0bf214520b0cba11796183c0b0468189a2133c5dc467b8e121a8c042451389ee144a33ac6110ce919e619886488ce709f4420466f83d60312334c3ab006e1d0438e415581f60552039c3270176124c03946678ca22b8a321c3130c860d0a2e8c4850831137626e851f0a3a281c507843f141a17443288a1689bb147c30884dd142a199618b86388cbb0efc36a813c8caf090c15d835a8c9b11e445a4453866e191a1aac54306a904d61848134857b0af422942d985b20f9a2e1c31d0b8508ce0e582328c970c3409b427385a209ca07ec14b0d4103b607e80ec8733124424988be81c702ec1cc40d381aa035c06980db17c5038607180e117bd18fe18d863e8c870bc4173826e8c6b052431a463d88f21bd231ac14d03f1101629d800681db101407646158c2a110422289ca8c2b273c21e89d48c0f0c6c3c2863e836f05240a581b68bbb05242ee424589d21b8a076c24501d917760a581b0803f0cd42ee801e8bff010c04443838882267a138c271070517ae26384bd0bd516361f985838daa088214bc58d052d086e243821b0c75097e2c1825e8bef09042a8428f86060a3c11145f589ba139430b45f38ad6083a2f1c4ed0b55178630685ff1861103e306840e8463113c11884ca8baf311c616827f184517166178c2d0a420fda007c00f001a0322118c2310046031a2e1c54b0b2e18e20d9c1b30362021c291447186620c5c23884df09ba18e22e0c2c1068516fe2bd824c85130c8c14445af8b420d6a2cfc32f046e0ce22cac0bb00e50c161948304854f0cb41534153862e054a2a8c1bf060e196228bc51b0c390b1e163807c81570564055440d881a0aca1cdc31d0735136e010801b0a2d125616382a488ff13a42a8425f8612097c1f9444f8042006c06343f18a8a152c14a41338266283a0dec2c109c104ce0de8133062a08ec23f40ab815607da1d4c331092906f60de8a0e86730b5c1a1401f84960a92008c01f002202ba0dec1bd02660c5427d402f8a4200ba0deca0f15e625cc53c81bd0266275c26d83050d4e1a6c06680471582) (ReplayFast.packedGroup 6 0x13fc3ab40a78ba6029a00ac0150c0d063e00a821a82fb005414b4177802a0fc2019c015006505d600a821082e3005423d415d802a05da0aac01505fd054600a8294828b00541924041802a010201fc015007d04f600a819c811700540454101802a040207ec0150f09036e00a8660819300540be408f802a132a014c01500510126232862708d60122028c0db14c5013619882608073137429340278aae139c1e2401f802a007c108402385760a6a00ac151002a226200ec2b904d1005601c84bd004e007400a8023009a014417081dd01f901360ae8039019217c425e84b5011e08ec1a08525097a130c26384b504620134207408f8be2023c32a889f02aa04f40a2416186620582064c32f046e14b2028c03902ba007401180c9043100e63f98051045600e41ee8175011d01460b8808f0662055401c805107ed05c60a882d3011e0d0c18b8170830b04b4311832b05c905560aa8898828b05740a241818662191a0aac653114900e601c8151069605541c4400b8602002a0bdc59b0c8505d63df88750f361f6c40a8173817a18f20b8c89f0caa2262005c00b03f1059e18681d9026d058618b834282bb0d2c01c815d071205440aa415d8f36023c1ee849d02a20cc41fa889910ea195444f8317008e1f6c40a80bd0f7e18f4115834305a61fca01dc23700750136026879a82ab12f425a834b070e021c2924125862604920a8c03900a21fca058c2c90161051e23982a2828b0cc41078647093617aa09ec317037904be19a82c30ba6094c1534125859e0d0a08cc235072a030c1f0872082170c9c2ca40fb837e030c14140e9827a1b541f940cd86621d9a060c48901b102c612183350415025612082af0b760a22049c32d0545023e09987928113168410f4075866a0af2038c2371a0900e601c886880c716c430f404d8fb602ec419403982ea00e201dc32f094d00e601c807506e20dac66d4039809a00e41b580710356067c0d78063195233441b5811f024618346378c5504fa00ec07d82b4807301c41a5804d0356067c0d78063194e333c01c834b023e048c63682e318a500e61a5804d035e067c65381ab00c60d2c2528ccf023e048c6368c5304fa00e412a8155056101d61a58cd906ee335a038c04d06d2007400a808880c70d2c3938c8e809b0da41fb804d0696018a032c37517d9018e5f5836b17d901361b9804c80bf0c5411d83a880bb05140a3865880b302f40ad405186961484043838c809b0d2c1bc8cd6808712bc25c855480630ff426c87228017010c5df800b0062014427786290c4a013434b826700be17c42d4806300b20172031c031009a017c005805104ce0dfc02e405f801600c4028804d04ce1a5c2b8862905de119431282fd08d6017c13880611416283421e80cd119d01862ea843280bf189431385a11422286c3288a1880bb18343048ba4809b002c01880c500ba13bc026845d08d6107434983bd07760c04177834103f90176018805d09d60dfc5e1803100ba13ac1bf800b1742017c30f8a1280bf181402f405d801600c402882ef05fa0d6a02dca170ca2285202cc0750a55012621a85e88087002c507803794120fa44684031808601b401b83dd012601840058baf00620e2c0248bc707262c7c1d38a0080932ebc018803707ba010c036838b0126018400583a5140100c60218baf006200dc1ee809300c205242718059178e13541d283530df6097402481cd00b901265d7803700b22f1c1d280430062018426a83530dee15bc2718345001618ac31481490e1e07d400a84cb0a02140c0478bd317022f3c32f82671741010e01b83dd01260c0417781490086138c5d78b070182012402c8bc703fa0e9402d8bcb156a0614038405b8c5618a402d404980862c1c06081cd175e138c01b83dd01260184005814902e601245e38b1f09aa0e940b386fb04ba017631586290a822f2c02dc4ff10de132a021c03707ba002c5838bc30086017458f838100ca1a1402d405d80ba010c01b83dd0126002c0f580b10701016e01b805b175d017601b8baf178601645e3804307ba024c030800b1722018c58f805d170202543358b3a80bb002c0308037175e2f0c02c8bc71722018c58f83dd012601745e5818502f601c61e88b3a80bb002c02e818c80c71344334812f00c62f2c02e8b3a80c71a1402d4059806e0f740498170806f01645df803700c218ac314845d0c4a11ac0a48baf17860d1426a84e300e20f3c0318b5308422f3c20a84110dee023c0c784ca811f13c427f85010a062f2c5e98b810a5e15d40a18ce880e3002c17b82fd174201c407485010a0614645e98b81054a17f404740e989c6002c31586290292042a038c4e300c2002c3158629029201c43f584ca80e32e8417b82fd0a02140c5e9815d170101665d78bbf00e20184005845d08d601645d0860f0a2a1cdc0ef85bd16a61a5c5e7841901d101660318037099a01845838bcf00b2077c39b86030a1a13d4342819b17a501c6036850b00c2002c1c68a0680c7002c314862502c101665d7806102322f3c20a812516a500de5d78bc700160e4c58f803700b22f0c0318bcb00c21d1439b81df0b0e0e7c0b840638016018c5838245039a0e4c58f803700b22f0c0c88b9100c205c41cf85870df6077c1d1873700e22cec02e86850e9d018e0058393163e00dc02c8bc30322)) (q (ReplayFast.packedGroup 6 0x5340a48447000100260498083003600240eb41d98106075e44d86511141006e19f801b08ce083c26284bf0ad50026004879683ab0c5c01941cf853a0a6418141a389ba112a068c3e901a101961b68064829f053c0d141b7859207f20d8c31509410076196801c835b137c33a415585e60552005c2ef001505b62a382748287050c0b641ab86660a3a0d0c2d10b5d067e16183b482ab0c040aa40578936015c0e581a8823b126c0d48648820b194c50b40c78936031618b8331015b06ac107402584e60314044401b829a053c31383310605002631280130036009418e80ad0e26086c1158083047608dc0238009018e1fb43e187a9013f027c05a40ad8676082c08e402580260084056802481a308b405f863c804b0474012809384721fc2012c11d0676189418b8713036208ac041819f096e052c009823d004a048c08f81ad010e068404980d1020a17c40a98365080e0f740db81cf03f21ffc3d981f50c79073e5bd8b4d17460ebc5ce41b78f6a02744004105889e07ac20782110fad0346227814916322c340ff81f4804b047411e844f062e065423384890c76131425f8b0500f206dc1dd80250a4217cc44a86531141009625f84b7002600940a485230be2054c2cd8611020a073c0688b2f166e2cb459a837303c9073e0a5814916322c5459581ff072d06c631284c5096e000418b833b0e26117c2aa87548327124c0c94045861201120d0c14f02921be20cfc341023b05340a4831703ee0002063c3eb10d502d60d380bb076500ae1038205193d00060a7814900020b9c015811d059e09b40d880b500020cbc0eb40b5800200ac08e82e7029e0524167826f04da046c2cd80c70662052c0cf8611016a075208ec0010662228401582cd09920004198832d097e179c063802b05ce052c0a7814904da073c0ec85dd023a067e0ed81a1033e318a0d0c2850342326a0edccbb034231a20ecc14b0fea16dc65d81a1023631a20e7c001065e073c0ebc7e70fc608b43b741cf8bba00ac0a4800105ce053c24b40c7818e00020d8c1230bb9031e1968854805700ac000833103b22282015c00100560cbc3e487c50f9606fc183832d0f9a0c7c12083310fbe188c3b687d50f4e04ac109878080570004197832d0662052c00d8149004206c4425881f10ba20f43fc802b05a6031c3d180bb045a306c60f8c2504fa305c12a811d182506c6000832f00360084063812d065a0c7c0e781d7043a07b40d883050f3a194c3c741b18482188c35385510361075e09681cf00020cbc00d8021018e0cb400980ad043a075c400877d03b61ed210ec013004202b43ff877b0f66076e11680bb06cd075e311812d00020c7c12081d70d4e0c143cf877302a6076c3c641d780020cb418f821d0aa2054c0eb41cf80020cbc0108623065a0c7c009802502921fec41b8823104a1ddc1838241043e054c41581050f5e02b403d809d01ee073a10fc32f106a194c416421d90b6206c2fb884883db21643298852839f1a645f981cf17e9076e120812d060e188c0df85510dda1a9c34c830507e61daa0ebc001065e0cc440f87ff0f8a1fec40687ab07e61a6435283050ee506c640b8653101d00060d880010c4e076c0eb888f0c9e224a0edc0010362189431388af114e194c44841d78caa194445541b1800206c416a81d683b3131425f84b7099219441ae41d78c4a189c0eac7f70ff219443f741b180020bbc1a140b585960942000c013029a006c0a7802103620c5c1818007000214ec0ca80b4836306c40a6801b029e0cf40eb41b1902206c40ea41d786060e8400041b1862608740d8814b029e05241d081d703da09440ec821f0c22125442a889b0f76047c3cb87d7086e07cc2c1888483b318bc44d41d7896e13240a485ab043e07640ed81d704462fea0edc53b0292088c29441d98292076c0ec8c7d044718bc30088a6843f087c0ed81d91905087e60081d7181508760ea833d0bba1f8c0f6c7a90fee1fbc241876f0ed21a6435287c30926038c0f641d5829a053c10e830283631e5c00387130362075410f802b82960524015421f8fc608b40f6c4db0fcd07563f881b10026008405683130296053c0a481ed067a047c091814703aa2ffc6018c0d17f2087c5fb41d58296052440881d5013a31ec6448c5b04fa1ed20f6c4c5096e154a0d8c4c5096e154c0098021015a0c4c604833d03da05240a581b119723284640814f0246047c0a38c5118ce087e12a8672843b004c00d8021015a000210dc14d029e0c5431a8405060508562a7831d0c6908463cb80bb105d024e0a5814f0125082e0098021015a011c10a41ff961e095458941fd822e108a0fcc14b029207e412a8b5904fa2d8a0fccb4b04fa2d1a0fac7cb0176208a0f6c7e3013a1ea20f5c7c1013a205a0acc45b0a7102460a88090810302040ac81b081c3169c10e40dd920203561f683e51219034e06a80d301c22f9c06e8bf083c30fa452241df8afe14ec11441dd87d2270a00bc017001a02ba0e5c1cb06a906f615983e9083d06d62e7856508a506be26f827a8357032432441a98bbe176c04741a78926038a0d2c09d03c21e020d1c5010af6023a0d0c28104fa328a0cfcc6904fe317a041c1330f1d01fe041807f0051067631d845708be1924389804083370c741cd85c304ae151404740c98a0a095c29980c88323) (ReplayFast.packedGroup 6 0x194455940638c3a187c03184ed0305018656b865115b1002e314821f001500e6066831504aa15b41a08159007214640a0806100f318e408b861880c3116c2c5863301f2085201cc0cd0ada056402383f50196170c312823b0072149c30c84b90b3610dc030875503e20cec08f847d022215e403c81e680c3116422b806084af07e4080861884ab08ec066805a84a7194456240398baa00e20e4c66715c105662e1861d0e6617540fc81d9028207240ac4071846e071418a872900e1094616a851680c71ccc031424d85aa33fc1f38521030613b40fc424b817e2f9a028c56d00a202fc621424583f2187205bc409016d038624380e08463040c2b940158912005207bc0af00ad03561f480d51555036e542896301ee2ab2004c0db01520022114c90d07c2240a113c5db0c4e089c12683b70291089e25784b3096209341d842238a72004a10fc54d0a8e004a06dc0db001108761f483eb1569086e538844514f5019666d806519ad085628c851d002508461f483eb1571045e2e581d881b7036c1ce4023822e008a105c3e907d62ada103c9230caa2482102c9dd0caa276a0fec9df0ca227720bdc9250ca2248a0afc32d0b81055e0ab81ed06620b6c506415782a20c5c2cf891902a2011c4b889d305ae054c0af8adb14e608ac50681a70d4e1a6c1f98a8b02ae05ea00fc09107be007a0f6cae90ca62bb20f4c5c30081006e0208452800b001400d41d98a961514009415f94e625c455f809f13a505465758ae5123207640af81e902a228344b884fb14922b3c4e982e90f02123c05e86990d4a04ec0c48107058e2a7a0f5c1a3008107a6539822d1491057e57281d9062a08ac0af8151075228320f2c29f0af614f20edc309026d027e1f5809e83b3066c57541d5802e198a0cdc19b123204cc0ea815083af08dc166822683ab2464099891903aa274c5248971013a10c456780bd0351075616b81b08337066c0a88ae48337066c0af8ae48337246409989710366017c50640038336000a0d9c9d3092629cc52480e3031f1b543c0407787c602f40c7401b803601da0a1c01b028501f6174807c83531a24027419b817602f4533418f8766056a07ec23701f9057e3288aec82a31954574413d89220f841ca82350186157c390411d85a2057a07ec2cf044d009e16b84e0803707540a887d90662009c2ae801b01fa04742b18873027a20c207ec887088206a2013c01b004e05441988181023a02442da87d9110e066c42b402783ae009c0a8820f0302115c24d858f0eaa03f429d854303521ef4436887302c6204a0a8c8a3004e076c0d4413d8352123c1a381ea803712bc258801b03ae0c5c09e401b8352006c222887e803706a425184b1095e009c3de8479068a0d1c00d8317027a22040c786650a76152c2a4881902a221c20c7c7bd035211e42bf802103da211a00dc1a90946127c25884af004e1ef423c812b06920d1c45481b30c4219440c78703115a03bc36e83d30aba083c0c0846108ae126c0f2841b003610720ebc1a903aa195444e41d5804e225a0d9c87b004e06a432a8878804f009c0ea81b3116218843de81a908f204ac1a4834705ae1e940eb882103e6076434c41d78f7a06a423c812b06920d1c0d887e103ae20fa0d9c1d50352009c3de8349068e194413581e90d4e1a8c16b81b30f0220740d887dd034e20e20ecc1d90de1075601381d50d46228c0f4c7bd035211e40958349068e188c248845483ab054c43f802703aa228a0ecc4930fc107563de83f3035211e4095834506920d1c31184910de21c14422805301b214ec244886d075a0fac3cc41518cf60eb2013c027019a221c0a885b50fb2066e0d4848d069207a20a8c1a9019a221c2468027068e06043ec855d044221cc251819a804f1ef40d4847902560d241a381fd0c4218b418881d50ba60bec2d685b308c6122c2ae86f108aa054434c86af0e1a04dc04b82c90fb221cc11a81d907c220c41ee886d03620ee40138cf883ab1ef40fe8621035211e409580cd10a2213c24681510e1a128c0ea877f017a1f3a0fec85703fa22720f5c235018607aa0fec2630352221c0a981fc83ff092c26b41fd887a21fa0fcc5d50b96004a0c7c7bd02560d241a3818e83db07b438b86a307e507de201836e83eb0904157825e83db1ef41a2834901ee104a0f5c28b07b507a6084822103d210b20f2c1e51112111443e41e5888210f444041db8ca6225a0ecc347091e0f4a0ebc4930956069a0eac347091e0f520d9c7a10ca21e92062c487018906a6099879083370a2c1e9418f877e120c2dc4029805200241af841a82fb16d414441778626196a0bac31b0b3610e205fc175017e02ec4e1417594d602f44d6417182ae060a0a8c34706921bba0a6c49109262742056c331062e1224056414b85e233d2000c00103a902b600080ac818b000406240c78002031a08ec0010239015e000805681230004048407f800201fa0a4c0010351032600080c8828300040cd401f8002007a00ac001002904f6000818e820300040be40fd800205da019c001006502be0008174812700040b8408f80020542020c0010081022e000813c81070004045402980020402010c00101f9006e00081408027000404740098052000600487f1000212fc25b814b00260524010801b062a0b4c05781b3042a0ea40ec401b8012))) (q (q (ReplayFast.packedGroup 6 0x22e44ca892d01a226e206fc11f093602b410240b1846a1a9c34d816701f500760ee88ba801b29540ec800d003a0c4c0038041021e29c200ec9ad12aa23a405f847914fe2884090815a801b0764006805f003a26b44aa88e901be01c40208a5b091a0c8c11081090d4e197421f869b01de11a45328a710396298a020c43d00e100760ec800d05a2010453e400d83b200344d680cd06620494115819b0c4e0c4c4aa8a2111d207cc34c86a50442296c00e80b0801b076406685f103d2063423c81cf02ae07c40fb87690d321a941108175001907de475815311cd07c65118153143d073e0ec8331024a08f421e81f0801b189c1898a5d001a007617d8075003a119c0e741f1819a29dc2cd82d9088629820c6c0cd12a610f40c641e9819a26c44d48153087a269a0bac15302ea29620c6c95702a62542020c59b01b205b402985c308ae0bc42a2818d0082185c27f864483cf0cd42b5864683b30194150821a83ab2a4c3288a9083a30fec48941cb8b4207ba0e3c48901b200c20e2c0470182045a0e1c22d029106e629d8018835f0c6408741ad838e0e720d5c3e914d5065e1f48a8682ff0fa44b44149837e0062087c2d10b42068432b861f0c32091c0cb40f7825a0c8c31082210d4e1a6c32c81d1009d00a6242802881d71b6c2578cf88193043c124406f88be119c06480ea80af0b140bf86b8806704242248220802b00542a1854901ee05242c981f6802b122431f8233002a16942b2805680270cdc15f81ab00660ba403780af0396004a037c58b00dd06ae25c85650035023e2a18549011d03260648648834b1b6c2d6419d8b5a174c16480930c310666057875c80d70bec2e985ad0592118422b85650ac601ac00985970bea18da0a1c3110c420904078858104b2161432c82870386050a0c6c4590a8a076431981e90af902162c18084803b0ae42e982a70b5a083429b801c83172a3c3298a92823304644bd4183817e23a206fc5ad00ea037c058417792ee19544bc417192f619444bc401d86ae15ac283801c82db0c64313859b00a6170c2a2819c82b32a240a98a8e82af29dc537815314e9051e4818769147904fe3298ac2827b121c2798162823f047c4ef41278596078a091c53f14a1045e5288653149901ce08b807280b71b7402d41218daa1da202dc0bd00b5047e32989da8233194c4bb41178ca6194457a411594fe194453e4111948e07d451841058caa2b0a080ca4f0caa2932039c07315ed03fe249811881db04ac109876881b724d44e389a101a222f2015c0db005630a41018c2281bf141c0c340dd8b360b3c30c40db999632d41008c4280b70f8402d40d581aa037206bc21d0451034e196817680e3001c0ab406b8b9a07fa024c2c5028d006618681a4802f0c6c010863a801b29740588a5680170c6c2d28638800f0c540038237065e0d0c0eb84fb02be0b5c005832f046e071406980df001a005c0384009803223b2003c009000e234201dc47d00d500c64928653124100664888235117d002600382db06620024023817a801322ec4748925121a04f44814007801200c400380d70017002c0d88121062a08dc0af81d7065e071421b80490b12036a005c1b1065e08dc0e28315043200ec28382930016075c0af80df086e006406dc5bf08da0c0a003c0090362035c093800701a7003c0ea81d700e1001e004821907ea08dc06980d70362001c19781c5062a06340d5801701bd035e18a84fb0011004605e8a6c801300c40088047001200d2062c3e901572b5c32a8ad4814b2a9c32a8aa480e7194c32a8af8801300440238031062a08ec05282d3010e032c1a182f105e60c7c0558205017e124c09f86a70d360314076810d00e608c400481af0229031602380c508a215cc1ac80ff001204540d6838c818b156c03185e112ee0fcc54740a581960fdc06a80bf186900460088747006201e401880110e8e0b4c01c80cb07ea02fc6168c430c1a2b5453d855f15ed020653f865314f501960328a7a80b7123c1eb401181960c5402d8011024e0202008c05b062a057c2b6833106860b34008408186860cc42b64011800e0c542b683f509360cc432480d30022089a039c2cb0331019632a8a7c80b700c4115823b0ada0fd410e849b06620144258844d068201cc062806500da016c05f840e80cb0e3c10e836100ca281a03cc105142501ce10280730caa25e453e809f158901ce5618a7b013e25da031cadf0caa2b8202dc98d00e627c2028c56d06ae1d4a025c9fd03ea282a01aca130caa2852003c007006a14ec11740398422194c1054031862a167c0188153008e170c01c831505ae0d0c179804b054e0334065821d07ea15b40ac80510baa146c28c85030c3210dc2cd811f0236092c06d80d70bae27f2028c5c30282116c03c858b0c66088a018c039019a0b5c018805b062a032c066856d054e33fc290824d010e05b41fa811080630c5401c82d700c60a9c06680d500b60fdc065856d0202147c28d825702da014408f8123014a00c2028c3f70196034c00b805104960b841b9808106c6335a080c61d0c3e16742ea81a3020205b41b18111023e048c018411181a606e400b818a80c700e418a82d7019a0a9c088806300b5044606580cd07ee035402884430391018e290861d02e2018a06dcccd197e332c5f48c4f0c820dcc06d40f99562) (ReplayFast.packedGroup 6 0x16e21e8a46809f16b42ae804f00a310f44b7404f891a10f40f98acb0d320fa405e86708097293c4ee89790f021a6421e86a515c208840ce8aa68023000c06681510052012c31084770616013c00889b51266267405b89ac80231884008805700a205044aa40579462291c2c6894c80230c2c23b80bf0022255451081ab14b61bd412080f6802304b418584770c4212340d383270d4e1aa434d875b0cda0144518894d148a0424008840d0cba076c0e0843f147a03bc07a8097028628d431883590a760582028c1a70d4e0c9c096814903361542027c0cb017e174c2d680a709fe013c67f83f701aa30d2027c23d025e061c0cf404b949e27744bc814914f9012617d85d308ae1d5412881a48053000c014803f80be2342014c003019a246401f88b50c9a00a446d83071176000c0668919091a248c310843d1226012447c876304820c8c11080110cba1a9c3ad804f05ae074c318857f04b205f430c4049833a000a014c003019a2464014803f82a600f621e8912805323a445d8003019a246432688b511b606fc19383071246188400888f90946003a008c12d0271003e47488db117616b42e980cb121a157407580c3016231044688cff07ed000e198800305b6262c007833100060b6c0388011038e2a92008c09513f9003e001800f058206c2007c33100060b6c5098049001e0cc400182db08e2011c06b83f5019602fc61f860b058230b2001c0031266003c0248003002200a401f8317007900fe4ae809512e225a40638747031212242ae86ab00b62592014c003126600440018049001e25dc4ae809512aa25c44a680c7032612244b24011800625dc1318003088225c2001c00f000600a44da89db0022121c06381ba8007000c024800f0052012c56a8a4d007e2a92025c3170882010c06384870912044405980d707ea027427d860908e2303a021cacf153e292401fc18f031100a60018049001e0c5c00f8029007b13ec509402981ae098c23c802902ea111456d402984c60cc403783170c4e121c17a87550b461644021815d02aa02bc0c0803d0522052c11281e3017208ac37a89ea803f0c5c0ca85490a86007a008c1f51399000e0018049001e0c5c1278029036600444ce8137032a110429d81c3135d00a619880c70e8e121c02885310a661992008c01115aa29340688a7a8023025452d81491461000e007831702be08f411582630092093c01480d70022267409b80030c7900461fa80d701960c5c0af822b04c600442208abf1492064c53940118166026c05a801117e100a606582c1062e0cc40568489032a15242a1808f08c20bd404881e701921af401f84bb00ae0aa4089811b0052106c1e0839c809322d445d800f062e012427d80631232098c06384870096248200fc2c1003e057a031c4411241012647480490d4e1a6c1f989211226121c0638166809308d4486400f801e0814038806303620b04052817700920882031c207040a01c403281a702ee0126353869b040e093c23c804507e610fc2208063024e07140828ac8801f05dc0808207040a0cc412787810d321a940d38065006a08e427d82d305d20bac00780a5031202aa007c17900d201241ec800f0ec904de09b8441138904de21284410c2a267c09e89bc81db03441c140d987e628ea019c241064600ca05bc1bf01d9006e0da80d90035019e1868475014604dc34f87070d4604ac05b806683330cdc0448273069e01542778198839f26744e18163137502162128a9d028e291c0428abc83972a3c32a8a90838f025450941ad884a051a0a0c9ad14b600342c68a7080170aec121831b001616941c840db8ba6029c2d98519028100f601e81c680df0bb403740a9849e036a016c0a9035900160168004838f0be40f241c586b204d40ed80ef012e07140f784e502c107160f7856107fe16aa0ddc44113a506e618b8001057e06542a185190489066e120895c81d3124c074418d8816085a0bac43d08822b7a0b3c441123104e612081390441026e217809a82c30f2416e40ed84820c8407640d982aa14e2069c0d908be115c06080530b36189430c861f09ba1c2c10780430aaa130429a80d30bdd05260c7825a828f273421e89d280eb166403a40238bb2008a046c4410119005e19781810c9215942b18457002d04fe46984451199049e5578655156101362b285df009900be1ee802f01a9013e34d864d116a013c32588de81ff0c4c09340e1954e194455440df8a4206ea06dc071001a00e44e980db1492064c48c40db801a00e40a88abf059a0c4c060819503da14ec0b08971045624640a48a488073036c006813f000e00e406f817b0326048a01cc0ff073e038423a81470072014c2cd853b02ce291c2218a3505b227aa0b3c19302af058c48640ff859a1d1c0b0855d0456001c07f8147013e24320a3c8b50326253209fc00d1176001c4ce8933021f03444e140db81b6043c006413184a62b1a090c13f158d00e60188117017600e411686f4821f043c00381210d321a940d389028243259423c8146821f001c249810f024205ec07181230d4e1a6c3c0817082430c4c0e281c7018206540df822d03720462087c49b015a037e0668007064e124c10381010e8e038c05d81bf045a04c206dc00d01be001c0878007019a030406d8651134624dc45f80d11391037e00380df021f)) (q (ReplayFast.packedGroup 6 0x4e002800900e6048c00780ff004a004621e81c8801f0014004817b000202a4006814902e100260048205019a0544007801100be262a008c005002206640d64011933a00ac499400f91760026004800f00be00dc0008009000a003c07e800d002202ec02f800702a200640658012803310f450540138662017c1a782cf0206015404485a1023a19e4041861f0b9e03cc6228c410c5e2852008c009007e003e004833105b600d2004c331000a002416780cd024a0544115800f0022066403a801307d207840bf806315ad004e21e8acb148e05cc4b74011801e00241988005024a08ac0668151047a00040068013019610fc008401383c205240bf40118176001416785f10926000408580b507de19f415581fb0e760adc28a85c4801f002400280cd001e066401e8150801f002419880050c9a049411580cd02a2124c0968001001a08f449188db001e243431080d701aa08d407d83cb010e1abc22a802f03a1003e000800d064e0024002864d019a054409683131246236c45a800f0c420c3c0df88f904421a9c21e8659122608fc0d0400986620014189820702020b341a181770456031431e80bd015500160028001136500160048071087a004c00285f100020562004c0090032004434c86a500022a4c02c8a868033004c00285f1000203340ac843d151500460008018800b0014038800108822a3a002c02700260c5c27d8011001200044ac809d0316065c0098471000a007c05983f5181e1824547401f801200044ac818b004e004c056801f0936010a013c0130002009c038843d08820562013c009000200340d386a70d360066008878112b1004e00081d50396004c02f89f280270044004800103aa072c066815112b205243c0800d0d321a94110843d151206745404011800228aa004c00111e5001622089f48007109404640018002004418b801309f6251a000c011062e004c1978027067208ac004802705ae06c40088153062e13ec00080050d321a944c5800300b22822001c003142d0006008815305ae000c0008019148e0fcc21e869914921a940dc85d5086e041c4ce8165088628da00cc011062e065429d815305ae00243c080190d320b7c352898b0566282c21e8443141a06e4501402780220c5c27d800300f1004e00480110006004c08c815312de009c4aa893312ca064c21e80711299009e00880030026046416b8009062e011c0ca82bf0a86009c4aa8933034e1aac366894d01760ca4183822d037e061411f824112ba0824196808b02dd009e001897a80270024008801302a6009c014802d006601044ce403387e61a6435281a700822882016c003029a29c455e80450d321a9407189cc805300a4015c10f135900a63c086990d4a069c014818302b500a60018a7e804f0044009815305ae0c5c0238001032a0afc2a18027148e10f452481f904a208f41a18437063e041c074898a804f004418b81950a76004c0a982d70012070c538843d0886298c0dc8a72802700240088317000602040098121008a1a6435281a7023d004e0018195008e14ec0e1811680130044001803102a6244c1cc82d7062e22d400481b103c6236c00989030166028c06b83f51646019c4654013800600c4008831700120cbc19c88bb116a054c48983f30d321a9416b8001032a10f448c81b90baa187406781b7086e041c0748165064623ea004c003002200c445a81531226002402088da8013000c008803102a6244c1f986990d4a0e6400980091206188c033890c8027004400180310002054c0098913087a24642ea8250802700440018031019615b40e6815305ae08f40098919037200ec1fb80d5005627ba009c43d11990046001817102f601cc16b80110362048c3c086990d4a07f4009801b81c206240304013800605ec03982d7002206c409181fd00c21e0434c86a500b21e0434f868b0d321a9404e832f09260fa405e80e7027608ac083834300fa285a008c00303fa124c23c817b00e6045407186a70d36011409a878103b60fcc09880ef0246025c0e48071087e03e41ac856102c20ffc20080cb0a8e0854016807f07190016022878101b1000e0148003019a004418a805f00e2009c1158237000a054c0238013128e05040a3809f087a2af2009c05f058616b417d85d308ae036c3aa81910c3900160088003062a009c02f89470006017c4c58003046e017c0148071017e00dc115801313de02641848479025608ac246810b034e0c9c353843f0d3604d40788a150c4201740024013816a06a453e40118006004418b81530052033400d806b002612640a38947008610f4042401b8006004418b8027047a0124001801102a600a4066801b00a225c200dc153019a006c02189d2803705040d6814900ad004600182d7019a054401480110096013c0198933133a270c21e81f3013a273434f843f0e0e01b44db82790302083c4dd81a30b92118423183590036077c2e8403385ae00cc02d806300a100ce0da82d7066201b40c085b5034617240aa803300c601a44ae4033946200cc0b5806513d501b62b1809303d61862034c2210d5219b4084832304820cc40c085b5051a05ac4a3806584720892031c48d03e6027434c869f0d4a1a2c1108a9b07d202f431e80e5027610fc115806d020e2a644fe812905b205a406f404f8096067402d804f0359) (q (ReplayFast.packedGroup 4 0x1400180c10002014c29d81cf1265000e0008003023d000600480050016030406b8009000a002c02980c1001e00040eb859b059e000c189832f068608ac29d82a1001a25ec4a68965065602840de8968801b02cc1fa800d069a30440088a5100ee2912008c78102c61a7c5658707031900365638ab5147a0cac04e81bc80030024002800b00a6000401c800d0a8a1204054859b059e0a8421e80dd0c3e053c0868a0a801f0014005800f001222d40eb80c100a6240c29d815711b5003e0048005001e02a2006c2cf01a5002e001800500120a84005811702ea01c2005c0030062001400081190f021a6435281a7001a03fc03c400380120014198800b0006004416d898a80230014004800b00060a84008801d00361852008c0050012002c001893311760004054800d01da270a005c331059a05b406680d280070024002833100de0c4c0018013002e075c00580110032005406b801b81fe11c41668747009a00542b1802107ea17b45094019808625c2008c0110009004e00280a90023002415081748007002400282a1000603fc09f400f854200f2005c00b04860512001c00500120a8400180a8801300240fe8005001e00240398007035e0044038400f800a00240bd80730246003c07f8025039205c403d86990d4a004c0a880230035) (ReplayFast.packedGroup 0 0x180010265000e48e80018012001400082a10006001c0a340038012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19736 : (runProg 6 (evenMask 217) (s19736,get4 s19736 0) p19736).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h20 h35 h44 h56 h64 h72 h76 h80 h96 h99 h103 h108 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u76 Z809 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z815 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z822 76) 80) 96)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s19736 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4322,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1154,(R Z5373 u20 20),Z1154,Z1154⟩,⟨(R u109 Z2116 109),Z6956,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u64 Z3065 64)⟩,⟨⟨(R u76 Z181 76),Z4663,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1370,(R (R Z5594 u56 56) u120 120),Z1370,Z1370⟩,⟨(R u45 Z2338 45),Z7507,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3359⟩,⟨⟨(R u76 Z500 76),(R (R (R Z4864 u56 56) u72 72) u120 120),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1497 93),Z5974,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2603 113),Z3641⟩,⟨⟨Z980,(R (R Z5194 u20 20) u79 79),Z980,Z980⟩,⟨Z1857,(R (R Z6416 u35 35) u99 99),Z1857,Z1857⟩,Z2953,(R Z4009 u72 72)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4367,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1193,(R (R Z5427 u56 56) u120 120),Z1193,Z1193⟩,⟨Z2187,(R (R Z7098 u35 35) u99 99),Z2187,Z2187⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z263,(R (R Z4718 u56 56) u120 120),Z263,Z263⟩,⟨Z1406,Z5695,Z1406,Z1406⟩,⟨(R u44 Z2446 44),Z7573,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3456⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R (R Z4898 u56 56) u72 72) u120 120),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1564 29),Z6070,(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2674,Z3726⟩,⟨⟨Z1026,(R Z5220 u79 79),Z1026,Z1026⟩,⟨Z1925,(R (R Z6500 u35 35) u99 99),Z1925,Z1925⟩,Z2988,(R Z4043 u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4422,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u29 Z1255 29),Z5479,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2248 44),Z7147,(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R u64 Z3216 64)⟩,⟨⟨Z314,(R (R Z4784 u20 20) u72 72),Z314,Z314⟩,⟨(R u96 (R u76 Z1445 76) 96),(R (R (R Z5807 u56 56) u112 112) u120 120),(R u96 (R u76 Z1445 76) 96),(R u96 (R u76 Z1445 76) 96)⟩,⟨(R u113 Z2515 113),(R (R Z7652 u35 35) u99 99),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3506⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5081 u20 20) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 (R u80 Z1649 80) 96),Z6150,(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,(R Z2757 u56 56),Z3816⟩,⟨⟨(R u29 Z1056 29),(R (R (R Z5287 u79 79) u103 103) u112 112),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1969,(R (R Z6578 u35 35) u99 99),Z1969,Z1969⟩,Z3018,(R Z4178 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4561,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1332,Z5545,Z1332,Z1332⟩,⟨(R u109 Z2318 109),(R (R Z7323 u35 35) u99 99),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3322⟩,⟨⟨Z369,(R Z4816 u72 72),Z369,Z369⟩,⟨(R u29 Z1475 29),(R (R Z5848 u56 56) u120 120),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u113 Z2551 113),Z3575⟩,⟨⟨Z930,(R Z5155 u78 78),Z930,Z930⟩,⟨Z1759,Z6272,Z1759,Z1759⟩,(R Z2809 u56 56),Z3879⟩,⟨⟨Z1119,(R Z5313 u20 20),Z1119,Z1119⟩,⟨Z2032,Z6719,Z2032,Z2032⟩,Z3043,(R Z4251 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4338 u103 103),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1169,(R (R (R (R Z5393 u20 20) u56 56) u103 103) u120 120),Z1169,Z1169⟩,⟨(R u44 Z2138 44),Z6977,(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R u64 (R u44 Z3069 44) 64)⟩,⟨⟨(R Z190 u72 72),Z4683,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1383,(R (R Z5634 u56 56) u120 120),Z1383,Z1383⟩,⟨(R u109 Z2363 109),Z7517,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3393⟩,⟨⟨Z531,(R (R Z4877 u72 72) u103 103),Z531,Z531⟩,⟨(R u29 Z1506 29),Z5998,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2616 113),Z3679⟩,⟨⟨Z986,(R (R (R Z5203 u20 20) u79 79) u112 112),Z986,Z986⟩,⟨(R (R Z1866 u99 99) u108 108),Z6434,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,Z2967,(R Z4016 u72 72)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4390 u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1200,Z5436,Z1200,Z1200⟩,⟨(R u44 Z2196 44),Z7110,(R u44 Z2196 44),(R u44 Z2196 44)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z283,Z4723,Z283,Z283⟩,⟨Z1410,(R (R Z5704 u56 56) u120 120),Z1410,Z1410⟩,⟨(R u49 Z2494 49),(R (R Z7597 u35 35) u99 99),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3463⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z5058 u78 78) u79 79),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1568 29),Z6086,(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2678,Z3738⟩,⟨⟨Z1030,(R Z5229 u79 79),Z1030,Z1030⟩,⟨Z1940,Z6524,Z1940,Z1940⟩,Z2993,(R (R Z4126 u20 20) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4462,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1292 93),(R (R Z5495 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 (R Z2268 u12 12) 44),(R (R Z7206 u35 35) u99 99),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,(R Z3260 u128 128)⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R Z4790 u20 20) u72 72),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u76 Z1449 76),Z5814,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u113 Z2519 113),(R (R Z7658 u35 35) u99 99),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3536⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5087 u20 20) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6178,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2777,Z3830⟩,⟨⟨(R u93 Z1077 93),(R (R Z5291 u79 79) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1975,(R (R Z6586 u35 35) u99 99),Z1975,Z1975⟩,Z3026,(R Z4198 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4576 u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1351,(R (R Z5561 u103 103) u112 112),Z1351,Z1351⟩,⟨(R u109 Z2322 109),Z7341,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3328⟩,⟨⟨(R Z378 u16 16),(R (R (R Z4822 u56 56) u72 72) u120 120),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u93 Z1485 93),(R (R Z5857 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2555 113),Z3583⟩,⟨⟨Z934,(R (R (R (R Z5168 u56 56) u78 78) u103 103) u120 120),Z934,Z934⟩,⟨Z1818,(R (R Z6365 u35 35) u99 99),Z1818,Z1818⟩,(R Z2835 u120 120),Z3889⟩,⟨⟨Z1132,(R Z5320 u20 20),Z1132,Z1132⟩,⟨Z2039,Z6821,Z2039,Z2039⟩,Z3048,(R Z4260 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4354 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1179,(R (R Z5409 u20 20) u112 112),Z1179,Z1179⟩,⟨Z2156,Z7013,Z2156,Z2156⟩,Z3080⟩,⟨⟨(R u65 Z232 65),(R Z4702 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1390,(R (R Z5648 u56 56) u120 120),Z1390,Z1390⟩,⟨(R u45 Z2385 45),(R (R Z7533 u35 35) u99 99),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3417⟩,⟨⟨(R u76 Z542 76),(R (R Z4882 u72 72) u103 103),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1510 29),Z6038,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R (R Z2651 u20 20) u56 56),Z3684⟩,⟨⟨Z1018,(R Z5209 u79 79),Z1018,Z1018⟩,⟨(R Z1870 u108 108),(R (R Z6460 u35 35) u99 99),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2978,(R (R Z4031 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4407 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1224 u20 20) u56 56),(R (R Z5450 u56 56) u120 120),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2234,Z7125,Z2234,Z2234⟩,Z3183⟩,⟨⟨(R Z296 u72 72),Z4731,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R (R Z1434 u12 12) u20 20) u32 32),(R (R Z5784 u56 56) u120 120),(R (R (R Z1434 u12 12) u20 20) u32 32),(R (R (R Z1434 u12 12) u20 20) u32 32)⟩,⟨(R u113 Z2507 113),(R (R Z7602 u35 35) u99 99),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3488⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5067 u78 78) u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u96 (R u93 Z1583 93) 96),Z6118,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,(R u49 Z2693 49),Z3765⟩,⟨⟨Z1036,(R Z5233 u79 79),Z1036,Z1036⟩,⟨Z1947,Z6538,Z1947,Z1947⟩,Z2997,(R Z4136 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4491,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1310,(R (R Z5505 u56 56) u120 120),Z1310,Z1310⟩,⟨(R u45 Z2303 45),Z7233,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u64 Z3267 64)⟩,⟨⟨Z354,(R (R (R (R Z4795 u20 20) u56 56) u72 72) u120 120),Z354,Z354⟩,⟨(R u76 Z1455 76),(R Z5825 u103 103),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u49 Z2525 49),(R (R Z7697 u35 35) u99 99),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3545⟩,⟨⟨Z883,(R Z5108 u78 78),Z883,Z883⟩,⟨Z1734,(R (R Z6198 u35 35) u99 99),Z1734,Z1734⟩,(R Z2781 u120 120),Z3854⟩,⟨⟨Z1098,(R Z5297 u79 79),Z1098,Z1098⟩,⟨Z1987,(R (R Z6594 u35 35) u99 99),Z1987,Z1987⟩,Z3031,(R Z4216 u79 79)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4611,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1356,(R (R Z5568 u56 56) u120 120),Z1356,Z1356⟩,⟨(R u109 Z2326 109),(R (R Z7364 u35 35) u99 99),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3337⟩,⟨⟨Z465,(R (R Z4833 u72 72) u112 112),Z465,Z465⟩,⟨(R u93 Z1489 93),(R (R (R Z5864 u56 56) u112 112) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,Z2575,Z3595⟩,⟨⟨(R Z957 u20 20),(R (R (R Z5179 u56 56) u78 78) u120 120),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u44 Z1832 44),Z6378,(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R Z2839 u103 103),(R (R Z3988 u20 20) u72 72)⟩,⟨⟨Z1137,(R Z5337 u20 20),Z1137,Z1137⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),Z6893,(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,Z3052,(R (R (R Z4298 u20 20) u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4359,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1184,(R Z5415 u20 20),Z1184,Z1184⟩,⟨(R Z2183 u108 108),(R (R Z7059 u35 35) u99 99),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R (R Z3101 u108 108) u128 128)⟩,⟨⟨Z249,(R (R Z4712 u56 56) u120 120),Z249,Z249⟩,⟨Z1400,(R (R Z5668 u56 56) u120 120),Z1400,Z1400⟩,⟨(R u45 Z2398 45),(R (R Z7537 u35 35) u99 99),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3451⟩,⟨⟨(R Z564 u79 79),(R (R (R Z4890 u56 56) u72 72) u120 120),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1531 93),Z6058,(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2662,Z3716⟩,⟨⟨Z1022,(R Z5215 u79 79),Z1022,Z1022⟩,⟨Z1894,Z6474,Z1894,Z1894⟩,Z2984,(R (R (R Z4035 u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4415,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u96 Z1232 96),(R Z5473 u103 103),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2240 u99 99) u108 108),(R (R Z7140 u35 35) u99 99),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,(R Z3206 u128 128)⟩,⟨⟨Z300,(R (R Z4775 u72 72) u79 79),Z300,Z300⟩,⟨(R u96 Z1440 96),(R Z5795 u103 103),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u113 Z2511 113),Z7638,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3496⟩,⟨⟨(R Z745 u16 16),(R (R Z5073 u20 20) u78 78),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u96 (R u80 Z1638 80) 96),(R (R Z6134 u35 35) u99 99),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,Z2731,Z3797⟩,⟨⟨Z1040,(R (R Z5277 u79 79) u103 103),Z1040,Z1040⟩,⟨Z1961,Z6560,Z1961,Z1961⟩,Z3008,(R Z4156 u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4502,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1323,Z5525,Z1323,Z1323⟩,⟨(R u109 Z2314 109),(R (R Z7311 u35 35) u99 99),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3317⟩,⟨⟨Z360,(R Z4804 u72 72),Z360,Z360⟩,⟨(R u76 Z1459 76),(R (R (R Z5834 u56 56) u103 103) u120 120),(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R u49 Z2530 49),(R (R Z7735 u35 35) u99 99),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3563⟩,⟨⟨Z921,(R (R (R Z5123 u56 56) u78 78) u120 120),Z921,Z921⟩,⟨Z1749,Z6238,Z1749,Z1749⟩,Z2785,Z3873⟩,⟨⟨Z1111,(R (R Z5306 u79 79) u112 112),Z1111,Z1111⟩,⟨(R Z2002 u35 35),Z6658,(R Z2002 u35 35),(R Z2002 u35 35)⟩,Z3035,(R (R (R Z4239 u56 56) u79 79) u120 120)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4639 u103 103),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1360,(R (R (R Z5577 u56 56) u112 112) u120 120),Z1360,Z1360⟩,⟨(R u45 Z2333 45),(R (R Z7492 u35 35) u99 99),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3352⟩,⟨⟨(R Z481 u12 12),(R (R (R Z4845 u56 56) u72 72) u120 120),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u93 Z1493 93),(R (R Z5871 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2586 49),Z3633⟩,⟨⟨Z967,(R (R (R Z5188 u56 56) u78 78) u120 120),Z967,Z967⟩,⟨(R u44 Z1836 44),Z6404,(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R u113 Z2928 113),(R Z3996 u72 72)⟩,⟨⟨Z1143,(R Z5353 u20 20),Z1143,Z1143⟩,⟨Z2083,Z6927,Z2083,Z2083⟩,(R u44 Z3060 44),(R Z4310 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4332,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1155,(R (R Z5374 u20 20) u103 103),Z1155,Z1155⟩,⟨(R u109 Z2121 109),Z6966,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u44 Z3066 44)⟩,⟨⟨(R u76 Z182 76),Z4668,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1374,Z5610,Z1374,Z1374⟩,⟨(R u45 Z2339 45),Z7509,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3373⟩,⟨⟨(R u76 Z501 76),(R (R (R Z4872 u56 56) u72 72) u120 120),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1499 93),Z5990,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2605 113),Z3661⟩,⟨⟨Z983,(R (R Z5196 u20 20) u79 79),Z983,Z983⟩,⟨Z1860,Z6418,Z1860,Z1860⟩,Z2962,(R Z4010 u72 72)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4370,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1195,Z5429,Z1195,Z1195⟩,⟨(R Z2188 u108 108),Z7099,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z267,(R (R Z4719 u56 56) u120 120),Z267,Z267⟩,⟨Z1407,(R (R (R Z5698 u56 56) u112 112) u120 120),Z1407,Z1407⟩,⟨(R u64 (R u44 Z2452 44) 64),Z7576,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,Z3458⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R (R Z4899 u56 56) u72 72) u120 120),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1565 29),Z6071,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R Z2675 u120 120),Z3732⟩,⟨⟨Z1027,(R Z5221 u79 79),Z1027,Z1027⟩,⟨Z1931,Z6510,Z1931,Z1931⟩,Z2989,(R Z4046 u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4432,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1281 93),Z5480,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2253 44),Z7148,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3256⟩,⟨⟨Z320,(R (R Z4785 u20 20) u72 72),Z320,Z320⟩,⟨(R u96 Z1446 96),(R (R Z5811 u56 56) u120 120),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u113 Z2516 113),(R (R Z7654 u35 35) u99 99),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3527⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5082 u20 20) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R u96 Z1654 96) u128 128),Z6154,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,Z2768,Z3818⟩,⟨⟨(R u29 Z1057 29),(R (R (R (R Z5288 u56 56) u79 79) u103 103) u120 120),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1971,(R (R Z6580 u35 35) u99 99),Z1971,Z1971⟩,Z3019,(R (R Z4190 u20 20) u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4564,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1342,(R (R Z5547 u56 56) u120 120),Z1342,Z1342⟩,⟨(R u109 Z2319 109),Z7332,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3324⟩,⟨⟨Z372,(R Z4817 u72 72),Z372,Z372⟩,⟨(R u29 Z1476 29),(R (R Z5849 u56 56) u120 120),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u113 Z2552 113),Z3578⟩,⟨⟨Z931,(R Z5156 u78 78),Z931,Z931⟩,⟨Z1761,Z6350,Z1761,Z1761⟩,Z2828,Z3881⟩,⟨⟨Z1122,(R Z5314 u20 20),Z1122,Z1122⟩,⟨Z2034,Z6723,Z2034,Z2034⟩,Z3044,(R Z4254 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4340 u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1172,(R (R (R Z5399 u20 20) u56 56) u120 120),Z1172,Z1172⟩,⟨(R u44 Z2150 44),Z6979,(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u64 Z3070 64)⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4694 u56 56) u112 112) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1384,(R (R Z5639 u56 56) u120 120),Z1384,Z1384⟩,⟨Z2382,Z7520,Z2382,Z2382⟩,Z3395⟩,⟨⟨(R Z533 u12 12),(R (R (R Z4878 u72 72) u103 103) u112 112),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1507 29),Z6014,(R u29 Z1507 29),(R u29 Z1507 29)⟩,Z2628,Z3680⟩,⟨⟨Z988,(R (R (R (R Z5204 u20 20) u56 56) u79 79) u120 120),Z988,Z988⟩,⟨(R Z1867 u99 99),Z6452,(R Z1867 u99 99),(R Z1867 u99 99)⟩,Z2973,(R (R Z4018 u72 72) u103 103)⟩⟩,⟨⟨⟨Z35,Z4394,Z35,Z35⟩,⟨Z1201,(R (R Z5439 u56 56) u120 120),Z1201,Z1201⟩,⟨(R u44 Z2199 44),(R (R Z7119 u35 35) u99 99),(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z292,Z4726,Z292,Z292⟩,⟨Z1411,(R (R (R Z5764 u56 56) u103 103) u120 120),Z1411,Z1411⟩,⟨(R u49 Z2496 49),(R (R Z7599 u35 35) u99 99),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3464⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5059 u78 78) u79 79),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1569 29),Z6094,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R Z2679 u120 120),Z3741⟩,⟨⟨Z1031,(R (R Z5230 u79 79) u112 112),Z1031,Z1031⟩,⟨Z1943,Z6528,Z1943,Z1943⟩,Z2994,(R Z4130 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4466,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1293 93),(R (R (R Z5499 u56 56) u112 112) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2297 45),(R (R Z7218 u35 35) u99 99),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R Z3261 u128 128)⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z4791 u20 20) u72 72) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u96 Z1450 96),(R (R (R Z5819 u56 56) u103 103) u120 120),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u113 Z2521 113),Z7663,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3538⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5093 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6182,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2778,Z3847⟩,⟨⟨(R u93 Z1083 93),(R Z5292 u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1980,(R (R Z6588 u35 35) u99 99),Z1980,Z1980⟩,Z3028,(R Z4202 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4606 u56 56) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1353,(R (R (R Z5562 u56 56) u103 103) u120 120),Z1353,Z1353⟩,⟨(R u109 Z2323 109),(R (R Z7344 u35 35) u99 99),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3331⟩,⟨⟨(R u1 Z408 1),(R Z4824 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1486 93),(R (R Z5858 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2556 113),Z3585⟩,⟨⟨Z936,(R (R Z5171 u78 78) u103 103),Z936,Z936⟩,⟨(R u44 Z1829 44),(R (R Z6366 u35 35) u99 99),(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R (R Z2836 u103 103) u120 120),(R (R Z3978 u72 72) u78 78)⟩,⟨⟨Z1133,(R (R (R Z5323 u20 20) u56 56) u120 120),Z1133,Z1133⟩,⟨Z2045,(R (R Z6839 u35 35) u99 99),Z2045,Z2045⟩,Z3049,(R Z4276 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4355 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1180,(R (R (R Z5412 u20 20) u56 56) u120 120),Z1180,Z1180⟩,⟨Z2161,Z7041,Z2161,Z2161⟩,Z3087⟩,⟨⟨(R u65 Z233 65),(R Z4706 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1394,(R (R Z5649 u56 56) u120 120),Z1394,Z1394⟩,⟨(R u45 Z2386 45),(R (R Z7534 u35 35) u99 99),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3422⟩,⟨⟨(R u76 Z546 76),(R (R (R Z4885 u56 56) u72 72) u120 120),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u96 (R u93 Z1527 93) 96),Z6046,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,(R Z2652 u20 20),Z3688⟩,⟨⟨Z1019,(R Z5212 u79 79),Z1019,Z1019⟩,⟨Z1871,Z6462,Z1871,Z1871⟩,Z2979,(R (R Z4032 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4408 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1227 u20 20) u32 32) u56 56),Z5464,(R (R (R Z1227 u20 20) u32 32) u56 56),(R (R (R Z1227 u20 20) u32 32) u56 56)⟩,⟨(R (R Z2236 u99 99) u108 108),(R (R Z7128 u35 35) u99 99),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,Z3201⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R (R Z4752 u20 20) u72 72) u78 78),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R (R Z1437 u12 12) u20 20),(R (R Z5785 u56 56) u120 120),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u113 Z2508 113),(R (R Z7603 u35 35) u99 99),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3489⟩,⟨⟨(R Z692 u16 16),(R (R (R (R Z5069 u56 56) u78 78) u79 79) u120 120),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1590 93),Z6122,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2708 113),Z3773⟩,⟨⟨Z1037,(R (R (R Z5243 u56 56) u79 79) u120 120),Z1037,Z1037⟩,⟨Z1948,Z6546,Z1948,Z1948⟩,Z2998,(R Z4138 u78 78)⟩⟩,⟨⟨⟨Z88,(R Z4494 u112 112),Z88,Z88⟩,⟨Z1315,Z5507,Z1315,Z1315⟩,⟨(R u45 Z2306 45),(R (R Z7248 u35 35) u99 99),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u64 Z3270 64)⟩,⟨⟨Z356,(R (R Z4796 u20 20) u72 72),Z356,Z356⟩,⟨(R u96 (R u76 Z1456 76) 96),(R (R (R (R Z5828 u56 56) u103 103) u112 112) u120 120),(R u96 (R u76 Z1456 76) 96),(R u96 (R u76 Z1456 76) 96)⟩,⟨(R u49 Z2526 49),Z7706,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3546⟩,⟨⟨(R Z906 u20 20),(R Z5109 u78 78),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1735,(R (R Z6200 u35 35) u99 99),Z1735,Z1735⟩,(R Z2782 u120 120),Z3861⟩,⟨⟨Z1105,(R (R (R Z5299 u56 56) u79 79) u120 120),Z1105,Z1105⟩,⟨(R Z1998 u35 35),(R (R Z6596 u35 35) u99 99),(R Z1998 u35 35),(R Z1998 u35 35)⟩,Z3032,(R (R Z4222 u79 79) u103 103)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z4635 u56 56) u103 103) u120 120),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1357,(R (R Z5573 u56 56) u120 120),Z1357,Z1357⟩,⟨(R u109 Z2328 109),(R (R Z7365 u35 35) u99 99),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3339⟩,⟨⟨Z466,(R (R (R Z4834 u56 56) u72 72) u120 120),Z466,Z466⟩,⟨(R u93 Z1490 93),(R (R (R Z5865 u56 56) u112 112) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2576 49),Z3613⟩,⟨⟨(R Z959 u20 20),(R (R (R (R Z5183 u56 56) u78 78) u112 112) u120 120),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u44 Z1833 44),Z6382,(R u44 Z1833 44),(R u44 Z1833 44)⟩,Z2893,(R Z3990 u72 72)⟩,⟨⟨Z1140,(R (R (R Z5348 u20 20) u56 56) u120 120),Z1140,Z1140⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6903,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,(R u44 Z3055 44),(R (R (R Z4300 u20 20) u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4362,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1186,(R Z5416 u20 20),Z1186,Z1186⟩,⟨(R Z2184 u108 108),Z7083,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R Z3102 u108 108)⟩,⟨⟨Z255,(R (R Z4714 u56 56) u120 120),Z255,Z255⟩,⟨Z1401,(R (R (R Z5683 u56 56) u103 103) u120 120),Z1401,Z1401⟩,⟨(R u109 Z2420 109),Z7567,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3452⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4891 u72 72),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1533 93),Z6062,(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2663,Z3719⟩,⟨⟨Z1023,(R (R Z5217 u79 79) u112 112),Z1023,Z1023⟩,⟨(R u109 Z1905 109),Z6478,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2985,(R (R (R Z4036 u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4416,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u96 Z1238 96),Z5474,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2241 u99 99),(R (R Z7141 u35 35) u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,(R Z3207 u128 128)⟩,⟨⟨Z308,(R (R (R (R Z4780 u56 56) u72 72) u79 79) u120 120),Z308,Z308⟩,⟨(R u76 Z1442 76),(R Z5797 u112 112),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u113 Z2512 113),Z7641,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3498⟩,⟨⟨(R Z746 u16 16),(R (R Z5078 u20 20) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u96 (R u80 Z1640 80) 96),(R (R Z6136 u35 35) u99 99),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,Z2734,Z3799⟩,⟨⟨Z1041,(R (R (R Z5281 u56 56) u79 79) u120 120),Z1041,Z1041⟩,⟨Z1962,Z6562,Z1962,Z1962⟩,Z3009,(R (R (R Z4174 u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4506,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1327,(R (R Z5528 u56 56) u120 120),Z1327,Z1327⟩,⟨(R u109 Z2315 109),Z7315,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3318⟩,⟨⟨Z363,(R (R (R Z4809 u56 56) u72 72) u120 120),Z363,Z363⟩,⟨(R u29 Z1468 29),(R (R Z5839 u56 56) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2532 49),(R (R Z7770 u35 35) u99 99),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3566⟩,⟨⟨Z922,(R Z5126 u78 78),Z922,Z922⟩,⟨Z1750,Z6248,Z1750,Z1750⟩,(R Z2786 u120 120),Z3874⟩,⟨⟨Z1114,(R (R (R Z5307 u56 56) u79 79) u120 120),Z1114,Z1114⟩,⟨(R Z2003 u35 35),Z6660,(R Z2003 u35 35),(R Z2003 u35 35)⟩,Z3037,(R (R (R Z4240 u56 56) u79 79) u120 120)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),(R Z4643 u103 103),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1367,(R (R Z5581 u56 56) u120 120),Z1367,Z1367⟩,⟨(R u45 Z2334 45),Z7496,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3353⟩,⟨⟨(R Z483 u12 12),(R Z4848 u72 72),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1494 93),Z5954,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2588 49),Z3635⟩,⟨⟨Z968,(R (R (R Z5189 u56 56) u78 78) u120 120),Z968,Z968⟩,⟨Z1837,Z6406,Z1837,Z1837⟩,(R u113 Z2934 113),(R Z3998 u72 72)⟩,⟨⟨Z1144,(R (R Z5355 u20 20) u103 103),Z1144,Z1144⟩,⟨(R u45 Z2084 45),Z6948,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3061,Z4314⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4334,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1158,(R Z5375 u20 20),Z1158,Z1158⟩,⟨(R u109 Z2122 109),Z6971,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3067⟩,⟨⟨Z183,(R (R Z4678 u56 56) u120 120),Z183,Z183⟩,⟨Z1380,Z5616,Z1380,Z1380⟩,⟨(R u109 Z2360 109),(R (R Z7513 u35 35) u99 99),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3375⟩,⟨⟨(R Z510 u78 78),(R Z4873 u72 72),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1500,(R (R Z5994 u35 35) u99 99),Z1500,Z1500⟩,(R u113 Z2612 113),Z3671⟩,⟨⟨Z984,(R (R Z5199 u20 20) u79 79),Z984,Z984⟩,⟨Z1863,Z6426,Z1863,Z1863⟩,Z2964,(R Z4011 u72 72)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4374,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1196,Z5433,Z1196,Z1196⟩,⟨Z2189,Z7107,Z2189,Z2189⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z270,(R (R Z4720 u56 56) u120 120),Z270,Z270⟩,⟨Z1408,(R (R Z5702 u56 56) u120 120),Z1408,Z1408⟩,⟨(R u49 Z2490 49),(R (R Z7579 u35 35) u99 99),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3460⟩,⟨⟨(R u76 Z605 76),(R (R (R Z4900 u56 56) u72 72) u120 120),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u29 Z1566 29),Z6078,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R Z2676 u120 120),Z3733⟩,⟨⟨Z1028,(R (R Z5227 u79 79) u103 103),Z1028,Z1028⟩,⟨Z1936,Z6512,Z1936,Z1936⟩,Z2990,(R Z4047 u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4455 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1286 93),(R (R (R Z5484 u56 56) u103 103) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2254 44),Z7149,(R u44 Z2254 44),(R u44 Z2254 44)⟩,(R Z3258 u128 128)⟩,⟨⟨Z323,(R (R Z4787 u20 20) u72 72),Z323,Z323⟩,⟨(R u76 Z1447 76),(R (R Z5812 u56 56) u120 120),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u113 Z2517 113),(R (R Z7655 u35 35) u99 99),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3528⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5083 u20 20) u78 78) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6156,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2769,Z3821⟩,⟨⟨(R u93 Z1070 93),(R (R Z5289 u79 79) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1972,(R (R Z6582 u35 35) u99 99),Z1972,Z1972⟩,Z3020,(R Z4194 u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4566,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1347,(R (R Z5555 u56 56) u120 120),Z1347,Z1347⟩,⟨(R u109 Z2320 109),(R (R Z7334 u35 35) u99 99),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3325⟩,⟨⟨(R Z375 u16 16),(R (R Z4818 u72 72) u103 103),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u29 Z1483 29),(R (R (R Z5853 u56 56) u112 112) u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2553 113),Z3581⟩,⟨⟨Z932,(R (R (R Z5161 u56 56) u78 78) u120 120),Z932,Z932⟩,⟨Z1762,Z6354,Z1762,Z1762⟩,Z2831,Z3887⟩,⟨⟨Z1124,(R Z5317 u20 20),Z1124,Z1124⟩,⟨Z2035,Z6736,Z2035,Z2035⟩,Z3046,(R Z4256 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4342,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1175,(R (R (R Z5404 u20 20) u56 56) u120 120),Z1175,Z1175⟩,⟨(R u44 Z2151 44),Z6987,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u64 (R u44 Z3071 44) 64)⟩,⟨⟨(R u1 Z207 1),(R (R (R Z4696 u56 56) u112 112) u120 120),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1386,(R (R (R Z5643 u56 56) u112 112) u120 120),Z1386,Z1386⟩,⟨(R u45 Z2383 45),(R (R Z7522 u35 35) u99 99),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3399⟩,⟨⟨(R Z536 u12 12),(R (R (R (R Z4879 u56 56) u72 72) u103 103) u120 120),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1508 29),Z6030,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R Z2649 u56 56),Z3682⟩,⟨⟨Z1016,(R (R Z5205 u20 20) u79 79),Z1016,Z1016⟩,⟨(R (R Z1868 u99 99) u108 108),Z6454,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,Z2975,(R Z4022 u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4402 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1204,Z5445,Z1204,Z1204⟩,⟨(R Z2215 u35 35),Z7120,(R Z2215 u35 35),(R Z2215 u35 35)⟩,Z3158⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4727,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1413,Z5773,Z1413,Z1413⟩,⟨(R u49 Z2505 49),(R (R Z7600 u35 35) u99 99),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3465⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5064 u78 78) u79 79),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u96 (R u93 Z1580 93) 96),Z6102,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,(R Z2680 u120 120),Z3756⟩,⟨⟨Z1034,(R (R (R Z5231 u56 56) u79 79) u120 120),Z1034,Z1034⟩,⟨Z1945,(R (R Z6534 u35 35) u99 99),Z1945,Z1945⟩,Z2995,(R Z4132 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4476,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1304,(R (R Z5503 u56 56) u120 120),Z1304,Z1304⟩,⟨(R u45 Z2299 45),(R (R Z7229 u35 35) u99 99),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3263⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R (R Z4792 u20 20) u72 72),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u96 (R u76 Z1451 76) 96),(R (R Z5823 u103 103) u112 112),(R u96 (R u76 Z1451 76) 96),(R u96 (R u76 Z1451 76) 96)⟩,⟨(R u49 Z2523 49),Z7665,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3540⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5098 u56 56) u78 78) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1712,Z6190,Z1712,Z1712⟩,Z2779,Z3850⟩,⟨⟨Z1095,(R (R (R Z5294 u56 56) u79 79) u120 120),Z1095,Z1095⟩,⟨Z1981,(R (R Z6590 u35 35) u99 99),Z1981,Z1981⟩,Z3029,(R Z4206 u79 79)⟩⟩,⟨⟨⟨Z141,(R (R Z4607 u56 56) u120 120),Z141,Z141⟩,⟨Z1354,(R Z5563 u103 103),Z1354,Z1354⟩,⟨(R u109 Z2324 109),(R (R Z7353 u35 35) u99 99),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3333⟩,⟨⟨Z455,(R Z4825 u72 72),Z455,Z455⟩,⟨(R u93 Z1487 93),(R (R Z5859 u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2557 113),Z3589⟩,⟨⟨Z953,(R (R Z5173 u78 78) u112 112),Z953,Z953⟩,⟨Z1830,(R (R Z6367 u35 35) u99 99),Z1830,Z1830⟩,(R (R Z2837 u103 103) u120 120),(R (R Z3982 u72 72) u79 79)⟩,⟨⟨Z1134,(R (R Z5335 u20 20) u112 112),Z1134,Z1134⟩,⟨Z2048,(R (R Z6848 u35 35) u99 99),Z2048,Z2048⟩,Z3050,(R Z4278 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4356 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1181,(R (R (R Z5413 u20 20) u56 56) u120 120),Z1181,Z1181⟩,⟨Z2170,(R (R Z7044 u35 35) u99 99),Z2170,Z2170⟩,Z3093⟩,⟨⟨Z244,(R (R Z4710 u56 56) u120 120),Z244,Z244⟩,⟨Z1395,(R Z5664 u103 103),Z1395,Z1395⟩,⟨(R u45 Z2395 45),(R (R Z7535 u35 35) u99 99),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3427⟩,⟨⟨(R u76 Z547 76),(R Z4886 u72 72),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u96 (R u93 Z1528 93) 96),Z6050,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,(R (R Z2653 u20 20) u56 56),Z3691⟩,⟨⟨Z1020,(R Z5213 u79 79),Z1020,Z1020⟩,⟨(R u45 Z1873 45),Z6470,(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2982,(R (R (R Z4033 u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4410,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1228,(R (R Z5469 u56 56) u120 120),Z1228,Z1228⟩,⟨(R (R Z2237 u99 99) u108 108),(R (R Z7137 u35 35) u99 99),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,Z3202⟩,⟨⟨(R Z298 u78 78),(R (R (R (R Z4764 u56 56) u72 72) u78 78) u120 120),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u32 32),(R (R (R Z5792 u56 56) u103 103) u120 120),(R (R (R Z1438 u12 12) u20 20) u32 32),(R (R (R Z1438 u12 12) u20 20) u32 32)⟩,⟨(R u113 Z2509 113),Z7608,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3491⟩,⟨⟨(R Z694 u16 16),(R (R Z5071 u78 78) u79 79),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1592 93),Z6126,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2714 113),Z3793⟩,⟨⟨Z1038,(R (R (R Z5254 u56 56) u79 79) u120 120),Z1038,Z1038⟩,⟨Z1950,Z6554,Z1950,Z1950⟩,Z2999,(R Z4142 u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4498 u56 56) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1321,(R (R Z5517 u56 56) u120 120),Z1321,Z1321⟩,⟨(R u45 Z2312 45),(R (R Z7257 u35 35) u99 99),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u64 Z3276 64)⟩,⟨⟨Z357,(R Z4799 u72 72),Z357,Z357⟩,⟨(R u96 Z1457 96),(R (R (R Z5832 u56 56) u103 103) u120 120),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u49 Z2528 49),Z7709,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3547⟩,⟨⟨(R Z907 u20 20),(R (R (R Z5111 u56 56) u78 78) u120 120),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1736,Z6210,Z1736,Z1736⟩,(R Z2783 u120 120),Z3866⟩,⟨⟨Z1107,(R Z5300 u79 79),Z1107,Z1107⟩,⟨(R Z1999 u35 35),Z6606,(R Z1999 u35 35),(R Z1999 u35 35)⟩,Z3033,(R (R Z4234 u79 79) u112 112)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z4636 u56 56) u103 103) u120 120),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1358,Z5574,Z1358,Z1358⟩,⟨(R u45 Z2331 45),(R (R Z7366 u35 35) u99 99),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3341⟩,⟨⟨Z476,(R Z4839 u72 72),Z476,Z476⟩,⟨(R u93 Z1491 93),(R (R Z5869 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2577 49),Z3620⟩,⟨⟨(R Z960 u20 20),(R (R Z5186 u78 78) u112 112),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1834,Z6390,Z1834,Z1834⟩,(R u49 Z2895 49),(R Z3992 u72 72)⟩,⟨⟨Z1141,(R Z5349 u20 20),Z1141,Z1141⟩,⟨(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120),Z6905,(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120)⟩,(R u64 Z3057 64),(R Z4302 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4363,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1187,Z5422,Z1187,Z1187⟩,⟨(R Z2185 u108 108),(R (R Z7086 u35 35) u99 99),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R (R Z3103 u108 108) u128 128)⟩,⟨⟨Z261,(R (R Z4715 u56 56) u120 120),Z261,Z261⟩,⟨Z1403,(R (R Z5689 u56 56) u120 120),Z1403,Z1403⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R Z7569 u35 35) u99 99),(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,Z3454⟩,⟨⟨(R u76 Z593 76),(R (R (R (R Z4894 u56 56) u72 72) u112 112) u120 120),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1535 93),(R (R Z6066 u35 35) u99 99),(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2668,Z3722⟩,⟨⟨Z1024,(R (R (R Z5218 u56 56) u79 79) u120 120),Z1024,Z1024⟩,⟨(R u109 Z1906 109),Z6494,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2986,(R Z4038 u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4418,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z5477 u56 56) u120 120),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u44 Z2243 44),(R (R Z7143 u35 35) u99 99),(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R Z3208 u128 128)⟩,⟨⟨Z309,(R (R Z4782 u72 72) u79 79),Z309,Z309⟩,⟨Z1443,(R (R Z5798 u56 56) u120 120),Z1443,Z1443⟩,⟨(R u113 Z2513 113),(R (R Z7643 u35 35) u99 99),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3503⟩,⟨⟨(R Z747 u16 16),(R (R Z5079 u20 20) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u96 (R u80 Z1644 80) 96),Z6138,(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,Z2754,Z3800⟩,⟨⟨Z1042,(R Z5282 u79 79),Z1042,Z1042⟩,⟨Z1963,(R (R Z6570 u35 35) u99 99),Z1963,Z1963⟩,Z3012,(R (R (R Z4175 u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4510,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1329,Z5530,Z1329,Z1329⟩,⟨(R u109 Z2316 109),Z7318,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3319⟩,⟨⟨Z365,(R Z4810 u72 72),Z365,Z365⟩,⟨(R u29 Z1473 29),(R (R (R Z5843 u56 56) u112 112) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2549 113),(R (R Z7772 u35 35) u99 99),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3570⟩,⟨⟨Z923,(R (R (R Z5134 u56 56) u78 78) u120 120),Z923,Z923⟩,⟨Z1751,(R (R Z6258 u35 35) u99 99),Z1751,Z1751⟩,Z2787,Z3875⟩,⟨⟨Z1116,(R (R (R Z5308 u56 56) u79 79) u120 120),Z1116,Z1116⟩,⟨Z2030,Z6674,Z2030,Z2030⟩,Z3038,(R Z4247 u79 79)⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4651,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1368,(R (R Z5582 u56 56) u120 120),Z1368,Z1368⟩,⟨(R u45 Z2336 45),Z7501,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3355⟩,⟨⟨(R u76 Z488 76),(R (R Z4860 u72 72) u103 103),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1495 93),Z5958,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2590 49),Z3637⟩,⟨⟨Z969,(R Z5192 u78 78),Z969,Z969⟩,⟨(R u44 Z1838 44),Z6410,(R u44 Z1838 44),(R u44 Z1838 44)⟩,Z2942,(R Z4002 u72 72)⟩,⟨⟨Z1145,(R (R (R Z5359 u20 20) u56 56) u120 120),Z1145,Z1145⟩,⟨(R u109 Z2110 109),(R (R Z6950 u35 35) u99 99),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u44 Z3062 44),Z4316⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4336,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1167,(R (R (R Z5378 u20 20) u56 56) u120 120),Z1167,Z1167⟩,⟨Z2136,Z6974,Z2136,Z2136⟩,(R u44 Z3068 44)⟩,⟨⟨(R u76 Z187 76),(R (R Z4679 u56 56) u120 120),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1381,(R (R (R Z5628 u56 56) u103 103) u120 120),Z1381,Z1381⟩,⟨(R u109 Z2361 109),Z7516,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3382⟩,⟨⟨Z512,(R (R Z4876 u72 72) u103 103),Z512,Z512⟩,⟨(R u29 Z1505 29),(R (R Z5996 u35 35) u99 99),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2614 113),Z3675⟩,⟨⟨Z985,(R (R (R Z5200 u20 20) u79 79) u103 103),Z985,Z985⟩,⟨(R (R Z1865 u99 99) u108 108),Z6428,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,Z2965,(R Z4012 u72 72)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4388,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1198,Z5434,Z1198,Z1198⟩,⟨(R u44 Z2193 44),(R (R Z7109 u35 35) u99 99),(R u44 Z2193 44),(R u44 Z2193 44)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z272,Z4722,Z272,Z272⟩,⟨Z1409,(R (R Z5703 u56 56) u120 120),Z1409,Z1409⟩,⟨(R u49 Z2492 49),(R (R Z7588 u35 35) u99 99),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3462⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R (R Z5057 u20 20) u78 78) u79 79),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1567 29),Z6082,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R Z2677 u120 120),Z3735⟩,⟨⟨Z1029,(R Z5228 u79 79),Z1029,Z1029⟩,⟨Z1937,Z6520,Z1937,Z1937⟩,Z2991,(R (R Z4122 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4459,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1287 93),(R (R Z5490 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 (R Z2266 u12 12) 44),Z7150,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,(R Z3259 u128 128)⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z4789 u20 20) u72 72),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1448,(R (R Z5813 u56 56) u120 120),Z1448,Z1448⟩,⟨(R u113 Z2518 113),(R (R Z7656 u35 35) u99 99),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3531⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R (R Z5084 u20 20) u56 56) u78 78) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6170,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2770,Z3823⟩,⟨⟨(R u93 Z1076 93),(R (R Z5290 u79 79) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1974,(R (R Z6584 u35 35) u99 99),Z1974,Z1974⟩,Z3023,(R Z4196 u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4568,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1348,(R Z5560 u103 103),Z1348,Z1348⟩,⟨(R u109 Z2321 109),Z7338,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3326⟩,⟨⟨(R Z377 u16 16),(R Z4819 u72 72),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u93 Z1484 93),(R Z5856 u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2554 113),Z3582⟩,⟨⟨Z933,(R Z5162 u78 78),Z933,Z933⟩,⟨Z1763,Z6362,Z1763,Z1763⟩,(R (R Z2834 u103 103) u120 120),Z3888⟩,⟨⟨Z1125,(R Z5318 u20 20),Z1125,Z1125⟩,⟨Z2037,Z6740,Z2037,Z2037⟩,Z3047,(R Z4258 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4350 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1177,(R (R (R (R Z5408 u20 20) u56 56) u112 112) u120 120),Z1177,Z1177⟩,⟨(R u44 Z2152 44),Z7010,(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u44 Z3072 44)⟩,⟨⟨(R u65 Z221 65),(R Z4698 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1388,(R (R Z5647 u56 56) u120 120),Z1388,Z1388⟩,⟨(R u45 Z2384 45),(R (R Z7531 u35 35) u99 99),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3413⟩,⟨⟨(R u76 Z541 76),(R (R Z4880 u72 72) u103 103),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1509 29),Z6034,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R (R Z2650 u20 20) u56 56),Z3683⟩,⟨⟨Z1017,(R Z5208 u79 79),Z1017,Z1017⟩,⟨(R (R Z1869 u99 99) u108 108),(R (R Z6458 u35 35) u99 99),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,Z2976,(R (R Z4030 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4406 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1222 u20 20) u32 32),Z5447,(R (R Z1222 u20 20) u32 32),(R (R Z1222 u20 20) u32 32)⟩,⟨Z2231,Z7122,Z2231,Z2231⟩,(R u64 Z3169 64)⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4730,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1417,(R (R Z5783 u56 56) u120 120),Z1417,Z1417⟩,⟨(R u113 Z2506 113),(R (R Z7601 u35 35) u99 99),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3467⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z5065 u78 78) u79 79) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u96 (R u93 Z1581 93) 96),Z6114,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,(R u49 Z2682 49),Z3763⟩,⟨⟨Z1035,(R Z5232 u79 79),Z1035,Z1035⟩,⟨Z1946,(R (R Z6536 u35 35) u99 99),Z1946,Z1946⟩,Z2996,(R Z4134 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4483 u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1307,(R (R Z5504 u56 56) u120 120),Z1307,Z1307⟩,⟨(R u45 Z2300 45),Z7230,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u64 Z3265 64)⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R (R Z4794 u20 20) u72 72) u112 112),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u96 Z1452 96),(R (R (R Z5824 u56 56) u103 103) u120 120),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u49 Z2524 49),(R (R Z7688 u35 35) u99 99),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3542⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5099 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1723,Z6194,Z1723,Z1723⟩,Z2780,Z3853⟩,⟨⟨Z1096,(R Z5295 u79 79),Z1096,Z1096⟩,⟨Z1986,(R (R Z6592 u35 35) u99 99),Z1986,Z1986⟩,Z3030,(R Z4207 u79 79)⟩⟩,⟨⟨⟨Z148,(R (R Z4608 u56 56) u120 120),Z148,Z148⟩,⟨Z1355,Z5566,Z1355,Z1355⟩,⟨(R u109 Z2325 109),(R (R Z7362 u35 35) u99 99),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3335⟩,⟨⟨Z459,(R (R Z4830 u72 72) u103 103),Z459,Z459⟩,⟨(R u93 Z1488 93),(R (R (R Z5863 u56 56) u112 112) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2558 113),Z3591⟩,⟨⟨Z954,(R (R (R Z5174 u56 56) u78 78) u120 120),Z954,Z954⟩,⟨Z1831,(R (R Z6368 u35 35) u99 99),Z1831,Z1831⟩,(R (R Z2838 u103 103) u120 120),(R (R Z3986 u20 20) u72 72)⟩,⟨⟨Z1135,(R (R (R Z5336 u20 20) u56 56) u120 120),Z1135,Z1135⟩,⟨(R Z2056 u56 56),Z6889,(R Z2056 u56 56),(R Z2056 u56 56)⟩,Z3051,(R (R Z4294 u20 20) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4358,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1182,(R (R (R Z5414 u20 20) u56 56) u120 120),Z1182,Z1182⟩,⟨Z2182,Z7056,Z2182,Z2182⟩,(R Z3100 u128 128)⟩,⟨⟨Z247,(R (R Z4711 u56 56) u120 120),Z247,Z247⟩,⟨Z1396,Z5666,Z1396,Z1396⟩,⟨(R u45 Z2397 45),(R (R Z7536 u35 35) u99 99),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3430⟩,⟨⟨(R u76 Z548 76),(R (R Z4889 u72 72) u112 112),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u96 (R u93 Z1530 93) 96),Z6054,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,(R (R Z2654 u20 20) u56 56),Z3715⟩,⟨⟨Z1021,(R (R Z5214 u79 79) u103 103),Z1021,Z1021⟩,⟨(R u45 Z1885 45),Z6472,(R u45 Z1885 45),(R u45 Z1885 45)⟩,Z2983,(R (R (R Z4034 u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4414,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u96 Z1229 96),Z5472,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2239 u99 99) u108 108),(R (R Z7139 u35 35) u99 99),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,(R Z3205 u128 128)⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R (R Z4765 u72 72) u78 78),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u32 32),(R Z5793 u103 103),(R (R (R Z1439 u12 12) u20 20) u32 32),(R (R (R Z1439 u12 12) u20 20) u32 32)⟩,⟨(R u113 Z2510 113),(R (R Z7634 u35 35) u99 99),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3495⟩,⟨⟨(R Z695 u16 16),(R (R Z5072 u78 78) u79 79),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1594 93),Z6130,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2720 113),Z3794⟩,⟨⟨Z1039,(R (R (R Z5273 u56 56) u79 79) u120 120),Z1039,Z1039⟩,⟨Z1957,Z6558,Z1957,Z1957⟩,Z3006,(R Z4152 u78 78)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4499 u56 56) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1322,Z5519,Z1322,Z1322⟩,⟨(R u109 Z2313 109),Z7309,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u64 (R (R Z3286 u32 32) u56 56) 64)⟩,⟨⟨Z359,(R Z4803 u72 72),Z359,Z359⟩,⟨(R u96 (R u76 Z1458 76) 96),(R (R (R Z5833 u56 56) u103 103) u120 120),(R u96 (R u76 Z1458 76) 96),(R u96 (R u76 Z1458 76) 96)⟩,⟨(R u49 Z2529 49),(R (R Z7733 u35 35) u99 99),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3550⟩,⟨⟨Z920,(R Z5113 u78 78),Z920,Z920⟩,⟨Z1737,Z6222,Z1737,Z1737⟩,(R Z2784 u120 120),Z3868⟩,⟨⟨Z1108,(R (R (R (R Z5303 u56 56) u79 79) u112 112) u120 120),Z1108,Z1108⟩,⟨Z2001,Z6614,Z2001,Z2001⟩,Z3034,(R (R (R Z4238 u56 56) u79 79) u120 120)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4637 u103 103),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1359,Z5575,Z1359,Z1359⟩,⟨(R u45 Z2332 45),(R (R Z7368 u35 35) u99 99),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3351⟩,⟨⟨Z478,(R (R Z4844 u72 72) u112 112),Z478,Z478⟩,⟨(R u93 Z1492 93),(R (R Z5870 u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2579 49),Z3632⟩,⟨⟨Z962,(R (R (R Z5187 u56 56) u78 78) u120 120),Z962,Z962⟩,⟨(R u44 Z1835 44),Z6402,(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R u113 Z2921 113),(R Z3994 u72 72)⟩,⟨⟨Z1142,(R Z5351 u20 20),Z1142,Z1142⟩,⟨(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120),Z6912,(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120)⟩,(R u64 (R u44 Z3058 44) 64),(R Z4306 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4366,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1191,Z5424,Z1191,Z1191⟩,⟨(R Z2186 u108 108),Z7095,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R (R Z3104 u108 108) u128 128)⟩,⟨⟨Z262,(R (R Z4716 u56 56) u120 120),Z262,Z262⟩,⟨Z1404,(R (R Z5694 u56 56) u120 120),Z1404,Z1404⟩,⟨(R u64 (R u44 Z2441 44) 64),Z7570,(R u64 (R u44 Z2441 44) 64),(R u64 (R u44 Z2441 44) 64)⟩,Z3455⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4895 u72 72) u112 112),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1553,(R (R Z6068 u35 35) u99 99),Z1553,Z1553⟩,Z2669,Z3725⟩,⟨⟨Z1025,(R Z5219 u79 79),Z1025,Z1025⟩,⟨Z1924,(R (R Z6498 u35 35) u99 99),Z1924,Z1924⟩,Z2987,(R Z4042 u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4419,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1254,Z5478,Z1254,Z1254⟩,⟨(R u44 Z2247 44),Z7146,(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3209⟩,⟨⟨Z310,(R (R Z4783 u72 72) u79 79),Z310,Z310⟩,⟨(R u96 Z1444 96),(R (R Z5803 u56 56) u120 120),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u113 Z2514 113),Z7644,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3505⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5080 u20 20) u78 78) u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u96 (R u80 Z1646 80) 96),Z6146,(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,(R Z2755 u56 56),Z3813⟩,⟨⟨(R u29 Z1044 29),(R (R Z5286 u79 79) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1966,(R (R Z6572 u35 35) u99 99),Z1966,Z1966⟩,Z3015,(R (R (R Z4176 u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4553,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1330,(R Z5543 u103 103),Z1330,Z1330⟩,⟨(R u109 Z2317 109),Z7320,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3320⟩,⟨⟨Z366,(R Z4811 u72 72),Z366,Z366⟩,⟨(R u29 Z1474 29),(R (R Z5847 u56 56) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2550 113),Z7805,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3572⟩,⟨⟨Z927,(R (R Z5152 u78 78) u112 112),Z927,Z927⟩,⟨Z1756,(R (R Z6260 u35 35) u99 99),Z1756,Z1756⟩,Z2807,Z3878⟩,⟨⟨Z1117,(R (R (R Z5309 u56 56) u79 79) u120 120),Z1117,Z1117⟩,⟨Z2031,Z6713,Z2031,Z2031⟩,Z3042,(R Z4250 u79 79)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R Z4659 u56 56) u120 120),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1369,(R (R Z5583 u56 56) u120 120),Z1369,Z1369⟩,⟨(R u45 Z2337 45),(R (R Z7503 u35 35) u99 99),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3357⟩,⟨⟨(R u76 Z489 76),(R Z4861 u72 72),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1496 93),Z5962,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2602 113),Z3639⟩,⟨⟨Z971,(R (R Z5193 u20 20) u79 79),Z971,Z971⟩,⟨Z1856,(R (R Z6414 u35 35) u99 99),Z1856,Z1856⟩,Z2946,(R Z4003 u72 72)⟩,⟨⟨Z1148,(R Z5360 u20 20),Z1148,Z1148⟩,⟨(R u109 Z2115 109),Z6954,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u64 (R u44 Z3064 44) 64),Z4318⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19736 ok19736)
