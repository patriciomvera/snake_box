import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1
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
private def s29757 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260771) (lf 57349) (lf 57349)) (node (lf 8560118005452542083208) (lf 138552156323916) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729796874249) (lf 738675560972320788) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 8560226107782356140102) (lf 15638257831) (lf 15638257831))) (node (node (lf 112710479093899) (lf 810737553593761820) (lf 112710479093899) (lf 112710479093899)) (node (lf 12282405043) (lf 9371864810638310735902) (lf 12282405043) (lf 12282405043)) (node (lf 123159329734856) (lf 1130534359494672422) (lf 123159329734856) (lf 123159329734856)) (lf 7315726417)) (node (node (lf 117659959279767) (lf 1008911876090257472) (lf 117659959279767) (lf 117659959279767)) (node (lf 1515577) (lf 9371765740242601426990) (lf 1515577) (lf 1515577)) (node (lf 119311441764553) (lf 1130538762238869612) (lf 119311441764553) (lf 119311441764553)) (lf 1777849)) (node (node (lf 88255274414891845003001860) (lf 123156577386536) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16980091053) (lf 738675560167014408) (lf 16980091053) (lf 16980091053)) (node (lf 17114587351) (lf 7969669061156398088212) (lf 17114587351) (lf 17114587351)) (lf 3440927))) (node (node (node (lf 2483134469) (lf 3449251) (lf 2483134469) (lf 2483134469)) (node (lf 7315234853) (lf 139654889193596) (lf 7315234853) (lf 7315234853)) (node (lf 15638143177) (lf 738675561106538518) (lf 15638143177) (lf 15638143177)) (node (lf 15638241449) (lf 9076861048134287851600) (lf 15638241449) (lf 15638241449))) (node (node (lf 9961593105863866925062) (lf 86866653634590) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 99517816152213) (lf 7379508369780556333096) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726248130400632852) (lf 1130538758749208632) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16980549875)) (node (node (lf 237595) (lf 138546787237955) (lf 237595) (lf 237595)) (node (lf 12416639145) (lf 7896107282434980642868) (lf 12416639145) (lf 12416639145)) (node (lf 1827037) (lf 7969669054559328321544) (lf 1827037) (lf 1827037)) (lf 2089087)) (node (node (lf 30239724216359) (lf 100067235512366) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819292319) (lf 1062934733338279944) (lf 12819292319) (lf 12819292319)) (node (lf 15101272273) (lf 7674674279463350894614) (lf 15101272273) (lf 15101272273)) (lf 3391797))) (node (node (node (lf 1543626759) (lf 3539327) (lf 1543626759) (lf 1543626759)) (node (lf 7449468967) (lf 7527082315773431414812) (lf 7449468967) (lf 7449468967)) (node (lf 100344827939109294114947084) (lf 1130538756467507222) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 139104127639757)) (node (node (lf 1220629) (lf 864785697394393132) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 7822203208151649861676) (lf 1499191) (lf 1499191)) (node (lf 65426781003847) (lf 1130522267685158992) (lf 65426781003847) (lf 65426781003847)) (lf 13798732086116386390102)) (node (node (lf 8117414155484147122316) (lf 109961632350236) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548459) (lf 918839882334961728) (lf 1548459) (lf 1548459)) (node (lf 6510321741) (lf 8781478916191355863048) (lf 6510321741) (lf 6510321741)) (lf 1843393)) (node (node (lf 31338833174565) (lf 117659824472116) (lf 31338833174565) (lf 31338833174565)) (node (lf 15369609417) (lf 1130494775330652172) (lf 15369609417) (lf 15369609417)) (node (lf 1990819) (lf 8560226089090658467876) (lf 1990819) (lf 1990819)) (lf 3162439))) (node (node (node (lf 2885804043) (lf 13690830883) (lf 2885804043) (lf 2885804043)) (node (lf 1071961176664227982) (lf 7895981169550786134046) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 61028197523471) (lf 1130534359360454692) (lf 61028197523471) (lf 61028197523471)) (lf 8523735087)) (node (node (lf 954862087049461892) (lf 1144013272338382900) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015777091735) (lf 7822338316140471222316) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061571270) (lf 1130534362850115672) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9372058511608756486326)) (node (node (lf 123158188507292) (lf 10603839518) (lf 123158188507292) (lf 123158188507292)) (node (lf 4362575917) (lf 9298113888429124780108) (lf 4362575917) (lf 4362575917)) (node (lf 16980353229) (lf 9076770936559321677832) (lf 16980353229) (lf 16980353229)) (lf 3457291)) (node (node (lf 7046897705) (lf 116561118134336) (lf 7046897705) (lf 7046897705)) (node (lf 98531217821732469624815622) (lf 698140415144149006) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2007269) (lf 9076861025044543668262) (lf 2007269) (lf 2007269)) (lf 3539287)))) (node (node (node (node (lf 1138821) (lf 3309929) (lf 1138821) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 15033172046) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14564270279) (lf 891797948303196180) (lf 14564270279) (lf 14564270279)) (node (lf 16577781959) (lf 9076770970644182138950) (lf 16577781959) (lf 16577781959))) (node (node (lf 112711552835717) (lf 85767142006812) (lf 112711552835717) (lf 112711552835717)) (node (lf 16308953267) (lf 9372080983420424912926) (lf 16308953267) (lf 16308953267)) (node (lf 1728595) (lf 891813891691561016) (lf 1728595) (lf 1728595)) (lf 7986913395)) (node (node (lf 5972877333) (lf 1144019866924638272) (lf 5972877333) (lf 5972877333)) (node (lf 35737953558569) (lf 7896107279136445759534) (lf 35737953558569) (lf 35737953558569)) (node (lf 14564384969) (lf 1130538762373087342) (lf 14564384969) (lf 14564384969)) (lf 1040507)) (node (node (lf 125905692598437) (lf 98967589650476) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592287) (lf 828747552714588168) (lf 4362592287) (lf 4362592287)) (node (lf 12986944728738600517712) (lf 7674674278363839266836) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178789))) (node (node (node (lf 11074084997) (lf 3391869) (lf 11074084997) (lf 11074084997)) (node (lf 130303739125925) (lf 9371657643955939688476) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906121) (lf 1130504671606538262) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040960235) (lf 9076861052532334362712) (lf 16040960235) (lf 16040960235))) (node (node (lf 11678113930) (lf 1134993975838007326) (lf 11678113930) (lf 11678113930)) (node (lf 103916265447573) (lf 7379562412976084877352) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295916693) (lf 972886381565771846) (lf 14295916693) (lf 14295916693)) (lf 16980549861)) (node (node (lf 1286299) (lf 1144030864524427348) (lf 1286299) (lf 1286299)) (node (lf 12953526441) (lf 918833285265195060) (lf 12953526441) (lf 12953526441)) (node (lf 1810587) (lf 7674584199774221926408) (lf 1810587) (lf 1810587)) (lf 115457101795695841518534718)) (node (node (lf 88859811084653856798556166) (lf 11677581358) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 17114325151) (lf 1098963530357309448) (lf 17114325151) (lf 17114325151)) (node (lf 843877) (lf 8707836062781040951318) (lf 843877) (lf 843877)) (lf 3506487))) (node (node (node (lf 4764917767) (lf 11275624488) (lf 4764917767) (lf 4764917767)) (node (lf 61026049777679) (lf 7822338307344378200092) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886871693) (lf 1130504672546062372) (lf 130305886871693) (lf 130305886871693)) (lf 139104127590573)) (node (node (lf 5704687637) (lf 864786796906020910) (lf 5704687637) (lf 5704687637)) (node (lf 30239992635415) (lf 8264952087519248678956) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151126) (lf 1130533262801600592) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16577880279)) (node (node (lf 10551960982613777399822) (lf 117658213859356) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564843) (lf 9371864829330008408128) (lf 1564843) (lf 1564843)) (node (lf 8389369941) (lf 8560181037701221892104) (lf 8389369941) (lf 8389369941)) (lf 3195139)) (node (node (lf 2751782921) (lf 105565330604086) (lf 2751782921) (lf 2751782921)) (node (lf 15369576581) (lf 936833944040112140) (lf 15369576581) (lf 15369576581)) (node (lf 7852597349) (lf 9076734923155465437220) (lf 7852597349) (lf 7852597349)) (lf 3342663))) (node (node (node (lf 13624254603) (lf 14228414548) (lf 13624254603) (lf 13624254603)) (node (lf 385069) (lf 7527082316872943042590) (lf 385069) (lf 385069)) (node (lf 100949364644900102929432590) (lf 1130504672680280102) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 140203773452463)) (node (node (lf 5838725143) (lf 900819985864613942) (lf 5838725143) (lf 5838725143)) (node (lf 100617327796375) (lf 9372080991117006307372) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061472918) (lf 1130533264412213352) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2023641)) (node (node (lf 303139) (lf 138549069316126) (lf 303139) (lf 303139)) (node (lf 8389107765) (lf 1135023662652096590) (lf 8389107765) (lf 8389107765)) (node (lf 1826911) (lf 9003074032256896827400) (lf 1826911) (lf 1826911)) (lf 3162383)) (node (node (lf 92919941079177) (lf 139650862661696) (lf 92919941079177) (lf 92919941079177)) (node (lf 15436677319) (lf 1130494775464869902) (lf 15436677319) (lf 15436677319)) (node (lf 7986815079) (lf 8560226100085774745656) (lf 7986815079) (lf 7986815079)) (lf 3440987)))) (node (node (node (node (lf 1335435) (lf 3178869) (lf 1335435) (lf 1335435)) (node (lf 11745452171) (lf 123159530176596) (lf 11745452171) (lf 11745452171)) (node (lf 128107132035271) (lf 972862741596012564) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 8707836094666878156880) (lf 1908841) (lf 1908841))) (node (node (lf 918828891447050372) (lf 1144003926019784732) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339638464533) (lf 7527046293573482151976) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916691) (lf 972878684984377400) (lf 14295916691) (lf 14295916691)) (lf 16577880275)) (node (node (lf 3825377289) (lf 1135017065582231619) (lf 3825377289) (lf 3825377289)) (node (lf 4362543157) (lf 9298113871936450363438) (lf 4362543157) (lf 4362543157)) (node (lf 15101272265) (lf 6789068426640514777096) (lf 15101272265) (lf 15101272265)) (lf 2056427)) (node (node (lf 125906229502117) (lf 112161729380396) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341879) (lf 1130512367248523272) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457315920) (lf 7969930269934786052116) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3309861))) (node (node (node (lf 1155205) (lf 3506557) (lf 1155205) (lf 1155205)) (node (lf 846771849111306380) (lf 7527046286976412385308) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5302214667) (lf 1130517865746268182) (lf 5302214667) (lf 5302214667)) (node (lf 16040943787) (lf 9076870070726705397868) (lf 16040943787) (lf 16040943787))) (node (node (lf 82814444134824463330082835) (lf 810740302842593320) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 103915996881045) (lf 9298059825442386935848) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832803989) (lf 1062958374113345606) (lf 14832803989) (lf 14832803989)) (lf 16443547829)) (node (node (lf 1286173) (lf 1144052854756982908) (lf 1286173) (lf 1286173)) (node (lf 499739) (lf 8265042165009354391606) (lf 499739) (lf 499739)) (node (lf 1826971) (lf 7674593206973476683784) (lf 1826971) (lf 1826971)) (lf 17114833121)) (node (node (lf 127005875314855) (lf 138550143057966) (lf 127005875314855) (lf 127005875314855)) (node (lf 1581247) (lf 698136016963354636) (lf 1581247) (lf 1581247)) (node (lf 1925349) (lf 6789149506826970382372) (lf 1925349) (lf 1925349)) (lf 3473723))) (node (node (node (lf 9740205152082650513412) (lf 11678277678) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 105015105872015) (lf 954848888547295260) (lf 105015105872015) (lf 105015105872015)) (node (lf 15906611405) (lf 1130517866685792292) (lf 15906611405) (lf 15906611405)) (lf 1135037413930598572)) (node (node (lf 117110136283283) (lf 900818886352863267) (lf 117110136283283) (lf 117110136283283)) (node (lf 93694038668630720082395158) (lf 819749695416352812) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441649815) (lf 1130537660848177232) (lf 119311441649815) (lf 119311441649815)) (lf 16577781975)) (node (node (lf 122606218043535) (lf 92369580261406) (lf 122606218043535) (lf 122606218043535)) (node (lf 1466523) (lf 1135017065582280776) (lf 1466523) (lf 1466523)) (node (lf 8389369885) (lf 7969930263337716285448) (lf 8389369885) (lf 8389369885)) (lf 3449251)) (node (node (lf 57727112241161) (lf 116560447045686) (lf 57727112241161) (lf 57727112241161)) (node (lf 116561924391044) (lf 1130531059214909452) (lf 116561924391044) (lf 116561924391044)) (node (lf 7852564517) (lf 7674674288259443916838) (lf 7852564517) (lf 7852564517)) (lf 3359055))) (node (node (node (lf 1155085) (lf 15033172003) (lf 1155085) (lf 1155085)) (node (lf 4362444841) (lf 9297978755151535980574) (lf 4362444841) (lf 4362444841)) (node (lf 5436465229) (lf 1130517866820010022) (lf 5436465229) (lf 5436465229)) (lf 139654017630382)) (node (node (lf 47832447049751) (lf 1135007169977540662) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802505322663) (lf 810743595673223214) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973401685) (lf 1130537662458789992) (lf 5973401685) (lf 5973401685)) (lf 2007273)) (node (node (lf 1351843) (lf 98967321215016) (lf 1351843) (lf 1351843)) (node (lf 12953559221) (lf 698134917183275016) (lf 12953559221) (lf 12953559221)) (node (lf 6510338079) (lf 8560226075896518934540) (lf 6510338079) (lf 6510338079)) (lf 3424537)) (node (node (lf 128104447402121) (lf 117661166649416) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933703852103) (lf 936833944174329870) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449927751) (lf 8560262128882793775160) (lf 7449927751) (lf 7449927751)) (lf 3375457)))) (node (node (node (node (lf 872488965) (lf 3252619) (lf 872488965) (lf 872488965)) (node (lf 3020251173) (lf 138552827412566) (lf 3020251173) (lf 3020251173)) (node (lf 128106595147913) (lf 1062934734143586324) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257865) (lf 8707908152260916215888) (lf 15638257865) (lf 15638257865))) (node (node (lf 25840603750411) (lf 819744752982736926) (lf 25840603750411) (lf 25840603750411)) (node (lf 93089501971846011145191444) (lf 6715398561528040243240) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1744981) (lf 1130533261190987832) (lf 1744981) (lf 1744981)) (lf 2007157)) (node (node (lf 1261038683465875464) (lf 1135019264605519939) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 101717107974313) (lf 7527091336166825705524) (lf 101717107974313) (lf 101717107974313)) (node (lf 761931) (lf 8781316786604770230280) (lf 761931) (lf 761931)) (lf 14020088513050138345532)) (node (node (lf 8412490009117514285188) (lf 123156845821996) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575607) (lf 972862740790706184) (lf 12953575607) (lf 12953575607)) (node (lf 15101321425) (lf 8707908119275567382548) (lf 15101321425) (lf 15101321425)) (lf 3260711))) (node (node (node (lf 1006706695) (lf 3408255) (lf 1006706695) (lf 1006706695)) (node (lf 8707709974640019669132) (lf 7379481341585722294300) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128656552321162) (lf 1062934734277804054) (lf 128656552321162) (lf 128656552321162)) (lf 8389501005)) (node (node (lf 12013723795) (lf 1144006675268616232) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 6715398563727063498796) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106587207) (lf 1098987171132375110) (lf 48934106587207) (lf 48934106587207)) (lf 9298262528114529304756)) (node (node (lf 10537312397) (lf 95667980976156) (lf 10537312397) (lf 10537312397)) (node (lf 1007679) (lf 1135007169977630774) (lf 1007679) (lf 1007679)) (node (lf 2056395) (lf 7305739390291907379208) (lf 2056395) (lf 2056395)) (lf 17114603713)) (node (node (lf 1035927981128999074) (lf 109963242962996) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 581699) (lf 1130485979237498892) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 7674674287159932289060) (lf 1990887) (lf 1990887)) (lf 3440961))) (node (node (node (lf 109962438189188) (lf 12214362166) (lf 109962438189188) (lf 109962438189188)) (node (lf 855780147877691534) (lf 7527028273677414498334) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 61028331806791) (lf 1130531060825522212) (lf 61028331806791) (lf 61028331806791)) (lf 1135037413527748780)) (node (node (lf 117110136283269) (lf 963869287243235380) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104730988573316399126) (lf 7527136367765052981292) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804116164759) (lf 1130531064315183192) (lf 135804116164759) (lf 135804116164759)) (lf 135805995245751)) (node (node (lf 15101075615) (lf 100066161770526) (lf 15101075615) (lf 15101075615)) (node (lf 2056347) (lf 9371954905720602493000) (lf 2056347) (lf 2056347)) (node (lf 15101304989) (lf 9076734907762302648328) (lf 15101304989) (lf 15101304989)) (lf 3178761)) (node (node (lf 31338833158153) (lf 139650191573046) (lf 31338833158153) (lf 31338833158153)) (node (lf 1630279) (lf 1130534357749841932) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 8560262118987189125158) (lf 15638241445) (lf 15638241445)) (lf 3359063))) (node (node (node (lf 9887652997285959254020) (lf 17046683683) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1466419) (lf 8265042151815214858270) (lf 1466419) (lf 1466419)) (node (lf 5436448841) (lf 1130531060959739942) (lf 5436448841) (lf 5436448841)) (lf 909421)) (node (node (lf 118209782210711) (lf 954868685058244672) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925142) (lf 9371756733043346669614) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973385289) (lf 1130537662727225452) (lf 5973385289) (lf 5973385289)) (lf 16443580601)) (node (node (lf 1351717) (lf 112161460944936) (lf 1351717) (lf 1351717)) (node (lf 12685058221) (lf 698139315229851656) (lf 12685058221) (lf 12685058221)) (node (lf 6375989279) (lf 8781623034677966864398) (lf 6375989279) (lf 6375989279)) (lf 3490077)) (node (node (lf 128105521160329) (lf 13690847308) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933166964745) (lf 1071941932995690510) (lf 48933166964745) (lf 48933166964745)) (node (lf 6912794663) (lf 8781695115361749106744) (lf 6912794663) (lf 6912794663)) (lf 3490145))))) (node (node (node (node (node (lf 90117) (lf 3178857) (lf 90117) (lf 90117)) (node (lf 1044936279962468488) (lf 139651667968076) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57730333745161) (lf 1130493676355878932) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577847527) (lf 8707800060372300988486) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552835723) (lf 819744752848519196) (lf 112711552835723) (lf 112711552835723)) (node (lf 12148170899) (lf 1144001175227056158) (lf 12148170899) (lf 12148170899)) (node (lf 14027423944) (lf 1130537658029604902) (lf 14027423944) (lf 14027423944)) (lf 893033)) (node (node (lf 963870386419851410) (lf 1135012670153392192) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 35737953558581) (lf 7527136368864564609070) (lf 35737953558581) (lf 35737953558581)) (node (lf 14564384981) (lf 1099009161364930670) (lf 14564384981) (lf 14564384981)) (lf 15638143161)) (node (node (lf 88255274414894044026257412) (lf 138549740404776) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16980091037) (lf 1130493675550572552) (lf 16980091037) (lf 16980091037)) (node (lf 14967038111) (lf 7674584206371291693076) (lf 14967038111) (lf 14967038111)) (lf 3473695))) (node (node (node (lf 2483200005) (lf 3187075) (lf 2483200005) (lf 2483200005)) (node (lf 7315234829) (lf 6420178592157042720796) (lf 7315234829) (lf 7315234829)) (node (lf 14564270217) (lf 1130493676490096662) (lf 14564270217) (lf 14564270217)) (node (lf 15638012073) (lf 8707908156658962727000) (lf 15638012073) (lf 15638012073))) (node (node (lf 96217938911371) (lf 954849988058832926) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702322573477) (lf 7527082322370501181480) (lf 134702322573477) (lf 134702322573477)) (node (lf 12544308436063486623764) (lf 936857584546742342) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 16443662549)) (node (node (lf 253979) (lf 139646433083459) (lf 253979) (lf 253979)) (node (lf 106115288703145) (lf 8265042163909842763828) (lf 106115288703145) (lf 106115288703145)) (node (lf 1810643) (lf 8707538817509052563464) (lf 1810643) (lf 1810643)) (lf 14093884496544902529118)) (node (node (lf 30239724199943) (lf 105564793733166) (lf 30239724199943) (lf 30239724199943)) (node (lf 17114325175) (lf 1130533257969762312) (lf 17114325175) (lf 17114325175)) (node (lf 15101272273) (lf 7969822184643240591382) (lf 15101272273) (lf 15101272273)) (lf 3424565))) (node (node (node (lf 2617368583) (lf 10940022812) (lf 2617368583) (lf 2617368583)) (node (lf 7449468943) (lf 7527091322972686172188) (lf 7449468943) (lf 7449468943)) (node (lf 14027432139) (lf 747687708499165220) (lf 14027432139) (lf 14027432139)) (lf 139104127639725)) (node (node (lf 1946329107) (lf 94568939372588) (lf 1946329107) (lf 1946329107)) (node (lf 31339772698647) (lf 7379508371979579588652) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426780905495) (lf 1044949473161969744) (lf 65426780905495) (lf 65426780905495)) (lf 13798732086116386390070)) (node (node (lf 1302559) (lf 112160655638556) (lf 1302559) (lf 1302559)) (node (lf 1548443) (lf 7822338327135587500096) (lf 1548443) (lf 1548443)) (node (lf 8389402717) (lf 9076626821371245559816) (lf 8389402717) (lf 8389402717)) (lf 139654889996480)) (node (node (lf 22542605918217) (lf 123157382692916) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758963845) (lf 828747552983023628) (lf 13758963845) (lf 13758963845)) (node (lf 1089999768121016482) (lf 8707800041680603316260) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3211591))) (node (node (node (lf 80396297311661228071944203) (lf 13690830915) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 8781505959233624260750) (lf 9371720695450234617886) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644900102929465414) (lf 1130537657895387172) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7449731119)) (node (node (lf 954862087519248516) (lf 1144013269854871604) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 101717107859607) (lf 9298077842039919706156) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191327264458147414166) (lf 1130537661385048152) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2023669)) (node (node (lf 123158188507292) (lf 116558836432926) (lf 123158188507292) (lf 123158188507292)) (node (lf 4362575901) (lf 9371900864724097204300) (lf 4362575901) (lf 4362575901)) (node (lf 14832738461) (lf 8707908112678497615880) (lf 14832738461) (lf 14832738461)) (lf 3178765)) (node (node (lf 7046766601) (lf 117660629778496) (lf 7046766601) (lf 7046766601)) (node (lf 127008023060679) (lf 738675560569667598) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547813) (lf 7969885253729721565240) (lf 16443547813) (lf 16443547813)) (lf 3277145)))) (node (node (node (node (lf 1204357) (lf 3342697) (lf 1204357) (lf 1204357)) (node (lf 11745468587) (lf 16912449614) (lf 11745468587) (lf 11745468587)) (node (lf 15638012103) (lf 1130512368053829652) (lf 15638012103) (lf 15638012103)) (node (lf 16577781927) (lf 9076843028238220197958) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552966797) (lf 954852741669879836) (lf 112711552966797) (lf 112711552966797)) (node (lf 16308920467) (lf 6420241649148895789096) (lf 16308920467) (lf 16308920467)) (node (lf 5839167571) (lf 1130512370469748792) (lf 5839167571) (lf 5839167571)) (lf 16577896691)) (node (node (lf 3825393673) (lf 109956397858883) (lf 3825393673) (lf 3825393673)) (node (lf 4362543159) (lf 9298077843139431333934) (lf 4362543159) (lf 4362543159)) (node (lf 123709622493385) (lf 1130538762775740532) (lf 123709622493385) (lf 123709622493385)) (lf 2072827)) (node (node (lf 99517145063557) (lf 100067101294636) (lf 99517145063557) (lf 99517145063557)) (node (lf 8523358271) (lf 1130504670667014152) (lf 8523358271) (lf 8523358271)) (node (lf 12986944728738600517712) (lf 7969822183543728963604) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195173))) (node (node (node (lf 1122437) (lf 3416479) (lf 1122437) (lf 1122437)) (node (lf 103915460010125) (lf 6346436651858344083484) (lf 103915460010125) (lf 103915460010125)) (node (lf 8560262142083443769480) (lf 891797948437413910) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726091) (lf 8781713156148537688168) (lf 15906726091) (lf 15906726091))) (node (node (lf 11678236815) (lf 1144003926154002462) (lf 11678236815) (lf 11678236815)) (node (lf 101716973625493) (lf 7822320299542938452008) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443449557) (lf 1130522267014070342) (lf 16443449557) (lf 16443449557)) (lf 16980549845)) (node (node (lf 1302683) (lf 1135024762163740739) (lf 1302683) (lf 1302683)) (node (lf 864792845495992488) (lf 9298077846437966217268) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1827027) (lf 8560027915313891016712) (lf 1827027) (lf 1827027)) (lf 17114783983)) (node (node (lf 88859811120682653817520134) (lf 116559910174766) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1581121) (lf 1130537656016338952) (lf 1581121) (lf 1581121)) (node (lf 942181) (lf 8707908120375079010326) (lf 942181) (lf 942181)) (lf 3359035))) (node (node (node (lf 4765048839) (lf 11274838056) (lf 4765048839) (lf 4765048839)) (node (lf 96218744414351) (lf 7896125283639350624284) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832771277) (lf 891802896575283236) (lf 14832771277) (lf 14832771277)) (lf 130307497500845)) (node (node (lf 46732801187861) (lf 819754099167117364) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424633258007) (lf 9297969755648862617644) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311441748167) (lf 1071971070926241872) (lf 119311441748167) (lf 119311441748167)) (lf 16577880247)) (node (node (lf 10671546511) (lf 123155772080156) (lf 10671546511) (lf 10671546511)) (node (lf 1564827) (lf 954868679756595264) (lf 1564827) (lf 1564827)) (node (lf 6241820701) (lf 8707754990291166740488) (lf 6241820701) (lf 6241820701)) (lf 3219847)) (node (node (lf 7046766631) (lf 109963377180726) (lf 7046766631) (lf 7046766631)) (node (lf 15369674957) (lf 972862741059141644) (lf 15369674957) (lf 15369674957)) (node (lf 7047258149) (lf 8707908128071660404772) (lf 7047258149) (lf 7047258149)) (lf 3424585))) (node (node (node (lf 13624270987) (lf 14227767363) (lf 13624270987) (lf 13624270987)) (node (lf 4362461225) (lf 9371756724247253647390) (lf 4362461225) (lf 4362461225)) (node (lf 100949364644899552838074382) (lf 891803996086911014) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 139654017663206)) (node (node (lf 5838921751) (lf 918834384642531382) (lf 5838921751) (lf 5838921751)) (node (lf 135801968418983) (lf 6715425586424339398702) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798001593970114710) (lf 1071984265065775208) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2023609)) (node (node (lf 319523) (lf 139648580960286) (lf 319523) (lf 319523)) (node (lf 4094009373) (lf 9298122900026426048596) (lf 4094009373) (lf 4094009373)) (node (lf 6510338135) (lf 9076861008551869251592) (lf 6510338135) (lf 6510338135)) (lf 3244303)) (node (node (lf 128104447402149) (lf 112163608428616) (lf 128104447402149) (lf 128104447402149)) (node (lf 126458200129735) (lf 1130504671069667342) (lf 126458200129735) (lf 126458200129735)) (node (lf 7047274567) (lf 8707800052675719594040) (lf 7047274567) (lf 7047274567)) (lf 3490139)))) (node (node (node (node (lf 1335443) (lf 3195253) (lf 1335443) (lf 1335443)) (node (lf 15772016811) (lf 138552693194836) (lf 15772016811) (lf 15772016811)) (node (lf 114912455614601) (lf 1130522263658627092) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047258153) (lf 8781623070961850581072) (lf 7047258153) (lf 7047258153))) (node (node (lf 918828892453707914) (lf 1144000075715338268) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 64325255864357) (lf 7895981175048344272936) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309215443) (lf 1130522266074546232) (lf 16309215443) (lf 16309215443)) (lf 16577880243)) (node (node (lf 5972860937) (lf 1144024264971190339) (lf 5972860937) (lf 5972860937)) (node (lf 3825639465) (lf 9372080992216517935150) (lf 3825639465) (lf 3825639465)) (node (lf 1008925627905638600) (lf 7674512142180183867400) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 2072701)) (node (node (lf 125906229436549) (lf 11543363628) (lf 125906229436549) (lf 125906229436549)) (node (lf 4228243487) (lf 936833943771676680) (lf 4228243487) (lf 4228243487)) (node (lf 1585320401323098192) (lf 8781587009179482718228) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3162407))) (node (node (node (lf 11074183301) (lf 3539325) (lf 11074183301) (lf 11074183301)) (node (lf 1062952877763674276) (lf 9371720694350722990108) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15772262603) (lf 1130522263792844822) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 9076897092324469669996) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10134659219) (lf 819747502097350696) (lf 10134659219) (lf 10134659219)) (node (lf 134702322458773) (lf 9371846801737359360040) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443416725) (lf 1130533262130511942) (lf 16443416725) (lf 16443416725)) (lf 16443416757)) (node (node (lf 10478164980977407000588) (lf 1144052852273938499) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1007677) (lf 9371846809433940754486) (lf 1007677) (lf 1007677)) (node (lf 1728715) (lf 7969741112153366380552) (lf 1728715) (lf 1728715)) (lf 17114833089)) (node (node (lf 127005875364007) (lf 139649654702126) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953559225) (lf 698139315498287116) (lf 12953559225) (lf 12953559225)) (node (lf 1990885) (lf 7674593222366639472676) (lf 1990885) (lf 1990885)) (lf 3350935))) (node (node (node (lf 110512261111941) (lf 12080930868) (lf 110512261111941) (lf 110512261111941)) (node (lf 131404458746023) (lf 9298113862040845713436) (lf 131404458746023) (lf 131404458746023)) (node (lf 14832738445) (lf 972867689868099620) (lf 14832738445) (lf 14832738445)) (lf 1067481769849749676)) (node (node (lf 99516339626117) (lf 918833285130903604) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407855638) (lf 7822239236948668891180) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415255) (lf 1107999867945271376) (lf 135804250415255) (lf 135804250415255)) (lf 16577781943)) (node (node (lf 8191210140077751713934) (lf 94568603549726) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 2056371) (lf 1144024264971239496) (lf 2056371) (lf 2056371)) (node (lf 15101305045) (lf 8560226073697495678984) (lf 15101305045) (lf 15101305045)) (lf 3482023)) (node (node (lf 3825541157) (lf 117659958689846) (lf 3825541157) (lf 3825541157)) (node (lf 125358017413252) (lf 1062934733606715404) (lf 125358017413252) (lf 125358017413252)) (node (lf 15906709733) (lf 8560118003799113007142) (lf 15906709733) (lf 15906709733)) (lf 3457359))) (node (node (node (lf 42333143932939) (lf 15033172035) (lf 42333143932939) (lf 42333143932939)) (node (lf 368681) (lf 7379562407478526738462) (lf 368681) (lf 368681)) (node (lf 53331750412361) (lf 972868789379727398) (lf 53331750412361) (lf 53331750412361)) (lf 1144045712696983726)) (node (node (lf 100615985488019) (lf 1144014371850010678) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968320663) (lf 7822230230848925761582) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288983) (lf 1130538761970434152) (lf 6510288983) (lf 6510288983)) (lf 2007257)) (node (node (lf 1368227) (lf 100066832859176) (lf 1368227) (lf 1368227)) (node (lf 12953559213) (lf 1130480481410842632) (lf 12953559213) (lf 12953559213)) (node (lf 8523604055) (lf 9076861010750892507148) (lf 8523604055) (lf 8523604055)) (lf 3375389)) (node (node (lf 101716168319113) (lf 123158724870216) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874311) (lf 972862741193359374) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927719) (lf 8781623057767711047736) (lf 7449927719) (lf 7449927719)) (lf 3408225)))) (node (node (node (node (lf 1409359877) (lf 3277175) (lf 1409359877) (lf 1409359877)) (node (lf 7315234859) (lf 139652339056726) (lf 7315234859) (lf 7315234859)) (node (lf 14564335817) (lf 1071941933398343700) (lf 14564335817) (lf 14564335817)) (node (lf 15638257833) (lf 8781695128555888640080) (lf 15638257833) (lf 15638257833))) (node (node (lf 43432789794827) (lf 819741998096760862) (lf 43432789794827) (lf 43432789794827)) (node (lf 93091568025198314593337364) (lf 7379481348182792060968) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327403610133) (lf 1071957876786708536) (lf 64327403610133) (lf 64327403610133)) (lf 68727329300533)) (node (node (lf 1261056277933637652) (lf 1144026463994478659) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 12416639157) (lf 9371765743541136310324) (lf 12416639157) (lf 12416639157)) (node (lf 778323) (lf 9076464691784659927048) (lf 778323) (lf 778323)) (lf 16980549869)) (node (node (lf 8412526037914533249156) (lf 138550008840236) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575599) (lf 1130522262853320712) (lf 12953575599) (lf 12953575599)) (node (lf 1843423) (lf 9076861015148939018260) (lf 1843423) (lf 1843423)) (lf 3309863))) (node (node (node (lf 1543577607) (lf 3441023) (lf 1543577607) (lf 1543577607)) (node (lf 1062952877763625100) (lf 7527055294175667142684) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1679437) (lf 1130533258909286422) (lf 1679437) (lf 1679437)) (lf 8389500973)) (node (node (lf 14161207443) (lf 783720904101576748) (lf 14161207443) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 7379481350381815316524) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426915254343) (lf 1130537660177088582) (lf 65426915254343) (lf 65426915254343)) (lf 2023543)) (node (node (lf 12684861589) (lf 98966515908636) (lf 12684861589) (lf 12684861589)) (node (lf 94905178124558540946620442) (lf 9371954895824997842998) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1663131) (lf 7674674271766769500168) (lf 1663131) (lf 1663131)) (lf 2072801)) (node (node (lf 1035927981531652258) (lf 112162266251316) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 614467) (lf 738675560435449868) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 8560118002699601379364) (lf 1892515) (lf 1892515)) (lf 3506497))) (node (node (node (lf 13423149193) (lf 12886237248) (lf 13423149193) (lf 13423149193)) (node (lf 1071961176664260774) (lf 9371702681051725103134) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 44535523106831) (lf 1062939682415673380) (lf 44535523106831) (lf 44535523106831)) (lf 1957999)) (node (node (lf 810733704834072708) (lf 1008905279020490804) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101717107957927) (lf 900814488709169196) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804653068487) (lf 1062968269717995608) (lf 135804653068487) (lf 135804653068487)) (lf 140204310323415)) (node (node (lf 15101075613) (lf 105563719991326) (lf 15101075613) (lf 15101075613)) (node (lf 9224227824150015983770) (lf 954875276826361932) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832804045) (lf 8560262102494514708488) (lf 14832804045) (lf 14832804045)) (lf 3211529)) (node (node (lf 57728185999397) (lf 109964048269376) (lf 57728185999397) (lf 57728185999397)) (node (lf 47834058006599) (lf 1130537656284774412) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443613413) (lf 8707836071577133973542) (lf 16443613413) (lf 16443613413)) (lf 3408215))) (node (node (node (lf 9887797112474035109892) (lf 17046986878) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 3691421747) (lf 918821190637289502) (lf 3691421747) (lf 3691421747)) (node (lf 6510223437) (lf 1062940781927301158) (lf 6510223437) (lf 6510223437)) (lf 7449944145)) (node (node (lf 100066162565266) (lf 963875884313002048) (lf 100066162565266) (lf 100066162565266)) (node (lf 9076626847213796245654) (lf 7379517380278345973806) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288969) (lf 1108015258624950299) (lf 6510288969) (lf 6510288969)) (lf 16443449529)) (node (node (lf 88253503491431971867082756) (lf 11274928168) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12685058205) (lf 1130484879457419272) (lf 12685058205) (lf 12685058205)) (node (lf 8523603999) (lf 9076861011850404134926) (lf 8523603999) (lf 8523603999)) (lf 3522845)) (node (node (lf 828755251310133384) (lf 116561923440716) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729259986953) (lf 1130534357884059662) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 8781713129760258621496) (lf 16040927463) (lf 16040927463)) (lf 3514795))))) (node (node (node (node (node (lf 90119) (lf 3211625) (lf 90119) (lf 90119)) (node (lf 1044936279962452104) (lf 14227767374) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12101532535098593320968) (lf 1130494775867523092) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 16040911047) (lf 8560262136579375169606) (lf 16040911047) (lf 16040911047))) (node (node (lf 95118293049477) (lf 864780749122306076) (lf 95118293049477) (lf 95118293049477)) (node (lf 16308936883) (lf 9298113863140357341214) (lf 16308936883) (lf 16308936883)) (node (lf 15034097868) (lf 1107976778201088038) (lf 15034097868) (lf 15034097868)) (lf 893009)) (node (node (lf 1543675913) (lf 1135012667535679552) (lf 1543675913) (lf 1543675913)) (node (lf 31339772813353) (lf 7822284274044454305838) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709622509769) (lf 1130537662861443182) (lf 123709622509769) (lf 123709622509769)) (lf 1108019664322756792)) (node (node (lf 99517413531813) (lf 139649252048936) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592311) (lf 747682759421771784) (lf 4362592311) (lf 4362592311)) (node (lf 17114587295) (lf 9002749779680795328532) (lf 17114587295) (lf 17114587295)) (lf 3490079))) (node (node (node (lf 9463472261) (lf 3219847) (lf 9463472261) (lf 9463472261)) (node (lf 59926403915789) (lf 7526983236581629083676) (lf 59926403915789) (lf 59926403915789)) (node (lf 15638012041) (lf 747682760361295894) (lf 15638012041) (lf 15638012041)) (node (lf 1049465172316979368) (lf 8781713147352444665944) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 95668115988618) (lf 963857187447791646) (lf 95668115988618) (lf 95668115988618)) (node (lf 134702322573461) (lf 7084369471799921393704) (lf 134702322573461) (lf 134702322573461)) (node (lf 12544308438262711230484) (lf 1130517868967493702) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 16443662517)) (node (node (lf 221203) (lf 963886874261880899) (lf 221203) (lf 221203)) (node (lf 12953526453) (lf 9298059832039456702516) (lf 12953526453) (lf 12953526453)) (node (lf 1810635) (lf 6125057697579801018376) (lf 1810635) (lf 1810635)) (lf 14093884496544902398014)) (node (node (lf 88858040197222780681601030) (lf 109962840309806) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12819226783) (lf 1071941932593037320) (lf 12819226783) (lf 12819226783)) (node (lf 1843417) (lf 9076626829067826954262) (lf 1843417) (lf 1843417)) (lf 3359031))) (node (node (node (lf 4764852231) (lf 10469531676) (lf 4764852231) (lf 4764852231)) (node (lf 25841409253391) (lf 7527136358968959959068) (lf 25841409253391) (lf 25841409253391)) (node (lf 15906480331) (lf 1130494776941264932) (lf 15906480331) (lf 15906480331)) (lf 130307900154029)) (node (node (lf 3557007381) (lf 954857689941966892) (lf 3557007381) (lf 3557007381)) (node (lf 65424767508519) (lf 7527082324569524437036) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038939215151174) (lf 1130531063778312272) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 13798700558169410289718)) (node (node (lf 10551960965571011592206) (lf 10469621788) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 2056381) (lf 7896125303430559924288) (lf 2056381) (lf 2056381)) (node (lf 6510321693) (lf 7674737322161552801800) (lf 6510321693) (lf 6510321693)) (lf 3162371)) (node (node (lf 57727112241189) (lf 138550545711156) (lf 57727112241189) (lf 57727112241189)) (node (lf 15369674953) (lf 1130504670935449612) (lf 15369674953) (lf 15369674953)) (node (lf 1876069) (lf 8781587017975575740452) (lf 1876069) (lf 1876069)) (lf 3227975))) (node (node (node (lf 9597722763) (lf 639011) (lf 9597722763) (lf 9597722763)) (node (lf 3154485289) (lf 6641611579735509680158) (lf 3154485289) (lf 3154485289)) (node (lf 100949364581849158054887438) (lf 1107975678689460260) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 69826438094895)) (node (node (lf 1237015) (lf 864791194952532022) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 9298113870836938735660) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571222) (lf 1130538760896692312) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16577896633)) (node (node (lf 15033958558) (lf 117658348077086) (lf 15033958558) (lf 15033958558)) (node (lf 8389140541) (lf 9298122895628379537484) (lf 8389140541) (lf 8389140541)) (node (lf 16980353181) (lf 8781695088973470040072) (lf 16980353181) (lf 16980353181)) (lf 3195149)) (node (node (lf 57728185999369) (lf 123158187999296) (lf 57728185999369) (lf 57728185999369)) (node (lf 126458200129735) (lf 1130493675953225742) (lf 126458200129735) (lf 126458200129735)) (node (lf 1876133) (lf 9076689898154307928120) (lf 1876133) (lf 1876133)) (lf 3359067)))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (node (lf 11611234443) (lf 17046683726) (lf 11611234443) (lf 11611234443)) (node (lf 13490512009) (lf 936833944576983060) (lf 13490512009) (lf 13490512009)) (node (lf 15503777959) (lf 9076861042636729712710) (lf 15503777959) (lf 15503777959))) (node (node (lf 774704907278172292) (lf 1008892084880957468) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8929043885775664726162) (lf 6641602578033813061672) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430150867) (lf 936849887965347896) (lf 14430150867) (lf 14430150867)) (lf 16443662547)) (node (node (lf 5972877321) (lf 954873077803057219) (lf 5972877321) (lf 5972877321)) (node (lf 3825655849) (lf 954858784151945262) (lf 3825655849) (lf 3825655849)) (node (lf 15101272277) (lf 7674476113383164837896) (lf 15101272277) (lf 15101272277)) (lf 2089211)) (node (node (lf 125906229469349) (lf 105564659515436) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228309039) (lf 891787497707888648) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457348696) (lf 8781478922788425629716) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3227941))) (node (node (node (lf 10000375941) (lf 3441021) (lf 10000375941) (lf 10000375941)) (node (lf 130304812884133) (lf 7379454319987958022172) (lf 130304812884133) (lf 130304812884133)) (node (lf 1663051) (lf 1130512368188047382) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 9003074085033454960744) (lf 15906726059) (lf 15906726059))) (node (node (lf 95668115988618) (lf 1144001175226966046) (lf 95668115988618) (lf 95668115988618)) (node (lf 134702591025317) (lf 7896107275837910876200) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564368533) (lf 1044943975603830854) (lf 14564368533) (lf 14564368533)) (lf 16980549813)) (node (node (lf 1269907) (lf 1135030259721961539) (lf 1269907) (lf 1269907)) (node (lf 516157) (lf 9371864822732938641460) (lf 516157) (lf 516157)) (node (lf 1827019) (lf 8707601867903835865096) (lf 1827019) (lf 1827019)) (lf 9408965512754617893054)) (node (node (lf 100617059377319) (lf 117659421818926) (lf 100617059377319) (lf 100617059377319)) (node (lf 1441187619047702584) (lf 1107970729612066824) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 106994141370981130044981282) (lf 8781713111068560949270) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391803))) (node (node (node (lf 1122313) (lf 11544059948) (lf 1122313) (lf 1122313)) (node (lf 131403384971431) (lf 9298077833243826683932) (lf 131403384971431) (lf 131403384971431)) (node (lf 15906513101) (lf 1130512369127571492) (lf 15906513101) (lf 15906513101)) (lf 139104127393965)) (node (node (lf 99516339626131) (lf 864790095440904244) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638307581975) (lf 9371756731943835041836) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610110881991) (lf 1130534362313244752) (lf 122610110881991) (lf 122610110881991)) (lf 17114783959)) (node (node (lf 12819095703) (lf 138548935098396) (lf 12819095703) (lf 12819095703)) (node (lf 2056383) (lf 9371900858127027437632) (lf 2056383) (lf 2056383)) (node (lf 8389369933) (lf 8781541966586139164680) (lf 8389369933) (lf 8389369933)) (lf 3227907)) (node (node (lf 31338833174537) (lf 112162400469046) (lf 31338833174537) (lf 31338833174537)) (node (lf 14295867525) (lf 1130522263121756172) (lf 14295867525) (lf 14295867525)) (node (lf 7852630117) (lf 8781695104366632828964) (lf 7852630117) (lf 7852630117)) (lf 3457357))) (node (node (node (lf 13624500363) (lf 14362632278) (lf 13624500363) (lf 13624500363)) (node (lf 385065) (lf 7379517371482252951582) (lf 385065) (lf 385065)) (node (lf 1712209) (lf 1130512369261789222) (lf 1712209) (lf 1712209)) (lf 131407344877742)) (node (node (lf 47832446984211) (lf 954863182198366262) (lf 47832446984211) (lf 47832446984211)) (node (lf 135801968418967) (lf 7084360467899201519662) (lf 135801968418967) (lf 135801968418967)) (node (lf 1777753) (lf 1130534363923857512) (lf 1777753) (lf 1777753)) (lf 16577798329)) (node (node (lf 352291) (lf 94569274638376) (lf 352291) (lf 352291)) (node (lf 8389107757) (lf 9371909876321398472788) (lf 8389107757) (lf 8389107757)) (node (lf 6510338127) (lf 7674584201973245181964) (lf 6510338127) (lf 6510338127)) (lf 3293455)) (node (node (lf 101716168335497) (lf 13422411848) (lf 101716168335497) (lf 101716168335497)) (node (lf 15436792007) (lf 891797947900542990) (lf 15436792007) (lf 15436792007)) (node (lf 7047274535) (lf 8781587028970692018232) (lf 7047274535) (lf 7047274535)) (lf 3539291)))) (node (node (node (node (lf 89070240874628) (lf 3277173) (lf 89070240874628) (lf 89070240874628)) (node (lf 15771984011) (lf 139652204838996) (lf 15771984011) (lf 15771984011)) (node (lf 128107668906183) (lf 1044920335634071572) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047028777) (lf 9002983999846767853648) (lf 7047028777) (lf 7047028777))) (node (node (lf 918828892453707908) (lf 783715955963707422) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 64325255864341) (lf 9297933724652820332584) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430134419) (lf 1130531062167699512) (lf 14430134419) (lf 14430134419)) (lf 16309182643)) (node (node (lf 5973155861) (lf 112155421147203) (lf 5973155861) (lf 5973155861)) (node (lf 4362543145) (lf 7084369478396991160372) (lf 4362543145) (lf 4362543145)) (node (lf 778333) (lf 7969660047360073564168) (lf 778333) (lf 778333)) (lf 14020088513050675347548)) (node (node (lf 6641602578041397330052) (lf 116559775957036) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8523341871) (lf 1130517864806744072) (lf 8523341871) (lf 8523341871)) (node (lf 15101321433) (lf 8707836061681529323540) (lf 15101321433) (lf 15101321433)) (lf 3211559))) (node (node (node (lf 1220741) (lf 3359103) (lf 1220741) (lf 1220741)) (node (lf 1062944631225090188) (lf 6641611578635998052380) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13758980235) (lf 1044920335768289302) (lf 13758980235) (lf 13758980235)) (lf 1941613)) (node (node (lf 12013707411) (lf 1008898686447255592) (lf 12013707411) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 9298077839840896450600) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002018649834406036) (lf 1071965573368102982) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 139104664461525)) (node (node (lf 10478164998020038606868) (lf 92369446043676) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 516147) (lf 9298077847537477845046) (lf 516147) (lf 516147)) (node (lf 2056403) (lf 8560036922513145774088) (lf 2056403) (lf 2056403)) (lf 2089185)) (node (node (lf 819750800968704162) (lf 100067638165556) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 1581245) (lf 1130484879725854732) (lf 1581245) (lf 1581245)) (node (lf 1876131) (lf 8560036937906308562980) (lf 1876131) (lf 1876131)) (lf 3375425))) (node (node (node (lf 11275411588) (lf 12080144436) (lf 11275411588) (lf 11275411588)) (node (lf 131403384938639) (lf 6420223629252828135454) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906480269) (lf 1130522264732368932) (lf 15906480269) (lf 15906480269)) (lf 1135037413930401964)) (node (node (lf 117108525670533) (lf 98961281540148) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104703966975552176150) (lf 7896026213243641315372) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804116164807) (lf 1130538760359821392) (lf 135804116164807) (lf 135804116164807)) (lf 16577650871)) (node (node (lf 12953313437) (lf 95668115193886) (lf 12953313437) (lf 12953313437)) (node (lf 1400987) (lf 9298122893429356281928) (lf 1400987) (lf 1400987)) (node (lf 15101305037) (lf 8707800026287440527368) (lf 15101305037) (lf 15101305037)) (lf 3514795)) (node (node (lf 2751766537) (lf 123157516910646) (lf 2751766537) (lf 2751766537)) (node (lf 125358554284164) (lf 1130533258238197772) (lf 125358554284164) (lf 125358554284164)) (node (lf 16443580645) (lf 7969930279830390702118) (lf 16443580645) (lf 16443580645)) (lf 3391829))) (node (node (node (lf 42333143932933) (lf 16912769148) (lf 42333143932933) (lf 42333143932933)) (node (lf 532525) (lf 7527136360068471586846) (lf 532525) (lf 532525)) (node (lf 5436465225) (lf 1130522264866586662) (lf 5436465225) (lf 5436465225)) (lf 7449976937)) (node (node (lf 118208171532435) (lf 1144014369366499382) (lf 118208171532435) (lf 118208171532435)) (node (lf 7010591510958326464662) (lf 7896017207143898185774) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401673) (lf 1130534364192292972) (lf 5973401673) (lf 5973401673)) (lf 2007225)) (node (node (lf 1400995) (lf 105564391079976) (lf 1400995) (lf 1400995)) (node (lf 12953559197) (lf 698136016694919176) (lf 12953559197) (lf 12953559197)) (node (lf 6376054815) (lf 7674584203072756809742) (lf 6376054815) (lf 6376054815)) (lf 3391773)) (node (node (lf 128105521160357) (lf 138551887888456) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535120453641) (lf 1044920335231418382) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798663) (lf 9076770962947600744504) (lf 7986798663) (lf 7986798663)) (lf 3440993)))) (node (node (node (node (lf 2483101701) (lf 3309943) (lf 2483101701) (lf 2483101701)) (node (lf 4094009381) (lf 138553498501216) (lf 4094009381) (lf 4094009381)) (node (lf 15638077641) (lf 1130537656821645332) (lf 15638077641) (lf 15638077641)) (node (lf 128108608430249) (lf 9076843033735778336848) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 43433863667727) (lf 864777994370547742) (lf 43433863667727) (lf 43433863667727)) (node (lf 101716973740197) (lf 6715425583125804515368) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544308438262711230546) (lf 1130534360702631992) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 68727329169461)) (node (node (lf 1261056277933637640) (lf 116553870327875) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 106115288719529) (lf 7527136372163099492404) (lf 106115288719529) (lf 106115288719529)) (node (lf 778315) (lf 6789077433839769534472) (lf 778315) (lf 778315)) (lf 16980484317)) (node (node (lf 8412526040113556504708) (lf 139649520484396) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575583) (lf 1044920334828765192) (lf 12953575583) (lf 12953575583)) (node (lf 15101305041) (lf 7674584207470803320854) (lf 15101305041) (lf 15101305041)) (lf 3326247))) (node (node (node (lf 2617319431) (lf 3473791) (lf 2617319431) (lf 2617319431)) (node (lf 1433647) (lf 9297942725255005323292) (lf 1433647) (lf 1433647)) (node (lf 59928820162573) (lf 1071941933532561430) (lf 59928820162573) (lf 59928820162573)) (lf 7315497005)) (node (node (lf 14161436819) (lf 810742501865848876) (lf 14161436819) (lf 14161436819)) (node (lf 9002857884217955877012) (lf 7527055302971760164908) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 1130538759688732742) (lf 48934106488855) (lf 48934106488855)) (lf 69826975162423)) (node (node (lf 12684861581) (lf 100066027552796) (lf 12684861581) (lf 12684861581)) (node (lf 1564861) (lf 9372080996614564446262) (lf 1564861) (lf 1564861)) (node (lf 9224371956932425629850) (lf 7969822176946659196936) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2072769)) (node (node (lf 1384489) (lf 12080234548) (lf 1384489) (lf 1384489)) (node (lf 680003) (lf 1130493675819008012) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 7674737337554715590692) (lf 1990891) (lf 1990891)) (lf 3522881))) (node (node (node (lf 1138699) (lf 12885450816) (lf 1138699) (lf 1138699)) (node (lf 1071952929991475342) (lf 6715389548831227346974) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 61028331806735) (lf 1130533259848810532) (lf 61028331806735) (lf 61028331806735)) (lf 8523735147)) (node (node (lf 954848892909928580) (lf 1135006073083625524) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107957911) (lf 7896107278036934131756) (lf 101717107957911) (lf 101717107957911)) (node (lf 122609976533143) (lf 1130533263338471512) (lf 122609976533143) (lf 122609976533143)) (lf 140204310192311)) (node (node (lf 12886196380) (lf 109961766567966) (lf 12886196380) (lf 12886196380)) (node (lf 1548349) (lf 963882476215320652) (lf 1548349) (lf 1548349)) (node (lf 16980353237) (lf 8707836055084459556872) (lf 16980353237) (lf 16980353237)) (lf 3293449)) (node (node (lf 57727112224777) (lf 112163071557696) (lf 57727112224777) (lf 57727112224777)) (node (lf 98531217821735768226848834) (lf 1107970729880502284) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1941733) (lf 8781623047872106397734) (lf 1941733) (lf 1941733)) (lf 3424599))) (node (node (node (lf 9887797121270128132100) (lf 17046683715) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3691405331) (lf 7822338308443889827870) (lf 3691405331) (lf 3691405331)) (node (lf 6510223433) (lf 1130533259983028262) (lf 6510223433) (lf 6510223433)) (lf 909417)) (node (node (lf 117658348609682) (lf 963875879145463872) (lf 117658348609682) (lf 117658348609682)) (node (lf 9076653869361651826838) (lf 7527091332868290822190) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691792317210438565960) (lf 1108015261108060268) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 1908953)) (node (node (lf 88255274414894044227608610) (lf 116559507521576) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 16980091061) (lf 698140414741495816) (lf 16980091061) (lf 16980091061)) (node (lf 15101321431) (lf 6789077440436839301140) (lf 15101321431) (lf 15101321431)) (lf 3359007)) (node (node (lf 1044936279962468516) (lf 117661435084876) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57730333810761) (lf 1107970730014720014) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577798375) (lf 9076861034940148318264) (lf 16577798375) (lf 16577798375)) (lf 3539297))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3260777) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 14362001486) (lf 1400875) (lf 1400875)) (node (lf 14027399367) (lf 1130504671472320532) (lf 14027399367) (lf 14027399367)) (node (lf 16040911015) (lf 8707836089169320017990) (lf 16040911015) (lf 16040911015))) (node (node (lf 112710479093893) (lf 918823944650850332) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282388627) (lf 9371900839435329765406) (lf 12282388627) (lf 12282388627)) (node (lf 15034097864) (lf 1130538757541249062) (lf 15034097864) (lf 15034097864)) (lf 860241)) (node (node (lf 3825393685) (lf 1144019869408149568) (lf 3825393685) (lf 3825393685)) (node (lf 3825655861) (lf 9298023799943902789678) (lf 3825655861) (lf 3825655861)) (node (lf 15101272279) (lf 1108016360619688046) (lf 15101272279) (lf 15101272279)) (lf 1024123)) (node (node (lf 95119098552453) (lf 95669054717996) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362592303) (lf 1130494775062216712) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 9002758786880050085908) (lf 1843297) (lf 1843297)) (lf 3522847))) (node (node (node (lf 10000343173) (lf 3375485) (lf 10000343173) (lf 10000343173)) (node (lf 95119232770189) (lf 9297870667660967264284) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311039013001) (lf 1130494776001740822) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449976939) (lf 9003074076237361938520) (lf 7449976939) (lf 7449976939))) (node (node (lf 10604372106) (lf 1008893184392585246) (lf 10604372106) (lf 10604372106)) (node (lf 103916265447589) (lf 7379517376979811090472) (lf 103916265447589) (lf 103916265447589)) (node (lf 16443416787) (lf 972886377069330459) (lf 16443416787) (lf 16443416787)) (lf 134706483601589)) (node (node (lf 221195) (lf 1135023665269669972) (lf 221195) (lf 221195)) (node (lf 12416622761) (lf 9371846808334429126708) (lf 12416622761) (lf 12416622761)) (node (lf 2056413) (lf 6789140484234552836104) (lf 2056413) (lf 2056413)) (lf 14093884496544365527102)) (node (node (lf 88859811120685952419553314) (lf 112161863598126) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 17114325167) (lf 1130534357481406472) (lf 17114325167) (lf 17114325167)) (node (lf 1843409) (lf 7969930271034297679894) (lf 1843409) (lf 1843409)) (lf 3424567))) (node (node (node (lf 2617434119) (lf 10603749406) (lf 2617434119) (lf 2617434119)) (node (lf 34637770711055) (lf 918820091125661724) (lf 34637770711055) (lf 34637770711055)) (node (lf 13758980237) (lf 828752501791981604) (lf 13758980237) (lf 13758980237)) (lf 139104127590605)) (node (node (lf 5704491029) (lf 954857684640227372) (lf 5704491029) (lf 5704491029)) (node (lf 65424767508503) (lf 7822230229749414133804) (lf 65424767508503) (lf 65424767508503)) (node (lf 103366625961301253300994070) (lf 1062963871671484496) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 17114783987)) (node (node (lf 10551960982613777399830) (lf 116558702215196) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564851) (lf 9298077853035035983936) (lf 1564851) (lf 1564851)) (node (lf 6241820749) (lf 7969885227341442498568) (lf 6241820749) (lf 6241820749)) (lf 3187075)) (node (node (lf 3825541159) (lf 139650057355316) (lf 3825541159) (lf 3825541159)) (node (lf 14295834757) (lf 891797947766325260) (lf 14295834757) (lf 14295834757)) (node (lf 7315726437) (lf 9002947946860493013028) (lf 7315726437) (lf 7315726437)) (lf 3293511))) (node (node (node (lf 11476770955) (lf 639043) (lf 11476770955) (lf 11476770955)) (node (lf 4362461229) (lf 7527055295275178770462) (lf 4362461229) (lf 4362461229)) (node (lf 100949364644900102929465358) (lf 1130538757407031332) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 140203773485231)) (node (node (lf 3691241495) (lf 864791188510081078) (lf 3691241495) (lf 3691241495)) (node (lf 135802102669463) (lf 9371900847131911159852) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076770979996205891734) (lf 1062977065811017832) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2023657)) (node (node (lf 15033958556) (lf 123155906297886) (lf 15033958556) (lf 15033958556)) (node (lf 4094074909) (lf 9372081008709192351820) (lf 4094074909) (lf 4094074909)) (node (lf 9298167940976408625308) (lf 9076842994153359736840) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3244301)) (node (node (lf 101716168335525) (lf 138551351017536) (lf 101716168335525) (lf 101716168335525)) (node (lf 14362935495) (lf 747682759824424974) (lf 14362935495) (lf 14362935495)) (node (lf 1892455) (lf 7969930289725995352120) (lf 1892455) (lf 1892455)) (lf 3391835)))) (node (node (node (node (lf 1204363) (lf 3482023) (lf 1204363) (lf 1204363)) (node (lf 15772000427) (lf 117661971955796) (lf 15772000427) (lf 15772000427)) (node (lf 119311039013063) (lf 1130517865612050452) (lf 119311039013063) (lf 119311039013063)) (node (lf 9076870068535266164902) (lf 8560262142076933308496) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 918820095354028164) (lf 1134996726765027356) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1482805) (lf 7379472340983537303592) (lf 1482805) (lf 1482805)) (node (lf 16309199059) (lf 1130517868027969592) (lf 16309199059) (lf 16309199059)) (lf 16443662515)) (node (node (lf 5973155863) (lf 963880277192015939) (lf 5973155863) (lf 5973155863)) (node (lf 35737953542185) (lf 1135002771931119662) (lf 35737953542185) (lf 35737953542185)) (node (lf 14564368585) (lf 5534689829625983565832) (lf 14564368585) (lf 14564368585)) (lf 2056435)) (node (node (lf 99517413499013) (lf 109962706092076) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228309023) (lf 891797947497889800) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401457348688) (lf 9002839851673342902292) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3260709))) (node (node (node (lf 11074117765) (lf 3473789) (lf 11074117765) (lf 11074117765)) (node (lf 130303739076749) (lf 6641602571436743295004) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302231115) (lf 936833944711200790) (lf 5302231115) (lf 5302231115)) (node (lf 16040943819) (lf 9076861061328427384936) (lf 16040943819) (lf 16040943819))) (node (node (lf 1543675923) (lf 774711505823563816) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025301) (lf 8265042157312772997160) (lf 134702591025301) (lf 134702591025301)) (node (lf 16443482325) (lf 1130531063107223622) (lf 16443482325) (lf 16443482325)) (lf 16443547861)) (node (node (lf 1269899) (lf 1144037459110920259) (lf 1269899) (lf 1269899)) (node (lf 499763) (lf 7527136373262611120182) (lf 499763) (lf 499763)) (node (lf 2056415) (lf 6789149491433807593480) (lf 2056415) (lf 2056415)) (lf 2089213)) (node (node (lf 127005338443943) (lf 123156980039726) (lf 127005338443943) (lf 127005338443943)) (node (lf 12953575609) (lf 1130538755527983112) (lf 12953575609) (lf 12953575609)) (node (lf 1892581) (lf 9076861016248450646038) (lf 1892581) (lf 1892581)) (lf 3440955))) (node (node (node (lf 4899282953) (lf 11543273516) (lf 4899282953) (lf 4899282953)) (node (lf 131403384971407) (lf 9371864809538799108124) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027432077) (lf 936838892849070116) (lf 14027432077) (lf 14027432077)) (lf 1135037413930598604)) (node (node (lf 117108525670547) (lf 864790088998453300) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424633159703) (lf 7527091331768779194412) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415303) (lf 1098992668690514000) (lf 135804250415303) (lf 135804250415303)) (lf 17114783927)) (node (node (lf 105014031999119) (lf 139648446742556) (lf 105014031999119) (lf 105014031999119)) (node (lf 1466539) (lf 9371909865326282195008) (lf 1466539) (lf 1466539)) (node (lf 6241755165) (lf 9076689871766028861448) (lf 6241755165) (lf 6241755165)) (lf 3416479)) (node (node (lf 57728185999399) (lf 12214452278) (lf 57728185999399) (lf 57728185999399)) (node (lf 125358554317000) (lf 1044920335097200652) (lf 125358554317000) (lf 125358554317000)) (node (lf 7315693605) (lf 9076861023945032040484) (lf 7315693605) (lf 7315693605)) (lf 3490125))) (node (node (node (lf 7453250302387237781643) (lf 14362001475) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 532527) (lf 7527091324072197799966) (lf 532527) (lf 532527)) (node (lf 53331750412365) (lf 936839992360697894) (lf 53331750412365) (lf 53331750412365)) (lf 139654017663150)) (node (node (lf 30238650327047) (lf 1135007172595253302) (lf 30238650327047) (lf 30238650327047)) (node (lf 105015642742935) (lf 7527082325669036064814) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348821) (lf 1099005862830047336) (lf 53332287348821) (lf 53332287348821)) (lf 16577667257)) (node (node (lf 417827) (lf 95668786282536) (lf 417827) (lf 417827)) (node (lf 8389107741) (lf 9372081013107238862932) (lf 8389107741) (lf 8389107741)) (node (lf 8523620447) (lf 7969930265536739541004) (lf 8523620447) (lf 8523620447)) (lf 3424531)) (node (node (lf 128105521160359) (lf 116561655005256) (lf 128105521160359) (lf 128105521160359)) (node (lf 1646665) (lf 1130512367651176462) (lf 1646665) (lf 1646665)) (node (lf 7986864231) (lf 9076734934150581715000) (lf 7986864231) (lf 7986864231)) (lf 3318163)))) (node (node (node (node (lf 1089541) (lf 3162487) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 123159664394326) (lf 1417261) (lf 1417261)) (node (lf 119310502125705) (lf 1130531059751780372) (lf 119310502125705) (lf 119310502125705)) (node (lf 13282128667113555558440) (lf 9076770976141740277840) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1171471) (lf 810734798842003486) (lf 1171471) (lf 1171471)) (node (lf 64324987297813) (lf 9371720700947792756776) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309182611) (lf 1062950677531951160) (lf 16309182611) (lf 16309182611)) (lf 9224480056519836713138)) (node (node (lf 5973155849) (lf 963882476215304259) (lf 5973155849) (lf 5973155849)) (node (lf 106115288719541) (lf 7379517383576880857140) (lf 106115288719541) (lf 106115288719541)) (node (lf 761939) (lf 8707529810309797806088) (lf 761939) (lf 761939)) (lf 14020088513050675216444)) (node (node (lf 8412526040113757855906) (lf 117659287601196) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8523341855) (lf 972852292208517128) (lf 8523341855) (lf 8523341855)) (node (lf 15101321425) (lf 8781623037976501747732) (lf 15101321425) (lf 15101321425)) (lf 3227943))) (node (node (node (lf 1351813) (lf 3383707) (lf 1351813) (lf 1351813)) (node (lf 1062952877763674252) (lf 6715398554930970476572) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15772246155) (lf 1130531059885998102) (lf 15772246155) (lf 15772246155)) (lf 68726792478765)) (node (node (lf 14161191059) (lf 1134999476013858856) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 6641611587432091074604) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 1130534361642156102) (lf 1761367) (lf 1761367)) (lf 139104664330421)) (node (node (lf 10478164998020038606860) (lf 94568469331996) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 516123) (lf 9371864823832450269238) (lf 516123) (lf 516123)) (node (lf 1728667) (lf 8707610875103090622472) (lf 1728667) (lf 1728667)) (lf 2089153)) (node (node (lf 1035923583082487970) (lf 105565196386356) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 1581241) (lf 698140415009931276) (lf 1581241) (lf 1581241)) (node (lf 1925351) (lf 8707610890496253411364) (lf 1925351) (lf 1925351)) (lf 3408193))) (node (node (node (lf 13422895236) (lf 12215148598) (lf 13422895236) (lf 13422895236)) (node (lf 131404458745999) (lf 7379454321087469649950) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854109071898132620) (lf 1044925283906158628) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 9298226494919463764140)) (node (node (lf 117110136348821) (lf 954862082686738484) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104730989123407757334) (lf 9371765739143089799212) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 118211661586583) (lf 1044953871208480856) (lf 118211661586583) (lf 118211661586583)) (lf 140204310421719)) (node (node (lf 15100797085) (lf 98966650126366) (lf 15100797085) (lf 15100797085)) (node (lf 2056363) (lf 9371909869724328706120) (lf 2056363) (lf 2056363)) (node (lf 16980386013) (lf 8781587002582412951560) (lf 16980386013) (lf 16980386013)) (lf 3547567)) (node (node (lf 7046766629) (lf 138550679928886) (lf 7046766629) (lf 7046766629)) (node (lf 125358554316932) (lf 1071941932861472780) (lf 125358554316932) (lf 125358554316932)) (node (lf 1908965) (lf 8560226090190170095654) (lf 1908965) (lf 1908965)) (lf 3424597))) (node (node (node (lf 42334217805837) (lf 16912449603) (lf 42334217805837) (lf 42334217805837)) (node (lf 532521) (lf 7822284265248361283614) (lf 532521) (lf 532521)) (node (lf 6510223439) (lf 1044926383417786406) (lf 6510223439) (lf 6510223439)) (lf 7449976913)) (node (node (lf 118209782145171) (lf 105558351306816) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925158) (lf 9297969756748374245422) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288981) (lf 1099008061853302892) (lf 6510288981) (lf 6510288981)) (lf 16443580633)) (node (node (lf 1466531) (lf 109962437656616) (lf 1466531) (lf 1466531)) (node (lf 16980123837) (lf 1130481580922486792) (lf 16980123837) (lf 16980123837)) (node (lf 8523604047) (lf 7969930266636251168782) (lf 8523604047) (lf 8523604047)) (lf 3440925)) (node (node (lf 128104447385737) (lf 139651399532616) (lf 128104447385737) (lf 128104447385737)) (node (lf 57730333745223) (lf 1130531059349127182) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986798631) (lf 8707908139066776682552) (lf 7986798631) (lf 7986798631)) (lf 3473761)))) (node (node (node (node (lf 1409392645) (lf 3342711) (lf 1409392645) (lf 1409392645)) (node (lf 3020201997) (lf 139653010145376) (lf 3020201997) (lf 3020201997)) (node (lf 14027399305) (lf 1130538756333289492) (lf 14027399305) (lf 14027399305)) (node (lf 15638241481) (lf 8781713142954398154832) (lf 15638241481) (lf 15638241481))) (node (node (lf 9961448981879698046982) (lf 900806791725080606) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 101716973740181) (lf 7084360464600666636328) (lf 101716973740181) (lf 101716973740181)) (node (lf 12544200349672429731860) (lf 1130537659237564472) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 13724904574675183108148)) (node (node (lf 1261056277933621256) (lf 117653516173379) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 12953526455) (lf 900818886755680308) (lf 12953526455) (lf 12953526455)) (node (lf 104576584825608356753915930) (lf 7674521149379438624776) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9335178535360133824700)) (node (node (lf 1368103) (lf 98967723868206) (lf 1368103) (lf 1368103)) (node (lf 12819292335) (lf 1130531058946473992) (lf 12819292335) (lf 12819292335)) (node (lf 1843421) (lf 7305739397988488773654) (lf 1843421) (lf 1843421)) (lf 3309867))) (node (node (node (lf 4764803079) (lf 3506559) (lf 4764803079) (lf 4764803079)) (node (lf 3154436111) (lf 9371729701549977747484) (lf 3154436111) (lf 3154436111)) (node (lf 12249124504285802504266) (lf 1130534358420930582) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 68726792233005)) (node (node (lf 7748434236364146507923) (lf 819749701120606252) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424645268) (lf 783720898397323308) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254295) (lf 972891879123910736) (lf 65426915254295) (lf 65426915254295)) (lf 69826975031351)) (node (node (lf 14832345229) (lf 105563585773596) (lf 14832345229) (lf 14832345229)) (node (lf 1548467) (lf 8265042170506912530496) (lf 1548467) (lf 1548467)) (node (lf 6510321749) (lf 8560117987306438590472) (lf 6510321749) (lf 6510321749)) (lf 16980385985)) (node (node (lf 2751782949) (lf 116560312827956) (lf 2751782949) (lf 2751782949)) (node (lf 14295867593) (lf 747682759690207244) (lf 14295867593) (lf 14295867593)) (node (lf 1925283) (lf 7969930278730879074340) (lf 1925283) (lf 1925283)) (lf 3547567))) (node (node (node (lf 1006739467) (lf 13422362691) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176664260750) (lf 7527046288075924013086) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 43435743043599) (lf 1071946881670430756) (lf 43435743043599) (lf 43435743043599)) (lf 8523735119)) (node (node (lf 954862087519248530) (lf 1135006070465912884) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 105015777091751) (lf 918828887218683948) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804116066455) (lf 1071975468972752984) (lf 135804116066455) (lf 135804116066455)) (lf 135805189939383)) (node (node (lf 15033680028) (lf 112160789856286) (lf 15033680028) (lf 15033680028)) (node (lf 4362575925) (lf 1135019264605536332) (lf 4362575925) (lf 4362575925)) (node (lf 14832803997) (lf 8781623031379431981064) (lf 14832803997) (lf 14832803997)) (lf 3326217)) (node (node (lf 3825541129) (lf 12885540928) (lf 3825541129) (lf 3825541129)) (node (lf 98531217785703672605851654) (lf 1130538755796418572) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676901) (lf 8707908129171172032550) (lf 15906676901) (lf 15906676901)) (lf 3490135))) (node (node (node (lf 95118293049483) (lf 711654507528044572) (lf 95118293049483) (lf 95118293049483)) (node (lf 7717969971) (lf 9298077834343338311710) (lf 7717969971) (lf 7717969971)) (node (lf 123709085556937) (lf 1071947981182058534) (lf 123709085556937) (lf 123709085556937)) (lf 909393)) (node (node (lf 117659959222418) (lf 1008911880586788928) (lf 117659959222418) (lf 117659959222418)) (node (lf 9076653868811560468630) (lf 7822239238048180518958) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509781) (lf 1108015258960576620) (lf 123709622509781) (lf 123709622509781)) (lf 1908921)) (node (node (lf 88255274378863047984037892) (lf 117659019165736) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12684992669) (lf 1130485978969063432) (lf 12684992669) (lf 12684992669)) (node (lf 17114603743) (lf 7674521155976508391444) (lf 17114603743) (lf 17114603743)) (lf 3408159)) (node (node (lf 1044928033423917192) (lf 123158993305676) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 48933703852041) (lf 1130538755930636302) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638257863) (lf 7969930297422576746566) (lf 15638257863) (lf 15638257863)) (lf 3162467))))))
set_option maxRecDepth 524288 in
private def p29757 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10547bb4fc78296029a7e2c5bb00293f0e1dc82cf0d823e6c7c1cf830f8d3f0622a83d288a7114c223853c89ab135429e4fbf89a603fa7dec23d01510bc601f8f8c85d70bac178835a9f77052c6f54fb980a2045c0868113002e20746dc8d9d1b0604e415786589f4b3e946e04fb7881618927dac7b3103d06e60b981b89f671bc46e34fa58dfa36fc08b8fa49f6301940544f4b8bee3d2a7d7c6290ca50b9617281b89f5b18a43364fab8bf619b27d4c4b71f4f0b0407f4fa58dfe36e27d1c6e71b913e863ba877e9f3f084c1ad4f9d82d617dc16781aa9f3300d47cc4f9b82d617e40d54ef78c023bda7ccc42107a93e5e11f81a89f2b1f1c7c181a89f2704346ce4f91822e36e27c7c139005a02527c6c3b90bea12ec1f04f8b8dd637227c4c1131b053e1e07583e09f0b042c6ce4f838fde1e6a7c0c5c70c2d3dfe30186e10b7a19ca7bec6171e42200a7bdc24103513de66ba8f2782960402274c40d1e4d139e273852b09d13d3e24684e48d171a2c2f085c29e2b17842558f28857f0b3c15f481d803a00646b646c18bea130c1f04067805a003c0338f4f06b50bf63f7875c85f70bec1a382fc8c2705a478a42bf82d60afa2d5c81d0f3605ac2d586130d8206a43908819847a19ba3cbc16b047e06a404f87970ed720643b54f7789a20faa7bac00b01f50afe2f68047035503660c580d905770afc19f82ba9ee7160c27246598166036a32ac6590b6219527b8c5eb0c2d3dbe2f2819c9edb12a429e4f6b80ca02320ddc3a1074a06ea7b4c5e5033a033406b801501020f5a6f6c39f05e937ae05980fc9bd337a46f686751bd505fe0b48021044a05fa7b3c0b301c13d9606b82b89ec705cc7b0c60b03753a6e1cd8e9a9ebf02a4106806504713d762a9855507ad3d6e1698f5990761e9e41087a69eaf01940474f55825e04a40474f53891e1a5a3e1c7c3104a204a7a8c065014d3d3e14f80da9e9b05d410680149e6f00fc79b4f4b858a06aa7a4c23d0cd93d1e2fc83df87720f7a7a2c3b900960f827a1c78f102b203440a4f4185020d6a79fc03501b93cf60b986070b853cee33887588f1701443c588250eb53ce633888029e6f0ee41ef8f3580a21f0441187589e6710041f98b909e63082c12c4f2f88ee25ea796cc9f05223072795c49d105a1f5e41087d69e53108c793c02b07a920a62e1870f0d2214f23a7c8290e9e3c963f9858c9e47150c38a4f2190461f0278fc2c5154d3c760b4817e8d1b1c3c3464f1b8ece1e3278cc66d1e2f082c1ad468d8d1a14f278ac2910b96008c0c0409581660372049c09300120252789c123071e039c0a34f1182460e4c04e81489e1f0db431f87189e1b1fe43fd87ba9e171c2c2ae86ab0e3d3c262648f078ea21e02071c1210b1a126c09a40df81be002c071474b806a0f423a4c0070e961d22782c62f08713c0e2c787271e0320d43f8477190421dc277fc4df0c120fb277ec3a70e593bee2eb83ce9df317640f586249def05cc17181ef03713bd62e5817e9de7133c1f54ef1894e12bc29e4eef8d8a16ac30b4eed82963bae07e8ee9801e029a773c1650ab20572772c28906b53b8e2ad84569dc31acc3824edf85020bda76ec03501c13b6e01a8ed989660382759c1291d653b5e05980fe8e5b1c343964ed582e200dc00a4ed3891a14f2768c40b1d753b3e76586169d9b135c29e4bf997f62fe429e4ecb9d862012764c40707d13b1e2f2803707a53b160a580fb014b003c0524ec3904a1e2a760c14b01553afe268840f07cd3af62088ebb8bfe0fa275cc4d1081e0faa75bc0b506b5392e0a58e4a80df04bc03747e3901a1f8a75ac06b014d3ace29e834502813ac6306825a9d5f0a8c2f1868f0d713a660c380148efb3a643be4ead8cb6097a3c1c7530f053aae2ef86528e2b1c1c38a4e4b814e003c07d47d39c961f4a754c6290cd53a9e38681bb0c0e182c3964ea58c1a0fa2751c60b03713a860b981ba9d3f02e407d4e9d816603ea74dc20b04bd1f463e88e99906e1fc274bc0d5019e005274ac7df0b1d3a4e30683ec9d2305cc30681ba8ecf20643b34e8f906e1f42746c60d03713a2e3f887d9906e1f62744c7750fe51d4e3a987d28fbf39143f947dd8ff61f7a3a8c7510fb93a1e1b98e6a8f471e8c41087769d0b082c72f4e83825604bc0534e818c52194273fc7a3104220b273ec20b04b539ee105864b031208ca73cc5b90b7a19aa73bc5af0b6219aa73ac755106139ce03886351cd5395e1b58e569ce320d44134e6f8e1215dc32f87229cdb05d40bb835a9cd31c242bb838b0cbe39a41d64e6b841608da734c7790e4d399e21a853c9ccb1c2c1c0864d0e3d1ffe38387fe9cc739341d64e618f6e1dd641587749cbf061472ec37904611e8641587a09cb7122c2644e5981821a6425a4e578aa218ec38c4e558502394e105837906b5394609085510269393e13a898e9c9b39143db47ff8aa21c5a3dec5e107a919c641187928cdf19bc2db86708eaf1d5c3de47478e8e1ffc2d64e4b901e20f2724c0b30029391e24684b49c8b20ac4144e3f8e1238fa721c7b51c8320dc3be4e3f8af2048c32f83970e4e052471ec83f0f0b1fec3c24835906e20d271dc37b056d38e61bc82328ef320d441b87b48eab1d543bc4e3788ee15b42c74e35824215141b181348b27048c2b88389028d16462c985150b21) (ReplayFast.packedGroup 6 0x36f43b48dbf07ee1b0c0e5805d1b0604546dc87931046200c7fb86f51b8d1e4e3b48dbf0d8607e40e587931b3a36f41fb816b0bd60ee4628405d80061b0c0fc81cb0f2636746de85eb0ed236fc1fb867d1b8a009c0598f611046200c30b8f811fee17146e18dc70e3618a4259865101c20174409479383f236f43b48dbf07ee1b0c08787931f8636e42e48dc90dca371a3b4c7010ed11f062ee8fc08f2705ac2f583b91ee2200c41187930f823e1c0d54d6d873e39523b4c0030ed207e43618db9039e3de46de80031de63dc46c18803020e208c6ce87931f7e002c21180568d87000c361876987de3fa2361c0031b661da46c180270d86205e0f680548d87360c6dc86c31b7e043c79c8d9c90270de47a682308d871ba46e48dbd0772360c77781f91b7207847b8880310461f043608d9d0bd60f8425b8003016603fc17482c1102e009c3798dc70d121b0c4098fef0a1e025471d80e0902707e46de85eb0772360c77781e11ee2200c41187c107c212dc6ce80b301fe06b43908d9d03f236f42f583b907c212dc7768d751fc619bc6e24769800636cc3b481ed005601523b4c0031b7a07e46dc8107022a36746df8f791026019c3ea82f309a608f40de81011ee2050c0a58803084635d44118fcf0ed23fc46b64f79800607e42e48f151b8d204e6e48db903f2078408a8dbf03f236f42f583b900061bcc2d28dc70b920a547fb8689100a200c412882310261f0434f83e1093212dc21185128f3b1ecc3ce414d839e05327b6c3a502c93d860b583b90f261f040d58fa907c13ce66dc8dbf1b7a02cc79c87c70fde20240fc83f70bd607847b88ff71f0219f42e28dc71b86371425986291dba1a9479e4f3983f20fdc2f583b907c23e3425b8dc905e603fa794c43508ad0b6e16d835a9de73bbc0fc85eb039e185c40188230f2605346ce80b31f7d3bbe00185c51e513a8e7f480029a5300240544c518f261f040d581a907c20b0411f84b71ef1313e07f800b00a9207e2c08efc903b073c7a5880b9e72185a3eac17305e63a8a172c17305c91e5e3048ef28ebb1fcc2d5c82b0fa9136e1dc8ffe896312c47b6424982d606aa0a6c16b0bda3f3202ec03100b9027e0b58fe304923e52033c17305e63d8202ec1f90bd63dc47c085c51f96370a001cd2903f2078c26d84031ef612dc7c58dbd1f2201747fc80671b6617b40868d9d09be372404f81131b0605341608e9d0286052c6ba8797000601420a6c5ed02d606ac3ce87b31016207c777409f83f217b40f1875f0eba1ecc3f7880b0c2e19f42d58dc480cf3a347c9405d9f2234a426d8f7b096e3e2c6de81f90806078c3088c51189e07fc0b9810d1b3a0b8c748823d0226360c0598e9d028605340a58d75007201740288017103a005409c80670552196202ec75910461da404f805d1f7300d400a4f8b83f2100c0f183b90bd600fc1f087c70f821fbc41188090eb23fdc7dc8dc69f1304e406d4f7b83f234a426d840303c63e247c88f8b1ff204346ce8e8d1b6617b47bd879d0f66202c0898d830166185c2e48dc7055e3b6a746c1731d193dee0fc85ed03c63dec1f64f8b9f1207e43088e9303fd3e260fc8d2909b613b43088dbd08563e447c481ff03f2078c2018aad09763e2a7c4cf89021a36741718ed69fff12f41f04f919a523e4426dcdbf0e02136a7bdc60d0c0a36cc6e286fb82d63dea26dc4db1b7e34a46dc86fb09b60fb47fec1f90c0a3fee33e8dc49ff300f47fc81731b653fe601e803b1b663674746c2e31d193e162f68f968df713447c246ef80d214f226dcdbf1a5207e40f18dbd07f63fe437d8dc71fee20243f7875d09b600fc1dc86ef1b9207e41fd81e30df6371c7fb880310461f043608d9d0bd60f8425b80b3095a00d4070831b01fd3fe66948db9022236fc6948dbd1b72042c6ce803f03f20fec0f18d83095a3e3c40e80510ebe1ecc4058ff70de6371a7fbc5c91ee10b9630582e48e5718a4395866a9feb18ac29e44db9b0600fc0fc83fb03c6006c02844d589b613521f5c4df07d537062ad84b488330fbc1f441f983f210641f78ebb1b813c0e2b78f029fe717ec3124fb3875605720fccdbd08320fbc6e08fb30e0607e27d9cdbd1fe610646df8dc107de0fe46948db91fea36cc02585f9038e3fdc6e484bb058a3d2c3ce87b3103e1b143448fb29fef1b9c6e04ff5805607c402c4ff38dfa37020fccdbf07f234a40fc802b00b13fc602f809e9fdf009c02c4f998bae3e627f6c14b01f93efe0258fbe9fd700247e34fe98056015a7ccc4ad1f311eae41b87ab06753f9e31085c29e5312b47944f9782d607247cb4fd7897a3f5a7f2c5d31f5d3f8e2f8846107bd3f862de866c9faf0ee40e685f91fae0b0c7cd4fa5804e015a214c62300ad10667d28d291b8210a42ff841907d13f7e0b98e8c9f6b1b147da879c9f471b5417d44299f4a34a46e086ff1b723e8c31184289f4736f46dc86fd1b7e3f846d98fdf1b721bf46df81bd1f463f260258fc89fc336fc0f88fdf80b2009c08a8d829fbb1b542734fdb82123f6a214c4291b7e04547edcd831fb3009c02a4fd79f060f827dfcf9b1e960b047df8dc88f8b02843b587c49fab16c43364fd38a6614b42704fd1804a01527e7c02500ad3f3616181aa9f9711541eb4fc180623f027e4cf8d1f063d2e0b58f4a9eef04e40ae44158bfe)) (q (ReplayFast.packedGroup 6 0x3fe46b584011c420fec70684031c52340467e81051b3612b42d1874b0a26110c22584cd099614f282ac4430a79414e17e88090c2d38c68168e311c5d41460868e28a0333fe46b581052031413e0f38dfca09b045c6fe504b880e07e2824c13901660aac06d50478226366a822c5d7083a07e21bac3750281410e01a87bc83f300c40fc50179ff235ac1ff8f991c513f5e0f58fd68df7175c80b45f38be61bea7b5c1391ed51e5e10b8796a0833fe46b58017003a006c6e78d9b207f07d42ec903d8556066a81dcf99204540de1499036a0731bc4719502b9ff240ac6b550378ba2060281ac5f10032116479b5033886618ca818c28105f140be7fc81111ad53f8e0188fe2a05b3fe46b586ff1bfa40ae37e9022a05304446cd5019829636ba79dc0511e7606a2808d011203238bc7fc8d6b0392077c0ea8de11bfa373c77b8033204f403c6d750139ff2404c6b550259ff235ac77b84151bfa408e08b8e28a04304146d7501f8bfe189280ec1bd1ff235ac6808cfd0bb2066c7eb8de1039a37f47fc8d6b0556366c809c1132025406e7fc8d6b021604146fe82ab1b3540667fc81e31ad5405e20583d2a02b18340db50119ff235ac8088dcf03ba070c0ec8e2f1bc237f477b8daf1ff235ac08690138e0638a27f1cff91ad60fbc1fa8fe2a0233fe46b590131bfa40440e48de0a0273fe40ef8d6aa02306f47fc8d6b03c638bc2ec8ef7033636bc155900f820a366a806cd2900ad1d8e3a2876300f9402e010821f1e39402602382c30491401e26883e68b431684243500585020e7c17c50038a421392800c5af07d13ffe01480589ffb16bc0cc4ffb86f239aa7fcc02b1ff238bc21280569ff300ac02b841f1f513f0633e8fc09fef113c7104ff190123dc27f1ce210bae07e27edc02900ad38c633e8e309faf18042ec8fcd837206dc0cd8d6d03313f2e2f2819a9f8717940cc4fc18f2638c27dfc02900a93ef600780e09f531a1c7104fa78bda07440d44f9b8ce23e5c6e2800f1f4d20862fc804b048211644104f978bf2012c3388fbd03513e5612a8f938c0e3a827c8c25510353e2e1d082f89f0f1b8424b8693017d3e1614780de89b7012426d4f838b1a1dbc3f947c5808a371c12187c49efb084c2e146c5897e1b127bdc4b307ad3de62db864e9edf071c7e44f698b0e05927b0c58702bd3d4e3ba8e349e8f18141f6414d808e0532415c04310553ce634380029e23034405f4f0f8b92185a77cc2491f060f8277ac4ad07a9295e55680e914ad3bce11f81a8800f001c0504eef8056175c1e9481d850602fa3b5c81d1b76072c6d840078ed6001a0d5c5c903551ef625987bc9d4f16140a94ea3886a01ba626cc4b189a14f2732c1571281395e03484471e093956021823f0bda06a26e6c6870cfe37326dccdb91f063712410c8211b7138ee2ee83d2906f17ec31287351ced20ae6e485f9047e2082412c839104739143df48218f921e740d4481d83c2071c6da481b8c0e06da407c60d07c9038e2a280e2901b05c47b44797805a1e5a400c5ed1039027e2f8809e8ff7012c7eb47f982e63a9a3f7c3f71fed1fb601c8f848fd700f47cb47e980963f0a360c3b90d811f9e0b48ef48fcb1c1c7874135824204d20a4c123029105f60b4817c830705a40c1417b82d205ea0c0c169030104de09081368267048409941478246051a0a2c123028906960b581a487c30ee41f041a982d606a20d3c16b034d1ca638487288e4b1c2439247238e121c8a3dfc7071cad1c5e38387168e331c1c38c47278e121c9a3c3c7bf0f0d1dee3df877a8f3f1fec3cf47cf8ff61fe23d9c7fb0f9d1d7e3d9875e8f8f1fbc3e3476d8fde1db2031c80f00c51f3640787cc8163208405847cb90421f2a3b7c82b0edd1d36415874c8f5b20dc3d647a5906e1e923d8c80d10351d9641287648e8b208c3a245ad900216b228fc7ed0a3d1ebe3f4851e8f5b1f9428f479f8fd6147a3b7c7e70a3d0cee3d7833a8ec31ec419d474d8f5a0cea104c79f041102c63b780b080c71d8403140078e9a001a3a2c745000d37262fc804b08b60f7a6e3c0451fc537160258f9a85e30fe417841bb82e606ea6dfc1711edd36f63878f5282ff173c0bf4db980963d1a6d9c5791e21184e0ed86129aeb180477c40bf825a02fa34bc70f0d2d06de0b981b6828304a40a0419d82e206720cdc1710335065e0b88196833305c40cc41b582e606d2319c7110c650a360bb828c832b05c40ca41538256054a38fc70b0e3d1ffe1b787fe87d718241f54c518ac239920fcc44f07a501761a7834905ed000e6288dbd00ba000c0fc8db3008a35d47f580549b6731446de805d009636cc0228d7503f236e472580f9035a02aa6dccc511b7a01740228d751dda07e21eec5eb07723df41ee4d9d891a13826c1c6890d3d3146001840d1d45202e3558742847707b474641ab8bda05ac40581aa83f3000c6ce8c511b72041c6c18fa518a236e46ce810f1b7e000c20b81f9009236f211ac235068208ea628c00318a237146df8dc91b8e01726e4c0031b8a36fc6288d9d009236f46e3c60d082e0fa26e2c00318a207b47ed8d9c9b8710341f44c519b3a36cc023805d18a20174206800298a33ff41f448138056103402c47978272036c007808c83f3000c02e81f91ff6105c3c9c60507d11da620b87968d8718a4327405d83f2) (ReplayFast.packedGroup 6 0x53c03d8e311ff2095c6b982a780ca07fc12a80a884fb3e5412a80f90159095e7178e310c0a01ec20c8ff91ad600740bc814f2022419c10281ff0f223e5417e82e300a200ec6d741ab9c621814811414f83563fe46b58e3100f63e446f0803d2022053c6e7801d00a21d6c76182570f260a9c6b9906704f90a9e1538fb100f50a9e0d58ff91ad638c403d8f911bc200f4808814f1b9e007402887590ce2095c3c9823d1f4e09f62058e2e84af383412b8e3100f63e446f085f903563fe46b5814f1b9e007401e901100a21d6c3ac8ec30ce23c7413481a884af053c6e785cb1c5e174481c41ab9c623fe46b583ef0f2638341fd8e2f1c6217ec82f414f9c623fe46b5814f07de1e4c70683fb1c5e17ec2ec8624829f38c40a78e0d0c0a1e4c1f685090356366c7fc8d6b006638a42f2819b055641320d5c14f1c1a38c430283ed1ff235ac0898e2909a240820a7c07b1a0233f40d58e2f0bb212e412b833b1b5e09f414e82a7006e06647a6835b029e0b8407d427d835638bc2ec827c86773fe46b5833b201d095e25c8ff91ad60cec6cd81ab1c5e176471885fb00f605c46808cfd0016066c14e82ad054e408400780bb0d2e170c318835b04ae053c05644b99ff235ac19d90591b350cee0d58e2f1c6201ec7c88de1006640fc05880b30bf23fe46b5803d202201ec0a58fed1d3a12dc1608ef883573fe46b58e3100f63e446f0803d20220cec6fe80b10222366c823814b1d3a38cc16081aa867701ec15982ab1b3640642f2807b006e06640558f511ff50ace2f2827d806e066a0cac5e5083607e2058d0611bf901ee7d481951bc23fe46b58d7b007200d403d8d7304fa02c47148f99095a38bc1598dcf003a0cec02883ef08023fdc3a5433b8eb219c43f642b3832a37847d4803504fa02c471484ad00f635cc6bd85e520ca3bd41ea844f1c1a0fbc4158e2084fb3ea40ca8de11ff235ac0e181cd03a2373c6fe903f1c5d02c603d8d731f5209f471790451c42405c058427d9ff235ac20180b1816201ec6b98fa9006a3fe46b58d7b007201440868117003a36bc6fe90491b9d091e71982b3096606741eb816b8116037a058c1951bc23fe46b58d7b0eb219c405887ed1c5d02c63ac8f2100f635cc7d481951bc235ec8228e21202e37247688e0c80f73ea401a81951bc235ec7fc8d6b016238bc0e885ed02d61ef471985c900f638a4201905280f702c47178fa9006a05ac3de8e330b9206546f085ed1ff235ac0e88d7b00be00e471884ad07aa0f442d785b10bca10ec6e7807b0f2a3d240d4407b9ff235ac00c87651d8601ec0c081311f0905ae1f7816a848b16e47f0416b832a37847fc8d6b1af602c471785ed03a2416c3ac86710fd502c66bd8ff91ad600647d48035032a37847cc8e291da238342fc83f901621074710845b1e6e070c80e8dce81633ea47cc8e291ff235ac7688e0d07f206546f085f90772175c71885fb1af6017c00c8035018205ac01c8cfb19fe0f4c21d8625037a416c3ad87590eca1d243388f2100fa01ec0d48dc509b60f841b58245048e09f425c80b106753ea67fc8d6b1b363ea482c417b852205ea7d4cd9b20263ea471744cd8bca13327d4c1951bc23fe46b581d1003635ec01c8e311caa1e6c17e8051020a044c20083fb1b5e38a47108e0d0c0a3ae20cacff91ad606547178fa91bfa3bdc6d7900f032a38bc7d48dfd1dee3f2a7e6c033207d3f2e6d78ff91ad63e648284fa9832a40ac7174edb83d6066a76cc35b0d1f1a3c14647978bca00dc7e641959f523fe46b58e310c0e06546cd8797055e41623cbcff91ad6065481342af85c606e20caced91f523fe46b581e31af638c430380391a0233f415780b3036e06e4129824d05c60ba41ad8dfd032a373c00e85cb00a21d6c7619037030238cc1478eda832b00cc158819506fe1962157ced91f523fe46b58d7b007236bc157901b0f2e005c00e8fcb1b9d1e5e7fc8d6b1af600e476c8daf055e406c0f180510eb63b0c8168dcf20ce1f9c3cb8d72a05b3b647fc8d6b1af600e47d48daf055e406c0198fcaa03738cc2e48ff91ad6078c147904f0eb63b0c8168181203540b67fc902d1ad5413e7fc8d6b00a240b600e901ba036373a76cce310c0e3fe482e8d6a855f36bc7fc8d6b1db20abc0858dfc9db300d48168ed8a08f00cc2f182b3033540b67d48e310c0e02d40db81b904a61bd417c4fa99f523f047064ff180620f427e0cfc10d0e101c7104ef588123bd27d4cff91ad6078c6bd83fb0bd6411c7148ff1003a00646e78d7320d6113c7d44ff18bd63fe46b583fb03c635ec79b845b1c42106c7f885c50b9617246e7902d1c653fc67fc8d6b07f635ec01c81e300a20bf47f850479ff235ac1fd85eb1af600e482787591e42136c6d783e1096e41b46fe82e31dae411a836cff9022e35aa835cff91ad63b1c832841b095a38846cd845b00363cda834c4dd07d9413e0de8ff91ad6014400e8117209e373a833c5cb201541962f2803707ad3c160348f04a0c7087c4b650619b5e3fe40858d6aa0bf0fbc2eb8624a0bb0fbc1fd83e91c19408e7fc8d6b07da0fa42849022a0a7414c82dc0190072014282cc1111bf93a360f38e8ca0af1344204880ea05b12ac266c03707a9132e26684cb1b5d13368168e2f1ff235ac2008e2107f638342018ebf1c51132e1f7902d1c5e))) (q (q (ReplayFast.packedGroup 6 0x328c2058792958f03b40ea85cf20161e4417e80991762005c097812b1d7a2b1c25c905b007e00f45f6908318d52b1e3788ac707f21bf401a8c1102221bfc6484ac78686088c1aa82370dfa32e40bc83430a520d4429b8ca9006a0af460484b5052e126c563508784460d0c1aa82370a7614a422b8990a103420465183ff195142061fa83f9197d41d63c98ca281db04b409780ed20ea3b54026907f8dfe07ea83ac0ed044601341a18355046e41745c2896c81db2ec41a18355046e0d4483f8301210241d401980ed0de20ae2840c1eb21014216097812b210709540565081a0fe41d45d8507f825a04bc76a8c471dee3084381810d18a541f621e8990a0f700dc0158b8081330d541a5809920f33a0c12f4c89981204446445077825a04ac0888105188e308417180fa81332ec41a18355046e417433c8098a04715c481150758222300601a8c00a0e700f42f95071976604145db409998fe317c04c802b1749026604c81d512d902665eb80170a7614a40de817f0f1a1d9c0158035174a306c64d8457199610f404c4c9b825a04a409581110226041464d8cdf187a168c07d831d02c1026629d85310a5214dc097812b157a297c03e8099015a2fe282ec12d025e3b5282cc601036d40fe12081c915152ec6096812f1daa2ec263fcc7f20b22f4a5d8d03f06860d5411b812d069604bc00a817304b641c45f3905d18fe2ec45e94c7f843e088c62d4be797ce090c11f8c7e97cf14ec29885290a6e2f9c1208bf8a0e304bc09580ac97632efc5d88bbb047e088482e506f825a04bc0b88014a0db0e241d64b85a0da06fc0ea8b84a0db310c0e48b80a07f04bc09680150b7e16ec1a58e83207e19b2835ce8304b14186096812f02e6005282fc683179d4176096812f1176005282cc2211775414e7418bb0828b03a40a250518c1a1e5a827c077026d41362c186d501f21392824c38505a20eb43d387b8a0831c44317853ca07f05d40b98258a07715143ee503981ea0052817c56f0e1204842a2876ea05b084412f4b4f8ad615bc5a7502b8efa1642814d0430281409e0438140a04b14cc29684e4a0470524810c77d0b1938ce3838e329b9718ac21c4db7891613c42504cff9e0a14f2130cd2d1b9607446db425d84c20d2412e47e58a8233fc3f2501d835a0bea80dc6bb05ed38ce7198718a03306b480bc05d04b5404e2a3876ea023125405f4fb79f6e20b2807c6611ff30e5c2bd87269ad703046b54ff78a9a1c627f1c693048d3ab604b8eac9fc3178c2ef871e9f9720d46e74fc18a9a1f927ddc69d0f79110621784409f6f1f5c2504fa987161c927c2c6290bb6193a6e7c5771b9d3d661b4869d0e2d132619d84c89e930f642704ef98af20e5c6e74e8d8cc21c9a73fc2810571395e29684569c9317741ea4e338f3e20c2718c53308ad0b4e1698e2f9eb21c92714c42f087d1ef61b487bd0e2d38863d387809c1b17841e94dfd906a1c9a6f0c491017d373e32f87269b5f08c46cdc5df033535ee0c282b69ae712342714d6b8d320ae2233c42f08cd340606082ba99ff20c43e7858899fb38f40a44cfb8c120f923e9c7d308c51fee31a82368fdb199439347dd818a04d23dece7f05351ece39387d308cd1e561a782328ec320e4244876e8e931e7c41f44cb8d7e1c92218c27b0f550cee3ee883e859b18241f442c98f6620c212bc82f0f9a110210ec2310433083c32741ab806a38ea0a8c5bd0c9d053e07286bb05f1040e0d6825881db17640cb40b183a6402a03dc5d71f6d018e718814f0206095c3c98e0d00c617e46f081ef02a202c2031cdcf09961fec3f68e3100f6095c3c98e0d0356040c0a79011012e3fe46b58cfb19fe05446d784b9016207bc6f0805102d20ee43ad87591d8619c47908f1d1b8a0f7c1f0821d04320b3416480ed0ec21d24218806282a338c403d82570f26383419d87590ce21e546bd8d9b1b9e132c3fd87ed0356040c8088ff91ad6340467e84b91ae601940568151005a175c72b87bc9b9f35ec6cd87fb04ae17448218e328677132c3f681ab067535ee081902f202637f23fdc103029e373c0fa8dfd1ff235ac8148103029e07d46fe8ff9207635aa3f6ce3100f6095c3c98e0d0206053c7fc8d6b002e007400d80192082373c6cd8d731bfa05c40f58f9900ca3f8c6f08e290ff639246d747bd89620f523cac1ab202201ec718823d04aa37843c5c5f9035112e63c5900a854f12dc05242578206188c0a741ab82063fe46b5803b007a00fc6d78de1204a3832081cff91ad6095c6e78103007600f401f8daf1bc2383474681ab1bf9040e0818e0d1f8238ba123c0b50519040e7fc8d6b0206005c00d80191b3635cc1238e2f0bd63fe46b583fb0206005c00d8d9b003235cc25c83e1100619c415342479ff235ac71783fb0bd6091a25ccff91ad638bc1fd85eb0f8e2024123c2571b9e179471790111e1e091a0b5c16b0339040e7fc8d6b1c5e0fec2f5833b0eb219c479082a707c102960a580a502050a9e25b82571b9e053c03d8ff91ad612e46d782a703ce37f40888fbb1b350a9e808807b1bc2371416081011dae0a9a25cc14f20223fe46b5810b01d637f46e281e71bc10cee8088ff900a235aa153d0191b35095e7fc8d6b1c5e095c70683fb007e40441538d7305c300743c59066854f3fe40bc814f00f60a9c718425782f2) (ReplayFast.packedGroup 6 0x141aa812d068604bc5e78b9d18ee072476a823118ae07fc8314039800a00e403c8bcf19d62e7400c807302d2103c63b81c9007a17cc3cd82fd00a20fbc04c8bf505c200d4076440f825a04bc0b98fb885c3106482d416980e6001403c8b9d179e00e46758355025a0d0c1a5812f02d2026412f8bf504860b8476a823118ae087c5f08a8a85c306f40e4901518ed05a660a840f0187044c66b4073800a01e401c8355069632b483c800500f22e7401c8ceb05c205cc5e7801706aa04b41a1812f0256177476a844d002a08c401a80730186335c1fc87c5015a2fd2061c41b099d01ce60a8c57043e07540b4803f077200641a1812906a233bc15e85d1052e402c5628a2f01861e24039874485c300e4002807919d62e745e78355025a0d0c0978c771daa08c462b81ff043e40fa03cc355025a0d0c09782e100f12e265c4826f04d226325d9c1290256057a5c4c98704ea268a03cc079002d2dd60ea81df188d01e62e985290a6e113420e81ab079e195437e807880fb3c6c03e4a5786360ae2407c1d30dfe2e223c8c01d00322eea01cc01704fa00e23b3c03f1e6a0bc2170ced5046109f61a1835520ba08c2002c01706aa04b41a1812f04fa001476a82310071001613e800507de0b845c983f30f262e3a170c00504fa0fbc20083fb20e909f613e8005181210045ba427d800a0fbc00b8355068641741188c0908060fec13e8bcb178e11340d5880e84fb078c1a183510cfa317c66f821f0bba11340d583cf183612ac68182bd19360a5c546409986aa0d2c097812b015a3ac41f44005825a04bc76a8791002e0d541a182310cfa00145eb80398bba1d9a002c79104fa078c00286110032026401c85eb007e0b840288c530eb23c845fe84b7083604b409580fd0e0230841028a568133078c04c8bb318a52f8675281fe899f12ac1e740998132133a3c8c7910d0e2f223c8c12d025e3b543c84b758cfa332a3c8c27d03c600145f080391e72419c33e8bb30f220bf43438b7519952f8600c81e30bd600fc79b82e10006116c5dbce8317c500e60f186110a7614c42948537189a0b8433e803d007200ec65a8c6b17da30ac7c88f9505c608125d9c1e305c219f401e803919be31cc8428bf296eb006482d8051007a00ec5ba8c25210a2f82407cbb3020a2dd45db44cf9d06103c1aa834306960d4412f8977134a2f9c3068ea1101e3ae426782f903ce0c7411889db04ce263a604c67d17491f1602f84610f891e36301872a84fb005c1aa812d068604bc76a82310cfa2e9431485dd0ca611343438b92800b04b4097800516e23b545c081d720ce19f47618ba5100a04bc0968ed51702075c2e58f710d0e2e3c6048b92800b078c00b8355025a0d0c094812f1daa08c40028bbb0b96007413e88051d860604147810d02262edc5d98659806a196213ec12f025a3b545dd85cb0cfa3dc43438bd7178e30245e440058bba078c3c6827d00091e36097812d1daa177433e868718be000c3b3c44d1f5d09f62e590671d961052002c01903c6087c83382e10cfa1e343c88005007e00f43b382fd00fa10ec329827d0c5232d213ec27d0c0a18246834bfd807e0f8213ec4ed0a6214dc09783ed182232142728d0717ba09f482d8bfc98233bfc395810d18792ec63148f3c974317740c14b7d8b6e194a5bac12d0256134407e44158bd2185a0cbc5dd0836060e22683d281db04b40978fc481630b1454e40798d5612d200bcbb100f2005a04cc40f0f25005e00b8037005600d463f8c5b174230640ea80990226336c0828c390162339c3f387890ce204b409581111eea03f464b82c109a20b8c6588dc518f502c600b8105187204a40958415196200fc02883f50222331c7ba8c970b460c7c0b0409997a607543ad8ec31e3a419c0bd85d119ce325c37c8cf680f32ec40158079176203b404c80b1006a060c21d85290a6e3bec37884b4816303b45d881970446005c83d803516f202c43c68767158e3a0c5ba4ac780be01f204ccbb101da065c04c841d03071a0c5ce409984460d0c1aa82370a7614a404c407986860d5411b8bb101da065c111853b0a5200ac03c809988ae41f45c9407997620264076802b032e088c00b907b02d200d45bc80b108361e4c5c783b903063a0c5ba805f00f1060e097804500922dd47e38b7c8163173c111817f030602c40eb829717122e7437c8ba880f301e45bc419780562dc2076c0ed20be03b40cb8bc71d7a1a145e4419781da02645d88683179e17ec0cb8ac707f21bf45e54ac7802e00fc028875b1d8641745dd85cf158d065e5e7834306aa08dc0de81c903aa077c5df8bbb178606e42ec831b032d2b1e63f8f1d177503b604c8bb101da2b1c6088c910d0632a67418bf4992300fc1dc8223002e017c3418037006a315c60a816903aa05fc03cc7890f1a1d143b380c300f130466048683195930263028ec8958f03b4843843d0d06330a076c22301322ec400b834306aa08dc29d81290a520d44076817902d2173c0ea900b0f121bc4563845718120ee401f84b907ea333c01a82bd181a0a5c5178ac500e6030c3a24c098a7614a422b81d50b9e402c3c687670f1205a4111801706860d5411b8c0907de304400b8129132224dc427843d00e600d43a280c318193046002807d087a41d2604c1d50b9e402c3c68767044612e4002807d087a)) (q (ReplayFast.packedGroup 6 0x3042617c34f047130ae36586d30b8530961408f8a984306141024c1b8ac640a20b5c02d02d530663848f028f2307a43c8476787f21d9a406c0351019295e3598a56982b0e547464b798ad62de20a2c57502891f761b387dc98230de46bd417b804605ea021c0431de508260b6820897af0dac5eb4bc98af62f22265c39109952b1e1b78ac68f17012c3c54c0d8a923d62604c0351de930062ec8eda97eb072c72a46c180921b02461c5df1185203e152880e8f2f17843cb4bf3806e3f0a212c4251ddd2fc601b8dbe97c70e5c720883517c52fb677c8be79e0238da5f1c57b1792051c35d80e509c92f762a0847b0b1d2f5e2a7904e97a73b1c3e08230979f03540a04a578502035c52b4bcd8af6209c720883502922f2e1218ff897930e5c3924bc786de15443ba8e45026a35ac3ff4bc38a92031c1b78134977f06b46f644cb8ae6132a5ddc57b1c8220d40a382c70e492ede2b7858c975315ac2a2858c974b2f345e5853c97433c240a34b8f8aea03a40a34b8589e616425c0c58d1e021c925bcc4ef1cb5040e1cf810296eb0d3c19f818504652dc612f806500291e561bc8795056d2b1e2a88136957700d42588e48931f0ea475348c3805e08bc0ce42d7888a114429e42d585ae0cd416a480f816a1a3a3e2c03d1f4d1e5e01a8f7a8f23182c3cb46f7825a04bc37b47658c521814335475b8b0e1d0a395c44d0c9d027e025809e8d431a8400247038c9e022432846f98192031c49d46f782e200bc00a46ed800a0d0c350c129025e00c422a808e8beb101c5d045f1880e14ea2d4ce950e3114ee2268ec68a53181433644b9868606f429484b90a76078c0ea8c56897314a425c81bd000a2e7426781d7170114a60de85290a770014267c02f099d14a625c8529101e2e02294c6ff16e9133e2ef822f033112e60de8fd10009118638182b880f717fc03d4419804a023a1a1d05d08322f4c1aa8343046604a40978031011910660388004869715ec0a442e58aa20dbc38c42e19c860eb20c1c5510e3105a6094812b02b9030e1fa9034815b113411b40998ba6189203cc5dd0056107c0c14039876e057200bca9b04e62aea002c005002e05cc01c4073881a1e4a01dc6291f5500e6096812f0056005200bce83000a0d2c1aa8259025a04bc01580ed002a16fc428866d17cd00161aa834b025e04ac01c80730076328c00b8ccb000a096c63780ad04822fc423089a8800b00e401d8b9300e612e45e4800501860d540968343025e05cc82e823100f207bc7dc809880f3000c10f8ca300f205cc09685310a6e04bc00a81691dee0b942758c2f19a6130c54941698006087c651803f06860d44646816921021bdc66782b705262a320b4c21f00a21d6c761817b02d101e60ea81df000632347e68ef7181a04146174017802e18a4002803900e6030c2fd866d06aa0d2c8358017000a00e403980c300760d541a1807905c208c203cc6290ba601e432842e18bf60b84097812d02e600545c980330131103e0e485f91e6d00ee01d840f097211c420c44b9825a04bc76a87908833103c0398419178e0fd401c8017000a030c25c85e70be217d45eb872b17b912e679b81c903aa077c5df8bbb17863f3477b90708833103c00c8039007610ec00280730186005c1aa812d068604bc76a82311fca19fc23c8c5f196a075401f8f370b5212e2207c03b0876001401c80730186005c1aa812d068604bc76a82311fca103a01dc12d025e00ec20c8ed5170110661a1835502f208c401d8b71043e005c002803900e6030c2e9812d0252133c5bc85290c5217ec7f2865100f200d420c83bf01b914a65c7812d025e2e9422c88c31f71133e1a1835502f208c45b8821f00e62e3c2678ba508b2264a267c34306aa05e41188b71043e005c002803900e6030c2e9812d025e18a42fd8fe50ca201e420c83bf08420f0c5cc8015118a126c38d8ba8883341fc312403b800a00e403980c300761bf4840403b8072001403980c3025a04bc01d8bc7083207542674419825a04bc20c84cf9daa2eea20cc03f002e174c1aa834302f2007411880510eb23c8433f8bd70c52194403c8bbf1b92414a01dc03b08320d0c1aa8179046226441a1835502f208c4096812f099e213400a44cf86860d540bc82310786263a20cc039000a01cc06180170a760d5409683430a6214a429b812f20ba08c46268419170a05cc83b8c010029106601f80190ba640d40288c5f0eb218a479086a0807700e40028073018604b4097821f00761d6479084191daa14ec29885290a6e3134623803f099e07bc77b82e518421b04632441980761d64790821f042e00e400b800500e6030c2e981df083240d482e8c5f0c521a863288079099f310c6e48bb680f30d4429b80791e79106610f812d025e3b54625403b843e00e400280730186106401f803d007631ac6258c2b20de3bdc0198c88883300641398050818704b40978bcf0186087c20c40c3979e2e746618cad025a04bc06184199daa315a061c0c3007e0fd400c81d500a21d6c3b28ac71951030e01f83f5003204b40978ed518ae075425c85a908e23cda039c00500e63b445ce812f025a05cc00a8035182a041461a905701850b860b982e0881f19fc5d242e18ba60d4429b86290b861be4376869682d300d46064099981a044464640798d421b9c34b40739da2) (ReplayFast.packedGroup 6 0x193a065c3670196435a888c00f015143be36690eea21f0efc243510d8c6a08d2218c38d0861442e0448230a2131a5424a828ca1bb0e6c1b990dca20f0e2c87a50bb872e42ea882c28905ed3f160d6839f1f89440e0d6839f1cf942c61c590b0892f125c34b504984f64122880c3a50b7616fc33590ae885307f421481faa0930c0c82450ff8e1e0a2c1ad50fd8b7616fc33550fb801e002c04750e9801e023a756ce41106a3ab23dec69d0a9203243de47298ae61ca2728ce510ffe030487450f986d2312a87bd0d71cea303263bc36f18ed43d6188907b0fb931de41c8841219e31da3d1c17102e607f2065c0cb0f4543ce0c3808904693d6e0758f5aa1e30a1c17c50ef8a063d3a876c65b04c53c0e1d18f028bff17fc2e1508187424202875c6230405405e1cf81ad063a43ac3c2883f17923fe435d865b202d43ae18e83970af60d2c0a3809701ca439e8738102a1d31a6484450e7869e2efa84dd09b0eed433e1b790cea1cb1244247828ca1c706b402e901d0296040a7adc3910d7e3d6c26550e18bb2066a86fce41106a053c1a78eaca1bb082c73988390efe3ab286dc5d904691abe35786a30ccd43662a887dca1af0d9c2a580cb02693eee2a880cb1f7543563ba87b721a70e141d64e7386de15443ba8e451ce53ab61cb8eac98b70e3c62d4e73958e39cc38c50d18722373a867c7751c8a394414a87fea19b09ec2a880c50fba1e8e3d1829aa1971abc2e150c983ae075469f50c7805e00b415a4c858716373a333c66719094316303866aa157025485550c3857200cc15b4bbb87222eec3b950c18af60e5c0a350bf86fa1adc2ae871e86970e5c1a550bda15600a415a50bb875a390c7a150b987c610aa85bc21101023a8a680c6991a0142d632d809704b942ce2ed86508327034c0c982baa1633b2c39350af82ea05cc12d4e219c420b4267ecff9072e15ec67e50ad9ea2097a855c2b50bc606627c5cf8b1e851ca635f8728a1530a0435886a518793e7e3888f9ea0bf20d482f8709071e048c720883506960b2c04b87ab040e097a853c0f3002942962ad908885970e442bd8bc90596051a651c70f19453b4e2ad8ed29af7158c1bd8d7aa1473f647e88140a143123425a85010f81427e24a853c9a071adc681509d8f02426e3b8811aa1331cdc0b250978d3203046db4f5987423d6284ac5730d7e132c278848b01d61322849c6b31a054236359855f211942464138718829f15ec1cb8e41106a053a2f1c2b50bc60ae2847c3a105ed317e1408c5e9873035c68182bb050a30e25d0c57509e22e82846c0d72111334e15b85df19a5422e75081fc831b063415b50898a06391a843c58302a5421636782f8a10739343ff50818b0603e40a9507f8eaa20fa692cd2f1a4a076c69a507d80fe005283dce61075941e61058232a0e3152c838507781e63d323d9c5770f6541d62a5836320e3031c09a506f869e0a8c119504f86f20a74827506b86f2063c7b2506786f2063c7e34ec98d760394764506383be078c0e48dd2a0bf196c7fc505b86de394282bc4930d921a9466d50538e02139a5d0c48b17413af61cb857b1d7a3fe27e5c3911f953f161cb8fc49e6f0dbc79b4eb186de1544758504f84520d6a81fcb8b03c22e7a81ac6f10575314e2af8c52a0531e1441f8bc881e315d41cb84cb01e23af2805c2a106b53fde0c782ba9fcb0de40c780d305693f5614086cf05ed3a9e1b78ea69f9b1e9c16a4fc7804a08c27e2c20b04b239f404b865b1f160d2a7e1c1910f293ee612f82590c0e06e27d7c3ef0c2d3eae7b181fc9f4f3e9415d4f95804e0aea7c5ce3d1ff13bce1d38ef29efb15cc60a4f7b874a394a7b2c0850461396e2788e5a9eb31b5407c82f8991b157c6464f438af63c4a21ec54d087a1c6277ac2811d1a35b43878ef49e730e1418583ac9e6f39443ff8cb1818232c279acf430d3d3c6e2c283a90ff13c261b287169e071b743964eff83d2096277ac2811ada0e7c3888c3c8cd319a477e4ef38cd2199c6634eef8c8e1c7a76dc71b05753b5632d86bb19211fb62bb87ec9da306b417b4ecb98ee2102764cbc91d7b38f40a3414f9792053c0a34eb982ee332a741c38b1d053ab67fc8ead06953ac638c8e75158d395e2908e569d4f39143ba83790aa22f1c56387190ff70d3c03887fa9d2b1c44107835a9d1b0de40c886b1056d3a0e4138833177631da65cc08b197139560388ee29b9304b41418e529ad715441b78d6b026936fe30f86b10e0935ee06990269ad739d43ff4cff827e022c67f4d07819a034c00a4d0386f63d9267bc629046533be1bc834f054208c2675c5af1fa90d561a7834106aa32a2673c34f06820ada66fc0a30029336e142869699a70adc15c80330331333e20d8456903f1b3440f4ccb85060052663c3791ca639b414285c29973158c0a04cb5899e0af2658c699057932b60dc825a995339b47be835a99470a141ad4c2f985e0af264dc2e11e25325e01883d68d231a442e14c578ab6315a648c58507521cb2646c0d7028132261b28c4a990b19a42e14c7f853a08e263dc20f206531de3ab83ac98e70e240a44c6f86fe022c11b4c6b86fe31960458e6a98bf0e841ad4c5b81e215d40a34c5782ce314e1bc80d701160502625c6391fed311e0c682049887082c71c4c3d8b8630ac0d982f6987306342e14c358502)))) (q (q (q (ReplayFast.packedGroup 6 0x19c40398db9239e31b40228be8a39f2fd40258bee9b730d4c1a68db8a39731c40258ca480e701cc1a9834d03d207cc6dcc2f71c9501ce03981e903e6105433880291b722fd45ff82c517d536e63438c710826015a039c353069a07a40f982f7082a19c438883570e1a01cc12c89a11b722fd412087c717f536e6388870d17d2090c3e38c8080e70d4c1a681e903e60bdc1ab8ec500e6096a3e3c6050ce5105640181f303d207dc01481bd069a0d4c20a8c9518f217d4657804b23961aec7e487e9058a3d2c17b8cd9186e36e43cd87c71e8a12dc080814b17ee116c6628427884e015a8e5c1f703d206f40f98803082a17d46578cf32396473c8e8c603238d473e63c85f9009606a43cd87c71e8a32541ab834d06a6096c676809f10422fdc66280ab02960bd461b84bd058633642138afaa39b3bb412c51cb83ee33cc0f48c790e221c3411e824119da47263018672a38f1c4438781710bca170a2fac1f703d207cc2fa51c5847a19ca2facc79192a1c441ab85390e1e0d64297834d0a4e0d4c0b885e5081a20a42e18cf305ee1814162825b19da090457d441580521c443878171082a17942e186050d0619f43438cf50bea33328e0c68318f9105620a91c49e2b17ac2f68c6c882b00a4388870f02e217942e185e70c0610543418c7d00f23c3e3438c70882b3c3c20a86830d0e3c547e48cb300f2329278ac06300f2335220acca1082a171c34391c09e1f1a0c7878f150d0e46fa78ac4231e2a0f4c67c844d0d0e33428e2c67d0d0633d403c91c38d0e33328e0cc9900f2323a8dfccdd00f233028ded1bb0cfa2fea8ddcf210ce22fd46408dc718d946e62f08e46a36f11ec31c85a8a36b18f431d8a00a3670a84123509b818e426c83851b18cc230628d7c36d0c7616a2779c70d1de5451e2b88543228d46b61b98e72a33b031c82d8e89233946ae0738f13060e42728d4c3791ca63a5433651a78866115a8d2c6d501f5468e00c81c900a13d162fc8f44a3430a5c6c4519f9c8a0b928cec4ef17513b2e7658fa8a33715f46b949eb88fa27aa8ccc0e7071e07628b8c5590281391e2a984ff1c8d30be1bc8185185d31fe1bc834f18fd3fd62ee864f0e223fd27d0d05b1f42051a7adc27b1eb5459e3569170a2c715148b191670a7e251c8cc893f0d56314413a8936a3331cf48b3519787564542780cf010b2140ce32090328d6b191c35a871e9f6f303434e8fb6a32b0e545c0503b863a438a7eac31b1fa91fb61ca87ec94af0dec52b449786ce40ea145c28b092d2dc68578b709c670d9471945a98a8616a28c4c37b1a0e3ae415e50ff86c646227e1c12d21fd17562ea8fc2a3271b542704bcd870e2f326fec56f1bfa16328c8c34d0a79463e82182b4a31b0db438b518b86d604da8c4d07b026d45862eb9160a30f1dd45e151858bc20f5a8c1cf1313b1460625582b8a2ff15bc2b8896a9e4b15c4792517d87122e3a8bdcfc1131945e60f2858ea2ef18342e1477d88aa1df28bac4fb09e627c289fc4fb227d376627b897c8fab1f542704dd783ba070c6eb4633842a18ca699cdd91ab6072c69943e58b5e0f928b9c5330a4a12d28b8c37d0e3d37f66fe87f0a2df15bc7d44091801e002c048516d837e0754698515d82e245728b5c5650e3d45a61c58c18a2cf150c2a2894ca2cb0d3c1408cac991b0dec6464f1189223c428b1c5450a82250a62fc12b18bd40fe81f81df03c632528b0c03107a9457e1b18136a2bb05d411940bf86f6341c75c80bea2b7150429f89faa28b45144a94df19be2077c0f08d5a9be334f40f18df0a0df453c4ee4dd98392078c6ec4e2f8bae0f5216cce2f05b12dae27b84f316d529262a285410a7e2922831c37920dd34fe27b8962970315bc5c04d2fa0c634fc0e581e11a5d34fe8318d35038e34fa8acc37b1d720ae415b81711a0d455e0b88173040140860b89020a2ab2144133884c9e230a0c78851538a8615045004a538a86151429f8a52a04305cc0fd4db18eea2f5a692cdff1c1e0fec6a84c978bba0f3a3bec5dd192d07963be814683b315c48108146839f07640e78db1038a077469241cf83b207940e78d249b63349c0e88db083b3454c8aa81c103b234928aacdd3038634fa8a9cdbb1b6a073469551518b0e059a8a7c9a704ce26428a6c5430a8229fa6eec37b0252332e7368ccb06b508fe121823f1bb9452e4aa895b04d625428a4ce451f81451e2c7877d029145167e08968a287150c2a0853f16c102fe0a080150a4602fa8a0c315061625ca89fc4f713dd44f61b083651335432e2b584c48d471a8c86542ed82560bb40a9418386de1dd47228ac7030601c4886513b8f0a3d0a89ccc151ce2312a5f1c48d17c544c6738871885db0bb41ad4f65830e3d92176c2ed226144de0128f568d231a4429e513582ee004c07e82fea2670a341ad513181721a4e349828c99730dfc65c512f81f23f725e7c55f06fe02145e7512d838a354a394c3910e5144ae2c18f4ea1bf0e7c86f40cb84f6032a894c35f0535449e1d58164a24b00cc1185123850e2efa890c3650e31447e364849309c120a6304882896770e3c1cb8b3aa23b16bc2ef908a977f0c845df4fbd80123ef288dc08502813b261cf81ad072e15ec5df8ec905ed446673b86c2a217061c885511787020d6a88ac32105ed443e2ad910f08ad444e11886290bbe) (ReplayFast.packedGroup 6 0xfc028801900360a9c07280ff035202cc5f78195181d0a9e1538bdf0d822ee2153c2a70d8233940ca8cd4854f30cc0ca8c3083532ed476b8bb8834f0124388870f0bca3cf40f3867d1939065e387870d0c160bcc3704049809206a40cb8c6d238e18140d34197809206a47878049037a2ffc0d48043170e065c63a83fb07b2471c2f38357069a0a9c00c801b17823014227879719061fbc4018f2117fa0bc426d84b7190e309c30182e704b602948de42a7809206f40d48043170e065c63a91c70ece321c30181a78cfa32020cbc68718e2106c29d91c0809306a45ff8043032e0c9c0d38b9100923ccc1fb8b950fd22e6a024c197008606a40de82ab100619c40d38b91009617cc5d3878b047a105c3018baf057e2dfc2f68bf516ee01241608f21054e3d1220bc7110e1a19ca0d3c417032e010c5d3867d035101260d38dc5047a09045c88049174d1e6e388870b0d0e1a0c5ca872b17450aae0cb80430bca06a42f681bd0e221c2c1558f8117461a1c327844d17290aae0cb804303520fbc1554657972a0ff45cd42ab8d0e1a0c5ca853b1745065e5ff81a9032e1e6c17e867110060aac1fd86f5007a06f48d186830f8a1fbc5ed8657118633e23e2c1a917fe06f47b885c90d0e338c32b87e919a10aae0cb8671100606a45ff81bd0fd60aac3e291c6855711b415586f50b8d0aae37a85ed05563ebc29d42ab8556101c415c68319650aae2f28357068a149c29a84cd03f212d411b82aa8fd706a45ff91c70f8a0c9c3f447c58d0e329430284278cfa33320cbc03d03522ffc0de819707de100420183fb084e0c9c2f987c50fd31e745f847c5999a1e4c652479d806e0d5c1a2879c8b8f171c2e48cf919a217c465d44278be6109a0cbc03d035206f42f9819723861f140d446578bca1c4438582ad030a33e45ed84550cad065e0de81a917ea00f42f981971006202417e91a30eb21f163e2823d0e1a19ba3acc5e517f62f6482580651f2e32da0cbc1bd007a17cc8e385e5006e06a45ff81f50e2214e41ac852f0a4e05c434187590c0620a467a8cb7032e33843f786e51a091d66341803d0be6471c3f486050eb11fa68e3860f0be233d23acd1c70f8a08f4386866f0c1d027e63c803d19da17cc3cd82fd23462f442f2904b013e32ba155c2ab17e106a65ff81f518f2010c5cf8357068a0c9c0d48c370eb200dc5f88c7d195e0fe41fa8cd9198a1e760ca8197046d1d6619381f5037a2fc463e8caf0fd21bac67941a997fe0c8419381f500862e7c0de81a8813f31e401e8357069a096c67685f3013e1e6c5fb82fd23463ec45e841a997e21bac63c8c7d195e00dc01e8357068a33cc0d48bd1046e00643b38cd9032e33141fa91a310561d645fb8f211e8a12dc79341a998fa32bc8e385e7006e00f40b88db9032a336417887c90f3a1fac0d48bf7047a3b126dcccc507ea20ac5fb8065002a02cc60b801b0ece1c0466c4c7da38e18146768c7d17a208bc33c8ce898fb471c3028ced06ae0d1403882370be2310633f8cc497ff010c5ff8202882b32bc0de805107de0fe408884cd082a3362616c11719b12ffe30d91c68bff1c4438785fe97f3045c6714bef822e04446094beb822a2dea5f4c11718e91f1e08b8caa8ed30fec01e870d100619c479081a907c208f425b866f193a027c7cd8bea8c131fbc33d8c93191e19d40cb8c988bf3460426645f598e231b42f88c7c884f32ac67084178c0a471a20ac4ad182d092666c83fb1735069616282cf185101ce2f28c0880931c4438687c68087010c1f78fda808707dc0248043034a32ba021c04903ee06f420a867103e632540f48c7900e630dc790870d009617e43c58dc51e8a17cc021823d05822ffc25b8f7f19d9069602485f480e71c44386804720120b0c2f985e7034a47146764049882a3c8433881f303d206f4388834d0e1a0d4c03982f5009217b420b82490e1e14bc38685351852109c62091cf185a138c02586e10be6180c61f4427986614bc29a86bb058a3f2427281a7185a09047a38c3e882f17b42138c290c1231041628dc5034e30b412084170f2630fa304c70d0ed230b4025878b1e8a17cc11e84b71efe30fa213c5ed0e221c34124c04720120afc0d485f3193a328411e91c8809307a41a9834d03e601cc17a84151e4200a4387870d184e092478a8c6d09b601243608c7507c20f7c64384b70dc2180c6408459084e31c2124c07303d2309c0f98c690052092420b80568493043c63a407380e6179c8e34073837a1054338870f0e1a01cc5f48bf50352092411e82c117fe2fbc30484df0dc12fbe79081bd0ce217cc12482c1035208f45fa85390e1e14bc293870d0a6a2fbc37086031d8a2fe25f7c4b707c23b145f74bff858207cc5ff8ec517d52ffe0de84150ce23d2c7628bfe97d301cc0f484151e4236e463683e1096e2fa48e8871106ae0d343868603239a19ca5f4d1bb1dda2fa28e8c1e918da10547908c871f1a31d42118fda9b7307a40f98c6900520d341a991cf05ee471c6dc8c05081a0f9c268811518e936e676b83e300ad01ce0398db9239f18248e34db980e607a420a86710e221c346dc804b239e47448ea8241239232da8eac1bd034e0b0476251d186ae0d348e8825a9b7307a40398357069a36e412d86030e22474e386866a9b7331b40228ec117d101ce0f481f3082a)) (q (ReplayFast.packedGroup 6 0x107e1b39106883b15f4271441b87363cc2207c75d093d0dd62c0853c85fb15c41c7917885cf1f3c5ee41a98352416a16fc16d02de1d3216dc37105020c5c5e342ada30e1fca155c38b075907461b787751c8a10f456341a99cea0b920cac699018235aa056c0711d61029616f82da813f16bc5be407386da18ec2a1871880970dd40b240499c1a12d201fc44d0bb60f3c25784a70e363fd42cb8480803700dc00c906120a100663878711035217948e38019009600fc6608073191e006c24c8049198a027c79e8426813f027c27481171729027e63881e1194a3f2433e8cd50c063332024c03f003201cc647804b1982471c0d481950bfa18046528cd51ede31c200dc03f003201cc647804b1982471c297834d06a614d400d8cc5032a17f430084e105ee043c08a8c311dae303a00dc03f003201cc647804b1982006c0249047022a303a024c019007e06a48e3801b05660a3c0258cc100923342039c04b003200fc660801b05660a3c8e385e503520ab41788cd1181e126c0398cc50093172421386050c0e180c65291cb00923352039c04b00360acc15685e505e2149c29a84b5099a18648e3403f814a027c039801b007e411c0258bef17d5027e039801b056600fc1569047180e027c052c01b083e016a04fc113171501ce01f801b05661acc025801b056600fc1568c93208e133420f8bef173500fe00d8bf3009600fc2f282f10a4e14d425a8072807f006c5f9803f00e741942278357068a02b2028c60b0e0900fe02591c70bce006c159828f006e06a424c8073083e10742038051171632546498c9f1916172401f80491942180c3058c9d18d2074430488031e421da426d8c2880a3471c052860b0c0601cc20e841f035240fc028809f173d0146039841f083a40fc8e380a50c16180c20385e70bca06a422c8051100619c41558c6d20e632da155c1a9100600fc40482fd0ce2012c8dd82ab1902468c3ac42ab8be62fa2052c073083a006c159804b1dc101ce00d834517e614ec1ab85e50555012e00d82b3068a0d4c380804b08360292025c0730032012c66240738e02006c159834506a610847cc85f8809700643798cd10b921c0400c8c8f238e006c15981a9068a0d4c34c82b900e6329433e8ccd0c0e180c638804b19a90b161b78e6305c9049e65b8d0909763382061c1cb03c231a2024c6891f1a1f0c34f4019824e006201ecbaf058a012200cc019238e1a1c1738caf0bf619fc65b401987b211b48e3801b05661794388870f0a4e14d400c86011e7a00f4207842b099a030c81f82ad09a5103e01e91c700321c4438785e51e7a1804380903f01871a1c342801b19d233b426780c317a100f600c91c70c021a1c5cf4019a38e179400c879b0cfe2e7c2fd8ba680331a148e381a900361a1c33f803d19da33d464085c70bfa133c2f68d090032103c3b3847719c2108422d84cc807b471c2f381a900361c342fd8ce918f2133c5e88019103200f22f6c82117b1171e0e48c8089a70bc425a44ab8d0e33a20e6cc8b069a0d4c2fe8601197a0734636403d839200f479d44618d0a33a222dc50f0a1a2aba22cc67d174d049e014801b00a9049609281270e891056385870d076e169c3a141cd85ee073478f404b80962002178c03320790afe331866116a506a61f78ec707de133420a82f1003600cc2ec819903520afc1f78357068a3e6420b853b089e08da20bc417172232941ff8caa882f105c5ca83f11735105e1fa83f919811056178801b05660d1429383530a6a1acc23084b485e310540d482bf173e32bc1fc83f504920bc46624415857e06a41ef841517220fdc1788b9a882b0afc0d483df07f6100c1788caa87bf3ccc5ca83fb194906a61f781a885e3006c3ce8bf2858332ac66c83f3237d0afe1f782bf03520b0215fc2bf05cf065400d8c7d17e50afe1f7840108060b9c30a83d900361c4429c83590a5e149c0b885e50566471c26682a710520a3c302849905e219f46668ce11a1212ac68286890d3e204433882bf1d7e30fa178c5f50cea3202173c3d907de006c15984cd0d66171a160d1c70c0a2e9c1f78195173e19ec5ca801b17e617941ab83450be20aae0fc823680932e9c5c38357069a096c0e580488353006c7ff419582e217642ff404984822a62021c6831991006e0d48043003601240f381710bca0a9c6458ca5032a1f1a153c7110e1e45da0d4c6850d0e01240f5870f19d219fc2ef8bb119d9010e00d804903d6010c388870f02e22e7c5c8860d0b86177c3418ba28037010c00d804903d62e7c388870d0cfa43145d341a789a6065a0cac04903ce0d141a9841b0329029605284cc832b065426640a5895a460200dc04903ce07ac1a28353003602941f783f907ea133466c8cc5032b12ac25682b90fd1029602481eb0036079c64a803f07b21c4438785e51e7a33b405287c90ebe069c00c8bd1185a065462040a5803601240f591c70c1633cc388870f0bca3cf467681b1035e179c5fe8dc70d8212dc5fb80a5186d069e02481eb03ce105464a401b809206f4388870f0bd60fec2f28f3d00360146388870b1f021a1c33e8ccd0e5633d200dc1a70092471c30581b1035e1c4438785e51e7a06f41fd85eb10063c845fe84b710120bf40288117003501461fd85eb007e200c79083df17fa12dc22c845b02162fec0528c3e8037) (ReplayFast.packedGroup 6 0x12ec25e8c67032e308a000c043002e00fc03c817300321c4438783450a5e1c341a985350b9605ec2f090430b860ad42f3860b0c2e13844028ec300022a845938b21030206c40118b170d7e307a000c0170b96010c01f80790e1e1c440b9817b0bc2170c2f38617100e1f8c4018f21100a3b0c385801906a60d1482182b50d72126429a852f0c16138434c814d0e1a05f40bf8f8d097600045568b5716aa0f7427e87e7035e150c8c68b09104e20d43f6417f99160a44605417d834e32820bdc017008600fc0b986110e221c3c0bd85dd00a2170a0bdc043002e172c01f814d00f218440bd8c99196633e42f58f71052620144018ec31e421c140c084db000230ec1f084b7032d05ee00c8353068a010c15b80170b96053403c817b039a0a542f58f71006a20144018ec31e4205fc26d817d178a30a40edc0b31f1105f6149811700ae2eaa0bdc01906a60d1402182b700f205ec3f78ac282f701e4385863b1649053603c80170086006429c852f0a4e14d462a8c930b96076c0a68cab1ee2201476186131826410c67182bf206e05f40108ba50f82088466e414d9d4a00fa058caa1181a2aaa03cc017007e01e475286111956092434182c080f3100c1fb83fd1d4a2e446528079105500fe00b8611008600641ab8359068a0d4c06182c70402105c32b814d02f602c41f58b8317561784821803f03f20ad45bd8ba316e608e416143eb80320d5c29c8359068a14bc29383530a6a100c62a8ce30bc2410c01f81f9056a304c66e8239174a0b0e1488225151905ee6498403171505365c3840318e902c600c8353068a1a6415b86110402030c1a680b117062e6c14983f702f62e441f582f516fe0b0c54e40b180320d4c1a28699056e030c20183fb18aa32ac00e82bf206e02c43c483eb0ce205346194417802e18440218019058e0804061834506a6105c15b8aa1052a28bc5de8a8f15160a4c5cf4a8b8032312411086871932323c22681aa945f327c5fc8baa882f005c308804300320b1c100870d01862acc1a9834d0dc60bdc55383910d32105c5548bbd04ea2a3a312c7571e71105e3868ab30e162ac400b83450e822abc2a1841700e63c8c54786350fdd105e2b78827106220d43e787270cf6163a163c017008600ac00c861103fa016215fcc930526338a0e6ccbb0526322a0e0c2c7184d02c61a9834d05ee324c63a80b119c905ee5d7801917062e2c1a68353170e0bdc058c1c10161049e01a8e2e802f05ec7f486fd0086175c3878711145e005c2dd8624802f1c3c3888a2f1fe61b9c38585ff0b862ef45658bbd06ae0d34300825b0a6a14bc270870f0e2228bc3868ba7002e105c8228223039a2a5c5458a930cc2049a0e6c01903aa077c62440178c020d5c1a6825b174e1c3c3888a2f0e1a005c0e682bf15b928be8108a2e973f2e0c08b8c54959b0c2c85d429580322b346248c63052a300a566cf2d05260a5c6034acb8ba61942564c1d3037e31a2517c61b1fcd1e3e37882b6843f1d040af41a78032319c1488c1e82f7010c00c834506a632545cf8c2d03fa310463082b51f9e305c00c8c5903a60d5c29c83450a5e149c385870d0a6a2f441188eb3043e05ec5658acd145e1e3c08a8107018e154440a8cd9186e16940d38ac919e615bc2c687f31c8a1ffc2e88d8298c33e945cf4c41973e006462c8c9505223e9460b4c2d80b62e7e00c8c59192a074c1a28353040a2e7c15b8cf10526006462c8bbd151a088410f8c40973f2e7c64a86f3185931065e887c119d1105600c81d703963112021c415008530fe00e8f1c8caf195c200840319812f568a487b688c3075c0df8c7880871bfc61f846100861a1c230cc3f08c23312111c01917aa088c62e4bd58442087c5ea4c3f977a1c4438585dd0ca12ef600c8357068a08c43e087ee8447088c5de4ba7974e19e45d14c31837e07545c34add80320d5c1a282330a6a14bc2708ba719c2049c61883f915b930c600c8c61044233d2607c3110f85301611b823300ca3a625ffc39f050235b46e4812f04fa431c00a4bfd869e0d0415a4bfb8bbe2ec25fbc7ed1c7a36ca5fac6f318a12fbe35d8b7897d71fcc72286790e312fa63f98bb697bf3d4c3f945f986be17e25edc6d50f390aae1b182aa97b30e5c5c784f320552e561cc8b94978315bc60a4bb9872a46c25dac39b1cf92e5618b903096fb0e5c5c74b77876e08123b5c76b03a6075c0df8dd286d70dac8384a999c3e19f470c49eb9c8a01ca461c74f0e311fbe1ab87ee905345b4001482183aa06fc0eb8d34903303840a048118ade1c8a404c391183120068988ff88fef193c83c47ef803208ca3f5c3971bf91fa61b58223026d1f2600c8357068a08ca3e3c1111b011f161af831121a519ce2a286728f8745f4721906c8f3b0c8480e479b8a8646623c5c58721311da62c391268ecf1ba4648475f88f627aa3acc7cd0fed1d3627980e903b11d1678683ac8e5736c43f946c188de163a33ac7530fee162a339c58b0c133a2424b45fda2fa03a484e45f986220eb22fac6bb2061110623884408be70e0c0a044d386e2134a2f8c6ad0bdb0df415c45c985020e8c84245c79cc204d2269c281062e0ae2267c3651e7112be140831707320bd2253c327030a0aea24dce890b2112061ca8dfc88b70e2c5c044598fe63914606444f87463f52210c1f70335))) (q (q (ReplayFast.packedGroup 6 0x6fe0b98d8702e236141888d8f064206fc45b82bf1171195e44290d711f118de355908886cf0d9c87a42d389c2138c35d80e505a5185e41987570bf1184e2c090ee8c070c1c18588cc8bd70034009817702e20adc15a86b301b914de094870b070639b2298c3e909cd032e18180ca88cf11c4233441b8dba16046de86671df90d4623e847713d9063e0d68ede80a346d44c88639133500b6028827d06e20d4401686f7056905f6298853709c216945d9405182fa0e6c105837100a2063c71c802f0836020c665441b841605f46b680510736394c0c78b751c7200bc831841b00fe456210fc21f1a3e36840888d7e843f087c689810b1b11087e08381051a75063e0c7858700a20e6c0be8e5304160dc4651802d1b9208bc15d85db0322087c5b8808920ce176c1cd871b0de2193c61085b722c9087e11782bb0bb61c6c7368dc90c521c0c3278cdf0116057a0c8c25f176209620c7c051005a063c0c8822f1db506461cd8371031e01440be8d6d1ca6082c71c8b7520c61c7c0178c510aca106a0c7c051073605f46b68dc90416063c71c8191005e2dc4779874113aa287c10f8a0921a2055441f913b12cd106e7ab8fb8843f28744ea8a1f1412252c86891ad1071063e028839b04160dc40be818f01060224665418f805a014411782bb0bb60e6c0be8e530416372432785b70c5245945b890670de23082028c17d1ada082c72f839b1f72087c0dc85b71ff60dc411885df1cda106c02885a5031e372466f802d02be32e40a085650c9d087e1cd83710416397c118818f02fa35b47dc8e6d1ff6106c0288dc919be2ed4314821e8837063c2ef839b1fae2ed431485fb198d01460be839b06e2082c1188e5f1ada394c151841b00a206e220dc17d07360dc410582311ca60a8c7fd8bb50f1a1c1210fc371005a3fec10582310bbe169410f864f0e3a05040af421f8b4a078665c815e805b082c0be8371073600b4677827d06b500b60be839b04160dc409c802d1c720a841ad812b043d00b620d839b041600b40be8dc916e21cdc73b41d383a617ac0f081df1a5517ae0e98dbb03c6349a0e9c1d32191106e1cd817d0c6a1bb472982a504160dc46518e6d005a37245b886290272331c79e86030bf6106c66f87050b4a057a0bec37106ae00640be87ef04621df41b8835300321acc15b417d86e20d4c00c82b5056e1c441ab870f073617ac0be825f04b21ac479e45eb86a60dc400c82b70d320ad4388870b0de242cc35882230c2617ac069861300aa40fc4b6461380321c4438781fd0f4606bc2e145eb81821c2c2f58fd9207d17ae54a8d6b1455179e12f90af19bd171e0fe876b115d0b8617081468b8b193463745b98e0e15243b745a1842640ca27ec61b0401136e279858c895b15ac0e044a1892a03d4272443f801e4562213c6db0dae170a210c4f31751105e1c1856501aa409a1fdc56f0a7e1d3c60643eb8eba12821f0c38b0bf10f7e10582591cd62fec11843dd86c6171c15542f38eea391472842d98cb212d2163ce410b250b0e21782c18b1e1d6421f42bf87160a461af855121e909fe3ba8e4520b6396438b4249a0f641c2114c0e917410886114822d06b507e62db831b050216e42d78c3c83cb18a430285c2839b1a3477886b8838314fc2c641a79c9a133a0d2c48b0ad6131a0cbc57d1b3905ee2b881e50b150536018877d07ae178438f40c38c5601a421c40b187d216dc21c404580521082021c1a5038231a201ec0191942319c1498d0a802f12b476e400180021ba40588043002e0114308801903fa030c0a6805b07be1e4c01e8401084d00f600c861103fa0d4c1a682f7007a2e2a0a6cc710802016c5c340c38b420002058c045002e1844021801903fa010c00b8045018600040cb870d0086005c02280c315661c2c558800109da00641a2834d06a6150c2b7858d0fe21fcc41a8e45029a1aec17b8aa709962ab43798503056e02c20a6c70d0086005c02280c3156615bc00084ed0e162ac42a1858d0fe220d40a68357069a465439190ed153505363868043002e01140618611003205ec1008ab30e162ac400084ed06ae0d140a68231151e088c1b6863502fe065e2d28aae82ff150c2b788c2829b05340218017008a030c308801902f608043868ab30e162ac400084ed0b4a04e40be8aaf145a060c2a18be882fb00b47b5414d802e18440228043003205ec10080c300020d141a9814c82f7010c00b8045018600043088019068a0d4c0fe8fef029b0ad455086f3052901e62a48fb6808b005c308804300023a947f4903f008a16841ef8976808b010c00b861100323fa4102403f80560f42000c001002e010c00c81e103ae3122000c03f1d4a053403c803f02e6005c308804300321c4429c870f0a5e149c29a8001189a17ac0bd817d02fe182c2e1868b0b8a0a547b8803510063c8426d83e11846011403382f301662f9466f8e9c82ff0064624870520860454601417d807e053400085350a7200642978527189a05ec021801700f218441a2835302fa1aec2708b21231e1c120bec03f029a000429a8539003214bc2938c4d02f6005c2f583b9008601e40b9819f0e221c3c1a2870b0e1a0d4c633860b0b861a2c2e285dd056e3dc41ee8c5d11a22c945938b21100615dc27186d501ca019c58b907907222b0c16c863704fe1d1a0bdc019096e) (ReplayFast.packedGroup 6 0x9860028e9683bb00142e14015800a0052023c0471f3907162be83ec83871b34648405f84c2017c6ef81c31ac5017e0ee81c51a6d008602f80208f23123427f84e48f1f157c74b908886ab27944ea835513851dde7ef87d48ac3158438f475d81460054853912285df080c01481fc85d30bbc174835a82e305c400a82111e9a3ff40db40078082017c0034759850e4042178c5e505e11b2e365828905f11d1e246904c8e8b0e0c8b54723801603fa07ec0fd092d1c760728ebc8e071dfc7208e450fe24484342858e8b270d8c3da87b71c821dd42c9810902691bde6c581051a791bb60a187688b770c6c2dd41a589de0692110c01904411ad61af8c0e8d4304ac7bd4637860e3d6a2e4c0190f21157600c8fd68943157431b419789fe065a224c583094110fe005843e86930c6c2e442a78ac21ad2065c3490195030e22480c2808b1764022417382e60a9a338c64518f5196600c8c44855300645c1413b855204ec06f45d5810a41f22dfc12919fd16ee1cf90a88b6b0d1c8b2435586be4122182c5d322390a6e00c904e82ef0c6c77a41758ba61752065c35706a9010e1448696807b1f040ed40138a86260a008c7450b190016182817502ee00141b9915d0c6a1bb400883b1001900461b9915d02ea05c4118867110ea05d40b88373046201c48ae86351d62210a002c00510b609bc428400d8e16445a002c03d060a00340ba801302e200440218131000a0a6c48181830fe616d43bd883305ca1ffc31a8699046a38e404788cd01b643dc47c855b0196422447f842111f516d62a8817502e22b1c3ee80711cba233214dc173176a0a6c38690fc800b1c2c14d800480870c142da870b0536010a2dac3050b7e16ec0b985b5176a474c14d45b5807a0c142df85b502ea05c432c8884807b00f41824671811616fc2da864e807b0eac3388131000a19c409883ab007a059a338c3ab0b7e16d40ba81710086210c32cc37f22ba08c4045864e8087010c4214657874e0d6a03ecbcb06950086010807d1e3914de2a790fe85a70c0c13d912885370e6c16940438e763db429b4005801a004400280430536023a002c17502e200140218381046100160ba817106ee08c4002465186c6153c09a45eb8cc23af207ec7750fe6108201ec0cb01fa17ac1bc833d07561cd401e40fd81fa210c43a86f50e6a032c1938650882b1a6420a46518ca209dc45c465186020e2c32c82ab04920de415487b71c8e39143df88c4831f0c640c740fd8e6a032c07e83010cad00f60b98175007a43f412d45c1856e065415a40fd819616ec2e080fd0dc20c6c43d81711086032c43a838b06c6154432846598716196207ec0cb01fa210c436887b07160d8c1d687b5106a132c42b465986c605dc0b885510a9632c41ee46578bd60de418246518a9634041ee40fd82e60c6c07e82fa8c2f1b7427246038c2e0cd43de45f38ae23c4a2e3c5431e11152e84183ac84930d8c12444ab869642d47fc44618a86163220ac0c11c8d0ed62b78726860b0014021429589ee07020edc5650be5010e42d8275109900f601e88bb04ea232201ec26904de2302002c3b1076e118406580050e161c342df85b50ca200f420a87a3076a22dc45c88b50ade18ec25591ae807b16fc2da870b0ca200040b9800d02ee1bc4373862305ee0c141118273116222cc14a803d03b6010a182c17302e222f445788bf060a2b246244461800a0d140bb817108c20c943c74461800a105442483230f4510560b98171082a118462c43b582e605c42e34005876a05d40bb835b001a0044094808d00090b4e0ba817706e64574350835a853719341c0915c84c70c4473440fd82e6004c0bb80fd211e03fa0e7c553091a422437284e4837f050c0ae40cb8e82214c0df80cb0e760034009885b06be0c440e781570dee036c39a82630aa6422434c829b112224c486688f28537154c844869906220d7c283857d05a6223c47780c504f60a6c3d087b705550b4e1c5848d06220d7c2dd82bf11060eb413d87b71c8a3c2428a854d05a6221c1df83e884c7249c44582bf1251073e0658869037e3b9c283854b091a16ec0b9817107d2098c25a840b081a1bd48ab81cf1091098e0df857d1dce1cec42d815d0a961cd487e85bb07d21234094813902760efc00880a70b7e16d40b9817502e2193c21c82390a7a0d3413191548a97141c2be80131ae646940cb41bf837e055c39a885310b621b42a5835f06220eb43da883502e6303c4558f5b0ae63df444c8fa9112a1aec1cf91348a970e241c588aa837f1cec43a884310a615443ee8773106a06fc39a88fb02ba241c7be9101119106fe15f873510f5032e39d85b502e6003400985c102ee126435c80e10cb219c40ae865701960e8439a86f710ea15240df888111b2238483a85730ee60f7441a830120363ea20dfc69d037e210a065c73b0cb219c40ae86570196152c1b2869d1102232c83a860321a9152e39d86590ce2057432b88dd111e23bc2a5838506cd032e38188dd111e032c47747038e0635ac44047038e0635ac4414703862209ec3de46578932233444289030cae152c34e87770fae36dc47d86f711ca180c13d8fba8def05cc0bb83a101f21b5417f46718e76055c429867110b51b5e190868b8c461c12338c8750ce21cd4455838b0c2d19c61c486178c2e303232cc0c910a5)) (q (ReplayFast.packedGroup 6 0x32323e9c1db0aca42843a247af8b0212342e18c91225613ac28087928f2b159424686b701ae140425a472d870a0042263c915123a0efc4854333908a0f940df87af10fa0ccc23084c70e6e2402263c7070a86131c47e87d3115d131e39b85430e0e0ef41dd84c70f2a2272263c7370d9a150c648865b103a23da230c73712090cce43b81bf10e611842a1886f108e22842b684c70746226c1858332898f15b436685810e5a196c26348478d9a324432d854310ce20762b684c788ee131a1dcc3b9077615b423147d3877a0eec3cac1230ae23e0a3a8c49501ea033440e46758e16123416b8f0a88c315c423045b9837e059a230c12307760ef438385430ede1fcc23044e988ee219a263c3b9077619d423143e587ca2112199c3bd0776163427487f106660cc43d644c588ee1f4a1f2c3e51162131c262885d01d61d442dc854310d621dc1c18f0b10c6193413a884e8b7315ac2dc886a8ea315ac435854110ba16e642c8a5710aa0d7c18884e88a2706fc0b244e9877a0eec008833706723e0a262c0e90989131e458851309d2131c423815510b9131e45883b9077a15ac26387510fea16342a185b90e5e21da2dcc8b10ad60ee41de84c70ea21fd42c8883b08ee248c1c5867f0e4d144e2b583b9077a131c3a887f5170a11dc44444e987720ef42b584c70fc21e1c0918881028e0ce43ca8543218213a4441873d126513a6235872f120911ae39e8876829b0e0c2b2814d03b600d43cb83d70bba1d121f2c8b108d616e429f8573093212dc0df83b909d2144c65383e510be2e5a274c46b0b7214fc2b983b909d2217e2c683bd07721fc43f987d90b56131c082849e89d313a46538423171913a6204840d172d0f961f284e88bdb0c6c2f645b98a7e15cc38483bd07763e0a262c155108d11ae2dc81bf077a0ee41dd84c5111a224c43f856b10ea12b435d87f119223a3c3ec865b098e03944c7809708d62222262c7af098a217c45681bf125e15ac2a483bd0772221c43a84ad11c61aec3f887d9098e039407588f507420c6c818485f8a9206fc1de83b910be229c2b58887095a225c3f887d9098e03940758349113521d61de83b921963a2c256485f82aa15241de885f093e16ac3f984ad1161217e2a488870e0e06fc1de83b9077621d446788db06ca15ac0e08f830fe21ff419b87d90eae217a43ac8b10ad621d40e048b1837e21ca43ac3bd07720eec3f887fd0fb21eb43ab84c7066e0cc407280eb020e0eb41a488e6898b06fc1de83b9077624b449988a90ad607043f88e8f0fb2131c26280e50d76263c64880970cb611ac490485b83420b523d7c72f10f916e60df83bd0776048c440857501d2216c2dc87e10ea21e1c43a814706721ebc29f892f12021ccc49648af82aa22920dfc1bf0e822172455c43303b91e561de83b90f2922662628ed508c51056722877520b610543ff47918afa1e4242fc4c7020e0eb20dfc1bf10be219c23a87d30e6a21f23e9c57707720eec3e948958a9e0d9a448c5f910a9223e80083ce910f0ef4606869d1e5522062ba885b1e0e45f2434c47108c51d2638483bd077615dc3a441bf837e1cec43b484b85023d620dfc1bf108e1444425886b02ae21142a88121110e1cd443e838b10d215cc4378881091a0c2c8268858909706fc423851102ae21142a88121110e1cd443e838b0e0e0ef41dd80c720ea09246b58773062a0c2c34c87ad1096216436b86d50ae621ba443c85d02b2221a3edc4710f651e563ca87db098d221e0df884690f704c40ae48758af60e5c5c784f110e91f4e642865f0fa506fe39d81be8b7315d409183bd077613c42dc887a837f06fc43b48758f021d4442d4617a0da1ed4720838905c23c4c072861711e106fe39a88750e821cd40df81230e0e217444887950a9a0eec1de85b907120d9444782e106160c44443488f8b36048c44883bb077a16e42d280e9111e22143da887d10de2f8c435488f81d2039c07285a5111d221e443886a91230e242d2877f0f6e3c4c0a38b8f110a0394447c10f0216169c447886f1fba2162447c40d081635443438d5a911709d44634887910e0efc469488794ae0efc475488586ca41b2441d0c1028e0e24484488186de152c1d682c50d321edc3ba83bf20b603047238639122d21ee3ed885a8e931d246e748758af215ec491486d8c720b92434c707077a0eec3cf8e33107e19e4393485b877a0ee407484c690af160c6b944a586e23d02251c4a30a2e1292429c139224a0382428c6991c8a171a426c7bd02a5212685f86b7196900f63558745077e00f22f6c2810bd91e561dd83bd0edd1c7e1cf90188a370dbc2d4407989ee303403c88310a361f3c14a45578aae1c7a0bac61b030a38e40ba8795041e1a940ee449b978613dc24d4843876e00b202cc72300b112ee25f84bb1b3d20ae15986b30999201e01990e08f1f367c6d284bb1b45075e0eb8ecf0f1d060614b81808d8b1a2436241819e6a06023c7c1d703010016002878e8ebb00143ae441b800a106a0f2c00503c9109e002842683f300140fc4805800a2ffa401c005180917fe00285fe8fdf00148c440bf800a02fa348c0050d211f9e0028d068d47001435147e3800a429a2ddc0050b75199e00286668d5f001435747d5800a30e22eac0050ba91ef60028cde82ef00140bb47a3800a30aa2e1c0052071) (ReplayFast.packedGroup 6 0x3bc4f1820904ea265c1c58a071b9e09dc41c8c7712fe27040c2818284131cd450d40ef80c2259421e80e381de038c10489970596278c2c38721140e0c3c29f8541141e27f4239c80b18a102e605c80fe85971cbc50d420981de09d44f140e381c6286450380ef13c60d940a18477236e265c13785a913fa0dfc4d6863518c903be071806102aa2592071c0e30e5e038c8b18a1b140e0c3c16540e3a2c6252450c8209132e038c50384731c6e11dc4e087f30a361dd4722863520b62b1c3ff80c100e21a64617897f0e6e09dc4f140e38412265c4a48a1906de161c50d8743236e27f407189ad01de210c4e0420984122862239c94906de46dc07789fc88df11bc3329168861f11dc32f916881c725241b780e3140d050e23b91ae81df252487b8a0f22c6125c3ba87f30b1a0efc8ba40e3a2c625241ca87ed0cca20e441f8c190eea39143e784730ffe27c407180ee80c3050c50b873500c1050e0a1858702ca1cdc03041638eea39140b14309872611dc04e914686071f7c36042098c760db42d48477140d018650d8061135a2fdc5034163837e0dbc2a8905b026e312c057801f0ec502861b88281178e1182030ca1b02c60c0c03089c1014213a44f1835f041101860308303932e09d4165c73d13c5018638580a1025235b442189d313c60c2c0304163943628640b1899706da09d413989e312fe0e6c80b89d320be209c039851e84370a0418c8ec882c7286450d80a102c627041b4821b13c6082610480610606274a10dc20b07363ab44138c4b13fa131c0ad8543142d08261058397073e3f14756897f0f6a0c3c1d641639086278c1b280a1025205dc56689d28143028450c820902861cec0b140a1929208244f183630af60e5c10d8997041602844e08c770e4e196c1658e73219e0cf41558ead0f690b2e1cb877f0f6e0d2c1d680970606097c1cf89d28437252410489e306c60e5c384812304e214dc4bf8e41106a12ac0d689d31d060b2c172821b0f5502861b1857b072e0de40508e7312fe20e43bf87b70e4a43041d686bb01ca0c04184900513a508264a485b914321cfc1048a168b730e6c1b790dd132e14dc82f89d3063e437a29bc5510ee6209c3f482e48a3f1d0450b451384161712274c73f142e0e6c2bd820b0b8a3ab44fe87f117b9131e1cd820b18de3ab431a9090898b1cac5ee420982863d82077c3bf141d02861bc820b1f8a061472f89d320f201c431a8eb1143219344fe80a113c60c8c01640a18a9e0e5c29b8bbb22bd018611e838904ee09d44bf89971f8a082c4e980611382061472f807101420de483c89490c6a14dc16289fd0c9a2862050c275132e082c13b897f047a3f144e980611382397c2bd808b13fa2b3478983651c8228643f8873b17ba285a030c57b0e120e24091835f04f642c483682e10cba197c3da80ef1c821eac1a5806101421db4104449d82ae2522230c77f10722f2486086bb01ca2e5221ec159142d109e21387ae86630d8c79c41bf837e0cc409885b886631cdc198887c877b15b48db43bb8bc20f3a198c8b1037e15141de83bb0e1204842b78f8309f613dc230877b0fba40bc3f98421093a13b426283970722131c21e88a30662235c47680f90daa2e5221ec1bf11621514230877b065a04dc09a80c1093a15bc1de83bb205e1fcc2c7870902421e7c418873d077e13a423588df087a234a274c1bf11621514230877b065a04dc1c8856f077a0eec81787f30b1e0484384879f106223c421e88ea898f2434487889f0e8e23a2262c1bf1162151409083bd07761c242b78f8309ee13143a484fb098d1316458856f037e0ef41dd902f0fe62f7224ec85d116215bc0df8545077a0eec817870902423e0c230877b0f6e0d8c1c583ad022a38d2235c6b309a511860df88b10a8a04841de83bb0e1215bc28f43b98da21b240ee41c18622180a0dfc1bf038221ca199c57321610b062c185c302a5070642282c1038213dc435433189ee13cc49240818102021c00a42c18662070419982c112661c342af812909da13ec2798911125611842468613211a1b342c088df0a7a24841af83110ada11dc30b88a9078e324421a865b07722462160c3830e5e3c2c31a84fb12260efc48d89230ada0b02199c33103820ccc43b42c18776150423d82c0866713cc27d846b07063c2c39e870b02521274246908d06660b5c1df8583113d0cce199885c877315041dc43338ade1c2426288d506662452235c73d08d5127647e84c5123d11ae0a18512866715041998bdc878f0f1c2e14333877a0eec24e43318662150c38381c1077a0eec19984e909ee13cc23588ad114622948468737112e2274450856d0b1e12763f887fd0f5a1d5c19b85f888d7070419884f309d2150c43e886f0d9a3244433865b077338dc3e883b88667050c0df81650e6e21f2198c4e90ade150c2c787f107760ef438387ad066e30641988bea83830ccc45881c10a860ef42b783bb0e123e0c198817f066e0f9633c8dfc83830f94437846b0381103e7808ef8838321dc19988b10ade211420780c110ba07044358795093a1ed441a8c8510cd12761c58890881f217442288b106661c840df87c1081e202c3e9440f9972076c2b783bd081e16343f985ab08aa1d1434c849d11151f0642284a10299103e29f886a83830ef429f840f03811e563ca90bf0f82))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2396315864e91c706146738e5e91c3057c0a5912a91bf3a447b184e691bb0dcc194839d0296160c0958c21040602a4752820d09c63f7446441c7838e34c246dc20f002a10dc46248d99d3a3a7c8448e950d45235e1cd820b1f7123566c88d51020a369a0e5cd310396354a469ca5b177229522efc2370bbe08c2468c6170c95233e7e1864a919b23348a688c6901f0e6c105812906e62ed48568231046e05046008221101e3f8c38248cd95022a245358a830ada147a465c20b014e3d440048231046e366c2ef864f0c524062464c53522120d6a463c56f183220241968a6f236e29c2462c0150baa01ba461c4eb0dd2138a460c49322123a540ee467d8cfa383a45fc3b90d263a52298c1fd03f61bf437386230c36015c7ba8530917b03dc7a682e89177180475048b988f62ee2156c2ad052922d623b89de8be31ab445a85f0916f00ac21548b5a1860252458c0f70c0922b60ee889b8cde19c2449c48d0a064132446c02f1ead21664db89e1127e43dc4f3480b90162852422c02b1c75202e4a789c721ee288237cc36506c62532347c12d213d195e249864a802f005c8a84605908a020c00a45b18df2251c06289be8a4b1334724823888cf11dc23d89f8858715c42b68960854b268c6d989de853f1c341058656819b34ec0e48dd0802f161c16188ad0b0e059400b82c30b02161c36680cd0a12225c27584950baa160444b84eb0a66148c2c384870e1a0dfc094885911061d2a0dfc56d08cd034e11b823500663d3200bc58702ca0b0c1bf8129075203d440581bf053e005c0698f4d10ea08c200bc0f5002d0a7e16181bf0e021bcc28480f9101603d4366858711261494725886f1fee32e464883a90e1a0dfc09483cf0b5e16c20dfc2c30d9a324407a83a90b021c3409481bf0d1e226c3028edd081646a4152829f0e091a3e1618c91101603d42c38793111a3f4c01a886e837f0b0c3668c910b02161c449852309c2181407a8525101603e4725886f07521c3409481bf23520d3c83541bf85861cbc3668c910b02161c449852309c218143c980f50a4a202c07c837f1c9621bc1d4870d025216c420581be8b6316cc2d8828d1e3106fe1bf8129037e1a3c38248ad8c26160424681290e1a157c29e8bcf06fe1cbc44980cf04c23d342ea84351fea08da449c37f1126050242cc5810282148c773889709d51a3e35c868f1e2e09120dfc60506fe04a40df832b0fa2091442c866c837f181482b81e5037d226e405844906fe13847e985230282052c43780d31db921fe6bd8edc819b1b3422483a90b020dfc44d898f0baa05040668035109a21fa40ec20f046d03361bf889b0282139c066881c912f1e4c648481581ee00523cac57114f50b0e1bf88150eb61e54501854111623c2c506863508f615b41614795902a1d6c45688b10f2a15bc44b8541137622ce4fc835f0cbe0c4485848b1902a05343ad48978ade22c444b82e785ce1eea44bc38b061e225a458c30f13f122b640a89dd0a8222b44ad8bed13bd22b640a89dd0ade2f743f888351d1e22b44e49081012e277c32f8466915f2724456d0d113bd22a626789d890970c6c42548a793622fdc5054303939a27444da89cf06063032452c963181a255a451c5f91369228627b8a14913f13dc509489d8ada283244dc5232005225e2fc89bc9127202c0b24891941626f442f8a0480f328544e380c91442285403c89c68c97192c32281dc908b211400a488b8a8614fc50948158b0e222c40a488d82960592443c20b0461033665c80cd1af60dfc09488871e9a328a445c75b11131ab462848879af632e4045856306fe04a43f38f4d086a21d411c864b0c8a07741f18001090e220e55d845691031b7c3074201864e080243fc3d720ca17747af487d8de61c0415c48778dc61bac15c48758032402a439c06f204a10dc1dc486f8b863d34037480b80fe202a40cc523092a2062435c6190c3e0772426c3a51099219e24984e490c70c2c1888b1a90bf032403c485d891a3fd242cc28d1d292156058853c902b20543ad484fa08219c2423c3cb077121167a68ea2902b32e40b2881518a22fd4371881d88923b7240ac70b1972158c2c18129091a14f421a8260901702142e147fb89d61fec27247d184161f423fdc5090fd33a943c98e7c8fbf009c0ed47d3864207ea34bc4930d2d1f461bf8f648f8314fc2a08a7c834306841684219846208d42e982188f6713dc5b647af8cbe1eca3d6c38318a2022c60d479f931e1e0e85b87e28edb15142a08a4a8c87192432181dc8e8f0c640c282810e8e317a3b1c3210d5a30d23a4c54117711d1e5fe8fe5041a033400a472b9f9a20ea392c5430b1e1f7c7e04201830a40d410046c195aa2b34530469f8aee42c232ec5cd0b5b1a7c40a85ac8c2f1c3c77241bf98fe46a2003c1bf000d04960df81248b5b06fc2d64603871e039c0638fa08b8b0a1c3de45c19af60dec18d8e7f087e1f9c3de90b686cf0e1c1b345b98646308228fc369236d13a63ba8e45178e2b1c3fd82e4898f0c2c64d44ab850e020224ece730fe510f61408bc681430c5c05042cb81163a1a104c6bb030737ac5ca40e38af2198c04e8db30f06119a030c0610e6a038a030ca1b00c215dc50340ef86f2061414085c081c7018450b856d140d01860718a170e7601844b280e3142e127450c80e3142e) (ReplayFast.packedGroup 6 0x2ddc0c3891880bb009c02280170b0e0174029812d0c0a003c1d888e903be32e474e850911bd04b6013805d008a005c2c380530c0a1254096800f06e60edc1d8890d11d2077c65c8e9d016a3a542848531031208841dc84e709ca104c72b405d808a009c00b858700ba05443378671076e246c74888bb0a122ddc0c4890d0772244449084e682a30ec42c087f880bb0e74013c045002e161c02e81512102071c02b815f004e32e20e3c373063a0e640d886d5123202240c382050de21a5a0a8cfe900ba22ec02e8045002e2ddc0c48187002e0ec42c3860503be0f5428188df1d3a078202ec045002e0dcc02e831d09a207ec10181870dce22c417d405d91e2011400b858700ba071c30d88f102a20172107c969201e28820e3c37302a207dc37886e7121a1a5a0a8c8fd00ad017647882030c36005c47887370cde080c0fd81890dce06142c3848706a2011439e86fd038e45fc0af8cb9018201740a884fb0439054627d823e80bb26944f6895d061227d2022c1510156005c1b982ed063a0e640a8858705ee083c0298bb302be243c11b804503d208c41a78357117a1b5417c404586e60c741cc890f060a190c0c48185008a0174337888103b908de74a828711b501761b987330dba10a402e85b70c9e08da321c1fd046a086430e8642841f0bdc00b837305da22fc0d881e9041e24a40a8875f002e1cf48a980e390de2ee407148bf85ee005c176831d06e6134636a805d124a015a182c6d922090bde00b82ed063a05442c382f7060a134440ec6230409083e107866c89a306c41b9831d073200640c4818720ba22f448f893306b6077414388db02bd0c1617682f7002e0dcc2c383051aea1cf4487821885ef005c176831d02a207ec1018189030e0bda214c5811e06243c40e42f7802e0dcc1cc85870dce0bdc02e8287121e057c11b88db0e7a193a176c8f1002e161c17684291f2607a40f8908b0b5e16dc24284670e7a1342437c9550c1f26a45f689b281c728344b580e31405134632788ec885323c40a8801706e6161c26883b11766057c214866f10de1424311853103120614832855f0c1e236427386e3117e003c002460f8da2183a437c2ed081a13422b3cec717a608ca268c2ed11e2005c1b9873d1292015a214c737002d0bb61768429002e161c2428e911176245c280842a88530bb41cec8f121d50bb6176801711760c167638b7685db23c476381fa847f08fc6bb421d933e25548d589a082a3005c1b985870652055410e814b02a21b546128f591f460d3c143848508ce34a47ab80db046207a410f41518b0e005c10e8373073a055439e812b05da077c6948f57046e08c42ef8e5f02a20882176c21d041a02a210ec373073a0ca40aa873d0b0604ac0a9908101ea087426882ed060a193c2de85b71d2a0a340c28ea108510bb62c1815301ea3d34840812b0f9208dc119835b030a442417685030acd13461ce858302a603d484083730652055409584df09a223dc182864f0b7a16dc3158e9507d221bc14686231dc2244a47bc39d0b06054c26880f51e9a42041b9832902561f241198189030a1bec47b421d8e7a0ca41b98187129222ec7508b770b5e009410e4949830e07ec47e80250c420872463cead118d083e1078cf692670e6430b481989ce13847ba848d10310a4e14991a082a3054414645c581120e6c1058373176624340af85c506b50f7e1cd83731d36243c1ef46df83661b7a446c20b06e62232477c39b04160dcc74d890d11de3ee2498d08101f224be12a82fa86eb1c341ba492d8ba6436a40ecfad103924ae7ec8fbf057524a62c08f02924f042c6d34925830e3f1a36fc6df05f5242e325890a92470554055488187c6220240ec81d0cd9246645889189237061c48d492182aa3a7465c491f869e083c17c891d8db20772021c4930085019e03384e292372ddc0fd861d1d41246617c82870c0924264848b62922f41945bb49159d4a0b3417d491387c6135c84580190acd2436044890c85db0bb446484e092230ec41b988e902be083403785831cbe14e41768fd2921f42040af87598baa04e407b8758921b020c04588e880871b64021490b9e9a200a484cb2d10be2d9a482cf751209241e0c481fe91af12547a688c88acf159c0478f550ddd1fee72587fa911b3a1c446823291830dcc1058843073604ac46485830e6e235c72587fb09c61b446568e770eca22fc119800b0335077e007800b22220b020e3c3730256160c1ce88c11201033606681df038d241687480fa92071c3c32587c892033aec27048ff899a074a46bd08111ad23f60c381fc91f7082c1b98daf1d0d23e600c8b7691c3082c1b98e870bbe19141dc84e709ca0f8c32b48298de2186434b46d78b0e005c39e86d700a60dcc19488290c46237c0fe81850312417405591110b060e747a688bf1192139236bc3291052188c6108203040a062446f86d507321b5c36588e10d7123de1b98583073a054c07a88bf1e9a3b6438248f58b5e3de2479d08102bd20a60a5815e8bb317640da90151fb9176669788290dce176480f84e691e30edc00b48ef8416221c1ef8ea3030e3f0c00a48ed9532237633c86831c351a5e11a82310c960d3c34b48ad8e6e237437386210c3622b4249815f02963dca46ec8dd02bd23ae0968eb691d3057c1d882c0843b087411a48e78a7a)) (q (ReplayFast.packedGroup 6 0x163c3f888351d1e22bc840873313bd01de03b84af8b0e1cf40b34257894a092c257407780ee161c3a181550dad01de00980510a3613142b7807704ae2882262c725098a253228dc937133626742b7851a8ff324dc3ee89888fd30d948db46d78f1611ec36b896b002615042b7858f0fe639144a991450e7a09d44ad46d788ce1b5c00985710a82163c3f98e450ce2267413a87e58e7a27a236bc5870dae05923efc98d190a264a36bc0130ae215042c787f1106a3be439e86d68e67197c399476b852a258a3afd17b13cd1d261cf8f408e8f3f6485e459386364012214c31b08510b1e1b187470b2641b43b9810f058d1d1e71a83630b26045483646df8dbe2b5a399c097037d1b7e5f68ad085db0c5c01641e18d1e005202ec2ed134e1b7c02e81e08dd30a54744836a8dbf0bb40f0846717721cdc50142ed88ce0bb2319c15512d5095e2a0825685db1b7c009863303c21cdc17646df83c21d2400987370bcd1b760aa914485db0bb44d846d793261c9450546938b221fcc3ba86928c8719c42b787ed0c851a5e4c587e513ad1a4e5eb87e5129919c65108fc11339190e4c987e5141518fe5e38a2880cf019c27046338e7a078210cc219127101de4a780771339179e134899c8487384c1218d768bb30d841b28ae28b93041c5ef45c59e9a23122dcc37f0e8d11be2a0846e8b5b0df44244175864e05d22c9c5450b25073e2be81ce8abb0edc0e9454b8d0a2372158c2b110e912b627784ac828715b40a144a587321292298c01300c114be2068fe88a03082c08144d1a0c215720c7c39f031d07e61cf81f8839b17840e642f386de0bca0e7c50d039d12061b1854a85c30e241704437874a179a214c3791009104e1c3838b13651046009899087bf150c1ef43b189ee14fc1d843df86ca00421d8c31106be00421cec0c51f410c2628483e31fb90c161878af0847f004c11f4303815e001a11fc23f13b90bb64c389a705da26ca12bc7251f8218fc28e825685ef09d456f42ed8ade1c92161c3611e7108fe4f38725131908de34485ac843b26a43308a0c84332f5c4c341fb886e18ca0f0c013171100be0ce8033005e076a012c0250fbd077e3759052838f07f47ed820281c7275c739893c802f160478186dd125d004e00b80131086038a096c5011e9d038e071848d002e004c1cd820b06e6161c39e8503025a0c7c36a904d1766057c30b855f179e0f7c7a888cb1d0e23ec0a0864b0c3604ce2598704825b038c28180170e6e004c2c3812d0266156c1cd820b06e60edc5d9815f179e32e40458c6f101e08c473c91b3044104ce09680e30a06005c39b801305860174233858f0fe2390439e839b0416161c1db815f0abe2f3c407865b119a231c8c1412d8b0604ac071848d002e004c1cd8587025a156c42788ef108e1fea096c0170026038c1db858302aa04ac39e8737091a0e6c10583730b0e1214233812d1d362ed43fd888d1c962174293835b0d263f8c87d88870b92087a096ce771cf21b0c1cd820b06e63a1c3e490fb2265038e00b80131086005c009839b04161cdc39e888b00f22244071812d1c6d038e00b873d11221cdc03c80130736161c071831f1eb203e436586d502aa1b7c1a989310b62037c23b865f1b26121432585c51d0d038e2c1812b002e1cdc39e80791116004c1cd820b06e6161c46481550b62038c4778e4b0ff6230c35d86e90fd223044708e7b00e20ee4338865b102220e441f87750f9e04cc71b894481c715bc445846701c6163c40487f30cbe1dd4505905b128904b63f887f31d5a391409641b5933e2fdc4de41b1936625ac04e8a0c82a325ac8cc89d8825b22944b440e391160c0c4eb402792de25e44c285411171004e0718503091a009c00b83730b0e2ecc0099015036a1b547ee904d09c2057c2978150802704b400b83b7004e1cdc39e801301c60dcc0d88fd11f7e0efc10c876a8363161c1df848508ce0332009c96f130a004c7978bb8825b161c5d98017076e038c281873d0e6e009c1b9805b06a2121c000812d019a17640da8ec111e605465e788bc825b004c0a840e3804e161c071815f025a14240d89015225e06d20d8c12d0b0e038c0af8583002e0edc01387370e7a222c0d88373038e3f447df876b04321b9c41441c78a12009c00b8737111606c433785871a5e071c0668485082219c488f886a838f009c00b8737111606c423b826d135104b600b83b7004e1cdc39e888b0362161c02d913f06a2121c066812d0dfa23fa096d0591be1038e00b83b7004e1cdc39e888b03620dcc0aa80ab025a038c2b18cb90116071c28481df03c240540da8fdd01ee21fc45841e1a14634ba0efc6e710d620a482b8806838f222c43782c3227e0d442c880450fe2390441a8db3182a28320d8c96f130a37640bec661090105464bb896f130a11f45dc412d9136038e02e846701c5017639e9152808b25545dc896a804f005c0228027025a017401380170a12248c36b405d804e011400b805d025b0dcc1cc831d01561b540a58f5905f61b2c1a782870362442c485405d80ba4034013405d802e0ec4013837300ba3a447b188bb02fa2ddc2dc818711ae04b42c180aa825b3b14461405d802e0edc01380450b0e080c37e89231159009e0228017004e01741cc831d025a014c36a8918825b0114013805d002e0c741cc86230daa) (ReplayFast.packedGroup 6 0xe7c105896b138e43e4510800d050e09dc4c282198fa21ef428041d180c215042b584f30b1a1ff43ab89c7082617e20b8c38513b103ce14083a10256003410683791d2a0b72013c2c7008a150401382f709e6116c35f81d101e609d44c540f384ea0a041bd81290a8213cc22d86bb047e254c18d83a1184a3b7c0798219130e063c7cf85bb056e39fc861817105610866237899283a315042798bb70fe61dd422d86bf03a2262c5eb893c83a315042798bb70fe61dd422d86bb03a2099c5eb821904e2063c49a41d18a8213cc5db87fd0eae1fcc72287750fe220d422d86bb126e0aac71a8315018225b4071818f03a2190c10c42278d5a12848b34027808a150400b802700c213cc22d86bf061e273a013c2270e160b1c0228541002e018411f823d025235b420d85b904ee009a20dc54104ee11ec3b188d2847b150403084f3176e1fcc3ba82770ec6038c06086511269089e2b780450a82005c113806109e6116c35f87e913ad089e02282c70a82005c03091970252089c0bb847b0835089e2798bb70fe6391411f838b0ade08f411342e7a0ee3092113c28109e62edc3f98e45071637f432d823f06f215bc1b285c700221a64180831505ce304421f90c3056e089c4b7843712a108f611e828106f20eac1b285c70e32004434c863506020b9c60882b70f92089c62f914a85cf0de41b285c70e32004434c8635060239fc21f80d2858f01141c58541002e0b1c03084f308b637f435f865b136a0b9c23d8bb904ee267c881897085cf0e2c6fe865b08b61aec2b789890dae099c008899f04e20c0438f8970858f15bc17383e0808b011416389e88943317c18d862d1d56339a163c017008a01842798b4f058d10a63e8875d0a0110867b390f101c10b1e2a0847b0b121fc43f988351d1e0b1c4ef441191d603821acc65f13bd0cde022915081c71ab42f64045808a038c00b806109e615ac2a0873d0e9e19c2071c541002e0cdc030835901c5068618681a086b315ac28f815081c7271c0aa80e2866f005c4a7806108421fcc722886d02a31cf451040e389e625ac0a8807705da26ca022c0e30e7a011216dc6bf0991011623d85410ade005c03084f30b1a1fcc722823f0dba005c03085410ade13cc2c687f1106a132c11f82db002e01842a0823f0ade05542a08969008a147c176895685b705544ac40e38e7a038c17b84f30ade15042c687f31c8a0b6c0e889371f8225320e8c77503a22f5c4cd42db85ee15042b784f30b1a1fc441a84cb01c615042c687f30eea1a5c34987f9126e0b6c4cd40e38e7a11ec17b856f09e615042c487f1106a132c3f98373066e038c2a08bb913410cde17b856f09e615042c487f306e60d641768337129a147c49d43598ade13cc2a085890fe60d64208841b977226c2208ce4510d90d665dc8938866f19cc73989c485ef005c03042dd86361ab474690c30f461f8c81842c78e1210bc32f8e6f1b9e118c26083370edd08fe1cb874c80ef0e4c3a6405d82ee0d64214401780ee01744078013047e1604397881f0d9a176432d8467002e2734185838521a61eec3e78591058e13b428c914305ba12347a442dd8bb20eb43da87bb1d1e1f3c16385150a86118c5af42c78b1e15b417b401780ba08fc009880f058e01dc16e8017210108fe009880f058e01dc20d87950b2608fc2088361140615bc8ad85c8847f0e0c3858795025242342508f0b10221774329862b096215a42c1823e8b931bec392459380ee004c40785d9083617248a187951406178c2b785928b93172403b880f08361ccc3cac38b070a2cda399c0770836280c4078077058e42340fc80130bb20eb43db8e450f6a20d402e856f22de1c9c35d865b100a1a642e38a008e4b00442f1c30b1399106e009880f058e1c9403b805d0b0e064c20d81652102028c2f187330716280a399c8491405178e13084a08837106c03b880f0026017416381931022450c484856f0716172428d85e30b251bee27b89fa88371c942c3848d0a0641340b242dd88361cbc0c982dd0df60e2453f8a7d038229a237dd1430bb21ccc1888592883715b43ca42dd8d9a207c2c0848d0abe140c30986af096a138406a87930df60f1438282dd083508fe84681f9075a1ed47208275047d21262b788110e660c442c9853f04ea2b82399c2751589164e1d680110f7613dc3e785928bc70c541888aa28b2738dc5ad41f986221cca0c9c6d5073e04a41bd831b03f20a0482b85931f3e077407b85bb0bc6064c423c015056e084415848298cbe3af2408c36106be2b12407c72500ee2772403c65f168120161d2855f0a06422422480d5000a1ef481645c98b0e1c940b242c78e4a45420ecc3630a8a15c41c482c70b1a00442e481d88ff71f7458e46e9948a2d2456c8b430ade1ba2399c30b16311c9639b8077140601dc233856f082246bc39e8a008513063c548423f94be3c4c56741df92861f744dd407788ce01dc3978737047e077c13a823e83bf1cbc3924017903e095436683a501f2005c17f81df05120a1c44b866707921ef2392c013077b44f44c983bd133508fe4ef856d047d01de23380770e4a09d439947df84ee2612399c01313391c9603b827500ee15042b7858f0fe220d41d580130fbd1b5e1b0835f1311131618589d680ef119c36b84c500ed146e07c8bda898b05542a089e90ade))) (q (q (ReplayFast.packedGroup 6 0x214402244c984de26c2253c6b32149128657f83bf15f505c6185856b070a0d942a1817082c718d472a409b979e22c43094041813601040b1449f9dc60f2c45544858dce3242238cd531a4a0fdc6a2445b806a0f4a227c44f08b6045408b8d1888b7365c0888d5e889f37cc6c681131a810cee0598f3e810b021419d872884e3325c13840858ae6021203ec8390efe01f221ec62f1e79107e14481dc883703a475e43e58b0619d21d0c4f1213500be1c185651fc200ba1bec34705bf0d3c142c285032102be38d8cd2800f048c0034075a0fe3212003c57b06c60e2c38482ab21621edc32f82df0af60d8c2a7838b055643fc17083dd0f6a01d40578e41000e05220c4c621031208120b7c4711c5105b60b6816f0f550bde32f880085bb10bc32f87da85b719844004289873e06b419087a3220909fe1b7827e832b061472f88e3032a2ff2138d0650471089e094837f053d01fe0728790801b038c397800d1402003403f801700c204744e6854308de1ff43ab84cf13b906de071872f002e0184279856b00fe003408e822716322cac58e854306ca06da113c061139a27743e287bb0f9e0b720fcc58703bf1cdc0b341b783f21cb20c0c5d1030101fe071872f002e038c11382f700fe01841bd870d18be295c006914308de1fcc72282710d9e113c0ef8c91049a181c0db82db224218ec1444271844e0bdc03f8a572286005c08e80e300c211bc3f98e45001a2d1c0ef827080ff038c397807e843304a414f8287043101fe08e82f7044e038c006801700c20b743f987fd1c8a1d5c4ee807f1402150c890407f86fa18d4028858502520dfc14f8e6b050e01fa1bec37d04de2bba1bec5f9070e269a17bc11d1ed10b768a9846e85b71b3c0ef818f08790a2613782770d9e0a2455e427180e62b62113c11d22a1077e3678c91089e181c140812b07461c348d4411d8e6e038e071800d1405038e071800d002e01844e680f389e615bc1c886bf05b6145c5c040e387ca077c38580e30aca0e0c17b811d04e203cc113427187ca003413889bb0ade22ca138c00d13b90476279800d023a0e2c13882dd0dda1f0422d8dfd0d7619845338277031e2962138c00d04e229a40748ebd0cbe2ca2138c56f001a1ad41af83112162197c53d411d94ea03a44038ebc81c7121427983e503be1c2c00680e302560e8408e837d0502317c18d80f308361ba452485f10bea116a08ec56f001a04742a28a4514820d7c18890b10cbe291a08ec46f0fe21fcc3fe88350eea1d5c13883e10716373c59440e3883e038c060811d0a8a28943768a44823b047411f846f17be29d220fc41f0a8a289452286b51481107e08e823f14ea107c534448587ca003400b8b450eda0c3c5ae441ba17e1adc31682b704423aaa1f2c73d03bd0806738807283bf454c2c3874303be055424241df802e0034242806108de1fc441a84cb0fe639143ba84f303be106c10083e5165d106e5268b4720ea1f7471a827504ee2d8459580c115c6106c55a42019c8a1dd40958bc100e60f94522827116062b641408d6d06f2006410041df802e0034030846f0fe220d426587f31c8a1dd40ef8a43166a2b1c3df82e5178201c456786351d0e2bf20efc00d002e12140308a01001a11bc3f98e450fe220d40958bc100e6077c1b881bf146205dc51d41df801a1dd40ef4485801a005c2428543229a2d940748ebd0cbe2d7a242c48505ed0f961c583e52241121611f800d12bd0b6e26580eb05b510f6571826716150ef615882e784220052138c7fb148906fe18d843c823b293c11f8a24810b03ac35f8e5a808b0de409583a106360a0473f90c3056e3a5474682b10f460b9a006c00d008a021439782750779021600b800d008a09c408e872f06fe04a42a0858700c215ac279858d0fe23a3c2428467093e0a7c3f48085066e025c50581bf0cb632443b386e70cf902161bf8129053e082c2c283a90d9e185c1438c9100fe177c333407f810a01fc3f1884c893f1cbc13789b10ad61fa223dc70d0d9e16e4227881b192111be2b584da88371acc253438d870e17e219bc0b9131d0b7614080d7191a340c18c85ac82c3251c5eb8994809b03ac0748958808b01340068017008a01843978160858f030406a80cf0236039442641618a8215ac279858d0fe639143af411d808a3da2026c00d0a82005c0b0804d008a09c403089c90ad613cc075858d0fe21fcc3fa87a50b5639143b8872f13ce18e46258715065a0cbc34c82c7094e25d4186811d03920b42163c4f30a82030406b89e10916127a0d0c38d03410586006870d0b0e013414082c705da35b4350812902c10b1e026800d0e1a150400b804504e201844d1807712b616e4161c26d12e909c60229150840339143ba8f36809b003400b804500c215ac4db872f0a3e279a022c7370019009e1088748801b009c0228541002e003402680610ad613cc2c687fd0eae267416189d882e313cc008404d8a8205c4138806113b215ac279830b01d6163400887f10fea0cbc3d2877105a2047408d8277033e01340608201130909c60b888630a8201842b584f300220d7c4e3400d802e01140138337001a08f613a899c801b15041bf80610ad613cc2c687f30b56003452b8a150fbe07461408319030a0ad484b8c10801b01842a0856b09e616343f88e4122fa1fcc722812903a2) (ReplayFast.packedGroup 6 0xa3c03b81b714a614c423684c109ee136e2f1880913a1131e8c58ac715c913062c8837586ea1fca253c3a502562ddc1c980191d5e32a2250c0610b0e0a3c03b81b702ce1cf419284a10da21b8c373892b037234bc797820e8943142422484a107861ef2250c50908920e941e1849b85ce3ee2242c21304bd11ee6bd8ddc88d70c6487343759c8a1dd48b1837506d503361d2812b06b61d1c12580cc866f0a0419b4461895a2ea42dc8590884311dc50243cb92e6132c4c24393835e1874101402d805a0dc40aa8723017242aa191c32306e223e41024375958e462c4cd4339891a04ac2ad837508660f2a182c4350581083e4c1897d093624d2102c0a3074a04ac102820f0405075e70b80031c1e36442f480230b96075a146d16318322024196893d048341c44e8420f8496062c665420184223a8a0dbc3a50ea235ec3de90b7058105f62d985af0dc105163e38d2080ef0514100809b007605f41c98077171e1e1441f85430e7a1cdc107417d840200ec04d814502fa1cdc140873d064a13cc1b884b7036e11ac52b818304821aec237828d232a18fc3f941b78e6e0a04006873d064a13cc1b884b7036e11bc14687f10fe62f1c41a830506723df4514433985020c94746839906e204a465c8e950f46060a182c46f0fe6391416d807314c50b6e23787f1106a3df20bec00d040200ec04d81450e7a0c9439b83050a8611bc3f98e4509e60dc416d817d00e6298c62984e914510c1653880f315110b6e27981b705b50bce0398a5c828b01841798201013600ec39e858702be1cdc8468145060a22845fb84f714090c161c99023013a06c410e87ea85e7080404d803b0e7a1cdc179858702be42341828d3f02f90c1654384f705b50bce0db908d04810b6e0be896a851b05f454440679d22019a0a2c5430a7e05145fb8b6e8487027450542418a86151451341d984ea264a0dbc5430a7e2a120d2c63b06da0b6a0bdcdb308ee40aa0a2c5430a7e2da208ec47712c1034e24580e909ee14fc2b8812308ee162c0bd87f10fe60ce472087d90ede06940a2409b823a026c01d8a650e6e2be40db8af70a86034a0dbc73d0135034e5f68af0813704740db803b14ca2bb41c4809b15ea1d342a1853f15ee2bcc13a86ab18a22ada04dc11d15da06dc04d8af901a62bdc2a1830481a704745788275061e2adc29f8c510d562bca04dc11d036e00ec53281d9146a0e242b886cd0e5e2bdc2a1836504ea1c0c2638ab702922bac1bf8cb90116025c04d83a315e62bc427b847707be16a418086350842002c069411d8076080439e873712aa0a3412184f709f613cc08e873d051a09041b8853100c226cc17984a108c206fc49c42f389ee13ec2f9877f0b8e156c17983bf1471090e12085430ae216348cc847b1602090c11f853088f71fcc3f8832506e20e6414081bf029e28fa120cb13147a1514120428d84d20a3427984f700c242344d5428d8a8646642b885430b1a1fc472089b3072e2e0486086bb01ca2e544d042698e7a26c2121c5430ae246642c682431572208c3f94243944628f43cd8a3684832fb458742019ed200ee01d899f048200ec12180e30e7a0dc44d989b10a8608044c3801302aa018449c846f01e61fcc0df89a084031cf44d8854300e60db441887550f9e055449c813508de080406084a700c1090e39b82418076136c4d14201935617244d940db8d2a0a3201dc0db0e6e00ec26d826522a107f60a189bc81b700ec26d89b701b61cf429889c50a8611bc3f8883503f9036e26d803b136e1cf406d41fd9782271a06dc03b09b626dc1db803b04d2271407184db136e080406d8243058609045bb803b081a0f041df89bf08f601848ce81fc88f7160c88f86b90e0a1b547d542c39fd22dda121c03b17e10906287850900c2271c260893a81b700ec33785870c460d4424389b909f61bf4709824304824444694814b1baa036c0f8821e84d300ec26d826582aa26da100c03b12e209944c4403b84021cdc01d41fd84d224da0baca5308de03ac3f887f30fb239145bc8947132a1efc509403b84020b0c2c38167171211ec78d8185064e07f4242803b02e90b0e26d82c288bf14c45c441a588be06922f6c9930f7e282a260c3950a8a19845dc8dfd08ee13bc5024201898208022ecc14b1e2108062ec873d04011766006820111122e22100c75b02aa17642f68013040117b62ec839500c213cc4a2866522c637f22ecc155129d08064a6893704022f021b5c94d00e624da156c7751c8a0ab45b7836b15d10ab62a2836f055a1c6431d8ae68983136c26085d88bc715b445044c1898215143f28be70fd9130626080e28adb13ec1df89f6898313043f6883f0f9e151471b44c18ada15140908587144227a4383836f055a050c33184771c6e16a450a899d0fe21fcc31a85311d1e1e943ba8e4509e62b1c82d871700e2030434c910f185e134c216898513b23e0c231830d01d6130442d45d981c628341ca85d909ee13ec50283bf13d917662a2821d1bf9109e359804487970f341e584268ba313ec2c645c98ade0ab22e3cb0d1622050c56040d19e22034405d8dc08b7311dc528420d841a3a8a2c9c6b30922034443e8dc08b1315bc44e454188ee282a26dc00d09b609bc4cf888904ea261a28fc4771419136e264854304de267c13a89870a6205c423789a10fe6)) (q (ReplayFast.packedGroup 6 0x3bba068c72b0995033623b89928197119c05fc3bf06a1027e0a189de804f04bc013407782c227ea005c00b0b0e059404f828f108601da057c4f30f65027e006800b1ed202bc05f806109e6027c00580cb0a8608fc3a6846f23320cb43f887f30fb2391403987170d32033452b898a819b03a4066873709a62b9c5f78182819b2b4c0698ad0819702bc05f806109e6027c06580cd14ae0efc06885910fe239042f989d681a311f44fa40cd911603a4279828f00ee0e6c1bd8129001608fc23791990fe21f6406682810e6e3e7c5b785bb16f2082426940cd8e6e2cf205fc0af013e032c14780770e6e42340c980cd0a86034405f86de81a3039c8cc82fd09ee1082066c88b019a2cf45f68b38819b227c8cc409f8b0e002c0b280af1af6032c005828f00ee03342a180d100c211bc3f887f3106a3914039809f05e6132c39b8a62813f0e6c192837b02520a047cf809e81a3002c39b908d12a645fc03988310f9e1daa066c00b12d1027e2dd809f087e0b9a065c73d0b0e002c0b240bf8286273a057c00b1ec1027e140874900320ada005c00b001900f631c844080170a3c03b803d1086002c2c38c56807b0034005828f00ee027c6bd803d0bb21ef201ec587051e01dc005803d013e02bc193908d01ae05541bd86b30eb60cdc5f982bc815f35ec84681550d6610fc84987bd066e1d0a04fc58702ce002c359828f00ee0dc419280cd013e002c1b8828f00ee0c940668587079a02bc0308737007a02fc065834f0a5a10dc73b8e81221e01c42b584f306ea458c2c640cd8506164a065c3cd017e02e442640bf879a1acc1d2812b108e0ae2057c6b3074a04ac2c18503077e034400087bd060a3b4a04fc371074a04ac14084d3056e430c1de403d80161cbc85f86b3051e01dc2578c8d01ae00f404f80911d5202bc19380d90faa084c21b40af8b6a16b201ec0d70079025609583e4811b06bc30d82028017002c006405387ea3812016c5231c61002e14780770b0e002c01687370692059c0a58d7b0f3d00b601681550b821ab43a1402d86360a040958177074a059c1b88f9f0b76134c15b90c3012a006412b846b17e500a65a5865f1699002e14780770b0e002c39b8167005235ec1bd870d074a028c3f3847b1d7221dc1278c9080530a3c03b858700161cdc0b381b7131e0dec095870d0ac6161407f8ed70176114c0a0400b851e01dc2c3805302aa158c6bd87430d5a459c4448647011a161c02981550e86158c8b38647001622243568d7b00520a3c03b83a5216e00b41939158805b0a3c03b82df06f600b40cc8301057a04e427981db018202bc256859108fa27ba057c7f10fea20d43b883cb0236047c075804f13950236051808d22b1002e14780770b0e002c051814b00a605542b18d7b0e8602fc22a916680a70a3c03b802909e6161c0b3846110861cf43f98e4500a60dac23b85ec80a713cc23087f31c8a1dd42b5836b055a17b432f828c80170a3c03b8587001605542b18d7b216e1d0c35691671112191c029808d864e06643f740538d5a4562016c199015e339c142400b80520a3c03b858702ce210c39e800b0d76294c23787f31c8a05d44eb80731315002e14780770052161c0b388430e7a00b4038820114a611bc3f98e450eea1fc441a832506e213cc2b583a50256002c311808d0e0a36fc34c86a5094e014c75c8f9f03ba06bc12e865b019603cc6fe832d04820daa065ce4514a62884156918d1465023637984230c460c941b8839316ee311c00c818b1d7200541458ca8805b294c1ba846e8017059c1928371108612dc1d2802d02a61484296800b1b7e032c0468fd91f720d3c85e40cb8a561bc430c8cdb01963ee2046cdf10795002e3798fb9031a0d3c108800b19a6023466740298b0e0a3c03b8061036e059c39e832506e214c406e800100521b9c0e380cd1fd208120e3c0dd00521b9c371828f00ee01840db858702ce0c941b883a5210e03d415a84cd1f4e2dda014c587051e01dc03081b702ce1cf4192853103ae052c01484e71d4a3aec0e380cc80530a3c03b80010b0e059c19283710de61bf4066802904090336147807706a2161c243814b0002059c192837100b6083c10f80cd054215720ebc0010b0e0a3c03b8061036e059c192837120ae160c1d2812b210e03d40eb82b505461c1430d86210196077412c825f086635d43c98487057613847c7852311050a8e192837120ae1ac437881c7035e32a415182c2856b3ee40c6834f10560cec15a41d780c20a3c03b83a5210e03d42c381b702ce0c941b884ed0de61bf40c681d70053015c0148f9483af01841478077074a161c0db81670e7a14c45bb818b058208040388351098106367dc849b069e430a06ec587051e01dc03081b702ce0c941b883a502561424250862301ba028c19180530f7a3ae42248f9f0dc606341dc40dd8942188c03085090b0e0a3c03b81b702ce0c942c183a50256421c07a81d70dc6137c26c844b00a60b0406e82111dfe0aea225cb7708560064225905483af01841478077074a421c07a84a10c4614241f781b70b0e059c39e8a53064a0dc482b85311b7e1c1434c84a700a60b0406e8211040240b412c80710cb607a423681d709ee136c28f85b9098e1dcc3bd883510660ed43ff839113ad136e27b8a5309b5075e0eb851f0ade0dd42c6446d8cb6) (ReplayFast.packedGroup 6 0xa5407f80110fe61fd434c83350f421dc41c282990236047c07281d5130a288404f80e300761d1404386410c8e1e8c3ce4087813e2762039c09f0a3d00ce3768025804a027c07180d309e6055429880d50a8600cc27b8073010e15bc05f91ae80e7150c1138963038e01ca06ac025013e038c06984fb01aa1cf408ec3bf13e9035601280d309ee1cf450940d3804a00cc04f80e30076034c1b4817f0c6a0b2c0aa856f0a8616343f98e4500e6021a069c02502aa0094019873d12d215042078a0a810f027c0b08952804b161c04f80250e261d0a017c39f0ac606b408e9115010e03540ba4029a10203e41cf85630daa034c380844901023b740ed4025804a00a47b4809f03f2038a014c029006627244f083910a7e13dc1ac8dfc8053009401d8f69013e038c4f38513131a018428d802e804b00cc31b89c9013e038c01d80250052279c289898d0706105c1538f0b0c821e8c08e802f84e625d2014c03312b622d45ec40258016027c071803b0052278407f869913ce144c0178745131a191c32082730f4625d40d6811d0642107c01284fc805300cc04f815114ee03a40148ebc82a300cc29f823f12b500ce019824f02a2150c389809f13b2063404f84f3233218ca019c24f02a21c4c0c685430016027c071803b096e11bc01987f313d626720a8c09f02a227a2019c39f06fe04a410586171972022c74382190462177c0d98019006606440cd8bb511d63fb418e878d20390476190875d0f06407205cc0f11391026e5f689bc807709c42a282430ade047401d84970eea1fcc2c684fb0136027c07180b9034a0efc4d2427184e202e449c409b8e7a026a138c11d02aa026e22f8b890486027c07185870136095c3a1409b813e038c05c811d007626ac25680ff0ffa1a643ab8c5107c2026a121c09f017226ca0d2c0b9023a00ec4d8885f135502e613880b9034a0e5408e803b013e09f41218531076a20e43ba8e45092e1cf41b54271823a055405cc0b9034a0e5408e803b013e09c4121849720fe0ed205cc09f01c606941ca856f023a00ec12183b5107e21043e7875707c2277c23b829501721644134854309e607e64f381f900c109f68b182da84e309bc49f426984de278212bc09f0b0e11ca121c6650439069608e803b034a095c121825f8a86027c0718589129e125c3ba83bf0fe617444fb4243823a090c01d4257823a05540d285430e26047401d824f071a1eec3e7846f031b027c0c685311339093e04f89e88487217c120c09f142907e61c1809481ff032407f41a5834a027c08e803b129e458c24b87750fe638dc50641a5834a055408e41a5823a00ec0d2916303f106960d2809f01c6047451089e90706090404a80608483047401d838d0f761f3c04f851f170907e604f894f06ce27a20d2c09f023a00ec2c4809f13d228541c383b082f7027c4b5411d813e45fc0bd895512d6305441c8e45023a14c44a9807304ea25a439e895a823b05ec04f917f12aa25ac60a883f0f9e13cc08e859082f7002c0bd409b81362c1c42f8b0482f705ec1208531130e06942a1827503f1090604d81a50a861ad40fcc2691345069604f860e82f705ec5fb89bd02f62fdc0fc8241034a150c50541a58a622ee404f8541034a0582120c571182a20fc42087850eae0f8439e82a483f305ec330841a82f7027c0bd85310bcd05ee04f84f302f6283204fc00b013d02e671b89de813f07e4397809f03fa090439b8587002600340b280b9049d090604f803b0f1505c62c2812b0e1a1b340e18ed30a0610cc2948fd2813f027c0fc40ff8a7e12b424584ef07d5027e12081710f16161404f81290e1a003412180ff00c23b4c21a833881ff027c0b882410f160c44121800d0a8616141af828f0e6e161c279846f0fe61fd472287710e2e1a645c482c7077e032c5f88487000603fc3808292848709d4113424182e21cbc04f8275133508262a08b8482e314c404f81710333150c2b5835f001a0c44279846f1972022c1ef87f301820cd43d08e4505321c640bc910c82e305c4298878b0e5e161404f800d062213cc65c8541170a1fd43fe87710eae0b1c2fc8387136105c6120878b013e14c40cc856b09e605c410489d1135610a413b897c84831e2c397801316d614c42b5809f06be0a3c445800d062200441c3824f1361089e42f8994813f1cbc12080130e6e027a05cc5851972089c5e780cf0f7a21343cf80b88483090439b872f00c215ac00689e7013e277c1b484770b5218d463542418e6e2e2439b872f00c20034121808b0ad6161c4f389a313be150c1b4866308ee38dc2d487f10c6a3a3c887842d08c60f6c120424380c21cbc39b8242849f0ea4386837f1972082c47580de8487279c0cc89e084830efc4ed421f84ea26520fec98903fa271210cc20b06e63a1c13e88d0841f090c4d8420d88aa3a8a104c311070e0f7a0e6c4450399034635f80d0840b3fc413841d786fe086206dc5b3051102f605e80da8303020c10640df90a6037a011c023030105860b0899c838f15c441388311c8220d43e7834b1ff2163c22e8a0483331164256418d941a050c5104175867e05020b0cbed1325054e1d182fe81ff364414b8e1481e71b8c3578c90813f263404f89e681bb197c10e40d989961de43e240d79f96209a069c6cb203a0bec17c8f9103660cfc2d081dd0d52)))) (q (q (q (ReplayFast.packedGroup 6 0x20e460a817f05da047406281a90c6a00440a4427d8eea3a9c86c811c81af035c069873d04f9035e07f80fd01ae05fc11a8737019a089c4128c1483bf321406a40d782be03fc06b80fd03be033406a87bf104e20d46428e6f02f61aec139903b01c5035e07e80ff030e09f406a8737019a035c0d2427d846a03fa0edc3850722076c0bd423584ea05ea01ec54d007a0b2464442278aee035210cc299187e046206fcbcf01bd01be108902d00de096473b8e790879014e10c822700a608d46a3427180e632a2135c65903920aa2132c3d3006a391a12fc37f2235095e60a817e849f05fc137817a84870d845ea83ac837f05ec0bf826b01c5007e1b781bf003d001e1378006803f15ec384854f0c720dbc17b801e848337a41208dfb0d0237e2120cde9048219ec6fb42418cee37a211fcda11a7604346f34235844e0fcc6ad422b8006375c8968d30844f086402983fd07e23522029c40107fe014a10cc4711a4a100c1fc8e00841312ec6f241bf8af644e20c7c5e10aad062e1c58eca8243123424a80e081af035c3df410387161eba00fc1210c72007a04dc09b01fe1cec4cd409b813624dc08187130e420eac0ab87428207254c03080f107562e24081821b1315026e1d5809b0316254c5c4821b0205062e1b286c103162974074917d1d7a1dfc33c919e83170d940c5409b86ca026c030898b0317132c312884081370e2c04d8dcf00c23df42b98fa90d762afc0c7810384ee25b204dc31b050220e43ba8e45037e416c3ff834104de030434c82770576261c4b6818b177e026c08140c989e203220fec0bd0a79032618880c90bf9071e31a80ff038e18ec06983770ac107e606a90d103b71cdc066416b856205aa0a2c1db028a045c08a8d0e83b734746d181131af9071e028873f02ea18f407f41a58e7a034a0b6c155025a061c0738737019a20a406a414981a618e40ba411b8f6e1ee472287710236030465c81db02ea3224069401f86de21b40d48eb1104e007c720816d028e0c0c0a4409991ea02620cdc54b11da19fc3438e2a833336d40e48d2a8017002c1aa419180162cea0c6c00b10e1061e00589d482ff002c4d7417b801627920bac00b13fd05860058b3082a3002c5084143801629e2096c00b12cd047e0058b3e823b002c4e140ff8016266207ec00b1295038e005898081ab002c50440d380162872066c00b143d032e0058b58817f002c4f940af80162c8a03fc3970af6105441c877f1792051c35d807e814715ec1c4830b01ce2b34789832f1c41026e05187e2801b440c04d80af012a0cfc28081ad0642188c177875d001902be04d80af017e24b41e940bf815e015c0d68321040502be28091030136025419f8187046a06b447a8ea91fd61e340a9400d835a37b41cf800d1dd5027e2cf853c8137026c2148f510a01026e280809b045606b489b87d28137440c28081ad0416019487d8f570832200c0c386c30ba607fa04ac20b222639aa044c71d09c9021e36d866880f3174c36140738e1e1c440ee4041a2820c344e4403b8082051a019d029218100be00589e51332099c4d7402986fe3d342ea8230802f002c4e18a1d181a2842009c63b1339003636a8ed08017002c00640118f92021a006c0110026005c389800d005207f2008c00d002224ea014c53109e600ea00bc00d00522712006c033002e00a4017800d00e615bc27985310a8a125c3ba877b0fe620cc2c782e5019618ec113407389ee13ec08e8a128067005c0148089002213cc298893702862512017c01700520034008809f0ada202a00bc02f0ade00cc017856f005202242a1858d0fe6391400b8531015d005e0148017005e02242a1856f0b1a1fc441a8011099624f2017c0730052004412f8094802f01e42a2802f00e600a403c8545012a03f40308017091a140c2ad904d04fe3c940bd403b807614c41b9849d175100be2b7802e812b027c51040798026026c1b48029012a05fc03c85430ade16343f98e45015f00441b540798c6a004401d858700f2003204dc02901110256008809f129d01e63e48078811300444a64079810e057a039c0110052294c039856f0b1a1fcc3ba8497002200a40398079128d021e095839f04160dcc743835b0112020c143801480f300441fd894c80e700a404f807880671514017c6090b1900a639e8013a2a20046008800b002600a44c4401384ea004a014c011001600a4009809f01c600ec28989c5137a150c18740298022002c04f89c68027004c008800b04c9004e00985430022002c04f89c70136255a009c587224e004400589b70e7a2712008c02900260042012c583078e04b2009c02507c21ed441a8c8500260762008c029002212dc0c640118052004404f80e3070602540194029804a0c44030856b09e600a41c583e107be1eec3e78209004a0184014856b07c21ed441a8fa90d761eec3e78b850c6e00441d5809f01c600ec12b8033013e038c1f087b5106a321406689cf04e600bc79740338ed20092014c029004a027c5108199047900a601280110756027c071825704790046008856f004a0f843dd87cf052a1ed441a8c851409004604f8011142a217c510401180220094019817b0076004c1af809f01c6002c0148073010e1eec3e7859109ee087a043cf39010d0046012835f0622027c03080af0ad6090429f885f0192) (ReplayFast.packedGroup 6 0x3fc0658175034e3222065c187002205ec185801d01a60d9407581db0116046c1d640c581a6005c008863b0292314c07f40bb819a02ec00e80d30022005c0c38155025a03140a885491e861dfc72280cb01fe0db48c687190d32071a065c01102aa04b400b884301ae05fa062d08d01e2018205dc0cd02f6031400e80d302f6012e2678186803b061c397873d0022159400b9167019a08d407f839102ca005c3568c5102ea192438580d505ba025c127837d0d41005e025817b023a0c441af8017019a0e2c1d68017019a012c062817a802f007405d87b71c8a1cbc00b40bb809605ec05d80bf84de05fa05dc04b017e004405d817b023a0c441af90d304ee061c0eb80e2803b012c0b2804b02f60074066838b023a0c441af80ca803b004405d804b02f6047439780d301a205fc1c687b71c8a007465c80ee803b012c0bd811d017603440bf838d0f721dc43db8e450f421ed439780d3003a03be87c8174803b05fc1d4872f01a605c403080ef0e1a1b1c367801c81df00440b8806106fe0ea409c80c102fe1cbc069870d179e012c0bd811d06220d7c0948c9119d6091400e80ef04f20d3c14c8179046103be64883a90e1a3a541ad8f3d20ee054a00ec0c10f4a012c0bd83870e0e00441bf8217023a0c441af8129031a061c123827b05a603ac1ad81a105321a6c1688119040e08640d1801d086204943c440d1802202ec1bf85850e5e034c3868bcf0abe012c0bd8129053e03540688c9101de033c09c87bd01e61e7c8728c6b088a14f2079c01106fe0252077c01106fe32e40a08175007b01c401e40d181e604a41bf829f0b0a1c342af86c70d9e4394123853d197205048b98f050ecd032e1d680c58f6a20d40ef40bf8096059205dc0ff009608d204fc4f507b611d444c404b81fa0e640088155025a047418f809f0abe1cf40698737019a035c0bf90df104e43e40ba80d50cbe38fc75e809701ca03a485b80610daa0be4255804a813f03f418f801102aa04b439b873d019a15ec00b8827106a437c12b404b84c2012a047c55b0aa20dbc3ba8e4504fe04dc172853302c50166047805913b5024607c8857059a44aa047c741017d00ee13a87b50f6e390401d404186c6010201dc579071200ec639405980b205b44fb406f863203ba033c38b0bf21ed441a83110af61ad45e4806705c1016613b89770716023c4a080590f6a20d46e7806f04ea2b6a037c94100de0e2c02c87b5106a373c3db8e450eea2d44563905b05ca1ffc03880c10c6a1a6461782bf163d016605f82ab1c9e0c044f68c8500b220e41c58c771d4e26e2047c0bf011e055c4ae408f84de26944f68c851c9e20fc7e287851e86272a037c73b017d01a6185838b06ca0a4412482c50902062c06290b080cf039435d879100c1016639d89f4808303ac18583a0806701044ba402586260c3458a400b80ce002c02c8ef705c602ec75081b903ce00cc21584dd09ae00941a9870b0a4e0d1429c83570e2201cc2ee83c1078a0f242f087c900d23a7407d82bd01223acc11185b1132a266c4c4869d183901a607a866b086d00e63be80c31de2391a012c2e300d203ec0128ef700ce00cc215805909be137405d80390aaa0f04347843303ba1bd414540399dee019c019842b00b201a417180fb1dd23a7401284dd017606e40f38ea100de00e4007855922e21a3c19e811e80df241409f8091027a1a3c061907880d300941718ef700ce00cc21580cb00b2135c26e815701a201bc018808f00d2027a037c0590066019c77b842b09ba135c17180cb004a034405d8ea1037601bc004814b023e027a037c2e30176016475080f50376002c2e187bd00dd03461e1855508a60b5c79485c2804b0b8c77b8067006610ac065805909ae137405d8ea1004a0f0c22980d101ea170c3de820081a30b8c74e80110ac605041d98164819704ac7ba9060804b009405d82e303720ca40b340259dee019c019805905c602ec0dc8ea100160c0406581bb02aa03d421584d709be13740a580d102ea03340bd838b00de005401287d1029a03fc12180d2823f10e4317848481a300c409f86ef0b85032e17180af81fa0592019c0671dee034401940a387a646e41e840339d4a02fc02c803305c6002c18086eb032e0564057403381960b8c0058059033e039405186bb023e29b40198b32823f0c0416a87a90f4e1e143dc811f071e43040a3857916a5047e1db833114e5032e171800b00b2067c06586eb0145032e73280be8177019c00580591dee0b8c0cf83012172183430580530146160c270848d076e02be05f815713b627dc4e589ef12820e4412440a381ca0c0407d80bb09c215a42be8143019605840c88f130f021e9c168827b015e0c94051811e80cf07b402d823b1dee22dc40b400b80b20b8c00585811e36019c043c0bb01f5002e02c800b0b020b8c043832703710346752805280170edc171819f01ca1cd400540599d26016477b815f08560694171819f01ca0c044e589f701a201820d2cef702be10ac02c816d8e6a02fa0afc2e303da313a02ccef705c60fbc02981ed00b103f60b6801081af2fdc06a401182ce035c07e8011023a1cdc0668227034a210c0bf8325182a3a9c41c40118022061c07e81a521b21dcc41a81f8818b1a2431386bd0cb900460b380d702be03f439b831f019a089c39e80d304fa)) (q (ReplayFast.packedGroup 6 0x391c03085730666062c31385ef046d05860088157128605644ee8861070a02041858a0301aa2804267806904921edc2b989fb082a01820afc0d5140105560aa8291062a271c4c2806f047905561248011142a0d941d687b50f6e390420a8061047a45f4148896b084e271a04ec9cf013a26820a9c9f9013a269a06bc0d7001900ce8a0803281a3055c008402581a200920a8c277021504662fb8118829b135467d414ba002116a0a4c57d09c21b9c00b406d8dce01b20a3ccbf01ba335a0a2cd5d01de381a0a1c57d1fbe1ddc20e41419bde350c0778de4827f0d8c1b08936815b02b40ca413d986209aa09cc20b073e35b420840d78642140406b81ad0eba43cc177861b0c9504de24884b4825b15f42839192824b04e40274025804a2a941838a9e823f35bc68680e31ae104766ac80eb1a9d046e2be8ed28233011c1678fb482271e3c0898de3098637d2089c4bd0411043e0f681ef002d04360ad80108093154c024410b92ea09b44d14059880a0162083c61500b103fe23a805881fb0ffc02c40f789ea016207ac3f900b103ce1fb805881df0fd402c40eb87e20162071c40300b10376200805881b70ff402c40d78b7a036a06ac73b0021034e039869081a30c54188830b153902a61078968812711a428e846481031cd4008404b809608fa036c48d120101ae27c805880cb005c28284ff079d010e3648866806f169c00b402d816603ec36a8dea803725ec32f8984801f18342f2803709a2418400c8ea5080e006c0cd802d00223d740668409001e3a4403283d700d618ac0ee83ed0872010c36c806d0d4e409406a819c80d7034c29e40659eba0fb401c81dd08661a3c00a8215041a07ea01cc0430db21a3481284351029006e007860d0cda006c00880cd0bca00dc7ae801920c23a94203800f1d2200b430684330c5218c4820845707da1254840860501022fc4252815c8037004406685e5006e3d74830800f0c1a0f5c33680d32081003e0168019006e41842f2806b00ca0f5c00781e5091e00447ae80cd0eca1cc47fa400f803200dc830802d00d601943068011019a003c1178093101a00e41f6400f9d4a1024016801b035a183405483ed042200dc00784370bca03ec43940a9802203342f280371eba0064830802d00d601941eb80150922372c29e40658c1a1154222845104020044032801480d700442f2803709a24184752806b0c1a3d7406680a907ae0fb424690410e6a19aa054c0371d4a1344016806b04a60934054801918de42dc23d8bf0815318341f680cd0bca00dc7ae801920c23a9420484d10036079c016806b04a609346e180a917e20ac4068853d09ae013a068c433086a19ac160873902b902a60c0860505821a3c2238e8702b901ae203819a805b00dc752840709a200b412a819b0c1a0fb4054906508a2006c016824b04a2006401b90611d4a10240f385e50c1a370c05a80d10a5601ac06b819d045a233a06bc28305624042068c451088a006429e84930c962fc4158804e80cb0fb4066868e805b02a4832801b03ce006401b90610c1a17947488065015e00b42228e9309aa02ac2c18c250a7a195c0ce402d8bca3a94054906500ca02bc20384090c1a0fb4748860d1f6200b472b845709ca10cc48e40659d22183403280f707d9019601b90610152419400c8ea5080e183400a8065015e3ca41f680b589ae137416b40af8aaa0042054c019006e02ec06884a9015202cc03540a981a212a405d8019006e418475284070812006c0f385e50c1a370c26880a904aa094412582b1033a02bc035d061002a01ac00880cd0a7902be05a8221048202bc02540a9803200dc83080bb01a212cc75284090036079c26880a90c1a0fb403584d50e09034675284090036079c3068dc3009e006401b90610c1a3a9420480bb0296034c06840bb8aa60042027c04f0175035611682e881a312d483480d081a712341f640d19d6a3bc2066c60d0389013e0278144819720a44ad40c581ba087433189b2807b00ac01e40bf81d220a205dc1450dee04240868d10815f1a1433f8dad021e3892025c04b022e249a04fc8d5013e04240898d1e813f36446bf810d1a25014e23c8058809f041c087810b1a29012e6a8810f1a3d00f671d818f07a500be00c8ec7099a110c769402787b6016200ec04f00b1005e215805300b1004601e817b004e005c008801d14ae05441bd81651096018402586990d5a034c2a483650e2e00bc0df882d0fae0742025c03d02f6009c0bf8017003a011413380fe804f005c00e831b050200441bd8129073e3e7c2dd90c3002e007418d801106f60a0415b8019004e456201ec01102aa04b401e80610e6e033400b801d0daa064c5ca817f01ca17aa01ec01102aa04b40748575096e005c00e831706f6295c0a88737019a0e5c86082290efe1e1435d8e45107e060c73f8699002e004439e80d3003a295c0a88549182a46340bf884301fd00760088187007a018404f87e10f0e00740bd815518b604b200ec03d00c2027c3f08757003a012c069403d81761cdc0bd80af04ea03fc05f80d50176070c00e80d30e6e05ec00b8011036e05d401e80f2813f061c0ed80bb003a034c07e817b01960d9418581510f8604b41d687b50f6e3a3c72280c5191244840ba85190a2a145c1df8059013e0352065c4f1003a034c0c3817b04ea) (ReplayFast.packedGroup 6 0x221c06685990b2a07ac0f48016809f004401681af035a002c0218029010e1b842de817d0e7604341bf808b009e015c0f487f6810f00441bf855902521c342bf81fd053d015e00885d502ae06b4080837f0ab201340f386e520f21df40678136809f022c1bf820b026500a60088157005a06b40058101008606bc08680290baa1cd47bb8f86809b3ddc027402980221cec1bf820b1cd6177c31584450c9d002e0088043005a06bc39d87d106fe082c3648057009a002c73585df0c962392005c011005a0204014808b0b4e002a02bc1af00e617743e4404d802215f41bf8559025214f434781210baa45c2014c0110afa06bc3e8837f0416055c2ac812903d2221c83c8029092a3aa406191912159010e008802d035e1cec0d687d106fe055c2ac8129008615f42838057009a205c0f881e90e0a41e401485db092a01cc4734057802215f42ac81291972240c74e8121204a14f2026c043025a002e0088507005a04341bf8157009a188c00b800f110e20747bb80a70016073a026c37f0416159a021c0110fa20134021850d0a22015c0c483d4808701340168043025a021a021c011009a010c01681af0e760dfc2ac812903e207a4382888720f2176c045864f00e618ac0a940878022055c0d6810106fe082c043808b110e3a4c0f58016810f013c2b387970d1501360088043005a1cec1bf820b0ab204a40f3888720f2022c099804d021e03347fa404d8022022c2ac81290b323fd2021c011005a06b43e8837f041604a42998535017a0d6c12885c5016e12448b88cb9014d00b6043837f041601340218cb901c200440468087009a010c1bf8cb922e2025406a802d021a05243788e471fe200443788e470ab2097c65c861f07ad052600880250ab2169c027825f197215f409480170146137c26b83e30e0a46143518ff520820902070d0eb0acd010e0088043021a055c7bb80950afa013404380d506fe082c2ac812901c200040a487d10406188409088e71cd5052615981ab0471038610590eb056608c2021c011021a055c7bb80950afa0234043802d0ab204a42d380430002220c29981491d3a0b342724043802202542be804d011a021c016837f0416055c87583c1056608e432283b910320f8c3258e9d00850256008802d021a055c0408061012a03840788b7d072e39043da88a31391038604a80d9938e1ad44f4409592b225ac4ad80d912ad0136008808d010e00b4086832b012a169c0088cb906fe45c410581570ace029c31181ff045e004437a8e4700c2040404f804d0d0a1a1c6d5409580220434016832b06fe082c0ab80951eee08c40fa8011011a021c105837f021a055c7bb823100321f442ac8129029e3ba40708eb50952054e2cd853c829f004400b837f1cd61cd43b2825c812b0044086802d0656053c311847f0022021c0ff8019120e1f4406a810d06fe055c2ac81291eee166473580950c9e09743158ee90a7a12a4070414f802204341bf820b02ae3ddc118853b1cd504e610580fb80221444286837f026600d40458524810f023404340a78efa419483c408780220dfc2ac90a300220434016808706fe082c0ab80a718de39ac83c8f771ea209641a385d51bc24192053c011014e03541bf820b02ae03ec443808b1ea209641d3911881f700440fb81f30032029c06a855902521e34382859b039a3e12053c01106fe082c0ab825d04b63d441a691710b36029c7de8eb5025212c2043c01106fe082c0ab8101010e03ec2be80b31dd245c412e8259069a16fa016c0110e7600b2046c5a5002100b6008820b06fe00b465c800d05661cd4046823280a7014c02e4133802214342888204825b169c008408d873e082c47a8ea904b500b601a81530252082c1cf837f0c2e04e47b3802d001a056404683bf1f4900b600881391ece054c0ab802d095201ec0968dea805b00442868157005a04ca09cc01102a604a4105839f06fe185c086815705f60bd43698353027205640068f77056612a4008837f0ab204a40a7823882b30044045864b0b4e127a0a9c011064204341bf81571eee051a0a7c59b1fe900de01b8010828f082c6d78e6a806f169401b8010815b18d405640a1811e1eda03fc07f0142330c0718b92814303f406d8b9c80ff051c5cc407d86de312c41787cd0c72153c0b7405d802201744ee807d0e72280a03ec0d5140201f44e6805d13ba00440ac895f0af604344a180f100c201fc30189fa80fb056c4dd805d13ba04344a181590142257a02ec15f02b2257c0b0857b029e250c430805d00d2273202ec161029e250c0ac895f02b626ec18d81531d4e017403e89a682a7053c4a1815912be05840ad89bb063626448a790df0a6d053e008816302b626ec06a8a0106ca05644af8acd139a0a0418d81651c82053c1a5839f02a505960ad89bb01aa28040ac895f06ca2b344e68a5713f6152418d828107561ed441388850e2e0c5434c897904363044837415b82be00440ad81638e6a280a0adc36902b2257c008815b13ba070403389fa82b705644af801102c601840ad894300fe43dc4fd416382b2257c2bd8397002203a41ce815b128505660ac81618102280a0acc0110e7600440ac89dd02c227340ab894314020afc4dd8163062a25e403782751321058e5008551057e0e2c1b1886100220b141ee82490902173406089fb0d32))) (q (q (ReplayFast.packedGroup 6 0x1416c4003825a1bd4375806d0dfe007403d8001011a016c03f80b907d2000c2468ed31b820f3406980b30029000e2d78113015e10ec046805b00fe020426683d5000600c401a811f006e002422b85cf044a10b40108022806f023405a809e803b023437f805b009100662178868801f0064046800f003a021c00b85d7077e01b40de886b0c3202c413b8273042627844c680d50c8a029c63786ff0de205744f38071127e216409583a5008a3ac40638c4302d600cc3428d8880573af44ad401d80da0234015800f0032007409681bd017a020402f86ff006e011c18a865f13d100de69c80571a7500ae00c800f006d006601581bd00a9003e03d83c10032102c0078087015e020c0ee843308ae033c31681bd10260efc20481d3010e02bc22b863509720f0403980a31fbe0294157813b013e3734343867f03aa3592051c1bd1026028a041c07b0c1a06f4409840b001e021c051401980f6021c0078083081a006404a8e930145006603d80870106003c06d840d088e0f0401881bd03a602bc05180cd1d26183480a8173055e0064347884d1ea242dc0ae40db837a3f44041800f0ab9020e205807a803302e485c807303c1003e03d80af037a00641e18bf301b6111c041800f0172078206dc1bd17e601ec1e08087014e0f8c00740a7815e077432591a6801f01ec205800f07860fb47a380ed010e066c0de8bf305e20acc14e8019053632e41d7815d0d4202c2007c1bd1f7e003c697407b837a01ec0de88131d4a04f406d8635089a111425c80a7099a03ec1f340a79d4a06f44098821011a029c00e8d2a81b71e4c096819a819f17740f240b1837a0542053cd3301b6078c0e540a3845620843438198803f01744c1893512a2007c4c240498092005a031c78522f9017e6a68d5701d6357a02bc0eb1a79014e068893a809f253c35f893c808f013c4bd402f8bf63aa2011c975130a040c4bd4015886a0052004c009025a00bc07780f5011a3842004c009025a00bc70180fd004500be004812d1a9635540758023811a0512004c0090046015c0298ea51d76377c0e4802f200e36ac0828d9920023022017cea51bbe02bc1a18e2301fa3864221802f00c60f9c2fb8343017214f426b8dab059e011c3cc87b1020a1b146cc90431c590026011805706860f9c05c814b014600241f480b10b5e0f3c77880e080af33a42eb85fe80a7008c75d8d62805302dc01440238686015c5d180a71aba036c6aa80231ad2410c68b8053015e110c1f380b90a7a135c0848d2280a717841dd83d300120f9c05881008047008c1668062805f02bc221814c8047029c6ae80db1aaa2e8c30883430d12008c05784431d4a34dc1f384b7017200bc29e805f09ae014c69140238c223b1c696888f09323a9402f80230296345a053c0a707cd015e04680e301ba38441f380b919ba0d0c7528ddb019e052c0518d950012041405880571d9a36a2067c0b9096e038c06e8e1119ba00741a180af088614f426a84d700c636a408c81050d1236548218e268087010c0678fe901ee353c0798d6681ef03d40718e0a819f010c297812d019e38740718d58819f036c07e8d6680871bfc75d804301ea045c6f240439fd2047402184ed019e03dc5d78bad1a8604542218d1b00c23b4c093411d8282045c08e40cf9d76048407b8efb019e0182090c121084a3582090ce0901de120c70b4099827e42c203cc3632161019622b84330cd5014e3448118809709bc4b7403d807a0484373804b019e3bea025c08d007a04b44228e3b03560484032808101aa01b437f809900f2195412f805300960574391844f01ae031201ed001025a023402481250c9e194c1c0803c824b16dc1f44121908a00da024cebb02420f9c000848d0172400422d804882433bec1e7803f0b5e0fa400b411b81ee009c6ff411381fe25ea087c26f12a902ee4538a20809302ec024807f00122152086c0af025e399a080c0b91de100468cd80108093012400840fb82360042066c0cd002100f601e801080cf019c00840a381460042070c2650021037e20a801081a71e4400840cf832e0042061ce47002102f641b8010817315f400840b789fe0042053c507002102562828010810f11fc008406d8e820042032c59f0021015e2ce8010809b166c00840438b2e0042016c559002100a6008857d00d9009605c89e8801700442ac812902ae082c1bf810d005a002c01490a3004a45c465c825f0baa010c1cf861703660a1c138835b009a169c74980010c3e005a026c0110a220002021c01103720cac08085af024a0f4c28583d6804b002c016810d004a0cac008837f041604a405281b302ae3ddc039801904160dfc2ee8238804b00440ab80291bd61564005837f214600b4086820b00ae00941cf81b30272010c00c807306fe1774026823880af082c07d8056808723ac02140578022055c0148deb00160dfc030802d041604a474981130c1606e41758c8b192612f461440298022002c016837f0ab200a48b88cb904be015400880570baa1d6424a81b9028616bc30085a300c9015e3ac8fde805300a4021c5d50085013e18a89de8087002c1bf820b01be051a014c00b005a1254059802903721b54008857d0a0e1392014c0110afa182c30684ea8017004401681af035a0dfc2ac81290086002c01480870dc205f42de804f01a6) (ReplayFast.packedGroup 6 0x24e2001c081002e034400d80030002017464488330eae0d9413a8f3904ee254c007810e8007000402e8c89104e20d464288330eae39041b28547179a2b348be8bc9110a002403086bb0602000c86f89a88037034400b812912d2282c05d82751052266c073800b02ee275a004c49900021d2c01f83d10042002200bc00100ba288464488330eae09dc13a826f130a26744d9800d1151004e49d800b133d003e0008951001a2562002c9731d0a2682001c04d0af61c24091800100ba025402389cf01ca10bc642876109c9000604080d5001e0efc0008a0d0026003c0468003005a00a403040038002004c068894f00062884007808d13b20cc409680a08003004c06880030756006c00080d5002604ac007801710ca282c4a2827513260afc4de8023139e01bc6b6800480470cc403487b70ae6037c0304017800600040958c850cbe09d407f8017107220ec42080970f961d5c011836504ee1a7c001826f099e009c49b8935127a035c49c40279c8a1dd482d82e5022204543418058804709d42bb865f1336253403c82771306132428084c480370efc007401781fe0e2c013803d00c210b407d40138062004c00b8003001e314c11e4017800609d4137899d001626ca009c00f0006004c13a8017001603140198311036a255a00bc6d712a6019c4c440138006314c13a908d0135003e01b80030756003c009815c801f000c00786d7002e00bc4c982631311004e007800307562e240078003002e004c06a8193227a076432f82750d3e0c2c4c5400f8046000c01b801700260eac0ae81690116002c742817720ae003c4a8801b1f1625ca011c023000600dc00b83ab007605740b4808b018a00cc6bd80391f16043a01dc0370006005c062810f000615ec67e826f00f242c449c83650f5a02a2019c0330af609bc858835f133d00ce4b0895706be1a7a011c037002e004c019803b018a000c1858041021e0c0475e80e5122a008a01dc00100060eac0ae81690116002c6b68e85228100ce001830b006e0eac0ae816901160f0c01c800b1d0a05dc0194039809a005c01b8013018a010405583c1011a021c057803b00720c24053404192b2027467e403b81ca22c4023403781a2000c00b838b006e00ec32f8577216201e404c835d06be0d9449d8277129a24d4137864d030a41e449c403b940a09244a240378026000c188830b006e273c42589bc806f035400b8003190a20e43ba830b06220c540688013009203e4137884b0daa25c43ce899e802f035400180170026034450a894f20ea202c3ba884b0f6e0cc44ec4017802e2674017c2750005005e06a8013142a005c4a7896b000628844058a0d06f221e41378277007626cc4c288850416061418080ad0465005e06a8a210116000c0e089c720ae003c4c28e8504de26ca009c0610006004c0178037025201040788043002e273c13a8993140a03240bb89bc808702fc030404180060eac00e896112c6321413a909509e220e4420895312b216ac3ab8cb904ee17e4060895112ae0a0418c8c110d32128a01bc01300633ecc001402f8026018450a896b011a000c1d5815d01b209d4278899d005e022c13b8e85130900be05580c50cde06c46bc401780c2031400b8ff8804f009c642865f107a1d4c04940138256018400180d101aa00dc0178013128a253c4a3894d04ea197c04281c1126e010c49e401382560d8c00985731f52062c41c8775061641d4018804880272854510880b018e01040bb8013035100de20980c50096013c01b8040809f15cc393826f107226c48c389aa809709bc49c402f825600bc4a3894d009e09d40e08937008705dc49d402f8d7600bc02086bf139e01d40244041942a01044ec402f825609dc13a8031005e202c0bb899c806309dc10f80d712f900be1c5824920ea0c043b990e3106a32144bd402b81a2251a00bc063107d000e0468017000601b403089df00530f9c07f812d0235005e03680d513ce000c030808113d200a44d186611efa005c41c895b0eea034449f83bf009500a6028806d01aa279c014812b01a224fc1df89e110b2031c0bb81a90c762632014c06d010227a44ad8359002f000c030806d0102106c4f4400380a201b404089e900060254014895b13be197c5fb801700b6268c0078bdb12e900a6028806d01a20354425889310b1000e0968002802f039407c802a80070234028806d010227a44ef865f01fe000c36a80171c2600a43378107126225d44ad80550f39005e36a806b008627844498017019500a67078e13005200bc2fd91610061016e02684930db20222028c06d00a2015e04089e880ab0394414405180da27244ef85770cbe02341c880d50e4e279c41c883f0f0a3d0c4ad805101a224fc096808e80a3277c2bb83910cbe1c9c41f87851e86256c41c877513ce27845e180d1127d012e5e189e0809324f44e88bc313ad011e4ac8829139d00f607f87ae806f02044a78155144100d60688968806302bc032402d816e0242011c08d1fb9004605b8010804300b412f401d803a0e5c1c489e8803b256c1c5896a802f039435d84bf01a60182001c6ff000602340968fe9002d005613489aa8013035401e805100110016058804b0215000e1f3852f025a1bfc0018327002a1bac37a8001000a13345f04015811a0122002c0af0172023424680d3021a)) (q (ReplayFast.packedGroup 4 0x138c4f0848920250016001806d00ad000e06a83ab000a21ec0048003000e0d94000805d1912209c72088330eae0014006800100ba32244198757104e39041b283ab1e7209bc0078081003a17e413a80131311003e52b908d12b245f4030400d8756258c4a3838922fa17e479c8061002a26fc0c989d0800b000c002802b000201740038c8910661d5c4188755000604c419890d9001a274403b827700de25f2002c00100ba001c64488330eae20bc3e6854d0c72005c007827506623ac413b826f00e2000402e86b302de264c0228004802f005c029800d800201740038c8910661d5c13a833104ee09bc4c489b512e200344cf4017800201740038c8910621d5486c800f81a20022003c0031426003c4eb80811442001c4a68a57138a00d41af8066800f003c4eb808114420e2c0018a1300020174098889504ea27144cd86b305020c6c0228c1112d2007c18a8006801f000c509800100ba0e1400786f9129a153c44a8331138a1ed43db86b3106a1dd409a80c10186018426580811441003e068896901ce0204510830b0006284c2bd80f105c201841af908d1389000e000805d000641d43bd883319121dd43db8275066209dc4cd89d713060034264400380060026000805d129a322441987570df209dc13a8f3904de24d449b893d001a) (q (ReplayFast.packedGroup 2 0x17403e89de800b034403681690002001c03080050e42000c02e895b003a05740128b8f01d203543bf85eb1c8a268c3af81770015001e0368001000601744ef800712b6034449f807d001303544f34007809a00142bb865f00020174217808d00da1c2400181231df220a441c883d01ca1d4c00c83d90022) (ReplayFast.packedGroup 0 0x1b4001800900da000c002893f0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29757 : (runProg 6 (evenMask 217) (s29757,get4 s29757 0) p29757).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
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
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h24 h56 h64 h67 h72 h76 h80 h98 h103 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s29757 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3771,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1039,(R (R Z4874 u8 8) u72 72),Z1039,Z1039⟩,⟨Z1837,Z6178,Z1837,Z1837⟩,⟨(R u113 Z2605 113),Z7770,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z282,Z4138,Z282,Z282⟩,⟨(R u93 Z1281 93),Z5284,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2077 u103 103) u120 120),Z6436,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u56 Z2852 56)⟩,⟨⟨(R (R Z563 u67 67) u76 76),Z4535,(R (R Z563 u67 67) u76 76),(R (R Z563 u67 67) u76 76)⟩,⟨Z1413,Z5531,Z1413,Z1413⟩,⟨Z2270,Z6684,Z2270,Z2270⟩,(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨Z907,(R (R Z4794 u8 8) u72 72),Z907,Z907⟩,⟨(R u93 Z1535 93),Z5974,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2420 109),Z7181,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1108 24),(R (R Z4903 u8 8) u72 72),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u98 Z1858 98),Z6238,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u124 Z2669 124),Z7810,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4223 u103 103),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1341,Z5342,Z1341,Z1341⟩,⟨Z2159,Z6528,Z2159,Z2159⟩,(R u124 Z2973 124)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4643 u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u124 Z1448 124),Z5611,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u109 Z2313 109),Z6772,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3211⟩,⟨⟨Z941,(R (R Z4814 u8 8) u72 72),Z941,Z941⟩,⟨(R u93 Z1591 93),Z6010,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u128 Z2478 128),Z7345,(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3886,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1155 24),Z5118,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1948,Z6288,Z1948,Z1948⟩,Z2768⟩,⟨⟨Z459,Z4326,Z459,Z459⟩,⟨Z1360,Z5424,Z1360,Z1360⟩,⟨Z2203,Z6604,Z2203,Z2203⟩,(R Z3020 u60 60)⟩,⟨⟨Z722,(R (R Z4758 u8 8) u72 72),Z722,Z722⟩,⟨(R u93 Z1486 93),(R Z5717 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2331 45),Z6835,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨Z991,(R (R Z4832 u8 8) u72 72),Z991,Z991⟩,⟨(R u98 Z1750 98),Z6052,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u113 Z2519 113),Z7540,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4013 u8 8) u72 72),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1199 u88 88),Z5216,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1996,Z6388,Z1996,Z1996⟩,(R u56 Z2796 56)⟩,⟨⟨(R Z509 u76 76),Z4466,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1392,Z5474,Z1392,Z1392⟩,⟨Z2236,Z6640,Z2236,Z2236⟩,Z3051⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R (R Z4776 u8 8) u72 72) u103 103),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1502 29),Z5800,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2363 109),Z6867,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3366⟩,⟨⟨(R u24 Z1007 24),(R (R Z4852 u8 8) u72 72),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1789,Z6106,Z1789,Z1789⟩,⟨(R u113 (R u98 Z2556 98) 113),Z7625,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3799,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1065,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1065,Z1065⟩,⟨(R u98 Z1846 98),Z6198,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2615 113),Z7780,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z292,(R Z4159 u103 103),Z292,Z292⟩,⟨(R u93 Z1293 93),Z5312,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2083,Z6498,Z2083,Z2083⟩,(R u49 Z2895 49)⟩,⟨⟨(R u12 Z569 12),Z4551,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1418,Z5545,Z1418,Z1418⟩,⟨(R u124 Z2276 124),Z6696,(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z922,(R (R Z4800 u8 8) u72 72),Z922,Z922⟩,⟨(R u29 Z1556 29),Z5986,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2456 u64 64),Z7240,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3874,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1128,Z5072,Z1128,Z1128⟩,⟨Z1864,Z6252,Z1864,Z1864⟩,⟨(R u113 Z2708 113),Z7825,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R (R Z349 u67 67) u72 72) u103 103),Z4247,(R (R (R Z349 u67 67) u72 72) u103 103),(R (R (R Z349 u67 67) u72 72) u103 103)⟩,⟨Z1345,Z5363,Z1345,Z1345⟩,⟨(R u98 Z2171 98),Z6574,(R u98 Z2171 98),(R u98 Z2171 98)⟩,(R u124 Z2983 124)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4670,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u124 Z1457 124),(R Z5617 u103 103),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2317 109),Z6798,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3237⟩,⟨⟨Z959,(R (R (R Z4818 u8 8) u72 72) u103 103),Z959,Z959⟩,⟨(R u93 Z1595 93),Z6018,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2490 49),Z7378,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z3986 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1167,Z5158,Z1167,Z1167⟩,⟨Z1960,Z6360,Z1960,Z1960⟩,Z2778⟩,⟨⟨(R u12 Z475 12),Z4378,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1374,Z5438,Z1374,Z1374⟩,⟨Z2212,Z6612,Z2212,Z2212⟩,(R u124 Z3028 124)⟩,⟨⟨(R Z748 u16 16),(R (R Z4762 u8 8) u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1490 93),Z5724,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2335 45),Z6850,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3319⟩,⟨⟨(R u24 Z995 24),(R (R Z4838 u8 8) u72 72),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u98 Z1754 98),Z6070,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u49 Z2524 49),Z7544,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4022 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5238,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2002,Z6408,Z2002,Z2002⟩,Z2831⟩,⟨⟨(R u12 Z519 12),Z4475,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1400,Z5508,Z1400,Z1400⟩,⟨Z2240,Z6656,Z2240,Z2240⟩,(R u128 (R u124 Z3084 124) 128)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4782 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1507 29),(R Z5821 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2382,Z6875,Z2382,Z2382⟩,Z3382⟩,⟨⟨Z1018,(R (R Z4858 u8 8) u72 72),Z1018,Z1018⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),Z6120,(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩,⟨(R u49 Z2577 49),Z7706,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3842,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1082 93),(R (R Z4884 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1850,Z6206,Z1850,Z1850⟩,⟨Z2628,Z7798,Z2628,Z2628⟩⟩,⟨⟨(R Z296 u72 72),Z4186,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1321,Z5318,Z1321,Z1321⟩,⟨(R u109 Z2116 109),Z6506,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u12 Z579 12),Z4583,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u12 Z1425 12),Z5570,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u124 Z2285 124),Z6753,(R u124 Z2285 124),(R u124 Z2285 124)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z927,(R (R Z4804 u8 8) u72 72),Z927,Z927⟩,⟨(R u29 Z1566 29),Z5996,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7265,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3495⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3878,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z1142 u88 88),Z5093,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 Z1886 45),Z6264,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2720 113),Z7844,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z429,Z4262,Z429,Z429⟩,⟨Z1350,Z5380,Z1350,Z1350⟩,⟨(R u98 Z2180 98),Z6582,(R u98 Z2180 98),(R u98 Z2180 98)⟩,(R u124 Z2987 124)⟩,⟨⟨Z671,Z4730,Z671,Z671⟩,⟨(R u29 Z1471 29),Z5667,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2321 109),Z6810,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u128 Z3293 128)⟩,⟨⟨Z971,(R (R Z4824 u8 8) u72 72),Z971,Z971⟩,⟨(R u128 (R u80 Z1642 80) 128),Z6030,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u113 Z2507 113),Z7490,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3594⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z3994 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1191,(R Z5165 u103 103),Z1191,Z1191⟩,⟨(R u98 Z1967 98),Z6372,(R u98 Z1967 98),(R u98 Z1967 98)⟩,(R Z2782 u120 120)⟩,⟨⟨Z495,Z4429,Z495,Z495⟩,⟨Z1381,(R Z5446 u103 103),Z1381,Z1381⟩,⟨Z2224,Z6620,Z2224,Z2224⟩,(R u124 Z3033 124)⟩,⟨⟨Z768,(R (R Z4768 u8 8) u72 72),Z768,Z768⟩,⟨(R u93 Z1494 93),(R Z5766 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2339 45),Z6856,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3333⟩,⟨⟨Z999,(R (R Z4842 u8 8) u72 72),Z999,Z999⟩,⟨(R u98 (R Z1760 u97 97) 98),Z6080,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u49 Z2531 49),Z7580,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3680⟩⟩,⟨⟨⟨Z247,(R (R Z4029 u8 8) u72 72),Z247,Z247⟩,⟨(R u24 Z1212 24),Z5256,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u56 Z2033 56),Z6420,(R u56 Z2033 56),(R u56 Z2033 56)⟩,(R (R Z2838 u103 103) u120 120)⟩,⟨⟨Z531,Z4507,Z531,Z531⟩,⟨Z1404,(R Z5513 u103 103),Z1404,Z1404⟩,⟨(R u12 Z2246 12),Z6664,(R u12 Z2246 12),(R u12 Z2246 12)⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4786 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1527 93),Z5954,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2386 45),Z7010,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3434⟩,⟨⟨Z1025,(R (R Z4862 u8 8) u72 72),Z1025,Z1025⟩,⟨Z1823,Z6138,Z1823,Z1823⟩,⟨(R u49 Z2587 49),Z7712,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3854,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1096 24),(R (R Z4892 u8 8) u72 72),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1854,Z6214,Z1854,Z1854⟩,⟨(R u124 Z2662 124),Z7803,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z314,Z4206,Z314,Z314⟩,⟨Z1328,Z5328,Z1328,Z1328⟩,⟨Z2136,Z6516,Z2136,Z2136⟩,Z2946⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4615,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1441,Z5589,Z1441,Z1441⟩,⟨(R u45 Z2299 45),Z6760,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3182 u64 64)⟩,⟨⟨Z932,(R (R Z4808 u8 8) u72 72),Z932,Z932⟩,⟨(R u93 Z1580 93),Z6002,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u80 Z2470 80),Z7278,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3882,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1146,Z5105,Z1146,Z1146⟩,⟨(R (R Z1920 u97 97) u103 103),Z6274,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R u56 Z2748 56)⟩,⟨⟨(R u65 Z446 65),Z4310,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1356,Z5419,Z1356,Z1356⟩,⟨Z2191,Z6590,Z2191,Z2191⟩,Z2997⟩,⟨⟨(R u80 Z708 80),(R (R Z4754 u8 8) u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1476 29),(R Z5685 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2325 109),Z6830,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u128 Z3300 128)⟩,⟨⟨(R Z986 u67 67),(R (R Z4828 u8 8) u72 72),(R Z986 u67 67),(R Z986 u67 67)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6040,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2512 113),Z7514,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3616⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u76 76),(R (R Z4003 u8 8) u72 72),(R (R Z191 u67 67) u76 76),(R (R Z191 u67 67) u76 76)⟩,⟨(R Z1195 u88 88),Z5199,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1983,Z6380,Z1983,Z1983⟩,(R Z2786 u120 120)⟩,⟨⟨Z505,Z4446,Z505,Z505⟩,⟨Z1386,Z5455,Z1386,Z1386⟩,⟨Z2231,Z6632,Z2231,Z2231⟩,Z3041⟩,⟨⟨(R u80 Z813 80),(R (R Z4772 u8 8) u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1498 93),Z5782,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2359 109),Z6861,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3351⟩,⟨⟨Z1003,(R (R Z4848 u8 8) u72 72),Z1003,Z1003⟩,⟨Z1765,Z6088,Z1765,Z1765⟩,⟨(R u113 Z2552 113),Z7612,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3716⟩⟩,⟨⟨⟨(R Z268 u8 8),(R (R Z4045 u8 8) u72 72),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1254,Z5272,Z1254,Z1254⟩,⟨(R u56 Z2042 56),Z6428,(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u56 (R u24 Z2844 24) 56)⟩,⟨⟨Z557,Z4526,Z557,Z557⟩,⟨Z1409,Z5520,Z1409,Z1409⟩,⟨(R u12 Z2257 12),Z6680,(R u12 Z2257 12),(R u12 Z2257 12)⟩,(R u124 Z3093 124)⟩,⟨⟨Z883,(R (R Z4790 u8 8) u72 72),Z883,Z883⟩,⟨(R u93 Z1531 93),Z5962,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2397 45),Z7154,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3456⟩,⟨⟨Z1035,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1035,Z1035⟩,⟨Z1827,Z6154,Z1827,Z1827⟩,⟨(R u49 Z2591 49),Z7719,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3793,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1040 u88 88),(R (R Z4875 u8 8) u72 72),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1838,Z6180,Z1838,Z1838⟩,⟨(R u113 Z2612 113),Z7771,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z283,Z4142,Z283,Z283⟩,⟨(R u93 Z1286 93),(R Z5291 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6440,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,(R u56 (R u24 Z2853 24) 56)⟩,⟨⟨(R Z564 u67 67),Z4546,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1414,Z5533,Z1414,Z1414⟩,⟨(R u124 Z2271 124),Z6690,(R u124 Z2271 124),(R u124 Z2271 124)⟩,(R u124 Z3098 124)⟩,⟨⟨Z908,(R (R Z4797 u8 8) u72 72),Z908,Z908⟩,⟨(R u93 Z1536 93),Z5976,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2421 109),Z7207,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1111 24),Z5059,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u98 Z1859 98),Z6240,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u124 Z2674 124),Z7818,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z340,Z4227,Z340,Z340⟩,⟨Z1342,Z5343,Z1342,Z1342⟩,⟨(R Z2160 u34 34),Z6570,(R Z2160 u34 34),(R Z2160 u34 34)⟩,(R u124 Z2975 124)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4647 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1450,Z5612,Z1450,Z1450⟩,⟨(R u109 Z2314 109),Z6774,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3232 u64 64)⟩,⟨⟨Z953,(R (R Z4815 u8 8) u72 72),Z953,Z953⟩,⟨(R u93 Z1592 93),Z6012,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u80 Z2479 80),Z7346,(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z3978 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1158 24),Z5129,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u98 Z1951 98),Z6350,(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z2769⟩,⟨⟨(R u12 Z460 12),(R Z4338 u103 103),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1368,Z5433,Z1368,Z1368⟩,⟨Z2209,Z6606,Z2209,Z2209⟩,(R Z3021 u60 60)⟩,⟨⟨Z724,(R (R Z4759 u8 8) u72 72),Z724,Z724⟩,⟨(R u93 Z1487 93),Z5718,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2332 45),Z6837,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u128 (R Z3314 u120 120) 128)⟩,⟨⟨Z992,(R (R Z4833 u8 8) u72 72),Z992,Z992⟩,⟨(R u98 Z1751 98),Z6058,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z7541,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3644⟩⟩,⟨⟨⟨Z218,(R (R Z4015 u8 8) u72 72),Z218,Z218⟩,⟨Z1200,Z5221,Z1200,Z1200⟩,⟨Z1998,Z6392,Z1998,Z1998⟩,(R u56 Z2797 56)⟩,⟨⟨(R Z511 u76 76),Z4467,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1394,Z5479,Z1394,Z1394⟩,⟨Z2237,Z6644,Z2237,Z2237⟩,(R u128 (R u124 Z3079 124) 128)⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R Z4777 u8 8) u72 72),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1503 29),Z5801,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2364 109),Z6869,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3372⟩,⟨⟨(R u24 Z1008 24),(R (R Z4853 u8 8) u72 72),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1799,Z6114,Z1799,Z1799⟩,⟨(R u113 Z2557 113),Z7698,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3800,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1070 93),(R (R (R Z4881 u8 8) u72 72) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u98 Z1847 98),Z6200,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u113 Z2616 113),Z7785,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z293,Z4162,Z293,Z293⟩,⟨(R u93 Z1299 93),Z5313,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2084 45),Z6500,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u12 Z573 12),(R Z4559 u103 103),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u12 Z1419 12),Z5557,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2279,Z6704,Z2279,Z2279⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z923,(R (R Z4801 u8 8) u72 72),Z923,Z923⟩,⟨(R u29 Z1557 29),Z5988,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2457 u16 16),Z7241,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3489⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3875,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1138,Z5073,Z1138,Z1138⟩,⟨Z1869,Z6258,Z1869,Z1869⟩,⟨(R u113 Z2713 113),Z7833,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R (R Z351 u67 67) u72 72) u103 103),Z4250,(R (R (R Z351 u67 67) u72 72) u103 103),(R (R (R Z351 u67 67) u72 72) u103 103)⟩,⟨Z1347,Z5375,Z1347,Z1347⟩,⟨(R u98 Z2176 98),Z6576,(R u98 Z2176 98),(R u98 Z2176 98)⟩,(R u124 Z2984 124)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4687,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1460 u76 76),Z5623,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 Z2318 109),Z6800,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u128 Z3242 128)⟩,⟨⟨Z960,(R (R Z4819 u8 8) u72 72),Z960,Z960⟩,⟨Z1606,Z6020,Z1606,Z1606⟩,⟨(R u49 Z2492 49),Z7383,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3987 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1186,Z5159,Z1186,Z1186⟩,⟨(R u98 Z1961 98),Z6366,(R u98 Z1961 98),(R u98 Z1961 98)⟩,Z2779⟩,⟨⟨Z478,Z4422,Z478,Z478⟩,⟨Z1376,Z5441,Z1376,Z1376⟩,⟨Z2217,Z6614,Z2217,Z2217⟩,(R u124 Z3029 124)⟩,⟨⟨(R u80 Z755 80),(R (R Z4763 u8 8) u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1491 93),(R Z5725 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2336 45),Z6851,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3320⟩,⟨⟨(R u24 Z996 24),(R (R Z4839 u8 8) u72 72),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u98 Z1755 98),Z6074,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u49 Z2526 49),Z7552,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4023 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1206 24),Z5246,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2003,Z6414,Z2003,Z2003⟩,(R (R Z2834 u103 103) u120 120)⟩,⟨⟨(R u12 Z522 12),Z4479,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1401,Z5509,Z1401,Z1401⟩,⟨Z2241,Z6658,Z2241,Z2241⟩,(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4783 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1508 29),Z5841,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2383 45),Z6876,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3385⟩,⟨⟨Z1019,(R (R Z4859 u8 8) u72 72),Z1019,Z1019⟩,⟨(R (R Z1815 u67 67) u97 97),Z6128,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u49 Z2578 49),Z7707,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3843,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1083 93),(R (R Z4887 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1851,Z6208,Z1851,Z1851⟩,⟨(R u56 Z2641 56),Z7799,(R u56 Z2641 56),(R u56 Z2641 56)⟩⟩,⟨⟨(R Z297 u72 72),Z4187,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1322,Z5321,Z1322,Z1322⟩,⟨(R u109 Z2121 109),Z6508,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u12 Z580 12),Z4587,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u12 Z1427 12),Z5586,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R Z2290 u76 76),Z6756,(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3158⟩,⟨⟨Z929,(R (R (R Z4805 u8 8) u72 72) u103 103),Z929,Z929⟩,⟨(R u29 Z1567 29),Z5998,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z7268,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3879,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1143 u88 88),Z5101,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z1905 109),Z6268,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2731,Z7846,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z434 65),Z4266,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1353,Z5381,Z1353,Z1353⟩,⟨(R u98 Z2182 98),Z6584,(R u98 Z2182 98),(R u98 Z2182 98)⟩,(R u124 Z2988 124)⟩,⟨⟨(R Z693 u16 16),Z4731,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1472 29),Z5671,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2322 109),Z6811,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u128 Z3294 128)⟩,⟨⟨Z980,(R (R Z4825 u8 8) u72 72),Z980,Z980⟩,⟨(R u80 Z1644 80),Z6034,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2508 113),Z7493,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3613⟩⟩,⟨⟨⟨Z183,(R (R Z3998 u8 8) u72 72),Z183,Z183⟩,⟨Z1192,Z5176,Z1192,Z1192⟩,⟨(R u98 Z1968 98),Z6374,(R u98 Z1968 98),(R u98 Z1968 98)⟩,(R Z2783 u120 120)⟩,⟨⟨Z502,Z4435,Z502,Z502⟩,⟨Z1383,Z5447,Z1383,Z1383⟩,⟨Z2225,Z6622,Z2225,Z2225⟩,(R u124 Z3034 124)⟩,⟨⟨Z776,(R (R Z4769 u8 8) u72 72),Z776,Z776⟩,⟨(R u93 Z1495 93),(R Z5767 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2356 109),Z6857,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3335⟩,⟨⟨(R u24 Z1000 24),(R (R Z4843 u8 8) u72 72),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z6082,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u113 Z2549 113),Z7582,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3684⟩⟩,⟨⟨⟨Z256,(R (R Z4031 u8 8) u72 72),Z256,Z256⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5258,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z2035,Z6422,Z2035,Z2035⟩,(R Z2839 u103 103)⟩,⟨⟨Z550,Z4510,Z550,Z550⟩,⟨Z1406,Z5514,Z1406,Z1406⟩,⟨(R u12 Z2249 12),Z6668,(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R u128 (R u124 Z3090 124) 128)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4787 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1528 93),Z5956,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2394 45),Z7029,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3451⟩,⟨⟨Z1029,(R (R Z4863 u8 8) u72 72),Z1029,Z1029⟩,⟨Z1824,Z6142,Z1824,Z1824⟩,⟨(R u49 Z2588 49),Z7714,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3855,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1099 24),(R (R Z4893 u8 8) u72 72),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u98 Z1855 98),Z6218,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u124 Z2663 124),Z7804,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z315,Z4207,Z315,Z315⟩,⟨Z1330,Z5330,Z1330,Z1330⟩,⟨Z2152,Z6518,Z2152,Z2152⟩,Z2964⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4619,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u124 Z1443 124),Z5597,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2302 45),Z6762,(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u128 Z3195 128)⟩,⟨⟨Z933,(R (R Z4811 u8 8) u72 72),Z933,Z933⟩,⟨(R u93 Z1581 93),Z6004,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z7285,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3883,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1147 u88 88),Z5106,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1924,Z6276,Z1924,Z1924⟩,(R u56 Z2749 56)⟩,⟨⟨(R u65 Z447 65),Z4314,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1357,Z5421,Z1357,Z1357⟩,⟨Z2197,Z6592,Z2197,Z2197⟩,Z2999⟩,⟨⟨(R u80 Z709 80),(R (R Z4755 u8 8) u72 72),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1483 29),Z5701,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2326 109),Z6831,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨(R Z988 u67 67),(R (R Z4829 u8 8) u72 72),(R Z988 u67 67),(R Z988 u67 67)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6046,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2514 113),Z7516,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3618⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u72 72) u76 76),(R (R Z4006 u8 8) u72 72),(R (R (R Z192 u67 67) u72 72) u76 76),(R (R (R Z192 u67 67) u72 72) u76 76)⟩,⟨(R Z1196 u88 88),Z5207,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1984,Z6382,Z1984,Z1984⟩,Z2787⟩,⟨⟨(R Z506 u76 76),Z4451,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1388,(R Z5465 u103 103),Z1388,Z1388⟩,⟨Z2232,Z6634,Z2232,Z2232⟩,Z3042⟩,⟨⟨(R u80 Z819 80),(R (R Z4773 u8 8) u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1499 93),(R Z5789 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2360 109),Z6863,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3352⟩,⟨⟨Z1004,(R (R Z4849 u8 8) u72 72),Z1004,Z1004⟩,⟨Z1770,Z6092,Z1770,Z1770⟩,⟨(R u113 Z2553 113),Z7613,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3718⟩⟩,⟨⟨⟨(R Z269 u8 8),(R (R Z4046 u8 8) u72 72),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u29 Z1255 29),(R Z5277 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u56 Z2044 56),Z6430,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u56 Z2846 56)⟩,⟨⟨(R (R Z559 u67 67) u76 76),Z4530,(R (R Z559 u67 67) u76 76),(R (R Z559 u67 67) u76 76)⟩,⟨Z1410,Z5522,Z1410,Z1410⟩,⟨(R u12 Z2260 12),Z6681,(R u12 Z2260 12),(R u12 Z2260 12)⟩,(R u124 Z3094 124)⟩,⟨⟨Z904,(R (R (R Z4791 u8 8) u72 72) u103 103),Z904,Z904⟩,⟨(R u93 Z1532 93),Z5964,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2398 45),Z7165,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3458⟩,⟨⟨(R Z1036 u88 88),(R (R Z4869 u8 8) u72 72),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1828,Z6156,Z1828,Z1828⟩,⟨(R u113 Z2602 113),Z7723,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3794,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1041 u88 88),(R (R (R Z4876 u8 8) u72 72) u103 103),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1844 u34 34),Z6184,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u113 Z2613 113),Z7776,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z290,Z4146,Z290,Z290⟩,⟨(R u93 Z1287 93),Z5296,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6442,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,(R u56 (R u24 Z2856 24) 56)⟩,⟨⟨(R u12 Z567 12),Z4547,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1415,Z5535,Z1415,Z1415⟩,⟨Z2273,Z6692,Z2273,Z2273⟩,(R u124 Z3102 124)⟩,⟨⟨Z920,(R (R Z4798 u8 8) u72 72),Z920,Z920⟩,⟨(R u29 Z1554 29),Z5978,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2424 109),Z7212,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1114,Z5064,Z1114,Z1114⟩,⟨(R u98 Z1860 98),Z6242,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R Z2677 u120 120),Z7823,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R (R Z347 u67 67) u72 72),Z4231,(R (R Z347 u67 67) u72 72),(R (R Z347 u67 67) u72 72)⟩,⟨Z1343,Z5352,Z1343,Z1343⟩,⟨(R Z2162 u34 34),Z6572,(R Z2162 u34 34),(R Z2162 u34 34)⟩,(R u124 Z2976 124)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4651,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u124 Z1452 124),Z5615,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2315 109),Z6793,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3234 u64 64)⟩,⟨⟨Z957,(R (R Z4816 u8 8) u72 72),Z957,Z957⟩,⟨(R u93 Z1593 93),Z6014,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z7351,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z3979 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1160,Z5139,Z1160,Z1160⟩,⟨(R u98 Z1956 98),Z6352,(R u98 Z1956 98),(R u98 Z1956 98)⟩,Z2770⟩,⟨⟨(R u12 Z471 12),Z4342,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1369,Z5434,Z1369,Z1369⟩,⟨Z2210,Z6608,Z2210,Z2210⟩,(R Z3023 u60 60)⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4760 u8 8) u72 72) u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1488 93),Z5719,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2333 45),Z6848,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3317⟩,⟨⟨Z993,(R (R Z4836 u8 8) u72 72),Z993,Z993⟩,⟨(R u98 Z1752 98),Z6060,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2522,Z7542,Z2522,Z2522⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z4017 u8 8) u72 72) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1202 24),Z5222,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2000,Z6394,Z2000,Z2000⟩,Z2807⟩,⟨⟨Z512,Z4470,Z512,Z512⟩,⟨Z1395,Z5492,Z1395,Z1395⟩,⟨Z2238,Z6648,Z2238,Z2238⟩,(R u124 Z3082 124)⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4778 u8 8) u72 72),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1504 29),Z5805,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2365 109),Z6870,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3373⟩,⟨⟨Z1009,(R (R Z4854 u8 8) u72 72),Z1009,Z1009⟩,⟨(R (R Z1812 u97 97) u103 103),Z6116,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z7703,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1076 93),(R (R (R Z4882 u8 8) u72 72) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u98 Z1848 98),Z6202,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 Z2617 113),Z7789,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z294 u72 72),Z4171,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1304,Z5314,Z1304,Z1304⟩,⟨(R u109 Z2110 109),Z6502,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u113 Z2927 113)⟩,⟨⟨(R u12 Z574 12),Z4563,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u12 Z1421 12),(R Z5559 u103 103),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u124 Z2280 124),Z6723,(R u124 Z2280 124),(R u124 Z2280 124)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z924,(R (R Z4802 u8 8) u72 72),Z924,Z924⟩,⟨(R u29 Z1564 29),Z5993,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7244,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3876,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1139,Z5078,Z1139,Z1139⟩,⟨Z1871,Z6260,Z1871,Z1871⟩,⟨(R u113 Z2714 113),Z7834,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z352 u67 67) u103 103),Z4251,(R (R Z352 u67 67) u103 103),(R (R Z352 u67 67) u103 103)⟩,⟨Z1348,Z5376,Z1348,Z1348⟩,⟨(R u98 Z2177 98),Z6578,(R u98 Z2177 98),(R u98 Z2177 98)⟩,(R u124 Z2985 124)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4703,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1468 29),Z5624,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2319 109),Z6801,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3263⟩,⟨⟨Z967,(R (R Z4820 u8 8) u72 72),Z967,Z967⟩,⟨(R (R Z1629 u16 16) u64 64),Z6022,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2505 49),Z7388,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3591⟩⟩,⟨⟨⟨Z141,(R (R Z3990 u8 8) u72 72),Z141,Z141⟩,⟨Z1187,Z5163,Z1187,Z1187⟩,⟨(R u98 Z1962 98),Z6368,(R u98 Z1962 98),(R u98 Z1962 98)⟩,Z2780⟩,⟨⟨Z491,Z4426,Z491,Z491⟩,⟨Z1377,Z5442,Z1377,Z1377⟩,⟨Z2220,Z6616,Z2220,Z2220⟩,(R u124 Z3031 124)⟩,⟨⟨(R u80 Z756 80),(R (R Z4766 u8 8) u72 72),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1492 93),Z5737,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2337 45),Z6852,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3321⟩,⟨⟨Z997,(R (R Z4840 u8 8) u72 72),Z997,Z997⟩,⟨(R u98 Z1756 98),Z6076,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u49 Z2527 49),Z7553,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4026 u8 8) u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5248,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2030,Z6416,Z2030,Z2030⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z528,Z4487,Z528,Z528⟩,⟨Z1402,Z5510,Z1402,Z1402⟩,⟨Z2242,Z6660,Z2242,Z2242⟩,(R u124 Z3087 124)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4784 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1509 29),Z5842,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2384 45),Z6951,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3388⟩,⟨⟨Z1023,(R (R (R Z4860 u8 8) u72 72) u103 103),Z1023,Z1023⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),Z6134,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,⟨(R u49 Z2579 49),Z7708,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u97 97),Z3847,(R (R (R u65 Z34 65) u67 67) u97 97),(R (R (R u65 Z34 65) u67 67) u97 97)⟩,⟨(R u93 Z1088 93),(R (R Z4888 u8 8) u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1852,Z6210,Z1852,Z1852⟩,⟨(R u56 Z2647 56),Z7800,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z299 u72 72),Z4198,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1323,Z5325,Z1323,Z1323⟩,⟨(R u109 Z2122 109),Z6512,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u12 Z581 12),(R Z4591 u103 103),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u12 Z1430 12),Z5587,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 Z2297 45),Z6757,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R Z3179 u64 64)⟩,⟨⟨Z930,(R (R Z4806 u8 8) u72 72),Z930,Z930⟩,⟨(R u29 Z1568 29),Z6000,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u80 Z2468 80),Z7273,(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3500⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3880,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z1144 u88 88),Z5102,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z1906 109),Z6270,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2734⟩,⟨⟨(R u65 Z440 65),Z4294,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1354,Z5388,Z1354,Z1354⟩,⟨Z2185,Z6586,Z2185,Z2185⟩,Z2989⟩,⟨⟨(R Z694 u16 16),(R (R Z4752 u8 8) u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1473 29),Z5678,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2323 109),Z6812,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨(R Z983 u67 67),(R (R Z4826 u8 8) u72 72),(R Z983 u67 67),(R Z983 u67 67)⟩,⟨(R u128 (R u80 Z1648 80) 128),Z6036,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u113 Z2510 113),Z7495,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3614⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u76 76),(R (R Z3999 u8 8) u72 72),(R (R (R Z188 u67 67) u72 72) u76 76),(R (R (R Z188 u67 67) u72 72) u76 76)⟩,⟨Z1193,Z5194,Z1193,Z1193⟩,⟨(R u98 Z1969 98),Z6376,(R u98 Z1969 98),(R u98 Z1969 98)⟩,(R Z2784 u120 120)⟩,⟨⟨Z503,(R Z4439 u103 103),Z503,Z503⟩,⟨Z1384,Z5448,Z1384,Z1384⟩,⟨Z2229,Z6624,Z2229,Z2229⟩,(R u124 Z3035 124)⟩,⟨⟨(R u80 Z806 80),(R (R Z4770 u8 8) u72 72),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1496 93),Z5777,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2357 109),Z6858,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3337⟩,⟨⟨(R u24 Z1001 24),(R (R Z4844 u8 8) u72 72),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6084,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u113 Z2550 113),Z7605,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3708⟩⟩,⟨⟨⟨Z265,(R (R Z4042 u8 8) u72 72),Z265,Z265⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5259,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u56 Z2036 56),Z6424,(R u56 Z2036 56),(R u56 Z2036 56)⟩,(R u56 Z2841 56)⟩,⟨⟨Z551,Z4511,Z551,Z551⟩,⟨Z1407,Z5515,Z1407,Z1407⟩,⟨(R u12 Z2251 12),Z6676,(R u12 Z2251 12),(R u12 Z2251 12)⟩,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4788 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1529 93),Z5958,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2395 45),Z7087,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3452⟩,⟨⟨Z1030,(R (R Z4866 u8 8) u72 72),Z1030,Z1030⟩,⟨Z1825,Z6146,Z1825,Z1825⟩,⟨(R u49 Z2589 49),Z7716,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3856,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1106 24),(R (R Z4896 u8 8) u72 72),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u98 Z1856 98),Z6224,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2664,Z7806,Z2664,Z2664⟩⟩,⟨⟨Z320,Z4211,Z320,Z320⟩,⟨Z1335,Z5340,Z1335,Z1335⟩,⟨(R Z2157 u34 34),Z6520,(R Z2157 u34 34),(R Z2157 u34 34)⟩,Z2965⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4623 u103 103),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1444,Z5599,Z1444,Z1444⟩,⟨(R u45 Z2303 45),Z6768,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u128 Z3198 128)⟩,⟨⟨Z934,(R (R Z4812 u8 8) u72 72),Z934,Z934⟩,⟨(R u93 Z1582 93),Z6006,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u80 Z2476 80),Z7312,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3884,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1148,Z5113,Z1148,Z1148⟩,⟨Z1940,Z6278,Z1940,Z1940⟩,(R u56 Z2750 56)⟩,⟨⟨(R u65 Z452 65),Z4318,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1358,Z5422,Z1358,Z1358⟩,⟨Z2198,Z6596,Z2198,Z2198⟩,Z3017⟩,⟨⟨(R u80 Z711 80),(R (R Z4756 u8 8) u72 72),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1484 93),Z5707,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2328 109),Z6832,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u128 (R u124 Z3303 124) 128)⟩,⟨⟨Z989,(R (R (R Z4830 u8 8) u72 72) u103 103),Z989,Z989⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6048,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2515 113),Z7531,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3619⟩⟩,⟨⟨⟨Z194,(R (R Z4007 u8 8) u72 72),Z194,Z194⟩,⟨(R Z1197 u88 88),Z5210,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1987,Z6384,Z1987,Z1987⟩,(R u56 Z2789 56)⟩,⟨⟨(R Z507 u76 76),Z4462,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1389,Z5467,Z1389,Z1389⟩,⟨Z2233,Z6636,Z2233,Z2233⟩,Z3044⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z4774 u8 8) u72 72),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨Z1500,(R Z5790 u103 103),Z1500,Z1500⟩,⟨(R u109 Z2361 109),Z6864,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3357⟩,⟨⟨Z1005,(R (R Z4850 u8 8) u72 72),Z1005,Z1005⟩,⟨Z1786,Z6094,Z1786,Z1786⟩,⟨(R u113 (R u98 Z2554 98) 113),Z7614,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,Z3719⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R Z4047 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1266 29),Z5278,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u56 Z2047 56),Z6432,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u56 (R u24 Z2847 24) 56)⟩,⟨⟨(R (R Z560 u67 67) u76 76),Z4531,(R (R Z560 u67 67) u76 76),(R (R Z560 u67 67) u76 76)⟩,⟨Z1411,Z5523,Z1411,Z1411⟩,⟨(R Z2263 u60 60),Z6682,(R Z2263 u60 60),(R Z2263 u60 60)⟩,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨Z905,(R (R Z4792 u8 8) u72 72),Z905,Z905⟩,⟨(R u93 Z1533 93),Z5966,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2409 109),Z7177,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3460⟩,⟨⟨(R Z1037 u88 88),(R (R Z4870 u8 8) u72 72),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1835,Z6162,Z1835,Z1835⟩,⟨(R u113 Z2603 113),Z7725,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3797,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1042,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1042,Z1042⟩,⟨(R u98 Z1845 98),Z6192,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 Z2614 113),Z7777,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z291,Z4154,Z291,Z291⟩,⟨(R u93 Z1292 93),Z5297,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6444,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,(R u56 (R u24 Z2859 24) 56)⟩,⟨⟨(R u12 Z568 12),Z4550,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u12 Z1416 12),Z5540,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u124 Z2274 124),Z6694,(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z921,(R (R Z4799 u8 8) u72 72),Z921,Z921⟩,⟨(R u29 Z1555 29),Z5980,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2435,Z7224,Z2435,Z2435⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3873,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1127,Z5071,Z1127,Z1127⟩,⟨Z1862,Z6244,Z1862,Z1862⟩,⟨(R u49 Z2682 49),Z7824,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R (R Z348 u67 67) u72 72) u103 103),Z4235,(R (R (R Z348 u67 67) u72 72) u103 103),(R (R (R Z348 u67 67) u72 72) u103 103)⟩,⟨Z1344,Z5353,Z1344,Z1344⟩,⟨(R u98 Z2170 98),Z6573,(R u98 Z2170 98),(R u98 Z2170 98)⟩,Z2982⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4666,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u124 Z1454 124),Z5616,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2316 109),Z6795,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3235 u64 64)⟩,⟨⟨Z958,(R (R Z4817 u8 8) u72 72),Z958,Z958⟩,⟨(R u93 Z1594 93),Z6016,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z7370,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z3983 u8 8) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1165,(R Z5157 u103 103),Z1165,Z1165⟩,⟨(R u98 Z1957 98),Z6358,(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z2777⟩,⟨⟨(R u12 Z472 12),Z4343,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1370,Z5436,Z1370,Z1370⟩,⟨Z2211,Z6610,Z2211,Z2211⟩,(R u124 Z3026 124)⟩,⟨⟨(R Z747 u16 16),(R (R Z4761 u8 8) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1489 93),Z5723,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2334 45),Z6849,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3318⟩,⟨⟨(R u24 Z994 24),(R (R Z4837 u8 8) u72 72),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u98 Z1753 98),Z6066,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u49 Z2523 49),Z7543,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R Z4019 u8 8) u72 72) u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1203 24),Z5226,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2001,Z6396,Z2001,Z2001⟩,Z2828⟩,⟨⟨(R u12 Z518 12),Z4471,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1396,Z5493,Z1396,Z1396⟩,⟨Z2239,Z6654,Z2239,Z2239⟩,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4779 u8 8) u72 72),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1506 29),Z5816,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2381,Z6872,Z2381,Z2381⟩,Z3375⟩,⟨⟨Z1017,(R (R Z4857 u8 8) u72 72),Z1017,Z1017⟩,⟨(R (R (R Z1813 u67 67) u97 97) u103 103),Z6118,(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R Z1813 u67 67) u97 97) u103 103)⟩,⟨Z2575,Z7705,Z2575,Z2575⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3830,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1077 93),(R (R Z4883 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1849,Z6204,Z1849,Z1849⟩,⟨Z2626,Z7797,Z2626,Z2626⟩⟩,⟨⟨(R Z295 u72 72),Z4182,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1307,Z5317,Z1307,Z1307⟩,⟨(R u109 Z2115 109),Z6504,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u12 Z575 12),Z4567,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨Z1424,(R Z5564 u103 103),Z1424,Z1424⟩,⟨(R u124 Z2282 124),Z6748,(R u124 Z2282 124),(R u124 Z2282 124)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z926,(R (R Z4803 u8 8) u72 72),Z926,Z926⟩,⟨(R u29 Z1565 29),Z5994,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7245,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3877,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1140,Z5089,Z1140,Z1140⟩,⟨(R u45 Z1873 45),Z6262,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2719 113),Z7835,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4254,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1349,Z5377,Z1349,Z1349⟩,⟨(R u98 Z2179 98),Z6580,(R u98 Z2179 98),(R u98 Z2179 98)⟩,(R u124 Z2986 124)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4707,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1469 29),Z5654,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2320 109),Z6807,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨Z969,(R (R Z4821 u8 8) u72 72),Z969,Z969⟩,⟨(R u80 Z1638 80),Z6024,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2506 113),Z7390,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z3991 u8 8) u72 72),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1190,Z5164,Z1190,Z1190⟩,⟨(R u98 Z1963 98),Z6370,(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R Z2781 u120 120)⟩,⟨⟨Z492,Z4427,Z492,Z492⟩,⟨Z1380,Z5445,Z1380,Z1380⟩,⟨Z2223,Z6618,Z2223,Z2223⟩,(R u124 Z3032 124)⟩,⟨⟨Z767,(R (R Z4767 u8 8) u72 72),Z767,Z767⟩,⟨(R u93 Z1493 93),Z5742,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2338 45),Z6854,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3331⟩,⟨⟨Z998,(R (R (R Z4841 u8 8) u72 72) u103 103),Z998,Z998⟩,⟨(R u98 (R Z1759 u97 97) 98),Z6078,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u49 Z2529 49),Z7559,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3677⟩⟩,⟨⟨⟨Z244,(R (R Z4027 u8 8) u72 72),Z244,Z244⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5249,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2032,Z6418,Z2032,Z2032⟩,(R (R Z2837 u103 103) u120 120)⟩,⟨⟨Z529,Z4506,Z529,Z529⟩,⟨Z1403,Z5512,Z1403,Z1403⟩,⟨Z2243,Z6662,Z2243,Z2243⟩,(R u124 Z3088 124)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4785 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1510 29),Z5852,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2385 45),Z7009,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3405⟩,⟨⟨Z1024,(R (R Z4861 u8 8) u72 72),Z1024,Z1024⟩,⟨Z1818,Z6136,Z1818,Z1818⟩,⟨(R u49 Z2586 49),Z7710,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨Z35,Z3850,Z35,Z35⟩,⟨Z1095,(R (R Z4889 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1853,Z6212,Z1853,Z1853⟩,⟨(R Z2652 u60 60),Z7801,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z300,Z4203,Z300,Z300⟩,⟨Z1327,Z5326,Z1327,Z1327⟩,⟨(R u109 Z2128 109),Z6514,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2942⟩,⟨⟨(R u12 Z585 12),Z4599,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1440,Z5588,Z1440,Z1440⟩,⟨(R u45 Z2298 45),Z6759,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R Z3181 u64 64)⟩,⟨⟨Z931,(R (R Z4807 u8 8) u72 72),Z931,Z931⟩,⟨(R u29 Z1569 29),Z6001,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u128 Z2469 128),Z7274,(R u128 Z2469 128),(R u128 Z2469 128)⟩,Z3501⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3881,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1145 u88 88),Z5103,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z1917 109),Z6272,(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2743⟩,⟨⟨(R u65 Z441 65),Z4306,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1355,Z5418,Z1355,Z1355⟩,⟨Z2189,Z6588,Z2189,Z2189⟩,Z2991⟩,⟨⟨(R Z695 u16 16),(R (R Z4753 u8 8) u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1475 29),Z5679,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2324 109),Z6813,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u128 (R u124 Z3297 124) 128)⟩,⟨⟨(R Z985 u67 67),(R (R Z4827 u8 8) u72 72),(R Z985 u67 67),(R Z985 u67 67)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z6038,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u113 Z2511 113),Z7496,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3615⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R (R Z4002 u8 8) u72 72),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨Z1194,Z5198,Z1194,Z1194⟩,⟨Z1974,Z6378,Z1974,Z1974⟩,Z2785⟩,⟨⟨Z504,Z4443,Z504,Z504⟩,⟨Z1385,Z5453,Z1385,Z1385⟩,⟨Z2230,Z6630,Z2230,Z2230⟩,Z3037⟩,⟨⟨(R u80 Z807 80),(R (R Z4771 u8 8) u72 72),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1497 93),Z5778,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2358 109),Z6859,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3339⟩,⟨⟨(R u24 Z1002 24),(R (R Z4847 u8 8) u72 72),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z6086,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z7606,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,Z3710⟩⟩,⟨⟨⟨Z267,(R (R Z4043 u8 8) u72 72),Z267,Z267⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5261,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u56 Z2038 56),Z6426,(R u56 Z2038 56),(R u56 Z2038 56)⟩,(R u56 Z2843 56)⟩,⟨⟨Z554,(R Z4523 u103 103),Z554,Z554⟩,⟨Z1408,Z5519,Z1408,Z1408⟩,⟨(R u12 Z2255 12),Z6678,(R u12 Z2255 12),(R u12 Z2255 12)⟩,(R u124 Z3092 124)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4789 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1530 93),Z5960,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2396 45),Z7145,(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3454⟩,⟨⟨Z1031,(R (R Z4867 u8 8) u72 72),Z1031,Z1031⟩,⟨Z1826,Z6148,Z1826,Z1826⟩,⟨(R u49 Z2590 49),Z7718,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3857,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1107 24),(R (R Z4897 u8 8) u72 72),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u98 Z1857 98),Z6228,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u124 Z2668 124),Z7808,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z321 u8 8),Z4215,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1336,Z5341,Z1336,Z1336⟩,⟨(R Z2158 u34 34),Z6524,(R Z2158 u34 34),(R Z2158 u34 34)⟩,(R Z2970 u60 60)⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4627 u103 103),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u124 Z1446 124),(R Z5609 u103 103),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2312 45),Z6771,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3209⟩,⟨⟨Z936,(R (R Z4813 u8 8) u72 72),Z936,Z936⟩,⟨(R u93 Z1590 93),Z6008,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z7344,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3885,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1154 24),Z5114,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z1945 u34 34),Z6280,(R Z1945 u34 34),(R Z1945 u34 34)⟩,Z2754⟩,⟨⟨Z455,Z4322,Z455,Z455⟩,⟨Z1359,(R Z5423 u103 103),Z1359,Z1359⟩,⟨Z2199,Z6602,Z2199,Z2199⟩,Z3018⟩,⟨⟨(R u80 Z712 80),(R (R Z4757 u8 8) u72 72),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1485 93),Z5712,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2330 45),Z6833,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u128 Z3306 128)⟩,⟨⟨(R u24 Z990 24),(R (R Z4831 u8 8) u72 72),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u98 Z1749 98),Z6050,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 Z2517 113),Z7539,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4011 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1198 u88 88),Z5213,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1990,Z6386,Z1990,Z1990⟩,(R u56 Z2795 56)⟩,⟨⟨(R Z508 u76 76),Z4463,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1391,(R Z5473 u103 103),Z1391,Z1391⟩,⟨Z2235,Z6638,Z2235,Z2235⟩,Z3045⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z4775 u8 8) u72 72),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1501 29),(R Z5794 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2362 109),Z6865,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3359⟩,⟨⟨(R u24 Z1006 24),(R (R (R Z4851 u8 8) u72 72) u103 103),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1788,Z6096,Z1788,Z1788⟩,⟨(R u113 Z2555 113),Z7618,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3722⟩⟩,⟨⟨⟨Z281,Z4123,Z281,Z281⟩,⟨(R u29 Z1267 29),Z5283,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2067,Z6434,Z2067,Z2067⟩,(R u56 (R u24 Z2850 24) 56)⟩,⟨⟨(R (R Z562 u67 67) u76 76),Z4534,(R (R Z562 u67 67) u76 76),(R (R Z562 u67 67) u76 76)⟩,⟨Z1412,Z5525,Z1412,Z1412⟩,⟨Z2269,Z6683,Z2269,Z2269⟩,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨Z906,(R (R Z4793 u8 8) u72 72),Z906,Z906⟩,⟨(R u93 Z1534 93),Z5968,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2411 109),Z7180,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3462⟩,⟨⟨(R Z1038 u88 88),(R (R Z4871 u8 8) u72 72),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1836,Z6164,Z1836,Z1836⟩,⟨(R u113 Z2604 113),Z7769,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3765⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29757 ok29757)
