import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s33616 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3195205) (lf 286725) (lf 286725)) (node (lf 3825508361) (lf 14362001424) (lf 3825508361) (lf 3825508361)) (node (lf 12953559217) (lf 747682759690207244) (lf 12953559217) (lf 12953559217)) (node (lf 15101321425) (lf 6789194529629104635916) (lf 15101321425) (lf 15101321425))) (node (node (lf 1006739467) (lf 3359103) (lf 1006739467) (lf 1006739467)) (node (lf 97318524510351) (lf 7896107270340352737310) (lf 97318524510351) (lf 97318524510351)) (node (lf 1044949476249747652) (lf 747687708499165220) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638241481) (lf 6789149499130388987926) (lf 15638241481) (lf 15638241481))) (node (node (lf 1946329107) (lf 918828887084204067) (lf 1946329107) (lf 1946329107)) (node (lf 134702591025317) (lf 117659421818926) (lf 134702591025317) (lf 134702591025317)) (node (lf 1712209) (lf 16845832248) (lf 1712209) (lf 1712209)) (node (lf 69826975031351) (lf 8707800052675719594040) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1302559) (lf 1144026466477916236) (lf 1302559) (lf 1302559)) (node (lf 1564861) (lf 7822338331533634011208) (lf 1564861) (lf 1564861)) (node (lf 778323) (lf 6493920521460625080328) (lf 778323) (lf 778323)) (lf 3449251))) (node (node (node (lf 1597587) (lf 3211601) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 98966515908636) (lf 1417261) (lf 1417261)) (node (lf 117111747322053) (lf 1062934733606715404) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990891) (lf 7674512145478718750734) (lf 1990891) (lf 1990891))) (node (node (lf 112711552835723) (lf 109964249595920) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781505959233624260750) (lf 7379481350381815316524) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928551710733) (lf 1130500274633703462) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127590605) (lf 7305658340891777351716) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7822230220957683957892) (lf 963877534318641198) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93694038668630720082395158) (lf 7896107282434980642868) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14430150867) (lf 1071964473856475204) (lf 14430150867) (lf 14430150867)) (node (lf 140204310192311) (lf 8560226107782356140102) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12886196380) (lf 1144037461594194016) (lf 12886196380) (lf 12886196380)) (node (lf 4362575925) (lf 123158993305676) (lf 4362575925) (lf 4362575925)) (node (lf 1728715) (lf 8560027915313891016712) (lf 1728715) (lf 1728715)) (lf 3424537))) (node (node (node (lf 13221666949) (lf 3375457) (lf 13221666949) (lf 13221666949)) (node (lf 130303739125925) (lf 9298077833243826683932) (lf 130303739125925) (lf 130303739125925)) (node (lf 98531217821732469624815622) (lf 1130531059349127182) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241445) (lf 114358739402766) (lf 15638241445) (lf 15638241445))) (node (node (lf 96217938911371) (lf 878296495806578716) (lf 96217938911371) (lf 96217938911371)) (node (lf 105564995961004) (lf 7822338316140471222316) (lf 105564995961004) (lf 105564995961004)) (node (lf 130306155323589) (lf 1130534359494672422) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203773452463) (lf 114360215797796) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 963857191810515078) (lf 13087703092) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 135801968418967) (lf 7896071254737473241142) (lf 135801968418967) (lf 135801968418967)) (node (lf 117112149942421) (lf 1130534362313244752) (lf 117112149942421) (lf 117112149942421)) (lf 2089211)) (node (node (lf 125906229502117) (lf 783720896249823248) (lf 125906229502117) (lf 125906229502117)) (node (lf 16980091061) (lf 1130480481410842632) (lf 16980091061) (lf 16980091061)) (node (lf 8389369885) (lf 7674728314962298044424) (lf 8389369885) (lf 8389369885)) (lf 3309863))) (node (node (node (lf 13355835527) (lf 3342701) (lf 13355835527) (lf 13355835527)) (node (lf 8707709976289488437388) (lf 7896017198347805163550) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729796874309) (lf 1130512368053829652) (lf 57729796874309) (lf 57729796874309)) (node (lf 6912794663) (lf 9002758786880050085908) (lf 6912794663) (lf 6912794663))) (node (node (lf 44533509398541) (lf 810737553727979550) (lf 44533509398541) (lf 44533509398541)) (node (lf 64325255864341) (lf 7084369475098456277038) (lf 64325255864341) (lf 64325255864341)) (node (lf 14966988999) (lf 16845766704) (lf 14966988999) (lf 14966988999)) (node (lf 13724904574675183108148) (lf 135251071254566) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1302683) (lf 1008911880586788928) (lf 1302683) (lf 1302683)) (node (lf 466999) (lf 7822320312737077985344) (lf 466999) (lf 466999)) (node (lf 12618104422856248672278) (lf 5534653800828964536328) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 115457101795695841518534718)) (node (node (lf 1035923583015338118) (lf 12214255632) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12953575607) (lf 936833943771676680) (lf 12953575607) (lf 12953575607)) (node (lf 8523604055) (lf 5534689831825006821388) (lf 8523604055) (lf 8523604055)) (lf 3408183)))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 1138821) (lf 1138821)) (node (lf 7046897713) (lf 86871887822876) (lf 7046897713) (lf 7046897713)) (node (lf 581699) (lf 828747552983023628) (lf 581699) (lf 581699)) (node (lf 876647) (lf 7231952416195958210572) (lf 876647) (lf 876647))) (node (node (lf 7453250302387237781643) (lf 89620666875920) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403519221927) (lf 112160789856286) (lf 131403519221927) (lf 131403519221927)) (node (lf 1044949476249747592) (lf 1130504672546062372) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906726091) (lf 96767089967126) (lf 15906726091) (lf 15906726091))) (node (node (lf 46732801187861) (lf 963877534184423468) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322458773) (lf 139649654702126) (lf 134702322458773) (lf 134702322458773)) (node (lf 53331750363153) (lf 1071957876786708536) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880279) (lf 134152767569976) (lf 16577880279) (lf 16577880279))) (node (node (lf 10551960982613777399822) (lf 1135023665269669972) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 2056381) (lf 116561655005256) (lf 2056381) (lf 2056381)) (node (lf 679963) (lf 9002677715489687502856) (lf 679963) (lf 679963)) (lf 3195149))) (node (node (node (lf 4630585349) (lf 3424597) (lf 4630585349) (lf 4630585349)) (node (lf 59926672416805) (lf 9371765730346996776988) (lf 59926672416805) (lf 59926672416805)) (node (lf 125907571875973) (lf 747682759824424974) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990819) (lf 6493992582353198022670) (lf 1990819) (lf 1990819))) (node (node (lf 112711552966797) (lf 116561319460880) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941189365777) (lf 7379508371979579588652) (lf 26941189365777) (lf 26941189365777)) (node (lf 59929625468997) (lf 1130511269750145062) (lf 59929625468997) (lf 59929625468997)) (node (lf 1135037413930598604) (lf 7231916400593078714404) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 3691241495) (lf 13087653934) (lf 3691241495) (lf 3691241495)) (node (lf 93696104730989123407757334) (lf 7822338320538517733428) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14430134419) (lf 16845946950) (lf 14430134419) (lf 14430134419)) (node (lf 16577896633) (lf 135253218738246) (lf 16577896633) (lf 16577896633))) (node (node (lf 15033958558) (lf 17046986878) (lf 15033958558) (lf 15033958558)) (node (lf 4094074925) (lf 117661971955796) (lf 4094074925) (lf 4094074925)) (node (lf 1663131) (lf 91268592222216) (lf 1663131) (lf 1663131)) (lf 3375389))) (node (node (node (lf 2617319431) (lf 3514795) (lf 2617319431) (lf 2617319431)) (node (lf 130304007577765) (lf 9298113862040845713436) (lf 130304007577765) (lf 130304007577765)) (node (lf 127008023060679) (lf 1130534357884059662) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547845) (lf 7305586274501646270484) (lf 16443547845) (lf 16443547845))) (node (node (lf 10671480967) (lf 864780749122306076) (lf 10671480967) (lf 10671480967)) (node (lf 3691421747) (lf 9298077842039919706156) (lf 3691421747) (lf 3691421747)) (node (lf 130306960629957) (lf 1130538757541249062) (lf 130306960629957) (lf 130306960629957)) (node (lf 1990771) (lf 135250937036836) (lf 1990771) (lf 1990771))) (node (node (lf 1543675913) (lf 918834390481076278) (lf 1543675913) (lf 1543675913)) (node (lf 7010591510958326464662) (lf 109963377180726) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470204565) (lf 16846225512) (lf 134704470204565) (lf 134704470204565)) (lf 8389566573)) (node (node (lf 1026919682631049378) (lf 1135001672419213328) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 9298023808193998979228) (lf 738675560167014408) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15101304989) (lf 114358336749576) (lf 15101304989) (lf 15101304989)) (lf 3391789))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26941189316623) (lf 7379517371482252951582) (lf 26941189316623) (lf 26941189316623)) (node (lf 12101424440460528091144) (lf 1044920335634071572) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15638257831) (lf 8707655917696434176020) (lf 15638257831) (lf 15638257831))) (node (node (lf 10035389090457605750796) (lf 954852741804097566) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 93091568025198314593337364) (lf 9371765740242601426990) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16040730767) (lf 1130533260654116912) (lf 16040730767) (lf 16040730767)) (node (lf 139104664576181) (lf 8707691961886615994416) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10478020865789331144716) (lf 1135012670153392192) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 532537) (lf 7822338327135587500096) (lf 532537) (lf 532537)) (node (lf 135804653068487) (lf 76974940848136) (lf 135804653068487) (lf 135804653068487)) (lf 1148555359906676926)) (node (node (lf 3825524773) (lf 918844280247222288) (lf 3825524773) (lf 3825524773)) (node (lf 12819292335) (lf 9127813128) (lf 12819292335) (lf 12819292335)) (node (lf 1843423) (lf 81373255860236) (lf 1843423) (lf 1843423)) (lf 3359035)))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 7895981168451274506268) (lf 1400875) (lf 1400875)) (node (lf 1728707) (lf 891797947766325260) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 107761535320076) (lf 1925349) (lf 1925349))) (node (node (lf 42333143965709) (lf 95668450738192) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403384971431) (lf 8265105202209998159902) (lf 131403384971431) (lf 131403384971431)) (node (lf 13758980235) (lf 11007123492) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023324234301610) (lf 108861718052886) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 99516339626117) (lf 1135001675037114412) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002839869819446395028) (lf 9371765743541136310324) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12396644407632368042000) (lf 1130512371275055172) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 17114783927) (lf 114362363281476) (lf 17114783927) (lf 17114783927))) (node (node (lf 14966579351) (lf 14362632278) (lf 14966579351) (lf 14966579351)) (node (lf 2056383) (lf 123158724870216) (lf 2056383) (lf 2056383)) (node (lf 1810643) (lf 7231799291609604079624) (lf 1810643) (lf 1810643)) (lf 3244303))) (node (node (node (lf 9463472261) (lf 3408215) (lf 9463472261) (lf 9463472261)) (node (lf 90673421238059478307651620) (lf 105563585773596) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 125908377182341) (lf 828747553117241358) (lf 125908377182341) (lf 125908377182341)) (node (lf 7852597349) (lf 6494001589552452780046) (lf 7852597349) (lf 7852597349))) (node (node (lf 918828892453707914) (lf 123158389325840) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 4362477613) (lf 9371756731943835041836) (lf 4362477613) (lf 4362477613)) (node (lf 100344237589254090412032012) (lf 1130517866820010022) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298226494919463764140) (lf 101166076067876) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 100615985488019) (lf 864790095440904244) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669491) (lf 117659824472116) (lf 135802102669491) (lf 135802102669491)) (node (lf 46734814781461) (lf 1130534361642156102) (lf 46734814781461) (lf 46734814781461)) (node (lf 135256306679992) (lf 135255500439656) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1351843) (lf 900805692213133328) (lf 1351843) (lf 1351843)) (node (lf 8389107757) (lf 123159664394326) (lf 8389107757) (lf 8389107757)) (node (lf 6510321741) (lf 96766150443016) (lf 6510321741) (lf 6510321741)) (lf 3490077))) (node (node (node (lf 4764917767) (lf 3178857) (lf 4764917767) (lf 4764917767)) (node (lf 130304812884133) (lf 139648446742556) (lf 130304812884133) (lf 130304812884133)) (node (lf 8486466154191170060422) (lf 1130493676355878932) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 9002686729286012026900) (lf 1892455) (lf 1892455))) (node (node (lf 9346855575561) (lf 10940022812) (lf 9346855575561) (lf 9346855575561)) (node (lf 12282388627) (lf 117659287601196) (lf 12282388627) (lf 12282388627)) (node (lf 8117504253868195217548) (lf 1130504673351368752) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16443662515) (lf 8560081975002093977638) (lf 16443662515) (lf 16443662515))) (node (node (lf 1261038683465875464) (lf 1008913531129298998) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 9076653869361651826838) (lf 116560447045686) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098995421161226388) (lf 16846274670) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1139548161054703836)) (node (node (lf 1368103) (lf 918829986595848208) (lf 1368103) (lf 1368103)) (node (lf 4362592287) (lf 792718755695558664) (lf 4362592287) (lf 4362592287)) (node (lf 16980353229) (lf 130851011411976) (lf 16980353229) (lf 16980353229)) (lf 3457327))) (node (node (node (lf 4899086345) (lf 3228023) (lf 4899086345) (lf 4899086345)) (node (lf 61026049810471) (lf 9297978755151535980574) (lf 61026049810471) (lf 61026049810471)) (node (lf 110514274869385) (lf 738675561106538518) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781959) (lf 114359142055956) (lf 16577781959) (lf 16577781959))) (node (node (lf 10134659219) (lf 10940039198) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740181) (lf 7896107279136445759534) (lf 101716973740181) (lf 101716973740181)) (node (lf 14966907023) (lf 1130538758212337712) (lf 14966907023) (lf 14966907023)) (node (lf 16443547861) (lf 127555160834096) (lf 16443547861) (lf 16443547861))) (node (node (lf 85837127663780156267462668) (lf 13423370312) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953526453) (lf 116561118134336) (lf 12953526453) (lf 12953526453)) (node (lf 1108007568553951382) (lf 6124958618387998687240) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8523620417)) (node (node (lf 3288653833) (lf 1135017065582231568) (lf 3288653833) (lf 3288653833)) (node (lf 17114325167) (lf 1130533257969762312) (lf 17114325167) (lf 17114325167)) (node (lf 17114587351) (lf 6493992581253686394892) (lf 17114587351) (lf 17114587351)) (lf 3375425)))) (node (node (node (node (lf 1204363) (lf 3457357) (lf 1204363) (lf 1204363)) (node (lf 15772000427) (lf 8264925057125391384604) (lf 15772000427) (lf 15772000427)) (node (lf 97926090784102505085681668) (lf 10403020812) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925351) (lf 8707908114877520871436) (lf 1925351) (lf 1925351))) (node (node (lf 81000834017446539126980612) (lf 100066497314832) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781505959783715651750) (lf 9371954882630858309662) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1679437) (lf 1071946881670430756) (lf 1679437) (lf 1679437)) (node (lf 13429720636300764741676) (lf 9003056025554968707094) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 810733704834072708) (lf 878301994572759086) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 31339772796967) (lf 105565196386356) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709085556937) (lf 16845930564) (lf 123709085556937) (lf 123709085556937)) (node (lf 140204310421687) (lf 130855037943876) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12953313437) (lf 15033720928) (lf 12953313437) (lf 12953313437)) (node (lf 1400987) (lf 8265096220299510841420) (lf 1400987) (lf 1400987)) (node (lf 1827027) (lf 6125057697579801018376) (lf 1827027) (lf 1827027)) (lf 3457297))) (node (node (node (lf 10000375941) (lf 3359067) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292645) (lf 7822338307344378200092) (lf 97318390292645) (lf 97318390292645)) (node (lf 8412670170696942895236) (lf 1130517865209397262) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778560549) (lf 7674638246268285353998) (lf 6778560549) (lf 6778560549))) (node (node (lf 25840603766799) (lf 139648916504592) (lf 25840603766799) (lf 25840603766799)) (node (lf 11215908654132681342992) (lf 105564659515436) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 114912724082885) (lf 1130531060959739942) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114718443) (lf 107763145932836) (lf 17114718443) (lf 17114718443))) (node (node (lf 118208171532423) (lf 963869287243235380) (lf 118208171532423) (lf 118208171532423)) (node (lf 135802102669479) (lf 9372080995515052818484) (lf 135802102669479) (lf 135802102669479)) (node (lf 12544308438262509879316) (lf 16846028880) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16376463544)) (node (node (lf 1351717) (lf 1134992876326060048) (lf 1351717) (lf 1351717)) (node (lf 12953559197) (lf 139653010145376) (lf 12953559197) (lf 12953559197)) (node (lf 8389369941) (lf 7674674271766769500168) (lf 8389369941) (lf 8389369941)) (lf 3440927))) (node (node (node (lf 11208302727) (lf 3178861) (lf 11208302727) (lf 11208302727)) (node (lf 8707709976289488486564) (lf 8264925058224903012382) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 40136939708425) (lf 828747553519894548) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 9002749779680795328532) (lf 7047274535) (lf 7047274535))) (node (node (lf 44531361898505) (lf 1144021518205829148) (lf 44531361898505) (lf 44531361898505)) (node (lf 29140480991253) (lf 139649520484396) (lf 29140480991253) (lf 29140480991253)) (node (lf 8707854109071898083468) (lf 1130512369932877872) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9224480056519836713138) (lf 8560118003799113007142) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 153935386148872) (lf 1144014371850010678) (lf 153935386148872) (lf 153935386148872)) (node (lf 3825655861) (lf 9298167919530025418806) (lf 3825655861) (lf 3825655861)) (node (lf 65426781003847) (lf 1071984265065775208) (lf 65426781003847) (lf 65426781003847)) (lf 9335178535360133824700)) (node (node (lf 127005875364007) (lf 900818886352863248) (lf 127005875364007) (lf 127005875364007)) (node (lf 8523341879) (lf 882790748243132424) (lf 8523341879) (lf 8523341879)) (node (lf 1826911) (lf 6493893502061884063756) (lf 1826911) (lf 1826911)) (lf 3424565))) (node (node (node (lf 109960357789828) (lf 3219847) (lf 109960357789828) (lf 109960357789828)) (node (lf 91277957880799342247591950) (lf 7896071241543333707806) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 128107132035269) (lf 891797948437413910) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 6789140491931134230550) (lf 1908841) (lf 1908841))) (node (node (lf 14161207443) (lf 783720904101576748) (lf 14161207443) (lf 14161207443)) (node (lf 134702322573461) (lf 8265060175009817395246) (lf 134702322573461) (lf 134702322573461)) (node (lf 1071971074081079438) (lf 1130512370469748792) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 139104664330421) (lf 7674728341350577111096) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12684861581) (lf 13691543628) (lf 12684861581) (lf 12684861581)) (node (lf 516147) (lf 123158187999296) (lf 516147) (lf 516147)) (node (lf 778333) (lf 78074452492296) (lf 778333) (lf 778333)) (lf 3162371)) (node (node (lf 7046750217) (lf 1135019264605519888) (lf 7046750217) (lf 7046750217)) (node (lf 11806208975238779568176) (lf 698139315498287116) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 17114587295) (lf 6494001588452941152268) (lf 17114587295) (lf 17114587295)) (lf 3506497))))) (node (node (node (node (node (lf 90119) (lf 3227973) (lf 90119) (lf 90119)) (node (lf 7046897701) (lf 15033171984) (lf 7046897701) (lf 7046897701)) (node (lf 12953526449) (lf 1130494775330652172) (lf 12953526449) (lf 12953526449)) (node (lf 15101305041) (lf 7674638245168773726220) (lf 15101305041) (lf 15101305041))) (node (node (lf 9597722763) (lf 3383707) (lf 9597722763) (lf 9597722763)) (node (lf 131403519221931) (lf 109961766567966) (lf 131403519221931) (lf 131403519221931)) (node (lf 936859236700815496) (lf 792723704772952100) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 128108541542600) (lf 91269531746326) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 3557007381) (lf 918828892922937388) (lf 3557007381) (lf 3557007381)) (node (lf 134702591025301) (lf 123156980039726) (lf 134702591025301) (lf 134702591025301)) (node (lf 53331750395977) (lf 1044936279022436408) (lf 53331750395977) (lf 53331750395977)) (node (lf 13798732086116386258998) (lf 127555697705016) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 10551816850382935736334) (lf 1144026468625399884) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1548467) (lf 112163608428616) (lf 1548467) (lf 1548467)) (node (lf 778315) (lf 6789068426640514777096) (lf 778315) (lf 778315)) (lf 3482023))) (node (node (node (lf 7158066364012550996100) (lf 3244369) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 7527091322972686172188) (lf 26941055131685) (lf 26941055131685)) (node (lf 125907840344261) (lf 1130533258238197772) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925315) (lf 6493929531958414721038) (lf 1925315) (lf 1925315))) (node (node (lf 95118293049477) (lf 112161125400592) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450033) (lf 7527055302971760164908) (lf 1450033) (lf 1450033)) (node (lf 59928820162629) (lf 828753601303609382) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127590573) (lf 91270471270436) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 954862087519248516) (lf 1008901984982138926) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 93696104730989123407855654) (lf 109963242962996) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16309199059) (lf 1130537660042870852) (lf 16309199059) (lf 16309199059)) (node (lf 135805189939383) (lf 127556637229126) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 15033680028) (lf 1144037463741677664) (lf 15033680028) (lf 15033680028)) (node (lf 4362575917) (lf 9298167931624653324364) (lf 4362575917) (lf 4362575917)) (node (lf 2056403) (lf 6494001586253917896712) (lf 2056403) (lf 2056403)) (lf 3473689))) (node (node (node (lf 13221798021) (lf 3408225) (lf 13221798021) (lf 13221798021)) (node (lf 130303739125901) (lf 9371864809538799108124) (lf 130303739125901) (lf 130303739125901)) (node (lf 12027736550504384708614) (lf 1062934733740933134) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443613413) (lf 6124994653782087483412) (lf 16443613413) (lf 16443613413))) (node (node (lf 10671480971) (lf 783715955829489692) (lf 10671480971) (lf 10671480971)) (node (lf 12886352046) (lf 7896125292435443646508) (lf 12886352046) (lf 12886352046)) (node (lf 114912724033677) (lf 1098969578946330662) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911023) (lf 127554355527716) (lf 16040911023) (lf 16040911023))) (node (node (lf 963870386419851410) (lf 1135006073083625524) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 105015642742935) (lf 8265006136212335362102) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704470319253) (lf 1130537660848177232) (lf 134704470319253) (lf 134704470319253)) (lf 2056435)) (node (node (lf 125905692565637) (lf 900814488306286608) (lf 125905692565637) (lf 125905692565637)) (node (lf 12684992669) (lf 698136016694919176) (lf 12684992669) (lf 12684992669)) (node (lf 15101305045) (lf 107761266884616) (lf 15101305045) (lf 15101305045)) (lf 3326247))) (node (node (node (lf 11208417415) (lf 3162479) (lf 11208417415) (lf 11208417415)) (node (lf 1433647) (lf 98966650126366) (lf 1433647) (lf 1433647)) (node (lf 44535120437257) (lf 1130517865612050452) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927463) (lf 6789194534027151147028) (lf 16040927463) (lf 16040927463))) (node (node (lf 44533509398537) (lf 819744752982736926) (lf 44533509398537) (lf 44533509398537)) (node (lf 64324987297813) (lf 7379517380278345973806) (lf 64324987297813) (lf 64324987297813)) (node (lf 16040730823) (lf 1044931880975925296) (lf 16040730823) (lf 16040730823)) (node (lf 16980549875) (lf 7674674293757002055728) (lf 16980549875) (lf 16980549875))) (node (node (lf 1269907) (lf 1008913531800387648) (lf 1269907) (lf 1269907)) (node (lf 4362543157) (lf 7896107289032050409536) (lf 4362543157) (lf 4362543157)) (node (lf 135804116164807) (lf 6493884492663606050824) (lf 135804116164807) (lf 135804116164807)) (lf 1148555360443678942)) (node (node (lf 1035927981061849222) (lf 900825483422728208) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12953575599) (lf 1130517864806744072) (lf 12953575599) (lf 12953575599)) (node (lf 6376054815) (lf 6051198665889813790732) (lf 6376054815) (lf 6376054815)) (lf 3424567)))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 1204357) (lf 1204357)) (node (lf 7046832137) (lf 7084324429206577840156) (lf 7046832137) (lf 7046832137)) (node (lf 1614019) (lf 1130504670935449612) (lf 1614019) (lf 1614019)) (node (lf 942183) (lf 7674674273965792755724) (lf 942183) (lf 942183))) (node (node (lf 1155085) (lf 89620801110032) (lf 1155085) (lf 1155085)) (node (lf 131404458762415) (lf 9298077834343338311710) (lf 131404458762415) (lf 131404458762415)) (node (lf 1044949476249731208) (lf 882795697320525860) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906726059) (lf 101165136543766) (lf 15906726059) (lf 15906726059))) (node (node (lf 99516339626131) (lf 1008900885470511148) (lf 99516339626131) (lf 99516339626131)) (node (lf 6936804533563976614036) (lf 7084369478396991160372) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12396644407632368042000) (lf 1130537659237564472) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16577880247) (lf 135252279214136) (lf 16577880247) (lf 16577880247))) (node (node (lf 86441664369572064459407374) (lf 1135023667417153620) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564851) (lf 9298113886230101524552) (lf 1564851) (lf 1564851)) (node (lf 614427) (lf 6124994647185017716744) (lf 614427) (lf 614427)) (lf 3244301))) (node (node (node (lf 4630618117) (lf 3490133) (lf 4630618117) (lf 4630618117)) (node (lf 59926672416781) (lf 7379562406379015110684) (lf 59926672416781) (lf 59926672416781)) (node (lf 125908377247941) (lf 1130494775464869902) (lf 125908377247941) (lf 125908377247941)) (node (lf 8929278100447367282850) (lf 7231862345302922264590) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 774704907278172292) (lf 117658683621392) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4362477615) (lf 7527082324569524437036) (lf 4362477615) (lf 4362477615)) (node (lf 59928551661581) (lf 891803996086911014) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413930598572) (lf 96768029491236) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 5838725143) (lf 1135002774548742190) (lf 5838725143) (lf 5838725143)) (node (lf 93696104730988573316399126) (lf 112162266251316) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8929188018558074372242) (lf 1044943975603830854) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577798329) (lf 127557308317776) (lf 16577798329) (lf 16577798329))) (node (node (lf 15033958556) (lf 17047249022) (lf 15033958556) (lf 15033958556)) (node (lf 4094074909) (lf 123159530176596) (lf 4094074909) (lf 4094074909)) (node (lf 9224371956932425629850) (lf 8560036922513145774088) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3391773))) (node (node (node (lf 4764803079) (lf 3539297) (lf 4764803079) (lf 4764803079)) (node (lf 103915728511117) (lf 117658213859356) (lf 103915728511117) (lf 103915728511117)) (node (lf 15503909063) (lf 1098963530759962638) (lf 15503909063) (lf 15503909063)) (node (lf 16443547813) (lf 7674521155976508391444) (lf 16443547813) (lf 16443547813))) (node (node (lf 11745222791) (lf 918841536836894748) (lf 11745222791) (lf 11745222791)) (node (lf 12282405043) (lf 9371864818334892130348) (lf 12282405043) (lf 12282405043)) (node (lf 121509793800333) (lf 828759092217905179) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986913395) (lf 6789194543922755797030) (lf 7986913395) (lf 7986913395))) (node (node (lf 3825393685) (lf 954863187500105782) (lf 3825393685) (lf 3825393685)) (node (lf 9076653869361651925158) (lf 9371846809433940754486) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269653364932) (lf 15838961772) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 114852565098911132447113276)) (node (node (lf 1026915284114751620) (lf 1144008871808172048) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1564735) (lf 1130493675550572552) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 8560226073697495678984) (lf 14832804045) (lf 14832804045)) (lf 3457325))) (node (node (node (lf 1122313) (lf 3195253) (lf 1122313) (lf 1122313)) (node (lf 61026184060967) (lf 7896026205547059920926) (lf 61026184060967) (lf 61026184060967)) (node (lf 12101532530700077023240) (lf 1071941933398343700) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16577847527) (lf 101165002326036) (lf 16577847527) (lf 16577847527))) (node (node (lf 10035389090457605750792) (lf 963859941058854942) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 93091568025196665124454420) (lf 7379562416274619760686) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16040681671) (lf 1071953478740197424) (lf 16040681671) (lf 16040681671)) (node (lf 16980549861) (lf 107763951239216) (lf 16980549861) (lf 16980549861))) (node (node (lf 10478164980977407000588) (lf 1144019869408149568) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115288719541) (lf 112163071557696) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116066455) (lf 8707493781512778776584) (lf 135804116066455) (lf 135804116066455)) (lf 9408965512754617893054)) (node (node (lf 2617548809) (lf 954873077803057168) (lf 2617548809) (lf 2617548809)) (node (lf 12819292319) (lf 16845438984) (lf 12819292319) (lf 12819292319)) (node (lf 17114603743) (lf 8559955859918876213260) (lf 17114603743) (lf 17114603743)) (lf 3391803)))) (node (node (node (node (lf 1204359) (lf 3408201) (lf 1204359) (lf 1204359)) (node (lf 3154485291) (lf 8264916049926136627228) (lf 3154485291) (lf 3154485291)) (node (lf 1613893) (lf 1130512367516958732) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 114358605185036) (lf 1990885) (lf 1990885))) (node (node (lf 42334217707533) (lf 107214061027344) (lf 42334217707533) (lf 42334217707533)) (node (lf 131403384971407) (lf 117658348077086) (lf 131403384971407) (lf 131403384971407)) (node (lf 1925323) (lf 1044925283906158628) (lf 1925323) (lf 1925323)) (node (lf 1941613) (lf 114359276273686) (lf 1941613) (lf 1941613))) (node (node (lf 117108525670533) (lf 1144008874291871788) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857884217955877012) (lf 7379562419573154644020) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14027432137) (lf 936856485035114564) (lf 14027432137) (lf 14027432137)) (node (lf 16577781975) (lf 8560226106682844512324) (lf 16577781975) (lf 16577781975))) (node (node (lf 12819095695) (lf 14362894422) (lf 12819095695) (lf 12819095695)) (node (lf 1466539) (lf 138551887888456) (lf 1466539) (lf 1466539)) (node (lf 1810635) (lf 7674521149379438624776) (lf 1810635) (lf 1810635)) (lf 3375377))) (node (node (node (lf 10000343173) (lf 3424599) (lf 10000343173) (lf 10000343173)) (node (lf 90673421184014633310388236) (lf 7527172387765978988572) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8412670172896167502018) (lf 882790748645785614) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258181) (lf 91268994875406) (lf 7047258181) (lf 7047258181))) (node (node (lf 7527046286980775231620) (lf 1335312) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288702993) (lf 100067101294636) (lf 3288702993) (lf 3288702993)) (node (lf 100344827885064449117683724) (lf 11141341222) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1135037413527748780) (lf 8560118002699601379364) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 118208171532435) (lf 900818892459933748) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015777091751) (lf 123157382692916) (lf 105015777091751) (lf 105015777091751)) (node (lf 64327135043605) (lf 1130537660177088582) (lf 64327135043605) (lf 64327135043605)) (lf 16510779576)) (node (node (lf 1368227) (lf 918820090991050768) (lf 1368227) (lf 1368227)) (node (lf 8389107741) (lf 138552827412566) (lf 8389107741) (lf 8389107741)) (node (lf 8389402717) (lf 8560081958509419560968) (lf 8389402717) (lf 8389402717)) (lf 3522845))) (node (node (node (lf 4765048839) (lf 3211625) (lf 4765048839) (lf 4765048839)) (node (lf 130303739076749) (lf 94568603549726) (lf 130303739076749) (lf 130303739076749)) (node (lf 1646665) (lf 747682760227078164) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 6493992585651732906004) (lf 7449944167) (lf 7449944167))) (node (node (lf 26939175854093) (lf 13087506460) (lf 26939175854093) (lf 26939175854093)) (node (lf 16308953267) (lf 123156845821996) (lf 16308953267) (lf 16308953267)) (node (lf 8707800064226900869260) (lf 882802294390292528) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577880275) (lf 8707655927592038826022) (lf 16577880275) (lf 16577880275))) (node (node (lf 153933104447496) (lf 12215148598) (lf 153933104447496) (lf 153933104447496)) (node (lf 9076653868811560468630) (lf 117659958689846) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002017000365523092) (lf 16846323828) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1139548161054703804)) (node (node (lf 3691372583) (lf 1008901980485435408) (lf 3691372583) (lf 3691372583)) (node (lf 8523358271) (lf 1130500272620437512) (lf 8523358271) (lf 8523358271)) (node (lf 14832738461) (lf 134149546344456) (lf 14832738461) (lf 14832738461)) (lf 3244337))) (node (node (node (lf 598025) (lf 3252619) (lf 598025) (lf 598025)) (node (lf 61026049777679) (lf 9371765731446508404766) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035271) (lf 792718756635082774) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577781927) (lf 129752305074196) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013707411) (lf 13087522846) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025331) (lf 109962840309806) (lf 134702591025331) (lf 134702591025331)) (node (lf 16040648847) (lf 882806692436803640) (lf 16040648847) (lf 16040648847)) (node (lf 16443547829) (lf 129754184122416) (lf 16443547829) (lf 16443547829))) (node (node (lf 10537312397) (lf 954875282128011340) (lf 10537312397) (lf 10537312397)) (node (lf 105565532897460) (lf 9371900858127027437632) (lf 105565532897460) (lf 105565532897460)) (node (lf 1108003719927611542) (lf 6493893499862860808200) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8389402689)) (node (node (lf 7046832167) (lf 1144024264971190288) (lf 7046832167) (lf 7046832167)) (node (lf 17114325151) (lf 1130534357481406472) (lf 17114325151) (lf 17114325151)) (node (lf 14967038111) (lf 6789140486433576091660) (lf 14967038111) (lf 14967038111)) (lf 3408193)))) (node (node (node (node (lf 1335435) (lf 3490125) (lf 1335435) (lf 1335435)) (node (lf 11745452171) (lf 95667980976156) (lf 11745452171) (lf 11745452171)) (node (lf 97926681079912863791333380) (lf 9396248588) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 5534689832924518449166) (lf 1990887) (lf 1990887))) (node (node (lf 81000834017453136196747268) (lf 107214597963792) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8781442908838841073806) (lf 138549069316126) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535388921925) (lf 1130537657895387172) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104127639757) (lf 6494001601647080685604) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 954848892909928580) (lf 864786796906020910) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 31339772698647) (lf 9371810779537410097204) (lf 31339772698647) (lf 31339772698647)) (node (lf 123159329734856) (lf 1044942876092203076) (lf 123159329734856) (lf 123159329734856)) (node (lf 135805995245751) (lf 134153572876356) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 15100797085) (lf 15033983072) (lf 15100797085) (lf 15100797085)) (node (lf 2056363) (lf 116561923440716) (lf 2056363) (lf 2056363)) (node (lf 1827019) (lf 6493992579054663139336) (lf 1827019) (lf 1827019)) (lf 3522833))) (node (node (node (lf 11074117765) (lf 3391835) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292621) (lf 7896125283639350624284) (lf 97318390292621) (lf 97318390292621)) (node (lf 8412670172895966150788) (lf 10403037198) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906709733) (lf 96766553096206) (lf 15906709733) (lf 15906709733))) (node (node (lf 9961376916589078724614) (lf 139651063988240) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 106114751783085) (lf 7527172396562072010796) (lf 106114751783085) (lf 106114751783085)) (node (lf 130306155323595) (lf 1062940781927301158) (lf 130306155323595) (lf 130306155323595)) (node (lf 140203773485231) (lf 8560172045895129923620) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 118209782210711) (lf 1008905283517022260) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802102669463) (lf 7379562420672666271798) (lf 135802102669463) (lf 135802102669463)) (node (lf 12544308434414017740820) (lf 1044949473161969744) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1024123)) (node (node (lf 3557138469) (lf 1144000075715018768) (lf 3557138469) (lf 3557138469)) (node (lf 16980123837) (lf 9372081019704308629600) (lf 16980123837) (lf 16980123837)) (node (lf 6241820701) (lf 101164197019656) (lf 6241820701) (lf 6241820701)) (lf 3473695))) (node (node (node (lf 13355786375) (lf 3244397) (lf 13355786375) (lf 13355786375)) (node (lf 8707655931444491223180) (lf 95668115193886) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729796874311) (lf 828743703551475732) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986864231) (lf 6789149498030877360148) (lf 7986864231) (lf 7986864231))) (node (node (lf 44533509398543) (lf 774708756708950046) (lf 44533509398543) (lf 44533509398543)) (node (lf 64324987412517) (lf 7379508373079091216430) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027415751) (lf 936845489918836784) (lf 14027415751) (lf 14027415751)) (node (lf 2007157) (lf 108862791794726) (lf 2007157) (lf 2007157))) (node (node (lf 237595) (lf 918839888039215168) (lf 237595) (lf 237595)) (node (lf 3825655861) (lf 138550679928886) (lf 3825655861) (lf 3825655861)) (node (lf 65427317907527) (lf 1108013062084804712) (lf 65427317907527) (lf 65427317907527)) (lf 2089087)) (node (node (lf 127005338427527) (lf 954862082686615568) (lf 127005338427527) (lf 127005338427527)) (node (lf 4228243487) (lf 1130511267736879112) (lf 4228243487) (lf 4228243487)) (node (lf 6510338135) (lf 6789041407241773760524) (lf 6510338135) (lf 6510338135)) (lf 3506485))) (node (node (node (lf 109960357789828) (lf 3391869) (lf 109960357789828) (lf 109960357789828)) (node (lf 91277957943850287122169870) (lf 8265006123018195828766) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912455598217) (lf 1130517865746268182) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047258185) (lf 90170020102166) (lf 7047258185) (lf 7047258185))) (node (node (lf 14161436819) (lf 878297596391964716) (lf 14161436819) (lf 14161436819)) (node (lf 103916265447589) (lf 112161863598126) (lf 103916265447589) (lf 103916265447589)) (node (lf 1071978771065159822) (lf 936849887965347896) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 134705544077493) (lf 107764488110136) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14832345229) (lf 13691805772) (lf 14832345229) (lf 14832345229)) (node (lf 516139) (lf 9298167925027583557696) (lf 516139) (lf 516139)) (node (lf 761939) (lf 8559928836122088685576) (lf 761939) (lf 761939)) (lf 3187075)) (node (node (lf 3825606693) (lf 1144026463994478608) (lf 3825606693) (lf 3825606693)) (node (lf 12953575609) (lf 666609718919331852) (lf 12953575609) (lf 12953575609)) (node (lf 1843297) (lf 6789149493632830849036) (lf 1843297) (lf 1843297)) (lf 3522881))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046733833) (lf 16912449552) (lf 7046733833) (lf 7046733833)) (node (lf 869299194305118384) (lf 792718755963994124) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123709958095056) (lf 96766418878476) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 11476770955) (lf 3244417) (lf 11476770955) (lf 11476770955)) (node (lf 105015240155303) (lf 9371846796239801221150) (lf 105015240155303) (lf 105015240155303)) (node (lf 8560226109437932765320) (lf 1130500274499485732) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449976939) (lf 9076545764274534137878) (lf 7449976939) (lf 7449976939))) (node (node (lf 5704491029) (lf 918841537910636588) (lf 5704491029) (lf 5704491029)) (node (lf 103915996881045) (lf 9298167915131978907694) (lf 103915996881045) (lf 103915996881045)) (node (lf 44535388905489) (lf 1130531062167699512) (lf 44535388905489) (lf 44535388905489)) (node (lf 13798732086115580952630) (lf 129754720993336) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 10551960965571011592206) (lf 14228414548) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1548459) (lf 9298077857433082495048) (lf 1548459) (lf 1548459)) (node (lf 1007711) (lf 7674512142180183867400) (lf 1007711) (lf 1007711)) (lf 3547567))) (node (node (node (lf 1089541) (lf 3375445) (lf 1089541) (lf 1089541)) (node (lf 24741897609229) (lf 8264961085922410414108) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713432342661) (lf 1098963530625744908) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925283) (lf 6789077437138304417806) (lf 1925283) (lf 1925283))) (node (node (lf 112710479093893) (lf 112163272884240) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719405) (lf 8264925065921484406828) (lf 3288719405) (lf 3288719405)) (node (lf 44535388872717) (lf 1130504672680280102) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307497500845) (lf 8560036937906308562980) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1237015) (lf 1008913530592428078) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 9298059832039456702516) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14295916691) (lf 1107993270875504708) (lf 14295916691) (lf 14295916691)) (node (lf 9372058511608756486326) (lf 129755660517446) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 123158188507292) (lf 16912769148) (lf 123158188507292) (lf 123158188507292)) (node (lf 4362575901) (lf 138552156323916) (lf 4362575901) (lf 4362575901)) (node (lf 1728667) (lf 6789149491433807593480) (lf 1728667) (lf 1728667)) (lf 3490073))) (node (node (node (lf 7231862348606289805445) (lf 3440993) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103915728511141) (lf 8265096193911231774748) (lf 103915728511141) (lf 103915728511141)) (node (lf 14430052551) (lf 1130533258372415502) (lf 14430052551) (lf 14430052551)) (node (lf 15906676933) (lf 6493929535256949604372) (lf 15906676933) (lf 15906676933))) (node (node (lf 11745222795) (lf 810737553593761820) (lf 11745222795) (lf 11745222795)) (node (lf 12886352044) (lf 8265060173910305767468) (lf 12886352044) (lf 12886352044)) (node (lf 121510062301325) (lf 1130537658029604902) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114718383) (lf 129753378816036) (lf 17114718383) (lf 17114718383))) (node (node (lf 963870385950048390) (lf 1144013272338382900) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135802505322663) (lf 105565330604086) (lf 135802505322663) (lf 135802505322663)) (node (lf 134705007206597) (lf 1130538760359821392) (lf 134705007206597) (lf 134705007206597)) (lf 2056427)) (node (node (lf 125906229436549) (lf 918828887084204048) (lf 125906229436549) (lf 125906229436549)) (node (lf 16980091053) (lf 1130481580922486792) (lf 16980091053) (lf 16980091053)) (node (lf 15101305037) (lf 7674737322161552801800) (lf 15101305037) (lf 15101305037)) (lf 3457321))) (node (node (node (lf 13355901063) (lf 3211631) (lf 13355901063) (lf 13355901063)) (node (lf 26941189349415) (lf 9371756724247253647390) (lf 26941189349415) (lf 26941189349415)) (node (lf 57729259970569) (lf 10403086356) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 7674638249566820237332) (lf 16577798375) (lf 16577798375))) (node (node (lf 10035244958226898321416) (lf 864780749256523806) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 93089501971846011145191444) (lf 8264961095818015064110) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14027382927) (lf 1130531061630828592) (lf 14027382927) (lf 14027382927)) (node (lf 16443662549) (lf 101166881374256) (lf 16443662549) (lf 16443662549))) (node (node (lf 1269899) (lf 12886237248) (lf 1269899) (lf 1269899)) (node (lf 4362543157) (lf 109964048269376) (lf 4362543157) (lf 4362543157)) (node (lf 118211661586583) (lf 6789032397843495747592) (lf 118211661586583) (lf 118211661586583)) (lf 1148555360443678910)) (node (node (lf 8486322024707295297670) (lf 1008911876090232848) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953575583) (lf 9127026696) (lf 12953575583) (lf 12953575583)) (node (lf 8523603999) (lf 6493920523659648335884) (lf 8523603999) (lf 8523603999)) (lf 3506487)))) (node (node (node (node (lf 1335429) (lf 3227975) (lf 1335429) (lf 1335429)) (node (lf 7046897673) (lf 7379472334386467536924) (lf 7046897673) (lf 7046897673)) (node (lf 1630403) (lf 882790748511567884) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 101164465455116) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 24740957888523) (lf 94568939094032) (lf 24740957888523) (lf 24740957888523)) (node (lf 131403519221903) (lf 116558836432926) (lf 131403519221903) (lf 131403519221903)) (node (lf 1679563) (lf 891802896575283236) (lf 1679563) (lf 1679563)) (node (lf 16040943819) (lf 8781478923887937257494) (lf 16040943819) (lf 16040943819))) (node (node (lf 117108525670547) (lf 11544059948) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857885867424759972) (lf 8264961099116549947444) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1513254010118275088) (lf 1107986673805738040) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 17114783975) (lf 7674737355146901635140) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671546511) (lf 1144030864524427348) (lf 10671546511) (lf 10671546511)) (node (lf 1564843) (lf 9371900862525073948744) (lf 1564843) (lf 1564843)) (node (lf 104576584825608356753915930) (lf 6493929528659879837704) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3162383))) (node (node (node (lf 4630683653) (lf 3539285) (lf 4630683653) (lf 4630683653)) (node (lf 59926403915789) (lf 7527136358968959959068) (lf 59926403915789) (lf 59926403915789)) (node (lf 117111747289221) (lf 792718756098211854) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 90169483231246) (lf 1876069) (lf 1876069))) (node (node (lf 918820095354028164) (lf 117660831105040) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 3288719377) (lf 7822230229749414133804) (lf 3288719377) (lf 3288719377)) (node (lf 59929625468941) (lf 1130512369261789222) (lf 59929625468941) (lf 59929625468941)) (node (lf 1067481769849749676) (lf 8560081973902582349860) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5838921751) (lf 1144009973803499566) (lf 5838921751) (lf 5838921751)) (node (lf 101717107957927) (lf 116560312827956) (lf 101717107957927) (lf 101717107957927)) (node (lf 1744981) (lf 1130531063107223622) (lf 1744981) (lf 1744981)) (node (lf 16443580601) (lf 129756331606096) (lf 16443580601) (lf 16443580601))) (node (node (lf 303139) (lf 1144052854756982908) (lf 303139) (lf 303139)) (node (lf 8389107765) (lf 138552693194836) (lf 8389107765) (lf 8389107765)) (node (lf 1810525) (lf 6789194527430081380360) (lf 1810525) (lf 1810525)) (lf 3440925))) (node (node (node (lf 2617368583) (lf 3162467) (lf 2617368583) (lf 2617368583)) (node (lf 130304812916909) (lf 123155772080156) (lf 130304812916909) (lf 130304812916909)) (node (lf 14430036103) (lf 698140415546802196) (lf 14430036103) (lf 14430036103)) (node (lf 15369543845) (lf 82473304375316) (lf 15369543845) (lf 15369543845))) (node (node (lf 11745353871) (lf 954852741669879836) (lf 11745353871) (lf 11745353871)) (node (lf 12148170899) (lf 116559775957036) (lf 12148170899) (lf 12148170899)) (node (lf 130305886822541) (lf 828759098861748272) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577896691) (lf 7674638259462424887334) (lf 16577896691) (lf 16577896691))) (node (node (lf 3825393673) (lf 963870386754863158) (lf 3825393673) (lf 3825393673)) (node (lf 9076653869361651925142) (lf 8265060179407863906358) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 990909030104334484) (lf 16846258284) (lf 990909030104334484) (lf 990909030104334484)) (lf 139104664527069)) (node (node (lf 1026919682161262724) (lf 864786790262095888) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4362592311) (lf 747682759421771784) (lf 4362592311) (lf 4362592311)) (node (lf 16980353237) (lf 127552476479496) (lf 16980353237) (lf 16980353237)) (lf 3506477))) (node (node (node (lf 139273) (lf 3277173) (lf 139273) (lf 139273)) (node (lf 61026184060943) (lf 8264961087021922041886) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912455614661) (lf 1130537656821645332) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911047) (lf 9076626827968315326484) (lf 16040911047) (lf 16040911047))) (node (node (lf 10035389090457605734408) (lf 1008895937332641822) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 93091568025198314593222676) (lf 8265006131814288850990) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 13624729743) (lf 1130534360165761072) (lf 13624729743) (lf 13624729743)) (node (lf 16980549845) (lf 108863462883376) (lf 16980549845) (lf 16980549845))) (node (node (lf 10478164998020038606868) (lf 918844288233209928) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12416639157) (lf 9298077853035035983936) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568553951430) (lf 5460875831733246869512) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8523849825)) (node (node (lf 7046750245) (lf 1008916274136809488) (lf 7046750245) (lf 7046750245)) (node (lf 17114325175) (lf 1044920334828765192) (lf 17114325175) (lf 17114325175)) (node (lf 15101321375) (lf 82472767504396) (lf 15101321375) (lf 15101321375)) (lf 3506491)))) (node (node (node (node (lf 1335431) (lf 3457353) (lf 1335431) (lf 1335431)) (node (lf 11745468587) (lf 94568469331996) (lf 11745468587) (lf 11745468587)) (node (lf 46734412161093) (lf 936833944040112140) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 129751768203276) (lf 1876163) (lf 1876163))) (node (node (lf 42334217805837) (lf 98966985670672) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403384938639) (lf 9371909846634584522782) (lf 131403384938639) (lf 131403384938639)) (node (lf 1663115) (lf 1130531060825522212) (lf 1663115) (lf 1663115)) (node (lf 68726792478797) (lf 127553416003606) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 117110136348821) (lf 810743601377476654) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424645268) (lf 7527136372163099492404) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101206733) (lf 1130517868833275972) (lf 15101206733) (lf 15101206733)) (node (lf 16577781943) (lf 127556503011396) (lf 16577781943) (lf 16577781943))) (node (node (lf 14966841503) (lf 1135024764781297750) (lf 14966841503) (lf 14966841503)) (node (lf 1466523) (lf 139651399532616) (lf 1466523) (lf 1466523)) (node (lf 2056413) (lf 82472499068936) (lf 2056413) (lf 2056413)) (lf 3408145))) (node (node (node (lf 11074084997) (lf 3490135) (lf 11074084997) (lf 11074084997)) (node (lf 90673421238059478307651596) (lf 7822320292945868685340) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7822338331541218279556) (lf 1130511268139532302) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693637) (lf 8560036925811680657422) (lf 7315693637) (lf 7315693637))) (node (node (lf 918828892453707908) (lf 1597456) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 35737416605713) (lf 7527136367765052981292) (lf 35737416605713) (lf 35737416605713)) (node (lf 100344827939109294114947084) (lf 16845684774) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 8781478931584518651940) (lf 1957999) (lf 1957999))) (node (node (lf 118209782145171) (lf 918833290969448500) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505339063) (lf 138550545711156) (lf 135802505339063) (lf 135802505339063)) (node (lf 12544308438262509879364) (lf 1130538759688732742) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 135256306679992)) (node (node (lf 1400995) (lf 954848888546885648) (lf 1400995) (lf 1400995)) (node (lf 12953559221) (lf 139652339056726) (lf 12953559221) (lf 12953559221)) (node (lf 6510321693) (lf 8707655911099364409352) (lf 6510321693) (lf 6510321693)) (lf 3359007))) (node (node (node (lf 9597689991) (lf 3228009) (lf 9597689991) (lf 9597689991)) (node (lf 130304812884109) (lf 9371720695450234617886) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535120453701) (lf 1130494775867523092) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986815079) (lf 6789140490831622602772) (lf 7986815079) (lf 7986815079))) (node (node (lf 44531361898509) (lf 1134996726765027356) (lf 44531361898509) (lf 44531361898509)) (node (lf 8929043885775664726162) (lf 9298167914032467279916) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854109071898132620) (lf 1130511270421233712) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577880243) (lf 7674674288259443916838) (lf 16577880243) (lf 16577880243))) (node (node (lf 153935386165268) (lf 13087719478) (lf 153935386165268) (lf 153935386165268)) (node (lf 1515577) (lf 9371909859828724056118) (lf 1515577) (lf 1515577)) (node (lf 1098999269653250196) (lf 16846340214) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 1139548161054572732)) (node (node (lf 88859811120685952352403462) (lf 11677319184) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4228309039) (lf 828747552714588168) (lf 4228309039) (lf 4228309039)) (node (lf 16980353181) (lf 135249057988616) (lf 16980353181) (lf 16980353181)) (lf 3375413))) (node (node (node (lf 9195012228) (lf 3449251) (lf 9195012228) (lf 9195012228)) (node (lf 91276186993368266130636814) (lf 7379562407478526738462) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114912455614601) (lf 1130504671606538262) (lf 114912455614601) (lf 114912455614601)) (node (lf 15503777959) (lf 130851816718356) (lf 15503777959) (lf 15503777959))) (node (node (lf 14161191059) (lf 1134996726899245086) (lf 14161191059) (lf 14161191059)) (node (lf 99517816152213) (lf 9298059828740921819182) (lf 99517816152213) (lf 99517816152213)) (node (lf 1071978771065159878) (lf 1130511270958104632) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16443416757) (lf 134152230699056) (lf 16443416757) (lf 16443416757))) (node (node (lf 12684861589) (lf 1008918479804039244) (lf 12684861589) (lf 12684861589)) (node (lf 499763) (lf 117660629778496) (lf 499763) (lf 499763)) (node (lf 1108007568553853078) (lf 6789041405042750504968) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 211114689265728)) (node (node (lf 3825524745) (lf 954875276826345488) (lf 3825524745) (lf 3825524745)) (node (lf 1581121) (lf 1130537656016338952) (lf 1581121) (lf 1581121)) (node (lf 2089183) (lf 90169349013516) (lf 2089183) (lf 2089183)) (lf 3440961)))) (node (node (node (node (lf 1597579) (lf 3539277) (lf 1597579) (lf 1597579)) (node (lf 15772016811) (lf 7084360458003596869660) (lf 15772016811) (lf 15772016811)) (node (lf 97926681115941660810297348) (lf 1044920335097200652) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892547) (lf 6493920524759159963662) (lf 1892547) (lf 1892547))) (node (node (lf 95118293049483) (lf 105564055535632) (lf 95118293049483) (lf 95118293049483)) (node (lf 8781505959783715651726) (lf 139648580960286) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 44535388921869) (lf 1107975678689460260) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104127639725) (lf 6789149506826970382372) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 954862087519248530) (lf 918829992434565166) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 30239992635415) (lf 7527172400960118521908) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728595) (lf 1130531062973005892) (lf 1728595) (lf 1728595)) (node (lf 140204310323415) (lf 135253084520516) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 15101075615) (lf 1135030262339436640) (lf 15101075615) (lf 15101075615)) (node (lf 2056347) (lf 9298113888429124780108) (lf 2056347) (lf 2056347)) (node (lf 2056415) (lf 6789140484234552836104) (lf 2056415) (lf 2056415)) (lf 3375385))) (node (node (node (lf 13221601413) (lf 3539291) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577771) (lf 8265060165114212745244) (lf 130304007577771) (lf 130304007577771)) (node (lf 1630279) (lf 16845488142) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 8560081961807954444302) (lf 16443580645) (lf 16443580645))) (node (node (lf 9961448974183116652550) (lf 734173611149213724) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 105564995961004) (lf 7822320301741961707564) (lf 105564995961004) (lf 105564995961004)) (node (lf 130305886871749) (lf 1130533259983028262) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943791) (lf 108862657576996) (lf 16040943791) (lf 16040943791))) (node (node (lf 118209782145159) (lf 1008913530995081268) (lf 118209782145159) (lf 118209782145159)) (node (lf 100617327796375) (lf 7527136373262611120182) (lf 100617327796375) (lf 100617327796375)) (node (lf 12544308438262509764628) (lf 1130531063778312272) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 1040507)) (node (node (lf 88255274414894044026257412) (lf 900806791724777488) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12685058221) (lf 139654889193596) (lf 12685058221) (lf 12685058221)) (node (lf 8389369933) (lf 8560117987306438590472) (lf 8389369933) (lf 8389369933)) (lf 3490079))) (node (node (node (lf 10134610055) (lf 3260781) (lf 10134610055) (lf 10134610055)) (node (lf 8707709976289488486540) (lf 6715425577628246376478) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535120453641) (lf 1130504671472320532) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927751) (lf 7674593213570546450452) (lf 7449927751) (lf 7449927751))) (node (node (lf 26939175837705) (lf 783715955963707422) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339638464533) (lf 98967723868206) (lf 31339638464533) (lf 31339638464533)) (node (lf 16040730827) (lf 1130517867491098672) (lf 16040730827) (lf 16040730827)) (node (lf 68727329169461) (lf 127554489745446) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 253979) (lf 954868685058244672) (lf 253979) (lf 253979)) (node (lf 4362543159) (lf 139650191573046) (lf 4362543159) (lf 4362543159)) (node (lf 65426780905495) (lf 5239505895649074839560) (lf 65426780905495) (lf 65426780905495)) (lf 8523800687)) (node (node (lf 819750800901554310) (lf 12080021520) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8523341871) (lf 891797947497889800) (lf 8523341871) (lf 8523341871)) (node (lf 8523620447) (lf 7674485122781442850828) (lf 8523620447) (lf 8523620447)) (lf 3522869))) (node (node (node (lf 13422895238) (lf 3416479) (lf 13422895238) (lf 13422895238)) (node (lf 91277957943850287122137102) (lf 105563719991326) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128106595131529) (lf 10403102742) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621353597059760200) (lf 9076536757075279380502) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7748434236364146507923) (lf 810742501865848876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447573) (lf 116559910174766) (lf 103916265447573) (lf 103916265447573)) (node (lf 1071978771065127054) (lf 1130517868027969592) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 9298262528114529304756) (lf 8707746009480191049784) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 103914386137229) (lf 1135019267223158860) (lf 103914386137229) (lf 103914386137229)) (node (lf 417835) (lf 138551351017536) (lf 417835) (lf 417835)) (node (lf 761931) (lf 6051198663690790535176) (lf 761931) (lf 761931)) (lf 3318163)) (node (node (lf 3288637449) (lf 14227767312) (lf 3288637449) (lf 3288637449)) (node (lf 12953575601) (lf 698140415009931276) (lf 12953575601) (lf 12953575601)) (node (lf 6510321745) (lf 91268860657676) (lf 6510321745) (lf 6510321745)) (lf 3547567))))) (node (node (node (node (node (lf 1106053) (lf 3293509) (lf 1106053) (lf 1106053)) (node (lf 3825606665) (lf 17046683664) (lf 3825606665) (lf 3825606665)) (node (lf 565315) (lf 1130500272888872972) (lf 565315) (lf 565315)) (node (lf 843877) (lf 8707655913298387664908) (lf 843877) (lf 843877))) (node (node (lf 11476787339) (lf 3277185) (lf 11476787339) (lf 11476787339)) (node (lf 97318524477583) (lf 7822338308443889827870) (lf 97318524477583) (lf 97318524477583)) (node (lf 1044945627757707400) (lf 828752501791981604) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040960235) (lf 6789194535126662774806) (lf 16040960235) (lf 16040960235))) (node (node (lf 5704687637) (lf 954857689941966892) (lf 5704687637) (lf 5704687637)) (node (lf 134702859460757) (lf 138550143057966) (lf 134702859460757) (lf 134702859460757)) (node (lf 53331750395921) (lf 1130533261190987832) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114783987) (lf 130854232637496) (lf 17114783987) (lf 17114783987))) (node (node (lf 10551960982613777399830) (lf 14228676692) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548443) (lf 9371864833728054919240) (lf 1548443) (lf 1548443)) (node (lf 680011) (lf 81372987424776) (lf 680011) (lf 680011)) (lf 3383707))) (node (node (node (lf 872488965) (lf 3391829) (lf 872488965) (lf 872488965)) (node (lf 26941055082509) (lf 100066027552796) (lf 26941055082509) (lf 26941055082509)) (node (lf 125908377215173) (lf 738675560569667598) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990851) (lf 82472901722126) (lf 1990851) (lf 1990851))) (node (node (lf 112711552835717) (lf 116559171977232) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737416622125) (lf 95669054717996) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928820162573) (lf 882796796832153638) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127393965) (lf 6789194542823244169252) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 2080563219) (lf 11678277678) (lf 2080563219) (lf 2080563219)) (node (lf 93696104703966975552176150) (lf 9371846808334429126708) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16309215443) (lf 13288824902) (lf 16309215443) (lf 16309215443)) (node (lf 16577896681) (lf 130855172161606) (lf 16577896681) (lf 16577896681))) (node (node (lf 123158188507292) (lf 16913031292) (lf 123158188507292) (lf 123158188507292)) (node (lf 8389140541) (lf 139651667968076) (lf 8389140541) (lf 8389140541)) (node (lf 2056395) (lf 7674593206973476683784) (lf 2056395) (lf 2056395)) (lf 3522841))) (node (node (node (lf 1543577607) (lf 3473761) (lf 1543577607) (lf 1543577607)) (node (lf 97318390243469) (lf 116558702215196) (lf 97318390243469) (lf 97318390243469)) (node (lf 15503794375) (lf 1071941932995690510) (lf 15503794375) (lf 15503794375)) (node (lf 15906676901) (lf 6789077440436839301140) (lf 15906676901) (lf 15906676901))) (node (node (lf 96217938911367) (lf 819744752848519196) (lf 96217938911367) (lf 96217938911367)) (node (lf 1466419) (lf 112161729380396) (lf 1466419) (lf 1466419)) (node (lf 130306155323533) (lf 1107976778201088038) (lf 130306155323533) (lf 130306155323533)) (node (lf 1144045712696983726) (lf 134151425392676) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 963870386419851398) (lf 864791194952532022) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 135801968320663) (lf 7896107283534492270646) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510330671253) (lf 15570526312) (lf 121510330671253) (lf 121510330671253)) (lf 2072701)) (node (node (lf 810742502000967812) (lf 11543085072) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 16980091037) (lf 1130484879457419272) (lf 16980091037) (lf 16980091037)) (node (lf 16980386013) (lf 108860778528776) (lf 16980386013) (lf 16980386013)) (lf 3375405))) (node (node (node (lf 13356032135) (lf 3285391) (lf 13356032135) (lf 13356032135)) (node (lf 26941189349391) (lf 7084369466302363254814) (lf 26941189349391) (lf 26941189349391)) (node (lf 57729796874249) (lf 16845537300) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257863) (lf 96766955749396) (lf 15638257863) (lf 15638257863))) (node (node (lf 10035389073414974177288) (lf 918823944785068062) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 93091568025198314593337380) (lf 100067235512366) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16040845521) (lf 1062946279485440048) (lf 16040845521) (lf 16040845521)) (node (lf 16443662517) (lf 8560118009296671146032) (lf 16443662517) (lf 16443662517))) (node (node (lf 1286173) (lf 13087801408) (lf 1286173) (lf 1286173)) (node (lf 466997) (lf 9371846814931498893376) (lf 466997) (lf 466997)) (node (lf 135804116164759) (lf 7674476113383164837896) (lf 135804116164759) (lf 135804116164759)) (lf 1148555360443547838)) (node (node (lf 3288653861) (lf 12885426192) (lf 3288653861) (lf 3288653861)) (node (lf 17114341567) (lf 10402988040) (lf 17114341567) (lf 17114341567)) (node (lf 15101321431) (lf 6789068428839538032652) (lf 15101321431) (lf 15101321431)) (lf 3522871)))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 1597573) (lf 1597573)) (node (lf 10920940896786848186376) (lf 7527046286976412385308) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 1663171) (lf 1130511268005314572) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 8707691942095406694412) (lf 1892581) (lf 1892581))) (node (node (lf 24740957921293) (lf 107213926793232) (lf 24740957921293) (lf 24740957921293)) (node (lf 96218744414351) (lf 9371900839435329765406) (lf 96218744414351) (lf 96218744414351)) (node (lf 15772262603) (lf 1130512369127571492) (lf 15772262603) (lf 15772262603)) (node (lf 16040943787) (lf 107762206408726) (lf 16040943787) (lf 16040943787))) (node (node (lf 117110136283283) (lf 13087637548) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424759956) (lf 100067638165556) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1513262256791027728) (lf 891820488761327684) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 17114783959) (lf 108864805060676) (lf 17114783959) (lf 17114783959))) (node (node (lf 12819095703) (lf 1008923977362178134) (lf 12819095703) (lf 12819095703)) (node (lf 1564827) (lf 117661166649416) (lf 1564827) (lf 1564827)) (node (lf 1827037) (lf 6789077433839769534472) (lf 1827037) (lf 1827037)) (lf 3211535))) (node (node (node (lf 4630814725) (lf 3359063) (lf 4630814725) (lf 4630814725)) (node (lf 90671650296583557193433100) (lf 7822284264148849655836) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 125907840311429) (lf 1130500273023090702) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315726437) (lf 8560027918612425900046) (lf 7315726437) (lf 7315726437))) (node (node (lf 918828891447050372) (lf 123156241842192) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 35737416622097) (lf 98967589650476) (lf 35737416622097) (lf 35737416622097)) (node (lf 100344827939109294114947140) (lf 936839992360697894) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1135037413930401964) (lf 8707655926492527198244) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 47832447049751) (lf 819754099167117364) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107957911) (lf 9371900851529957670964) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327135158341) (lf 1130533262130511942) (lf 64327135158341) (lf 64327135158341)) (node (lf 16510779624) (lf 129757942218856) (lf 16510779624) (lf 16510779624))) (node (node (lf 319523) (lf 810733698323546128) (lf 319523) (lf 319523)) (node (lf 4094009373) (lf 139652204838996) (lf 4094009373) (lf 4094009373)) (node (lf 6510321749) (lf 7674638242969750470664) (lf 6510321749) (lf 6510321749)) (lf 3473693))) (node (node (node (lf 4764852231) (lf 3195235) (lf 4764852231) (lf 4764852231)) (node (lf 130304007577741) (lf 138548935098396) (lf 130304007577741) (lf 130304007577741)) (node (lf 15503777927) (lf 738675560972320788) (lf 15503777927) (lf 15503777927)) (node (lf 9003074085041038983332) (lf 8559964871516177481748) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 783713206178758790) (lf 963859940924637212) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16308936883) (lf 9371900847131911159852) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898132676) (lf 828759096714264624) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16443662547) (lf 96768163708966) (lf 16443662547) (lf 16443662547))) (node (node (lf 3825377289) (lf 1008906383028650038) (lf 3825377289) (lf 3825377289)) (node (lf 9076626847213796245654) (lf 112162400469046) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098999269653364884) (lf 15973179502) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 139104664527037)) (node (node (lf 8412526040113556504708) (lf 900815587817930768) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592303) (lf 1130494775062216712) (lf 4362592303) (lf 4362592303)) (node (lf 14832803997) (lf 129751499767816) (lf 14832803997) (lf 14832803997)) (lf 3359023))) (node (node (node (lf 4899086345) (lf 3309941) (lf 4899086345) (lf 4899086345)) (node (lf 25841409253391) (lf 100066161770526) (lf 25841409253391) (lf 25841409253391)) (node (lf 128106595147973) (lf 1107970730417373204) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911015) (lf 107762072190996) (lf 16040911015) (lf 16040911015))) (node (node (lf 1204243) (lf 1008913529518686238) (lf 1204243) (lf 1204243)) (node (lf 101716973740197) (lf 105564793733166) (lf 101716973740197) (lf 101716973740197)) (node (lf 16040681615) (lf 1107982275759226928) (lf 16040681615) (lf 16040681615)) (node (lf 16980549813) (lf 114361021104176) (lf 16980549813) (lf 16980549813))) (node (node (lf 10478164998020038606860) (lf 13423108168) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953526455) (lf 9371864829330008408128) (lf 12953526455) (lf 12953526455)) (node (lf 999917328870719638) (lf 5534662808028219293704) (lf 999917328870719638) (lf 999917328870719638)) (lf 8523849793)) (node (node (lf 3825606695) (lf 13422362640) (lf 3825606695) (lf 3825606695)) (node (lf 12819226783) (lf 1130531058946473992) (lf 12819226783) (lf 12819226783)) (node (lf 1827031) (lf 6125057699778824273932) (lf 1827031) (lf 1827031)) (lf 3350935)))) (node (node (node (node (lf 1597575) (lf 3391821) (lf 1597575) (lf 1597575)) (node (lf 11611234443) (lf 9371720694350722990108) (lf 11611234443) (lf 11611234443)) (node (lf 97926681115943860034904130) (lf 1130517865075179532) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876131) (lf 134149814779916) (lf 1876131) (lf 1876131))) (node (node (lf 81000833945388945089052676) (lf 107214463729680) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7010555477762724118670) (lf 123155906297886) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15772246155) (lf 1062939682415673380) (lf 15772246155) (lf 15772246155)) (node (lf 68726792233005) (lf 130851950936086) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117110136283269) (lf 819750800632234030) (lf 117110136283269) (lf 117110136283269)) (node (lf 1499191) (lf 7822284277342989189172) (lf 1499191) (lf 1499191)) (node (lf 15101206729) (lf 13154607172) (lf 15101206729) (lf 15101206729)) (node (lf 16577650871) (lf 129755526299716) (lf 16577650871) (lf 16577650871))) (node (node (lf 8191210140077751713934) (lf 1144031964036055126) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 2056371) (lf 7896161338824648720460) (lf 2056371) (lf 2056371)) (node (lf 1810587) (lf 9076473698983914684424) (lf 1810587) (lf 1810587)) (lf 3440913))) (node (node (node (lf 13221568645) (lf 3539287) (lf 13221568645) (lf 13221568645)) (node (lf 90673421238059478307602444) (lf 109961632350236) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8412634141899923931268) (lf 1130512367651176462) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 6789194530728616263694) (lf 7852564549) (lf 7852564549))) (node (node (lf 1171471) (lf 138549404860432) (lf 1171471) (lf 1171471)) (node (lf 4362477585) (lf 8265006130714777223212) (lf 4362477585) (lf 4362477585)) (node (lf 100344827939109294114897932) (lf 1044926383417786406) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1648378493627318318) (lf 9076626836764408348708) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 100615985488007) (lf 954862087988478004) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107859607) (lf 139650057355316) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544200348022960848916) (lf 13959913552) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 16510681272)) (node (node (lf 1466531) (lf 10469212176) (lf 1466531) (lf 1466531)) (node (lf 12953559213) (lf 138553498501216) (lf 12953559213) (lf 12953559213)) (node (lf 6241820749) (lf 9002803816279254106120) (lf 6241820749) (lf 6241820749)) (lf 3408159))) (node (node (node (lf 10134560903) (lf 3309929) (lf 10134560903) (lf 10134560903)) (node (lf 6936768500368374268044) (lf 7895990176750040891422) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729259987013) (lf 792718756500865044) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 90169885884436) (lf 7047274567) (lf 7047274567))) (node (node (lf 26939175854089) (lf 1144003926019784732) (lf 26939175854089) (lf 26939175854089)) (node (lf 1482805) (lf 138550008840236) (lf 1482805) (lf 1482805)) (node (lf 8707854107422429315212) (lf 891809493645049904) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16309182643) (lf 101166210285606) (lf 16309182643) (lf 16309182643))) (node (node (lf 153935386165256) (lf 1135007172595253302) (lf 153935386165256) (lf 153935386165256)) (node (lf 35737953558581) (lf 123157516910646) (lf 35737953558581) (lf 35737953558581)) (node (lf 1761367) (lf 1130533264412213352) (lf 1761367) (lf 1761367)) (lf 1139548160517701820)) (node (node (lf 100617059360903) (lf 1135002771930857488) (lf 100617059360903) (lf 100617059360903)) (node (lf 4228309023) (lf 1130504670667014152) (lf 4228309023) (lf 4228309023)) (node (lf 9298167940976408625308) (lf 6051171644292049518604) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3391797))) (node (node (node (lf 109960357789828) (lf 3187075) (lf 109960357789828) (lf 109960357789828)) (node (lf 91277957943850287122169894) (lf 7527136360068471586846) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128106595147913) (lf 882790749182656534) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076870068535266164902) (lf 9076897043945958047764) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12013723795) (lf 1144003926154002462) (lf 12013723795) (lf 12013723795)) (node (lf 134702322573477) (lf 7822338317239982850094) (lf 134702322573477) (lf 134702322573477)) (node (lf 999913480043151502) (lf 891813891691561016) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 139104664461493) (lf 135251742343216) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14832345237) (lf 13690830883) (lf 14832345237) (lf 14832345237)) (node (lf 499755) (lf 9298122889031309770816) (lf 499755) (lf 499755)) (node (lf 9076798001593970114710) (lf 7674485120582419595272) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1729451534465105984)) (node (node (lf 7046897703) (lf 13690830864) (lf 7046897703) (lf 7046897703)) (node (lf 4362543153) (lf 1130538755527983112) (lf 4362543153) (lf 4362543153)) (node (lf 1826975) (lf 8560027917512914272268) (lf 1826975) (lf 1826975)) (lf 3473729)))) (node (node (node (node (lf 1335443) (lf 3178833) (lf 1335443) (lf 1335443)) (node (lf 8633859947400709554314) (lf 7379508363183486566428) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 97926681115943859833552900) (lf 1130531059214909452) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892515) (lf 6789068429939049660430) (lf 1892515) (lf 1892515))) (node (node (lf 112710479093899) (lf 109962102112272) (lf 112710479093899) (lf 112710479093899)) (node (lf 8781505959783715618958) (lf 7084333445201925619756) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 59928551710789) (lf 792724804284579878) (lf 59928551710789) (lf 59928551710789)) (node (lf 130307900154029) (lf 7231871364596804927524) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 954862087049461892) (lf 954858789453594670) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 65424633159703) (lf 7822320306140008218676) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839167571) (lf 1130533261996294212) (lf 5839167571) (lf 5839167571)) (node (lf 140204310323383) (lf 114362497499206) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 15101075613) (lf 1135030264486920288) (lf 15101075613) (lf 15101075613)) (node (lf 9224227824150015983770) (lf 117661435084876) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826971) (lf 90169080578056) (lf 1826971) (lf 1826971)) (lf 3408153))) (node (node (node (lf 11074183301) (lf 3318163) (lf 11074183301) (lf 11074183301)) (node (lf 95119232770189) (lf 112160655638556) (lf 95119232770189) (lf 95119232770189)) (node (lf 12027736542807803314182) (lf 1044920335231418382) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638241477) (lf 101164599672846) (lf 15638241477) (lf 15638241477))) (node (node (lf 9961448981879765196806) (lf 774708756574732316) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 11879694508) (lf 109962706092076) (lf 11879694508) (lf 11879694508)) (node (lf 112713566560397) (lf 1071947981182058534) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718439) (lf 8560181053094384680996) (lf 17114718439) (lf 17114718439))) (node (node (lf 819742003734659206) (lf 12080930868) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135801968418983) (lf 7822284278442500816950) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704470319301) (lf 1130533262801600592) (lf 134704470319301) (lf 134704470319301)) (lf 2072827)) (node (node (lf 99517413499013) (lf 10603446288) (lf 99517413499013) (lf 99517413499013)) (node (lf 12685058205) (lf 698134917183275016) (lf 12685058205) (lf 12685058205)) (node (lf 6241755165) (lf 8781478916191355863048) (lf 6241755165) (lf 6241755165)) (lf 3326245))) (node (node (node (lf 11208351879) (lf 3309933) (lf 11208351879) (lf 11208351879)) (node (lf 8707709974640019669132) (lf 7379508364282998194206) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729259986953) (lf 891797948303196180) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798663) (lf 91269397528596) (lf 7986798663) (lf 7986798663))) (node (node (lf 44531361882121) (lf 878297595452440606) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325255864357) (lf 9371756733043346669614) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027415695) (lf 11812429872) (lf 14027415695) (lf 14027415695)) (node (lf 13724936101522781798484) (lf 129753513033766) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1286299) (lf 963875884313002048) (lf 1286299) (lf 1286299)) (node (lf 4362543159) (lf 7527172407557188288576) (lf 4362543159) (lf 4362543159)) (node (lf 12617996332616565440534) (lf 5460866824533992112136) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 8523800671)) (node (node (lf 1035927981531652258) (lf 1144013269854748688) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8523341855) (lf 1130512367248523272) (lf 8523341855) (lf 8523341855)) (node (lf 6510338079) (lf 78074720927756) (lf 6510338079) (lf 6510338079)) (lf 3359031))) (node (node (node (lf 13422895236) (lf 3473789) (lf 13422895236) (lf 13422895236)) (node (lf 97318524510375) (lf 7822320294045380313118) (lf 97318524510375) (lf 97318524510375)) (node (lf 128107132035209) (lf 1044920335768289302) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257865) (lf 6494001593950499291158) (lf 15638257865) (lf 15638257865))) (node (node (lf 1220629) (lf 819749701120606252) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 9371900848231422787630) (lf 101716973625493) (lf 101716973625493)) (node (lf 1071978770662473870) (lf 12349300792) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 2023543) (lf 108863999754296) (lf 2023543) (lf 2023543))) (node (node (lf 8117414155484147122316) (lf 1135019269370642508) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 94905178124558540946620442) (lf 139650862661696) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1007709) (lf 6124985639985762959368) (lf 1007709) (lf 1007709)) (lf 3350935)) (node (node (lf 7046832165) (lf 1144030862041055248) (lf 7046832165) (lf 7046832165)) (node (lf 12953559225) (lf 738675560435449868) (lf 12953559225) (lf 12953559225)) (node (lf 1585320401457348688) (lf 8707610877302113878028) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3178821))))))
set_option maxRecDepth 524288 in
private def p33616 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x414a278c4f10b55423620680650ad61142845c5cb0a9d42261fa81a089fb12342d544f989f2166c27e50878c6e14cc3705085830205023c6c8770f19420e115863509564172840c18d02811fa644187e906fd41fe1de8312a0fb3edc0d4907b8bd2181283cc63b208d181e303843ea0ef06cc7b845558e2e0d3a2a8c5510b22155283ac03300e941ce0198076a0e30edc12b506f8e2e15ca21cc40b087141b621f906b817a1e4440650698b42166c2b65067806201d2832c03100ed418e2d0856c8997102c01e84caa0c3098c35b42f185fa0bc41cf505f891a13ea82ec6850d31416e0b980aca0b3100c161505782e6068282ac2871f75132e2668436897f132c25f85aaa0a7158c2d550518bde16aa827c65d0d6d413632e843ea09705cc01c80ac9fcf0a0411e8087043d213e383862a900f1b441cf4345867e0d141cf460d90f2213c306474f8d521ab43a78fe688df11bc31f86828efb1df44035049803202ca823c6870d59078e19c81e2a08b101c014841ca0871eac3db5041843a0e7a382c17d02411c0e382860b0e0540fe3348fc0a07b21f442185fea07706cc0f1503985123eea7f8cff10cf9092e125823b073d40de400880aa05f203c817867ca06b098c16150338c421b1a818c24f099a02ba817c83f10ad3fc621f880910a115d620684711fe115ce2b985990ae940b62908570a0571b34324862aa053016403b484d88162132813c03902e64012220c40303410d4632f855d08810d3e1a7838b06a1409601a805b00f51e464398790a047002c003813ea043001c0a043158e1e1c440a14311862a0e0c188501f8bde11142b64f7180ce3dc27bec3f11ef940762ca858f07da1d9a0a3c03100ea00440574143828e004c0a14fbf8e223efa80dc1b10076071a80cc48d09ed1ace07881188d5f1acc30886ae90ff21fc3e5c8690f95405e109827a866b15042d54331866a0cc41cf501587d20d22809c0f10281404630786110d8d28f60498a3ca01f03c408f500d822a0c3a805c083019d402604180aea00f06cc0f2c67303c912de1f184b68fc721d43f15005810602b2801c5230db121ae43c886aa00306d410b80229fff00543154ffd8cc210fe204843e90db219c4364ffb85960e7a7fcc04102353fde0d9866f0c551f4e43987d29feb202440f4d0b842a0a5a636cd0b05ba31b2414c87510513fce06784f69fe300dc21c4fef8c561d0c36985aa8837101c20d480990ee20227f6c5970b5213427f5c05700ed1b3e3a186ce9fd3101c319846108353f9e11e839e8d9f1b3c2d54fe5842a021c0674fe38df21d523b4c0f1023502d62fc83f30ed102c60588009016903a628380e89fc3172c21084d08e431d042f887210ecd3f7e0ae83d70252061a7eec3e70e821c1c3b347578e820f9c2f587670cd60eec2e387570d0e048a7edc5eb1fb112de10a82bb053912ce259857d096d3f663a083e70ed13f5e2b087810f713f565bc8bb90ede2eda7e9c5d10ead3f4624987450bea1ae43b4838d0d21048e39f87550eae1b34321862a823b0474005812280ff06c401a864b0602073203ec07f000e01f27e7c04108693f3629484e50add3f2e3a087070ece166436c4fc9908a1e8643a87a09f8f0fc43b54fc58c7e10ca7e1c6410d053f060d9833703c53efe1f687649f7b1a1c12f45458a7e15142d54fbb836619a40f0428f810e0a3c0674fb98772068a7dbc1a90b9206827dac2d3073d3ece37a87349f630b2c1a54fad831a3eb40674faf8082047a7d6c01902811dae3a0876a9893102c6244fab881606c402180229f5314842d54c498876144c21c44c98c8a1324219486f8b9616aa431c87710c51df63be886e89c3136c27085650b55311e6248c470b553e9e3268043086d3e9641f88069f47063409f8019019d3e86079839e8f7f00fc184811e8eff1dfc3df408982ca02227cfc28504fe0e7a7cec091012628527cdc66d0cea0a627ccc5c5091a14542684f938eda2b5a7c2c4e51f251ed67c287b49f2f191c3564f958e821da27c9c4e305393e463a081e50cde19cc3b54f8f8ce6078a7c6c1b303c93e2e07b813e9f1303c409f4f87819a0a727c2c88310813e0e089810d00453e06066821505393dfe2e5854c9efb1d042fa86c50ed13dee0d9867503c93de62e2851909a13dde0cd8a889eeb200c3c5c8730f15216e439885a8fbb067454447858f0a1f72442c87311093dce39f8756900321e44004f718cea078a7b7c85b10e6200a7b6c841105f220c41748358f56210a3e4c87d0f9120ce42488348f031e044194f6b8ba2135a7b4c3b71eb53d9e3ec88750f591d963a087649ecb085414c4f6386ea0c927b0c3531ebf0e4c1504f5d836a06dc1cf4f5b842a09727acc9ef056a2afa7abc2b713dd3d5639f83c50d4e1d627a2c3cd1e891e0e3c1879901d13d4e3f987ab90fa1eaa7a8c2e90fe61f5e43e87d69e9f103c20885aa9143228444f80229e9b147c2b04f4b85963d2610a83bd073d3d1e0ad85c102d91e1e3c3882f0ac12b8e1e783cd15c53d161648324909b192421c47fb8f0a1fea3bdc77b109a18323e8c8690fa11f3e44187ce9e8714842a7487b90fa21ea7a0c7f11e7f220c3da47bd90921ef2440c88311013cf61de82589e77056c047816f01d23ce63d5887d0f293cde0ae85df07a2061a79ac691073216aa799c49309e9) (ReplayFast.packedGroup 6 0x37de1da830c8f23123424a905a8f1b190c39c40bb809a016476080bb01aa419c6fa40bb809a01f476080bb0f1a1e42408c59f0b5213da406c5490875202e30c86a88f8717dc0cb4085810a087a3c8cebd08ee3b0a3c6c05908a6419c6fa8471968e1294077404d9c5a013475140bf8c663fc204bc6f50a950136026804f1d8201f422986611ffa203440887910f86025c06d8269017e075423881291cf5025e04b8eaa88e3202c05f404d812e01f42298ec1009a3a6c75080db08ee016c2388ea520ce3a7c8678def0a1a438c5a340bd8c6a0204015822b01323dd420d404d9d8201f404b8ebd08a611dc02d847120ce435471781f304d2013475d8df70102129405e878d103e1432717cead1d5237c432c8ead168e20044298e2e9c5717ec0d2480b83023cd40ea450b89463fa2077d0e30a1902ee75e84711d71025e7168ea300fa02ec2298ec1009a03bc7fe880b101a20043c487911046142c04b8df50062419c8698011002639ec87a8e2b02e6046c055852d049e105c31a8ec49c57395c84c802d0806106c162863521e1025e06a80968a1701f423e8eb881df01f405d84771d7902ee71680ef00fa3b047158480812f020401584a50176025c285818102ce3afe2fd81a29c5f18cc33e4e2b88a600dc7518ec31d7a3afc0268ffd21be2034404840300ea1e444288011024e3b148188df501aa020481a80bc9baf171c3a841278c5e19f2077cea300fa11c402d84531d8203bc7178e2b0cb218cc8338dd721f62d1a077c1af00fa11c402d8ec1009a3b0c75c840720ce37d406a8081168e00ac07787ff1cf61e34093800481df101c0408b47005603bc3ff50fb90024216429867c81df1e3400280bb01de421287ccfb70c0a06a287bc5c30a9943d624c84a3015e43c61278ec4a13343c4758478f8f1e02f27facff50a192d1e01590988c6f18dc20e4a6994d22a040948b4694d304b40958a68a1e717dc1f58196a1e3052c72b50ef806e43b631f84369d7f19643308ebe9d93157476450eb859a03f2874c2d101f93e467c88eb31d3a07cc75350e7891a1342872c0591e89438e4118802a1c3191485850df9d623b0c0fb8ea2a1bb152442650db8bf2065a86cc5eb0c0912462488088991f323464785aa9ec30fa47b0478f8f1e1e44400880d0c0f181c20d50d78c761a0a86ac0db01aa37c2867cdef094a3a7a287c657087e3fd42875099894a3fa2815c7390d9a1cda7f1c645086d3eb639286cd0e713e8e2cc85a109ed3e467c88ead03de3a927c8c1f704123a6a7a2c2891e7719bc0f0487d8b1e21f279ac3170285221e33a84509107199c228487d8b2613da3a7c6430e9d21e67a7909890ef0ebc79d487580ba3e8a439c05d1f5921a60d98f9090cf1d1479a48498816433a41fc05500e920f633186829077102c815435188120d423abc73f1fc51d2e3ab8fda82db056c0b6418382ba060a0c4c15d031106f639d874a835b06b40de416f82b605ba0b8c15b02e105a60ad816882d7056c0b54417880e105a20cc4070831107e203841e8ffb0d5c7a2418b82ba062a0c3c15d030d06160ae818483ab06bc0ea47618e7a1d82221c40908851f9e3fe87e68f671ff43d947a78ffa1e9a3cdc7fd0f3520ae424882a9037212440d47a590921e92407c83f101d20664348818902b21a440a47c590d21f123ccc8690f311f6643a87d88fd721f43f5477990fa1de240bc87d102d1fb644187ec8fbf220c3ef483990ce221a411c87310451e2643c8788800b21dc002458d907a16323f6c8390b191fae41d858c86ff1fb41bf47798fd60dfa002c77900094136027904ca1a7015c83350038e86400a7fec0531ff93f4e39f8fd29f9f102c7e744c9881613227e2c40b1f893f060318fc0a1a319a47e1428f80be0a3a07ec16301f91b663a186d8843f06d410f47638e821d8a3b3c7410ecd07860d981e083bf06cc0ef417f82be05fa0e7c1b1039d07360d881cc839306c40e441cb8362072a0eec1b303b910d620584348877102c21d46918e8a1a423aac73f0ea91d4e39f87528ea31cfc3a84451881a114216ac1b705a914ae208852a838f06c40e3419782c2065a3acc73f0eb110de20584368867102c2194f8f80c63e3a7e3c5f51f8d4236338908ca07f018c81f4fe7836a3f9a82ac05f20a91c861f68720816b1d0405a4f7b80ce3dea7d3c40b1f4d3d562e88f54a19f130c21b50cd87260e341a550cb8a4215b2864c2f9073d42ae02b90aa84c301640d9828703c1096e12d838504c1431e2c984faa18b1dc459b50c380b601d2860c6870d5142fe03a8037090142f601990b8a177114c03e44cb8c8a132a85cc05700e93d2e1f48f4a8f631ec41bf88490fd942de02c80748fdf01640f147c38fde1f0a85ac3ef035142ce196839ea163123426a50af80aa01da856c6871e6542ae0a2800b00e942a633586870c553e3e0d983471f1d429e2d08576a14b06cc19c867303bd049e09380baa14717dc850c48d09e9078e0d981e2904f21f4413509f8302069a84ecf5307f1426e24986a8a1331b3c2d580f90a55151e12782c4866b151c19a5097877e06aa20ec40708393f9e3458fe683cb018c0d9834703c9425632b843e9ee306cc7b85093818a008a848c5c30c093dc619b8f70a07b40f441341e38ce6078a847c6890b55414e121839e9f8f1b147e345698ad2)) (q (ReplayFast.packedGroup 6 0x58c0b0814f0292321c6388337027d230646088fb15462ff2614c041189d2ff65e48cbb041607843348c92954723ec4608cbb03fa07fc0f0866917d9243e5fc814917f923ee46088fb17fe07fc0f38c1d1f76300247dc5970b52223c01b84d7070e0e6412e88c1184200dc47d890f191523ee01b81ff03ce23ec2558d1b1f76329a460c5970b5205940b18fab09ae223c01a8387073209744608bbf03e230040f0866904163072460c22b1182243e25588fb95460ab44e248c197b207c465381e10cd2082c68d488f870e0e6412e91d3111e0e1c1cc825d02c60e3c0b288c1184223ec14c81b3121e008a47dcc2111f62f442d481630b3e059460281b30046103427f4c21985247446104c29844e08ac64b4c05980a09b41348cbe980b16a42cf85970b4a30a41358c4697a305940b080ce9183223c1c3839904ba16a40b1838f0b2e05940b08ce7180a33ac6418bd1045a135c205802303660a6464f88fb04e6033c616488f870e0e6412e85a902c6165c0b2888f19ce30144608c8317a2135426b840b004606cc64f861f0c2e07b48858ce297a3320c116816302ca473c25384ab19b6334c20580230366185c64f843708f624160f58bd0918330146738387073209742d4816302be165c0b281b11f56008c26b8cd309562414465808f1149223e1c3839904ba2304447816302ca4764115890f23b7243401151d382c605948e951d99802079c0f98bff21c630728ebc1e71d81474e0e581b10c2a008a8e7c16302ca240c48280229a27344c25384a31819344e60a84ab1a2532ee65d81e703fa2f3265dcc8103e22f22621cc4303fe07cc6404c439926079c65b48c1870e0e6412e816302ca23040118c210362325c113815f117e310c48180911119310e61081b1192e089c2d4859709aa13a444680d3188523061c3839904ba223c65d91cf03ce325a447c5a902c6165c0b281b30046102c30a84d71182308444781cb192d223e0af8227111d23062cb85a90816135c8e988c0a3ab07fc60e51d38452243a460c61502be474c115888f920a2304048888ea3a7072c5ff48fb82c6059447d88f9004547461148bfea39f18540e54185825606123abc5cd07821d5a8e6c11506e5472e18081c8a39302540b751c78c8a190c2a551c58be61c5c09d8570a3871f8c3fa468d8e8a1a342d551c1836a06cc14b51bf8b6a45128dec1170dea15428ddc1330272008a374c6e90dee18aa8dcc2b3236f01b407651b58b6a3c823cdc79b109546ce03880eca36319244248439235f02940bf42378b42166c2b84233846e0ddc11950a78bde429c27f4f21875e023c0b74f13891a135a6e5cf131b96116479051ad8b9e1bb48d5c3c70ea946a628f8538a2e317548b8519f87460a9c8cf51a78c421bf224dc587093614da8d2c6db0a71468e2f7844d09fd0a7e38785f10ecd0a6e14f838d053546863878fc6a33f084c11a519d8bd6466e1f88f94a333171c7b951978ce6077a8cac6dd05d1464e29480fca3230eec7b9518f8b2215c28c6c05f03b9462e84688870695462624a8088a30f022c11751858c8e072a819c61b2065460e369852aa303088c172517f8daa44aa8bec5f51fb145ee32381c8a2f31c443b347e18ef21f84190517783a609d28bac64b0c8e1d628b9c6970b7a06f28b8c3c71ee545be1be822305cd45b61bc82e8889f113c27c516b8dde1d528b4c643208d40560eb9014a2cf0b2c18751658dda457a8b1c49b0a6945863228438a2bf0f142e38754a2bb1f8c3dc515b8c9210da8acc66f03bd455e0f58ed0a2ab1ecc416515384ae454632381cca29f14842b7514d889618aa8a5c1d30645452602f8022a28f01947c45145820605b28a1c5210a9545061c68258a27f1a5c527513d85b61fa20b8c3a90b6e02540848170a27744dc0a851398c96072289bc7ab0f3d44d6322825704321aa27f1c54f0a9601047f15133807e071a898c641039103a604980b905520624074912f8f321eea896c641006a072a895c0f305a90a5602f8294a25317ac3b346378a6618da716c05f1c591f1e3f487c70469449e01d81caa2271934889510f807e443a892c6d105a9448e2fa87668e0b00e43825121807e192c18481cca23f00f421a511d8c9a010c21d511b843e0e7a347c68f043d44662fa911787da1d9a88ac3010399444e0218438a22311b427850dd8c7e11e4278484980824372278c03d109113b627684f0a21f1904886c2ff039918e631c841aa21711e4341448f891e1a42884c2cb0699441e3338682a20b19d40f051038bf606aa880c031216d43fe32581cca1fb163c2b850f58c1e072a878c3bd1eb5438e32081caa0a3148482850df806a096a86ac4a513ed433e32681cca13311fc341506b8c9a072a82dc247039540d62f7856ca06301547644f3b806220fa764c03500e913663f0832489a7134c2c984d89d77439c246858f09e90a5614a866f1f1938b614a8f3a9beb3b2473d478f87d60d3205dc6e30c550136716804d00b23b0483380bb01aa37d205dc04d1d760164833866903c2098c03e847d08a63b0405d804f1d7237d404084a500561e3a042c2430d1602127fec3e108093fc601584a51eeb1434410881f100220243034f35809e4134136906a9d7702ec21e807d0902013401b90b69d530b2c1854ea18ce6078274fc21d0c5538be2cc85a109f5) (ReplayFast.packedGroup 6 0x102c7d58c81193234dc643400599be089c1108c25083e22844b680bd0b52165c26890791a42001464c8d09221e31aa002c02702be28fc0468105020210643ff8977000925b62d481630b2e05940b08c1d17da34ec695845d138a2aec1138c9303623eac268848512da008c01f8c6903e2081c0a48cb7188e340a55dcc1d17da34ec69589c508ba16a40b1815f0b2e05940fe8c9303623eac268848514662aec4b68023007e06fc6348103163927160b18165094a271468d48a199be30946898bed02ca058c2068bf90366008c0fe8c93007e31a4450814918fd22860b28163081a06cc01181fd192600fc6348f7111413cd631d840d0d0e3fdc33a85a90b2e0e542d2907708de1c2c26886d90dc61aa269bc1b319cd344e20f8cdf0b52165c68984d117ce308469b8d1721aa30626adc6051ab3057c0b081a49a272fe433a846e97f32fe45f34ce78c760e542d286870c561cb439586d897f3337c0f88cb291831b8c3aa48a1829e340a20fccdf184a23045f688a10732107c1c784e5053a07c48828cb6914330944608bed19be307420f839902c60e3c0b28d2b17f20a644e28d2b17da037468d8459090e228266dc2071a0522860b1816502c222840fe82071926340c01f8c690292311e6238c7e97f330944608bed083e356460e8cdf02ca058466d8d1b08b22fe40678c3e99b7337c0b18165138b3eac43048c19182107c2d4859f138a199c27f49c59182107c05e863b19b611cc34148c182ca0e1c1cc89c504ae107c0af838f02c2033c14c88c121a127164e2815f02c214540d14cdb8b52167c27f4cd393aa279c627c2a7138d271605e83870b2e1abc3aa838702be0e3c0b08c4f0e5a10144e24c6f83fa081c6434c4f817a18ec35686190d05223e1b6830e883f02f4627841f0c76223c8234c599a4e116468b441f817a313c6128cdf17da1a1c0f881fd040e32dc6498d03036619bc32391d3083e003c3154c4f817a309466f8399070e095c3238c4f17ce316460e8c6f0cde07c465b4c6f89c634ac02580dd18de356c32f81f1196e38b40f08c3f04c6330e040906c98df07c41038cb703c6340a62cc663017a1a1c1c3839904ae191c0d8859f071e165c62c876718de434428986a90eaa1b8c377862b192f003c0e64c6f87320e3c36384e9052d316633180bd0d0e0e1c1cc82570c8e05940b18fab0b52057c1c7859702c21cac39384050eaa1aa43418f79034d223e331888e989f05940b18fab08a6138c627883d17d9313e2298c4f08b220f46954c4f88a620f468d4c2599be082c5f34c2181c6037460a4bfd8b52167c27a4bf98102034c79a4ac180821aca556c6871fed28363228a0c954708341028ccd221a320a506c4c1086d271628b81a692031bb43aa48c18a2e068a447c5130d051f06334868288871f044078442817b337c05e8d4a90bf038425289c490b3270c50680911575196e23b807c817b223c1c3839904ba02f42d28597006e00cc2a685a909ae3064115865b09562b04632815f020a283a32dc0371a2d02f605e8be6835b00dc01a8033035a057c5078103020a2aac37a8ac0835b057c50783870b2e0e542d283130aa62aac0848ac0817b02f40d6820b183a198c60e8387073209740f881fd040e30045ff8c09207619041b681c8817b06b4447865b10b2217c05e820b09d230fa05ec20b017a346c021886183fa324a05ec0dd08b202f242fc4e3041634aa42cc5a90b2e135432d822b070e0e6412e8ac7094e082c69d465b83fa196a3bfcd2708ba34da35bc76f15b1196e32d806b197608ac4478387073209742d481630b2e16940b28fab007e190426b82070d6e472c2a981f1194e314c66184ab0a662b0235bc1f11945196e10381ad0cc603741c3839904ba058c0b28e2d207632447d5913121a20db42298c3119e602f625580bc883f0e542d281e30d6d06b6447800d001e0e1c1cc825d0b52167c1c78597072a169443388c1053206b40fe820b040e1dfc20f8c991ab2196c684477f872a16945ff8c1d1812196e320866903c61dfa20fc5970b52223c2cf85a510ce0e641c788c1053206b40fe820b040e107c26b829d004a0034007838704ba037432d885909562ff242cc22b1389196e32d8d1b0c6a420c25584590d93217c7d2841a8cb71974204822b0d0a19a432d8c8719e6190431a9083095618ac42c89010d921dea32dc669072a169481f81e30cb619043bfc62b0d6f472c36c465b8b3e10f42d28577191631c464e84ab0aba2b0a20fc043154506b61cc838f11820a642cb859f0b521694433888f001a003c1ca81ad083e104c62781ff03f62fb45ea86690c7e078c315872d0db1107e0d68bbf04560e1c1cc825d1182353c34282630b52165c26b8bd9210612ac42c8863138a413c64b41ad911e00dc6a78d1707320e3c460888f006a30842cb85a9006e135c01986850532098c012838704ba167c2d281ad17fe420c2558859138a218c07086b71d8219747c28c8e835b0e1c2cb83950b4a07fc0fd81ad095630745fc8c090e5a30942a783130a660b8c55641ad8c6a1a140af8a0f0d32216442f886110c63e943bf86b7083e06b4328865b021240ec62c833918dd325e1cc838f177e2f740708f8517c1313e6278043006e2f22627cbd9006a322a623c337204530b662f814f19ed2ff668784e51a252a8e0208c4f11f7))) (q (q (ReplayFast.packedGroup 6 0x243c67f803504063242487cc7f18d2052c681490982ca23ee4848d0311f6217c64981e9216e32da47dc1651a0623ec67181ef196d24260b2890911f6243c64f81f71999243e10481f3194523ee02c88fa9213059442f8909040607b485b8ca29213321c0fb90b7190123ee8338002808f094c02348a18b3e169403e84750ad9217e01a8820857318ec8834165857200c4003841f0806000a002c16302ca001215cc85f00ea16a42cf80550571217e03e807508fe0164659885f1042351c0f98cde90bf32440f68d46904309248c2481f80be0a1c5e847d38c964452237c66708dd1e261cc838702be059405680b1007609623bfc5a90b3e415481c84fe8cbb100c20f465ba22a073417f854e8c0f17940c4451199d607c465f450f80ce4412238c7f307f110fe22d850e883f057c0b081a08813102464f820b196d10260f881f919c50ae602d84f6835b0dc42024101840e328a05ec015002e198c67340998c7620f2046c15f02c2068a024c8410bfd009e343866f071e0e5431d8d371fee1c2c1a640259832009466f80dd17cd009666f800300aa30640698c3a800b185430b80228007000c002815f02c2068c28b807c800b02f40138005009200940808d3a804b000c0138049000a19bc66f80bd207600943238035039a08241b68cfa804b01240128cde8093000c01381b30c0e06b4204804908b611846874049881206b401380050cde07841318cdf0132038435a80030366181c0e8808d1a1e012432b804f198502360b28163004e06cc04680230c2a102466f81ad000a19bc0f08263207638b404c80e100060e1c0af859f071e16940b084a5168e200c0ff87d3104614442fd81a507ea101415c81e31f820dac1108577039e0132046ccdf035a02f401380030366181c002810101320384046440999be06b405e8027000606cc303800502020264070816302ca1034011803508120236238803501191026230808c835b02f401385a90b2e000c0d9860709a200140808e2d19be02641cc8163070e059468d84a51022103401180350066095c6498c69044e06b2080ce2d0b52167c0804099804e001405e85a90b3e38b404c8c1d02033cd427b409999be009c0028e2d000606cc2d481630b3e059404c80350046103427b409983fe2ffa002c1010006009c0d98cdf02c605940028d3b17fa10340118035004b07fc76040058006009c0d985a902c6167c0b28005006a0092002ccdf0006009c08080050b52165c0d9860709a20e641c382570812217c046cd1b03fe322a012c023081a13d2002c221008e02640d98607011a00142308c1d044e324a002c1b30c0e02340b18165000a107c2068023004a10240708227094a324c0778fe8881347545ff41018b52000c2cf865b09e9026660a82271d81023604c8c0c80970a640674027820210241c38399011a095c0138cdf0096304420f80e1138d107e2d4859f0b2e16946088227191d04061c38399011a095c0018cdf017a0404602841f087e07fc61f8269196d10fe6408269184d107e34385a9070e167c2cb863b20f23fb435584f7120215d2080ccdf02020e3c1cc829708120e1c0468257000602f40af8597087e185c31288f91186089c04a8c8d123a3fb420f8574887f000c21f860782c605942058037004510fe66f8399070e023412b80bd0b52167c2cb84d1188641e427d4101811a040466f441f92021aaa204c43d011a337c5fe8409188510664f489b1012a270a204c0bd0d0e0e1c1cc808d04ae000c2cb863b20f23fb4355803708fa24048b041019802079c5ff4099844e322a046cec90005012e1cc838f02ca058406784f30531011e01a91d2804f32bc0018ec923ae337a002c43d17f9000e20f800317c2228466f85a90b3e13d427b81f11c5a32ba001c0bd19be309420f88a112da16a41cc8163070e167c0b280030932001427a84f720f2095c7d58e2d004e12940f88ca6804f07c40fe820718022ffc604910f207e243a002c0030932337c612841f114225b405e85a90732058c1c3859f02ca2efc2528bd91f56095c0234003817a337c612841f114225b42d481630b2e05940028bbf17ba03840138bc91f5613445ec8bfd20f2088422a802b0a1a3fc441080030f120262013c0051142107c2d4859f09ea0e1c1cc81b904ae2efc66f8227017a309420f88a112da18ec0b181650cc641e47f6840b0d0610948ed4005883e22843bf8cdf083e3094450896d02c6059400281f103fa30045ff8fab0201001666f81fd000a337c20f8c25114225b42d4839902c60e1c2cf85970b4a05940138257191e32ec63781b3207e078c6388577193a15744848ac311f6008c6148fec804f337c20f8c25114225b401381f1040e02346554027883e337c6108ff5004d012669080491865009e20f8cdf18423094450896d040e009a024ce2d194d009e0138049009605940b18fab03e232cc81f81e3081231dc1a88d248813012c7ba410189064342024c04b02ca058c7d5802719e60124410850c809320043034047a0f213d2002ccdf044e088420f8c25114225b4002804b0092011c6558c8d18f2474c81f803f1859001666f8227083e3094450896d03e2081c0028cab191a023667b903f221e31e40a48c5e800b337c10381f1044e107c6108c25114225b405e816302ca1024286881f101210fc328865d000a) (ReplayFast.packedGroup 6 0xf421d4d2b80320512687cd0f16f11b4e369862a9a4b02dc09287c29a4317d43b14d1b80aa1c12689c05903b9343e15b836d074e0d545ab83cd07f21fc479f87cf0fbe2f747be8b0297bb2f740e98a97180202d437f86b506460df413b4d0d8842133a684c087043d340e15a8ad2999b172c66642ef85de0e7a3b5c5f907e61daa67dc11502fd33de360862a8e331c643154c9f8d2e327a247c219091d33ce39c87330d02213a677c5e3031133ae28990b099cf0f0c054825c97bb02e45ee4ce387d60e7a66fc36907f1336e01d905a99af04bc2f18186999b06ac663c3bd022a02a40bf4cc3822a32ea65fc5c11e41108e211864e997710842a84cb78c5632ac0ec834a99670e4c12f4caf84b6097c10a82c299571c2c38a862a994f01b40ab4ca386be324264fc09304691e3e165878e993b17bc27d4c99812646e2649c4450ae5324615b83f881d30f6c074457d88fe40a221fc0db087d126e2be849a991f0ea48b7488f8dea223a61dc649187530a62e78c28984b12346124c8d8bb63d32645c653024d313e1578c4e830b178c0c24c87875645123c8c0390f21320e02e908097ff0ebc6344bcd8bd22f325fcc3c117fd2fb61d98bf897c317d45f646398b8a2f82017c02f0c7118de32591ca805b00b431b4351876245ca028c05106a130c62fb8c30938b0be44e2480d8c92203263fc04320d531e61dd919898ef17548d54c7388fa43ba443c067110d31be1f38fd921521d9a635c17f10923c4a634c5bf2391317e2df909d239131667d384cb04ad315e089817e911f0b2c08a888e988f16e408283b302d9310e2f59116987f0e8c15a83f8987710cc2e991b0986716ec7904a0d8b7e2832618c3ef019a065a616c6710ac61142614c115184f1bd42a74c25a1c21342610c1291e6d307609d90f298333f5c0c34c15831244bc0754c1189f6164c3024c0d8bc604ac0c34c099e7e1fc43dc87e306be0abc602cf6307f130062fc83f30ecd2ffe377875297fb0a6414e808322912fe62e0816e97db1afc386876297c3123428a84d4945728ac0488b5e97bb04a40c14bd98bd62f56387876297a3017c8034bcd8b8a14543024bc98a2a171486c4bbf80820cd48b04b558d4e3f4a55dc6b90c552a8e2fd81a8941b02440b7484f8e1a213a4f4caf316ca0abc4f7470587e6436a18cc37d079a0fe418c82748653190c556432786520de4193417d807205f48248704938b03cc892480d808220324e1c5cb091a41424d7c9af1386082c0fc8e30938738f40f88e34935f35c46b981f31af525b67148e3103d635ca482c513203121b623982b890c3015427b481f802e3ffa2cfc59f071e3e52288c107020a26ba025c4e900951026319841a820311b450640bd88da13047d340279a96009c05e886d081214440b2800300ce02f4436851102ca000c204805f020114462888ce3040a320a288c20b10c1040643685a90b3e13fc05e84090cde04047e08511041607f463f8c930c8e05940018007039a0bfc0a48c688a2302f46398ce3040a320c32381650006001c551814918ad0406080820d04163332080ccdb19c502f60238be7017a040467f8207029a31ca05ec72b0202207c0b28003000e18ec0e6804717ce1444677820703e2343466380bd0cd20db44824101808e207c0b28be70006018c08080bd000601942d4859f00ba13fa47dc36d0285144663e85970b4a207c023816517ce14443348101221e18ec0018007039a0c042a78395071e0d4c2cf86670aee0e1c0b0875511f6458462c8a6891f7198c33386190c76057c0b086a917fa14640d14511903e059400180070c7607340238be70b3e0e3c2d2857111f602f43b390d706da0dc448285110eba25b40308cb303e20c7c66b855d16a925b6001859f0b2e01a42398d5a920b0e641c7805f053a077a47dc63b103e05940018007039a005c0238be703620e641c783950b4a0d34080805f03be0a74343862b0dce1b62080c8fb0202327a47dc1f103ea33320b2c03b02c9207e40f886d808e2f9a40fcc9103fa337a32eccbb193e241464140279a9621b4013881f008e197442f481f804e18ec4108249007e072440f88fb06e20b1240fc63b0492072440f86190dde1aaa40fc63b04920724410890f0076435c37786af0a263fb2013c81f1a9e19a47a28289002e018c01381de903f167c35a877f103e16a44b6897788e613ea4b6c81f0b52167c35a84fe921f010c41048fb808e0e1c1ca885f061e0924898486d91f6352a370c86d0dc123ee32e88fa9213093c26380b091f7011c5f38d47041a33fa450cc3f041a30c242fc85f17922f340f48bd48efb1df4843485f90be08040fa8c8090bf328c0f58c868eff19a486b41658c8e094c0e540478efe011c02b816502c6057c2cf859702c2434c001814110be068c30288a11f1e25b2023c165008e00cc47d804700fa057c0b180330232046c2cb85a508fa025a3bfc15f0b3e165c0b0897700f9011e484816519fe243c23b89c300b21dfc66f800303f6011c648477f80b21dfa4e1ccb303de07a466f885f1921243e487863b0b52167c03c805500b620f427f490f82ca270c4878cfe938718ec0af859f0b2e0584334868312ef11fc30281a2921f00d464881e9196524260b2890f121125b64b68d03192607a465b496d92da080c0fb8c8092db321c0f68ca2921f)) (q (ReplayFast.packedGroup 6 0xdb46da8b429a37015c68d4e3d86e229ea71cc06d1f4a331a6dbcf3f23c936d615681d31d9d331e15681d31b45312e6db87491b6929ee1a38bdd1c72331c6258a7b03524854165896112c60784339920f069929ee57682ad03be07748c6866900c638f405c87c314f5331e5ee8e39198e2d0c0d482cb069225844b19218998f2f7471c8aed068e074c1568cc6a47338d43e14e39868e37661de84049ae735cc6ec80df1c7148de9178bd704122fba91ac58f2467164c27f523180da0d840948d8e9c7b35cc71e8e36a45f2f4c668820d19c9485602f9214a43735cc6b180d51b5d484e24684fe9897016462550ef9ae643bc71ec20d1c79477e8ef8057027d48466d18e3101a237e282cc4451f7717bc27a4fa580ae47aa6bac1d3198f0d847654c4b877a41d48338075037e0c2c1c9825697870db40ee8063231a1f0c0d448a18bde3e921a3d059068d1cc62e78cc6868f2edc90d81b31aea0b2c3988347069a19cc0f0801700be016445082cb077a2f0c393916f004e2c0c54b87490172312a450c2cb077a22849094bc385964842450cb03152e02e44508bc2868f35d490d8063068e3eec39b47a38f321e8a916c39f0b4e0222398cd7524360b0c0cc873102c20b2c1de834d0ce60784009800700be065c2ce839f04724134910c30b0dea046a398cd7524360b0c5db8199026e04ec1a38fbb0e621b6c37a8a4d17622eac90fc5c1188e041491052178ce6017c0f04d75a436344c8c6921716062a5c05c8d74a42f485c90d4d7596ae01b41b08d74a437487c90d82cb06961c2c38a82cb22920ef40d1815f22de40a2915c055245601d203cc05500f248ae00480cea45304b474052278a5616aa912c6b522f9488e07f9144957717d45f08abb1f29487e0b0921f243548868aa91a8a43f0b2c1a583bd22de452438a870b2051486e90d8b02a2770ecc89d8f4685eb0bd41cf521d8fbe1ea290dcb5703a60d8476b5219826e483e098920f0355485e0ee918d242b018c3e15213a2de48468a48caaa41f05841de920d2002008c1cf809d0b4e0634044520d877a06fc088830aa417074c1b08da4a4133f54600871110d148061659200a40f015c0a252058f3203aa79ad1b11f823cd438252038dfe1d82900c711069547fe156836121dd47f68ac91970ec947ee413879ea3f338146d880d11c7547de00880ac97bb0fd45ee8bb6a3a71f7c3ce504f87e2474a604c71118012f768278bdc969b20fc0cb4af995f2074c5a64bdd85ae176460483a7058601f47ea8b0300da0da41e78dad07f20db43f88b571e7e1f3c3ef8bdca3eb408c85c51f387de3d228f8c3eb069204940ab51ef8e2e04ec1a651ed82520c9267dc5cf19f547ae02a87c2a3c745648f151e58bca3f7a852d0a523c942c605485d3216147a67d1856ea3cf465c8f2cf7b03ba018c2b951e39ef6463427c51d9859645247a5874323b1478613a837d0641477e16680f106154776166830ca33346645ac51dba13a05a28ecc2cb1e960fa43a28cb6a3af0ddc1fc50e1a1c208ba8eac66b0e4932ce1de8cb30615474e36086bb1fd14076388901d0ea947463778c769747022c049817f0ba62e8a8e7c48d09ae33ac889444f8d86008c849844e843b08747fa4fa59f4a15ba8e5c445090547267a78122a3630fc436082990ce61daa619cad318662eaa5ccc5d10b9a2e62434c3f30bf24564434876aa35f0e3412f4b99874a2e645068c33158946ae1d28a0ca333074c582471f8e3e03b28c3c44509f146160db8ff09df312ac77c517387160c2a8b7c74504320e7a8a4c3bd03821bcc1864d718bca35c2835c71122453d061df873b0f921de464f82c71e822e8214ac3f30bf2302405a829520d533ce6798b029faf02a47eb514583821bcc18851178bea3e527a0c30b0ba606e48c3817e8f071e0c3dd4e35819238d2191cf4107f109c61be8271064544561ed8188a127032c849432b82c60b347a440c784ea0df419540c1818e0302885c111235d44161b081d321df38dc8c68ecaa1c306e41854cef81720f6c67750db8f961eba86ac6cb0ef942a603181e09edf3dbc34c5087821604440114f419e82060a686c5cb1a1942060118111038a0c2a836c31118fe1542806c3bf2019416e1de839305ea095a679c0b9152d17668278fd519e6176271ac0c3004521a60f2886900be1c12604c2af160517667df8e35016a0e9c5818a9716ae0abc05c85d90dfe1c3c5d885e3025e30240c445d99f7e02d454b87630bb2062479f87f120720fe2679cd0f166633cc7ea4295852a21a4031819699e7416c30a86170c221bcc679506b96062d5c0e9835d1d95416e0d483f318023f2c33586b92051413e7be8fd4a09b0e4c1c2830c818303040115049859e1b623bec77d0059411e186830f007e072a3fcc7a50ff140e61af8b56a05326644cd862a9f970b3c3738fca9fff08540668c311f1e0a827fac4930d213fc616680229fdb1bcc3984fe9877a3d247ae82cf0c553f5e2e9817e8e3f022c0bf47198e3e1c627d5c21b0045343e7ea8d0f16653e962d084f49ef30a6479a829c9d3f3d7474f839e9eeb0abc15a8aa49ec700ec8714e35879e38d279bc12d0ac13cd602f903a9c6b0f345724d7b859e0e7a6b8c0b903112e665228a0d1731356e65983129a9f0e7c7ae82190c5520264288809209934ee7a083f89a6f) (q (ReplayFast.packedGroup 6 0x25844b183bf07d2057c820928b061e0c34088810b0182008c10d887e92eb04dc80a487f87d20e7c14b90e303ae01d491746c1868e0adc1598ab68bb3486c14a8fd50d8a0a5490d85d9072606a47ea91b1216a3de22ecd21b0bb22dec5ac83cd068e2b541af8c3f0fea1e843f987c91a06332c6688ccf03520e8c4cf899d216a4a341df815f052a0e7c108821b0ef243847008ba301fe044408580c1004638dc0688dad02a2016418e8eca8bb342d490d82950bb206a436086c507263e1c14a46c1a4363f522ecd0b524364a341df815f052a0d1c16b904103522de468186c1201a0c3c1868111021605dc0b981b1251e40e47ea85f90bb23d3c8898d0f01823c4c28d8d728d830d1c6818295077e057c36d8ad320720e7c108887f1faa17e44ba80b50d821bcc37392a0a07340e466852a58c861aaa951c111038a0c42950d0410c563a7c4b0894f056a0d7c668529f92c21dbc4d0529d92c6268e3b789a2a16b486c85a8294a537086c8c45299836a06cc14c52978926414294ac3bf19f6045437b5293a2ba0c82948c30b1aea072a947c6470d554a3690d81aaa5170b2c37986e7196d41063a29040a5131af4361862aa50f14842e584210a954a163078f78a50304dc0988022a4f30334618926d9eea018c14b521b852a442e1da92469f570f8c1da8f5d061e0e7c0878faa9af71d0c6bd4fa985662b4a7bac29d052e19bc81d4ac598662932509c3c122d51a3e2e58fa8857b0af450980911589021e043868e9c073d7471c4d73a43635cc06880d91c0538e62ea815f22e2492c34380b4852b0a548e8926c947b17447e9869b24950af60478a3c852b0a541b682bc9a1f346c03b4b058ba60efc88542bda4f24a0443483f3068e49b40cc8f75077e0af46878ad5160a46645ac806d1c72368c83a9067174637e2687c29524f249b416b8d0ea50741d4833817e9a1f06646875281a4da49e40cc8fd4a4f30a541b881a8a4db0a541b881aaa41314a42d551ef8f7245363d0815498d7174c1df91cf19d631ac186512789f613e4249914ca20b0fac8f7497582be3d3c2e9897495db1bd480647bd8dea173c3de46f79aea449c1854295a4da0efc0af92790e820a542ea9171220a0fcc05a8f5d0d0e492a14ad2790dee06a460483470dee49e457682c1052a06a28bcc3ed22f135d6185864b061d2bb693c83470dee3dd488282c115da48246048d74a4f349b48e89278a4ff0fac1a54b4386c22d0a93ec065028949e637b8fd4a1c30efc045817321c1338e1658ce2a3c30dfc6b84f759eea49e457651058dee06a270cc07d1b751ef608a8f428def49b40cc8a97068e49b41df86f7057e10141f08b03017244145ab437f8f7a0dfa6ffc30d0c8e411a6b5c0930d2e38647078d6b03ee42dc6ff512f81261a5c119481b8f721e840a844af882a14d42c384ae8f9b04a40e9836123c11f1e89780e48b1708d43e387cd0b16206c25a527b880a0f940d15279855e0aa455b50dba1b608d293bc3f5035549d61af83f8a4e7017409f527186c249be0368150a4db06ac0d183e5068e0ed464fc2bf080921fe1d8835110fe327a935c5f30276065a934c2031da1499e6d28d99040636aa930c15b0f612a962d185950a991bde15682b315490d1e1a386f724c231da932c12502a9498e2fc8f4ea4c31bbc1a3525f8d2645c237bc6f7035549762c38538a4b7147c60cc5e318313d1e35c8f46a4b33ce40765137a26e0562928c5bb24a1495e80580072009490e15b8b78a3ef419c01891f6a2af41dc27f4eada4863ab48ab8db2a487490c0fc82051d3549563778c770355494e2dd83a524a304140b6524f80aa016414b524d87260bdc12c524b8e7e300405a85f90cd647226bacd751685492615b82ad15d90c261de830904a605fa923c3e3080949162dd8159226e05aa8a0d1410809414e39f83bd0baa31dc8b8830305e6414c0bf51eba17247ac03a52439b3607b46d146f786e21bda920c105235148ee1f182bb080948c60928c30a42b0ef45aa873f24611bde91d83e5242a066437b523f949a04145d54e31a0ea00cc009811a8def0d1c37b83bd16aa1d5c39f81611eba1bbc5fc8e310eaa1a7412482cf059a163c2c983110236003c31587390cfe198c333923d8a3613d291dd215068e1cfc1de8b5507fa068c918c15f0baa31dc8b8869d049e1d3c17c817ea42b0ef490a83e50809486633786c6a42b0d1c907d1d1034543be2fa8f950ece1ae438c4f478d7e1ba237bc3bd0dee1a8c3a94e31877a1bbc5fc824906193766048816a94b30ab4581497792ee13fa1a3c34714b20f8c85a4bdd87662832572c207041607c476c4a9997ba1ee252cc34714b20f9c1f981a895230ecc7a34a6d888e13e252ccfd5068e0fec1a383e11c623dec0e88dd903be45648cb918d03ba344c334806307c20f9452c8ae514da02e48774a5994b243bc05c90a715322a448ffc06d1b2d29669188a58a1df0ab48774fa58a4e1c2437390489c7b3fd43154cc780da331a718c34707c20f945ab8dd91c7a2a5c58181d301720ab47184e3d868e0f845ab8dd9016e2c0c0e991fe9bb30ff41a34d978e0204b46cb4bc38cd21cda1a3c3471efa2f0c7ea4dc59e7e060a5e1c371178536d622b8dc497870d1c15d8dd894f70b2c1a4434794f60d1c1b88bc297bb1e840ab434797ba38f45768a7b068e) (ReplayFast.packedGroup 6 0x42dc8698e799cf215540958bb0986707642aa42eb9f5204445268b3316f22b4c0dd827d15a6023c0888b3307560eec4808bab186604243d787ad0f961f64119822f0d260df417552ef877649ae1f0926aa5db0b246b552eb87762402974c24f02fd4b9e1d082e8a5cb00fc12b52e382761552970c13b18614b7e12782c080d304e42268068a5bb00f480452db8e12149c2b652d9999e419296bc26506414b5629480fd072e16aa7f7c6711fdd4b4e28280eca5a3041c8d452cf8f721f8c8f652cd84260ea43bc51ed85920d6c8f641918bde064464e52cb86b60ba2964c713089615ca16dc0a302fd08c63e4877905b608c2963c7170e654b1636786fc91830f1446052c386ae34ea960c3c5073d43861ab90e0a57f09bc3f452bd84ae1a1c95dc6470d5135ae1d58d6b2071492e1f9874102c23d749258f72a5731c3c81652b786ae0fe295ac35b0649492e34e924aa56717e460086d518dd3d9e7b38c869f0f0eac0818f87190d4ac601c8118a16b0eac81c8f6721691b5e36b852905a94abe81186b2a55b0b4c1a552ab85920b9a863c58f218d3eb67d68736a553189c01082d4a54f006400580aca54b006405652a38a3613da950c35b05c90bae3a986db05d509c61388760a53f11142444a45820e291294ec3c516a94a5616986fca51b13a43e152718e2e1cda4ced29f133949ae1b7840492031734480427786fa0b1c13b4d6b821235aa923c031015948fe30786c6a467213c350c5d10d4148b63499190a4370eec3aa46a18d421bac3a840bb8ba23f4c3aa869b0d4202ea8f8c6670c5547a63768750a3bf1a4c3a84c6985921ec4634506b87da41aa8a6d14d0f593d0636a8f4085270a3416040878526021a8c0c7a90f5a1fa43ec91808447088c3f442778696074413b51c38f4a1f6a8e0c3d107f146c619e8296a32b08547ad82590076433632081cca0071b94801427f84fe43328abc7330c7a1cda13ecbb7149a044413e8b330b8201b40819137190d09f61b38d0284f309f41bd8278a1c341b43fe50b58212465284bc63d0df942062e08c86a0f31d24173506da3860fe2823c6f10e7140e61d585bb021205b207dc0fb05a94056019811899af0f5c66b500d842a3f1e1f792789f57010c8674f878f5a1f641724f7f9a3641d27a9c12f0bc60c948ae81869e83002c16a4e8d8fb21ee2586c36106ce2c326dfc2c90b82040c6438d6b9ece0ba2687c00b002601d2681c111166533de378862a99a3097412c8ccb807643fa374c01b001a02b21a3d1e517710a561d1823085071aec67b419189fe111428d4111822247440c842818d1213fa0c8c1ab06e20642107c0070235064610782cb02220d1c14a81910baa1bbc1e08dff0eb106461f1808d07821cfc165839f20823d740d18ccb1f3e0a0c140875714f60d2c935819102623344374861b0c1e19c429592330e7e46442d5848d0d5933463b4929099970f0492346e98782003c3748bbb861e00fc18646f782e61bda107c29507c604441e0834719960e4c5dd875518ee1d4c2c785930ba2068c0668b43041d333e0088007015d332e08883c1068e2eec6ff875297771bbc0884b7b8bca0f7c0c346f987821be42e687588c0f0f7c3034b43a0f21ce256ac7b3106d267e811807692c73d4c61f471986d22d0a107d15705410446107836d052a083c16583e9199e0584665896303560efc820899f133a04444ba8ad50e823e7c1cf8a7b0696086c09890810e312b56665896316f62eec1e98295041e0b2c66789751996258c5bd81ab077e0d1c56a83a302c2267c4ce8111054601b41b483f90fea1e848f88f9f19a22f5c83a8d74999f06a4665c963052a083c1a383b506d6023416583e92082267c4ce83e905964a2c823830d18d7190439c4963999631ac1078c09253e4a7484b829505960db44ba816107d20d1c82081ab2516411c951830f021605cc4b14ccb98d60a541078111068e0b2c1da836b07d205848208ccf12ea06640368ccb208e0c341878615038a41d46818f9f1f561da453d4d0397ea1d245f84c6b98d606a2668c2cb07d241040ec827f1af618aa667d2a51bfd31ae14a820f068e068c16583e9076a057c820836b252a01b45698ccb1bfe411c951830d061e19040b98c6b1ad62e82665c6e70de60b2c1f4899b133232da5d1c2891f7d2d662fc80cd186212343628fc7134713ec90985132119083e1078347058a04424b0c21b013e1242360c3cd07f1083e5db806d0222100c10781990d811f163cc91b88d830a546188125068e2d5c5268361227603fc91f86f520d9083e5db806d041d0ec63608ba0841f2d5c14a81110546100c4b081a307c60ed404682951efa2a5c1eb812902ba0ec44cd899917720d848f287b70f761ee43e287a10fc649c407f8f4104220df46bd83250dfe1d7439b87330cf21bcc107928903723a348ef8dbe92c30d1c569487f8bde47a2088c2951efa04447ea46c18ba603fc0bf411186e204422ecc4211efd044614a8347251a057c1df921b0bb20b2c1f490410d8226744cf81a925160442360d28d2436176414a83470d8206a40888f7d12c1044643f82cb12ea0fa41df815f061e0444085817312c6185482349638046030410d922c92c321fc4d182cb077e0fa40af9041251521fe1f481b32382063453d46c1a51a486c2ec86c1052a0d1c0d482cb12ea))))) (q (q (q (ReplayFast.packedGroup 6 0xd46dd4eb59dca3b5c1358f069cf30f548a546218c42087a5cec5b30b6216bc5ce4e3f8b4213fa701ce3f01ae36ea6f3cee51b62053c7334d719d1236c40a48e6693830aac15889c09a5738fc6dd80d11c1934960378d949a3700446954d13855a279a681c5910db133de81c904319ad0cfe1ed815d067d1b963728cf6947b0fcc51e4cf38b9a47a262bcbe10bea315c34d8fd0992f3ad43ae8eb698af02ec91983810ecd312e0ad8109230240e25dcc4031ca92a5e0b08a97032d2ede63b916922e12eae32186ac9733049440d471986b21c625aac597245a009a38cc2c902062d5438c81eb1cf12d5616483ab0206479474682e48e330f7c0948718961b04445014b039e7e3f7a38cd29323c90cfe79f87df0fd2060c1378320857b190c8d386a8837b109c2a54111857a06a408881bc85d70cfc7cf41bd85d606f41f385f50ece1bfc15e829f0e312be61eb92ce958b0f9c8914a9792a20e7a52cc3c30baa4ba48b84a4d91de49ca38ccb3316ae2a5c5d882c906b61f3215ec1bd008e0af40cc83f30222490c604829f0e320dcc5ab8bb1025a3a1c855806d1b5929161f9815f0e820f1c70142bd837a0fcc2fc80b51802011c0af8741057a0b0c1628215051a0f0c1cf819702222542512c3f31812286614f814492a30d0450c493d879a438215ec199008d08fe87f81cd0c8e1d4a023c1ab034606f43a082bd076e0f9c0b08f5d1802011c088893d124a1c1c64b8aba808f011c0de83e7057a0edc202811106de0a7c0d18c010e0e1c34394893d037a17e460083e7076e02343a08f7d14b247f44a8823e931f45bc7a081cc847f065c50c839f047e42ac908919900da09046254951837a02d435c80c91d922544323902892a301b46258bb6927b011c15e83b7037a0f9c20281a318021cac3a0808d1eba0a7c1b78111127a085412c82571e6a0e7c14b92a913364acc00586a5200924f60de80b507ce29648fe8ead1a36343c03e920700ea1c1401b827c91df006400980ce8da73d3c36985aa84fb13cc2748480842306dc00f801502820d4a023c1ab08060af41db81bd07ce04443a0827d05d624940238249047207348c887530016165c37182d5073d011e0de83e722460af41db81bd07ce09f449282bb04220bac8fe81110e821bfc383804710be3d74477893d157523be0de829f022223bc55d4047837a1c1c15e83b704fa2494088821105d60aec94e898f008e24f649e835912a1263e0de87070dfe0af41db83e704fa249494e829f022223bc02349258d461bac3a94047876e0f9c3a08a45157606d47ae804704bd23be477893d124a25444c783db144929163749247003a2aea175d06b0379084620181bd18120af415d83b7022209f494e8901161a0474681821105d50af615e81aa947b05843a08f5d147928961648f52857b0af40d14a1981ee266a15ec27d077605840de874107ce3d7451e80b1057a3ea470281bd1efa0afa4cdc6d505a9266616487cd87ae3d4a391c7c50f5d1b4632186fc83170b241ac85e507ba1c04097914b22ba062a2dec3c31fad06f65dc8111037a2cca265c5cf0786028c62b423380c63e2a0dec233037a0fd415b83d307423f541e2890106c62eac1fc87f50f4201b40838158893b05fc8908256868f0f746b842eb85d601b46c142eb9a2647dc72d8de715f2024450c81d314490b9e16386db1ad508460818a44837b2de417381bd042208cc1db8199152e24049778bab16ae0d6403681071cf1084611991710d3a31dc32183b716aa2e842ea873f02be0a8c15d823d049e2c0c0cc83fd02fe0f740368a9719e60e7c07f83670bca305436889c510361414814812502562e442238bb10e4615ca0decbb7075a0b9c0de8199152e057439e83df04660edc9358b5705920d1c3db877904221ee43f18359022201b473c91ed01fe041c37f870117562ec42e785211e8615340bf901f099633420dec2e703322a5c036823305762c0c1ee8d710f761e641518cf301ca022c2f28c150a021ee43f187a10fa21edc43d815d176e0eb41db899b13321cf408883670f9a2d5c1f0836f05d62e842de84a7093a06f43f586db0dba14745d585cf258e153c5d880ff02560542175cfd70ba642c434f90e701fe30940a88cab024a1ccc1a6854925290b9e526827d05d60eac11983b716aa2e8450687ad0f421ebc3cc87a91e7e02440ad873d25de2d5c16483d90fd208441a38a9707ca49e452c82e685d729341d58233076e09f45aa8ba1141a1eb43d087af0f321ea479f809105460aec58183dd1ae22a5c173c3e5020601b41b381511a4a0392119c11116660bac1d083d307ea3ea47ea8ad303760d8c1fc87f30f561f243eb823318ee45c436d869305ce0df414a423395a62934562808f17321bb48ef8232a273144c03e512fa27245ec3a942eb82220bac5995079a0ea00cc009811e9cf30f642f281291037206c0c343b18e2e0502175c2eb02222de456981bb075239e45ab82c906b20ec45db8c770db60b9c3ea8f3f25e10ec60888e7916ae0d641648ad3075206ec1dc8fa925e21edc3e487d720f244bc172808b076141e61d487c90fae41e411952f183320d1c54b4e7995a606ec1dc83e106de06642028a97057e01b41b392f10116024c5d085d302fe44cc6ce907503ae015c73c52f1a5e2406c0e380351ac94bc66ce8df30062) (ReplayFast.packedGroup 6 0x2fac69484591a314ce63a287430362102c326862a9a47195c32c8cac8c6318cc3188d22a66f281434b89f6a5fb271c15889e6a3630bfc80d516b87a20e8416483f9067e1fc2841c3932361413e082914d24a13d8e3a0904e9e0b01c477dc6650d053ae61e085c722d538661f387669be704a47ef835b23dd21be246886e99970c046654a7b8e2e04fa364c24718fd0d761238f6285d712ac01586c9210505f61628eaa80e301c431f863b0c821a04395872702fa0bac75c8a7b16ca0d745a4871116f31dbc5ca4a7b8e4e1cac320863f00e21a0431d817d05d63c6c03887270e561a04320863b0c7e05f41758eb914f637cc5bc8df786c22d125bcc41516d61c445bf876d16f137ce2968df30e221dcc3b78fd5179a38626f9c35d0a5a37dc3b98bcd16ad29ee393872b0d02190431d863f00e205f41758df31d720da497e8b71237a01cc1b08b451ba601ec02b805914f537ce3408df300e22c64393872b0c8218ec31f817d05d63ae41ae8b0f0e221dbc59b4ec5825a1ff26f9c7270e561a04320863b0c7e01c40be82eb06ce37ca75cc7270e5618ec34086410c7e01c40be8df305d52de65e68b789be73b14782417da2e22fe467989250ea61a843a885c702fa2dac58c8ab916ca2dc420a81bb1d7105f677d8a3716462e2455f8b8306c604240dd80951caa05f46f94efb9df60d8c1ae8b33161e1c448624efb9df63ac499b81bb159a10545635337965a10545954e19974e10545d74df796a210545a742eb80e21a043958b7d172601cc1b48e1880e318ec32086810e561c9c98e82eb140a2e4c038807d1b760d9c1b08b351bee2d6a99ac1e91b4d4cce039933180da27ba6fbc2cb1bed4cbe2d085930a954cb6566869717354cae2f3914ea65316643025327a64e27bc28189f6a64f14242838b829e131db45d74ef38b96152a76fc8871d8f1c5c83b42eb8c761904340872b0e4e0bac03e8ec51d8e08046e94ec78e923b1a762c7491e110bae31d86410e561c9c33280271a9a3b14782932703d207ec6e98edf1de6016481d8ea108020baa993cec504023c12107c013041d45061db9140a64b0e342025323882a3c6e78d87491e2d374e6e787491ba54c862e19142a63f05ac41a85fe9e6f147c2ff8841105e3cda98ec3bb0ea540f62d785db207a46a298dc5c902fd471e2e18f42a11f471c3548745211d410e5489043030d4c66643904318194bfe24f87eca5370fc43b25299875605b264ecc9d09f1485e90b92fe9c730f1c71c520186da48026ecc5bf1bb13ffe1f78ffe99871bd4661443f809e10fa492c3c51249223e1df888ea37f0eac8df4399818a4a6a10ec6bd04390e1e1cc80270d260e1c12e4bfda5322ff262fc3af18bd462e032918aa30b0efc843918506252b861ec8ae09b7b469c6de53178e2e15b2574c3d3079e0f3457453159b8611846e65313875e05ba766cdaf03d63b3254ac5dd0bbe176c54a53118b3a13da987c64908754c361e88c0ca617018c8095115817244526b3cd7301ae034c06d8d66a61316742d384faa60317bc2b74d5d81c603846ae4e3f8b3238fa8fcc6750c550b3e0db82ce9c7b47e46bcd3011af203746ef4c9d993a114269bc4cd1a6d0b3e1c982cf1c794c1e7c7856c9013202464553058de64c126adcd5b08694c160e0864ea5534a546e192a91b9948b69168dcd03e636a2981c60f08a14c0606980d71ad14bfe7c790f3232d4bf61c5838106194bee8ac81e107d604dc3e15063a0c613fa97cc019001602ba97bc0f502354bd60f381fd1b4d4b3e0d892cea5e717543ac42ef9d5a0bbc6728bd3245f07e46504da39b4648ba978c59d0b4e13d2087c00b059a043c9484cfb877e33ea93cd1a724f14ba60378156a46f11947884ce382c2338a6d1d237040e082c6824ae595ca368a94ad2951e2a116479152cf836a0962959d2951b864aa622b8dc6a52b117c2328f0ea52716c42d78b6895ef16c42d78af6a4f33b946d882011d55499e349802693eb16c42d789f4a49b3e9c2198fcf0c920c42921cdaf03ea3b32919c63d0c820c32916c1f104163b72913c5b50b6216bc51c4d5b8086356a6b2cd651b5a03846dc5211877a4932781c58f1e0536f67558ecf03d636c2572cae51b7a07cc1048da49b7b2b946d581ef1b7947a61668397059e489a8efc3bf230a0c3c18681b1210d469e8d38da903ce367a8d3c1fd03e23a8a0f2c1e50ad9466621b800d0c5546068c08891054e22328c0c2b5055e23e2689c2ff1a2545a62d985b50b6229028aec5b30b6227e2870c009000e033a6a7c3bd1a9d29262d985b50b5e292277ccef91e013fc63d58bfe9faf3c7c795845f1b913ea632284329a6f191469b4f53859a0c4a7a0c03306253cd63da81869d6700d485742ef85f60bba752cea51e6a3acc0f6820524cd3cd6752820d03ee499a759cd9d03f23a72752cea51d6607a410092669d673b640f58dbc9d4b3acc75281f51b413b467688f3503da08146d44f359b3e07e47514ed19d8637340f58edc9ab70ef401e80411ab536ce1c983850625368e6d98ecb1da208346d14db39e6a36cc0fb8dac9e6b07e40fa8ee69517017402f8a7a9417024450549cd8b6616c454549c193822732689cfa70602154254fc3bf02be3d747f8839e939b344c54f82b31399270615b89c09e07164c27a4eb79dae3c0c0f681f91d62)) (q (ReplayFast.packedGroup 6 0x344466c8bdf0c6e43ec05e886b1826091c665901b1a660bfc0168c608c6f083467c46318932091c05886f72035182e01580bf1a5115f601a86b50b4e167485784fe810334e404080bf04162faa23ac6791b451106131826b0a1e2f3a0e3c02b1a2202f42ca85a300fe34cc0168c610a961b7a040c02b009e02f43178d1105d6304c0f9820b195a44045ef404f805602f40408d111a5e191c9478cd9038e34b42208bdf006a073416b820919f201fc17f8d33009e3182220c1c71a5a4a3c0e5c20b19b1071e9478cd90c8e309c0e38bdf03e232b428990d0838f336405e839b072200d423f857d107a32b47598d30810306c434a80811aae191c947860d19ca32e40f88147817e2fba040c081251e3532040c39b072202040a38ca103f202fc998414783e6082c5e780bf88ea409204dc39b072202067c2850e809f18cc016877d1002182c842402b817a10f405f84cf009e18c440f8d3d0cae18cc0e58d43010200ac04d8c172036051c17f8c6321f64d1a0a3ccfd041a08245f1814719b9026e05f84cf009e18c440f8d3d087a072c6a180811a7e195c05e863321f621aa040c0bd02ca191c3588cdd041608240f98be319fa32c401a87ef221a071c6a2880f18c500ae110804f017e18c440f8d3d0c6602f469f802b1a821a140408c1709563dbc43540818c6202fc40f8d3d0076091c66e820b03e62f8c85b8cb0805718c405f804f103e34f43198657017a00ac60b824719ba082c10481f317c633f465887ef0cde35147e08b9118f500ae31880bf1a7e0884027881f1a7a18cc21e80bd0736169c1c4859d0722022c01584ab10d609744018d050f1632c40fc81f717c633f401a90311872020404d81672172065c22041cb8c6602f42d3859d0c96308c66e86b119b634fc60b84ab10d6200c42d81cb044241746a08d05196207e40fb898a8397192c0e58637006a33f41068be29847082c104898b97c601fc67e481f817e10f49788631017e190421e87450e8606c4331862b001e207a42bc7491315207e3a287430cc6207c2d3859d0e821b1c27b8e2d051a32c466e81f100ea2f8a318c04f017e133c21e87450b4e1d0c2ce87410362215c31886410cc6207c315800f184e1b1c27b8e2d051a308c6748cbd03e201d45f84c23894625ea318c857009e18c425184a5017e133c21e85a70b3a303c6ab8c231a2a30d2318c0bf099e10f405e8b83090a00d441f8630986b02fc21e85a70b3a13dc7168c351942082c8188bce986b07e40f98c349a2b00ec123900909ed30d68188bd29857310461781f31855303e3a2873f2575203e16b90d4809f02fc26787450e7e013c68e8641101e1aa468f480f901e215e21e80bf25e1203e318804f1a3a190405f8d15099e1d143a181b10cc618ac4078c0f094e25ea407c04f1a3a19043a187450cc638b4654881f19b633540f88ec917b518c605f843d0b4e4c42027c0bf099e02f432b8d19186a013c40788570c62335435881271a3d1ac63a2873f0c8e09243584631817a08241058cf517b601fc318867c9a3302fc21e903117b607e46548e2d25e1013e02790949a0b38b427b4cc98cc64bc261ecff725e1051e123814690d700ac9a04809a0ce308a130c64b22420c0455286fc817f02f405f886b1fde34046aa820d03ee08245f58cb519c219cc94790e504c235346a88809187931167b685fe90d702fc664843d1a92355432b87291aa6168c2ca854b1a32352431980bd10d6319c87d802c90d702f439f910d0c8e35343a48b93090e1b7e01a82ff1a1e047a20ec20b19a9105e05e867c800318cc365867d10a620044359045083a105c36f800117e12e468178050817f332405f8d488cbf32e40fa8d04817f47e46a8865f017a13a4622880f10ae2e4433e862f017d311605e9095009e30f205fcc451a3e013c05f4b91817a1d1439f874102ca191c3548f990a262e545c9876d17210a263a2874105124862998cbf1251e2f4a8fcc43d199247e2886c03f22194816423806d240947e637f80bd0e821d745ca84870e5e01fc39b50bb9a0e08345f84fef9a9233267f78cc90c821d143a181b10cfe18ac03688b49fdf332405e93309d670a641358af299932fac320843d0b4e167423f883d1d6613fa613c7450e7e1aa21aec5a70b2a4a3c1ae84d6817b114c85d80bd184e444c99d44cf8b4e16542688165099d309e85d80bd2676309c664910f22424ce43328732984f42ec05e8c271f564cea613c5950b46309a664ccc9217602f499e8d2c999342ec5f580bd08be34a242ec67b1f4d02f622980bd2691071e1cd8389038e0734323825c8dc31a540d8864d0c1a1b2665c81f119c919ee2d38595121e1b2426a40bd817a1a546a440bda3f2114c233867b041a07e468c840d087a1d142d3839d0b3a16540d8804318fe19347d593391f4e444c110860d1fde0b5c33684990a5a02f46528cc919821f4c82e8cc510ba1b2c370534b979e07cc5e951f9a3f211942299349a692016c5f55349a69200d45f5534980f62faa8fcc69500e62fbc22990248d2b06c432091f08a1700a4285460d8e8a1d0c20691f880031a54000860ca68f115c01650458c66119482251f18e8a1d0c20691f0a68b00ec1239008a68707dc65e53418956106a05eccb1195232b405e8cbca51f1d1439f8249251d4cfe2718bf2a67b352422f8beaa677) (ReplayFast.packedGroup 6 0x193420587450e8615d461e85010002447433d802b19c207cc65a402b80520004015847d1a9100ae2808001005202fc02185a70b3a218403d40298052000404d80ef0056018434a86e1121e355a030c001267234bc696890f0cd233640f88cac805703bc000809b005200ac697890f039500ae05e8501000201840d880010c9a183433c802b01df000404d80290c9a06c45f88bdf121e051a05ec09b000219340d880bd01de2f7c0a3c695035d03be05e809b000203bc3708cd9040e33e2077c475017b026c01480010c9a06c44878d2f1a0e1a5430693431aad026e01480012672026c4878bf1017a341c85d81f51aae19a465e40bd80021404030c67b00c2447204dc43d0a021d14000840b0e86193461e8ce100024ce404d80bd03e232d205ec43d0a0233245f7402b80563eaa04dc67900023eac015934a8053140400093390c9a169c2ce81b1005202f4077814717de2f4c0d784f50cde026a0d7cbd317de183404d41478a0202fc00080430b4e167441f84f681df000428080ef267102f62808001267202f4077c695199102f60008fab0a0219ec88e806101031bd439c402980d61a4c2808001267202f407786e10052122404040ef8002140433d911d00c2217405e93390c9a06c407786950053198c01440ef80d61224306865e817b01ac349850100024ce433c8081088e1222040c0010c9a169c2ca85a31f4e444c42e84d51b46332c886908a80c3000432680430b2a168c32d404fa21a153a015c06b07360e741c88da304160bba014c50125e1000602785010056051c287806700c206c401581470c1a18b404086950002013c05e81af1a3a339401484a30836038c07741af836200ac0a3860d0c5a41dc0408695000201ac02780bd035e142c40088530416368c19c8cf10caa19f20d7c41d0001051e000802b0d2a051c36481f9041632820a3c08100561a54000804f017a051c68e80290c6a128c20d88031046143401586950002013c28084cf01b2037c6209345183d051e000812783f232d2040c00100d600ac34a804f0a02122c01586950002013c28084cf0b4e02043588d5703f232f4287867500ce3d141438c9c810302040158695000206c46728ce903f2191c3068ca0810300ac34a8001009e1404267820b181e355a015c001009e1404267802b010234b40938d2f0d62072a093c02b1a220204696804f0a02000405e85a70b3a142c40081f910a632b46828c8b1a610206000802b1a2200a40278501099e02f40d88641024e34bc31a84a30836200c42d8147044241740408d30828f00ac688804f024e34bc2518001005202f431a841b0ffe190420387450e8606c489890e3001e18ac33481af195a34cc0fa830119f100060278501099e00ac0d880010c821a5468881271a5e128c97880818e8a1d0c0404127809e14042678c0e8103198c4bd862a800300ac0008bdf006a01d402785010b4e16744304001809e140426781b1000235240408bf10c8e1ac4306934a813707cc5e7408181023534206804f0a02133c3a287430362191c358860d0c5619b467681f3198102060278501099e06c40408d1f0c8e1ac43068cd503e632a2040c0bd0ca6013c319867d10a620045a3805b0a02133c0d8880902ca191c358860d180e07cc6014001817e0002030cf45050e4c22000c001081a013c05e87450e8606c45f78bf317b619b4251862b0c962fd40308bc10102049c42988551002208c0168bc701362f3c0f98bd3048e406c17f81f717ad026e0338f451c5a2f4c5e280db0a1902065f786590caa2f3c5fb80671e8a078c6d14061894618bc5a388031002216c429867d0c12196434c8bcf0456019c7a28bd28003013c05e80bf17de2f6c329800117a601845e08081168d018602786b50a02133c9a293088003013c05f8bdb0946101c5f786530c5e1ad4349840d0a02133c05e839b07221cfc1cb85a3054611041758afb17822e9404d82990076368c0308f7103c62ff413080fd17ee2fd417f80010dba2caa05fc0352185026e15186b507360e4414e850f15f609b461540819002214c093404f805634e4040804f0136051c696409b8c821a545ef847f107a15f4698404f810234e4027802b017a1d143a185950e7e168c0d8809b1a2234b420386350c8202fc887826118c2154c699802d0a661ffc0d788570c5506be32886630cca19a46988d35195a1a1436581af0ef502fe01580bf0cfe00ac67c804f03621d0c3a286410c5600ac688820703ea3364656835d20aa336c61b8c130956034445240bf9f8633e433481f51959026e34a8d490103020469c809b0056071c05f8d3119f208240fb8288838f071c05fc0bf267d071e027862f005602f45ef81c71002214c33e86551a461fbc69a409b810200ac04d8d31041607e4144ccd9051232b204dc0811a72138c6a840819a7219e4040860b0136368c69c804f010218dc04d860b17d6105c400820d009e18bc05e8389072e33d4014886b081218c460544178ca61a1443281f9041a1df4652409b8c6e182c329804f0d0a18bc05e841710a621444008863013609843be86df17b62fd4435802d1782195c5e3477da0c2143a36fc2611002013c31780bd03f232a4662886b005a300c62a8657848e46c2130c7430e7e098204dcbd3013648ba20bc04f0c5e105a31bc60b0ca6013c317802b017a))) (q (q (ReplayFast.packedGroup 6 0x234c08d84e7130e1eac08288430bfe17743bd8de8881b11ec1308047081a140485186c888230aec208461587c21852319c36b1f6118761f182bb1ec9104600b83b724d6011c30e83e3042a3de2144d1b903ff1e6c2ff401788f609840ff88d30b6a005c2808049051226ac319894085130a245fc84111425188e1d792508c2b0dac88441ff851217540ff83b9002e188c30a8021001e3dcc35684c70c6a05fa136c04904d91d961ef8c0c83ff4bac0af87ef0b9e3d3c31186150d5617d43ff41fb9f221d940fd81ff03ce3b623b2c77d03d249a220bc15d0e7a0f7c8f0440b87ce1d9200bc801008e10342058ebb082e103400b840b20ce120a144c47b0511200631186150d5a11ec023840d10020a2613080490511200678191908fff11ec8c882888fdf1cfc3a0847b05111fb676092f51d991ed60fe81e703fe36aa3c5ce9d1d4e07c46ce477d9d9607b4773477b9306236404888ba8937147c082849b0fd91b8608f817e8dbf34ec9864531876a14c2358c09105dd194e0e682588c671774329450d81720aa471144118c46185420886ac89cf261c4bd88d3116a11d60828dd8841b00041cd838905760962023c47b04c201244d5847b04c208343ad85dd0ee20a244b889670e7e2d5423a850109ce144c2868f4f12f6011c4694475841a11d44b8433985760ce2208c5d10d5501260108017009217e41f986330d6230247ec829f144a066420892eb0ba24a3400780210236234c4aa8993116a261c4bd812d020a141c725441180920fcc2fc86b10332386437f829f181218cc2d681610e8210444698955132622d44d3812d0bb61b7c2ff86c910de261c6468ad5188d1b7e4208843105e1eac6468bdd130e172c4bd46cb829e3932358c0490bf217ec0d5850d0d61195e2da86528c6347440d2440f876a06b20e5c10305923e1c72281e71c85012647985df081e17d455183e722f2386414f86ff03960f6c318889b115a3f7c0948c191e7e15ec02441cb8bea2a8c70c86ff1efa0f9c14f9179081e23cc2ef81cb1242246479f812b07ae21042ff857b183118c620785df0e8217ec05c83db03123cfc42081a30c62143432b85fe8d9325ec28388b483970f9c8358f7d03951ac64d3877312cd1a6622f8dc08d2b494408291368d0b041c2d791a88cfb3fc4421467b878a3dca319c1610c65197e1d2865b8bfe20d4928465987e60a7a32bc5b30b6225fa32ac1071be5194e2ff8835237d19463da85fe8c63057c2e98f4e8c4f04b4827445786c206ec1648f86880f040c0aa42538b6a16c4465418b83160074311929d043e0afc129840725de115a203cc77078e057c39f82f3080d115e1e3815f0e7e008431382d5080f0fec1cf4253802e45c400785d5253a0afc03a861d03c20f1c206802108164bac8e8811f02fe131c572848321ad062e8b88c770baa0f1c0af873f0c46187430a8021002e003c31386ad033218c422b817f010a094c93582d51f1a0e7c1f383fb00ea194400b861d0c461b1c7c68021027e103439385730316225c449889b06b23ad20c5c40711e625544d589291282062c4c94651802e007406789af080e22d2129d171078e17540bf825302be18dc1fd90528c6f45cc2024457a2e2188c30a86ad0c6231dc1e3817312020084007811f0f7e0c0c22b4631878e00840078a5907fa48543184635a3a2047a319c74124c518c6480811e8c5f40e48aa853880e701cc0ac462da61a04ac8f7460d8806366a305c12906b63892304c3e7053d15f60948e468aeb0f1c0bf453186d63ff2285c3b50a1514be2e88a128a1b1cfc0af85d51e9d142e165836b061d13d6165836b099f0f841a4440f881a005c207801d0a0217d47be8ff2893f0fb490042ef820a4c7a023c5d50b9a174400b800f003a02b402388a9012201d40368d68808f003c2e8801d0baa02b42e680210816011c24f8e110a6214bc6f482ef1c2d011e023849f812222d2023c5d508f6127c02388b0893f16b42ff840b001e174400e85d5015a384460d815b0b5a210442187ed0f56127c70a874d1c2e14cc0b5447b882e145c23ac40d0816120c00b800f00e9115e99282568883171c86c441d85763da220dc06d1abd105e106897088131bf439c440791e602e4494439d83fe079c76e435d8bce15ba19cc3e31a1508360078453002e01dc106433388ae3baa106c4530c3a1854206840b041a1a0c94a42ff9dd6116477642ef8dde0482175c9670ee226aa106c4530c3a1854206840b04190a26311861d0c2a189c814826d93561db44d342618c46187430a86272051083695986831b99082630085aa83f311946da41cb9232237c66b829f1241071e3d688290a6d06be0f78dba828f0ccc85940ef8c1e186435640bf9b9a367c0ff8db0817b15348ad854e81371a1c91f86a880ff3dcc8b885c7034900a62e3921a800300a40008d3880572ebc5d6876f16e100060008fab0056193402186f518910186389856c80570004015864d221a16542d1854f00863122015c0010056010c3268c4880573404000802b08f211ec99c80610ce6352410681f7179d0186000802b08f201fa015c739000201f499c8d0117d619a40fa8cb48053000499c80290ce2140433592f0805300a4030802b0cf2000403fcfb31f55013e224856c8053018401480010c9a16542d1807f009d018601485010002) (ReplayFast.packedGroup 6 0xec61c781610366005400f81b707612fd6006801f036e06c4910830c97e7057c39f83c71eb92fc647e8103117d0ec61a483b106952f7e4a1836512d12e4616492b493330d5c4cc471d8e3a2f125abc35725d92d1e6b98d671aba35dc06e8ddc9577024c0488a168fff4cdc4e3429d853a1ffc14b498b9eea004600880070159261e2f78445120925c68a68a908f6716fc082826d082a1ebc3d68819105212c42c385368b671ecc2d98b5704a62d144a9898715ce0f3c3b8877312e22d745ad8a6f10ca17541e38c77169e05fc48086db0dd616c407f8b5112822f4c5a949878b662d5c1298b451efa1dc45ae47b38b662d5c1298b450f6625fe3b98b5a8f6716cc5ab808b12e229bc1298b4513c2177c3b88b5d12fe2acc7be8ae70f6644524bfc253168a16cc5ab877116ba05ec4a98be111bd25c62d98b5704a62d144a987710ee62d7471c8b5a8f67094c5a285b316ae1edc3e4919f0d261dcc8b88b5a8b6727841298b4512a6066c53785b316b60f1c4b884410bd625ec1f88ae7055e02e44bf87931e7e1eca4bfc50101d601bc28b8b4892e3066c5378253168a2d745a385b316b625c475c8b0e92e3179c2d98b5b04a62d140cd8a6f07a227842e483a106ca25c45a8860522e231dc34986db192214043f98817104e2f3428b8b4f169212be2db84ae92e316cc8d68b5a8b67094c5a289550b662c3c1298b45033629bc1e8897116a6261c5a885b9020e1b744a049718bd6094c5a285b3161e0d941d3819b14de0f444f087b3053e3cfc1f887f115ce0abc1fc45b3833629bc1298b450b662d443de8b53130e04ac4c58b5c8b67094c5a2819b0b660e9c53783d113c217243b7860516ba1ecc79f87f112e22d4c0a1812b12ce1bfc3b1876707e22b9c05c84e91c4d25c61e8829f07e22b9c1578cde8f670f449868b530e1e46843b18ae717c602e409281828b6717ac2f38b9116b9094e129819f16ad094e0cc8a6f0bbe16cc63b86db0baa0ee44f0897116ba0f7c5f88b51142616bc5878bdf020e25fc4a08b5304a614e43d9851d1e7e21042ff8509203e2d224b8c5b322e231dc321897091b323643b3497187ce254c4b845b3833229bc0af8b5b033e2d5c4f085b30bbe1db45ae874107ce0a7c5a9812b15763cfc42085ff0a0e2d3c2e9848d1efa17d42d58ae70ece14741ed86ff18312fc63b6890116b5229600c801311492f8e2f485730ae2138c2c8860497b7177c88a482d811e436c8da4825891a0f1c2ea86a71eaa02a46758c3b1ed51ece2ea873f02be17741ef8187024a16bc29c851d0bde16ac2468bdb169d094e1ef85dd0b5e20944168f3f0f66061c0c49039024a02dc513876d16b627841a38bdf15ce25fc3618252928346a44a08c0c92ff1bfc389897e97bf0f1c2ea89530176237c5a78ab30a0e024c14447c58f8a211a5edc5390a7a147420a8b4917ab11149804bd38e1e1b8c1288bc4978f085404e80c52311268e24689a2958317ac70c454f8a9e2b042a54bc58be21d8a5d5c06f1b0d2e465378b4796a604ac4c54abba22a2ab67be8ae6953f17548b88c7711be2eaa52cc5c7135f145c83d49ab8b8e179c3028cf30dda471c8a1914f008204024d3d1ef030d262e2f283df030e1ee43d0898a9327179c2e485170c09262e3b7877116b62d5c75c8b0f06ca0554083810316a246b451349878bd606042ab81430256170c30285171efa2d244f08ae700de02e46ca80791c4d260e20a8e6e92ff259c5a9497b8bd6171c3b388d91f2925c637188548c5f16ec084862e92cf04ac92d49558ede2d724a0c8290f71094635f86b90c5509061208251073d24a685c87049243003400a8074915f044445749198bea3f72487c7550b1e165c3b38f5d100123ce7d1901e91bf0f1446089251ee61a7431548d98cd63dcc343812291a71c4462148cb8d0e19b431548bb8d9e151437e416f81ca3ce40b748b5884a029426848b1872e1cfc1c4800106161bf2456c5e72195082e2ef8f350bfd0596105820502ca3aaa454c03d1a6e10ec3248758801f003c8cc48a5801e477a44dc00f2309225e0078d4e859f003c1674893801e2a7a435c00f210d21960078c568dcb003c3724863801e4a0205dc00f01752186007928a90bb003c9444283801e0a0a42dc00f1e8d215e007912690ab003c55d4853801e48e2428c00f21dd213e00790929047003c71a444f801e113a060c00f0181207e0078f62901f003c7f44809801e3a7a401c00f23b12006007884e8fff003c5564329801e0ca23f7c00f196d1e6e0078caa8efb003c637477b801e46ea3a5c00f1f051b2600790008c6f003c3a54123801e048a315c00f0c55008e00780228c6b0ed431b44e78be22f52255c36d1f610b8e750834d03b90b863a2873f0c761aa216fc00105be322464d82e118a10b7e63682df05c6317223dc4e50541104603b803302fd10360f381fd179d0bae0008ca1190a07ac5e9426d820a05aa130c73f16aa0e7a129c44b214d062e1c983850615010e0218c7f21e2433a024c0710d05011e005902080431b34956401d803a008470984a31c21008625384ab1e2100767968e15094a3c5a007c47b04c2012400782ea802f17ac3b1400f88f60984007826d002e062c0d140178822005a007c047001e17e47ec400f881a005c23d82610042003c00e826d03324bac94e80ad04a6)) (q (ReplayFast.packedGroup 6 0x170c3ea862703411f5649882651192250a18fc31b04de0994006801f12ca0e841b287d50336256c08c8659113e170c7a186db063e235c4d68dbf12b10c7e2e183650bce1dbc46a831f0c09227e4c4876f13191f564b2831b0bce09bc1328015003e3edc3ea89890c0a1dbc4c688d30e1e04fc47287628fab06847db89650636179c132862788e21814290815f020215340b981750c4a185c0d981b503622f3427284e309b61aa4828825f0e820e4415088a71256460416088f5116e02e461744718bce005400f914f14f622b2080c617001a040423691110c7210da18dc93f12ca099418d819b0c4e0eb423888b313221f54478488b80ee34923eac36507a2303479f87f107f20abc7be892688e3099418d819b0c4e11c43b788b888e30c6c0cd82650c4e1dbc3ea8365075a23dc23889968fab0f441e988f68c4f250c5ef896911ea22dc4ca83a10a5b0f44238d30d1e7e1fc4648431b84ca0c6c4d2431f874a22dc1e98c910fe61eac8d5851512f90c6e468831b034225944538c091802264437f85c1190e1ea43ef8ec512a50c6e0d085ed003e09bc00a89371262170c18d81450ede251438280b509d2181218dcc09111509be1328617001a007c314852d0dfa047c44f831f034209bc18d8c0908e2222c00680150dba1f54451888888e3250c5ef88d5116e0eac03686948637099444f831f034209bc30b86290a5a1bf4238831b12862f7c46a8957132a0eac313431b803e00540a2800d0a5a047c2dc831b0dba39444a388c7025a233a4a3d25316ae1eb44a6882923510c6e462892f12720c6c096897088e3099444f831f034209bc23889470dba24fa4a3c265134911c6238894311aa2d5c4ab447188e223263b78659128911c6238876f0cb22562238cb570ede11c2137c52d126223244b4826f0b761b743d688292352257c4ad89470636257616490b492b706cc0db83eb02761c5c1a9431f913e003400f852d023e185c31482650dfa00542e4819b127e0c7c4b4889d0dba228a481c06d1b110c7e4d286dd12060c7c3b788f6863f06cc7308015003e234c09f88e31ca204b418f88eb0e1e39da481c6dd0b72005400f83d11282229c4c885eb11a61c3c5e2813f0c0a23962718572914f1dbc4d448a380da01d46c4489f820e24fa445c76f12891f560d98e610362396481c87ab0fe60eac1b28d6b06f2079c1fc46e9820a041c462426584ca46b48b883c7127e171c006801f023e05fc69b89850b8e41ec26389af020e003400a80770dd2228c4c1889e8dd3041c5d5896e863b01bc0ac4265863a0ec40c0873f0c4a185c0da81b103420eec63c8bcd0d5a095c13283fd05ba3d722bed2eb03410c7618e88d088e3196446b431d803e003408c893f0b8e0eac2be86e9111617b43028103063a229c0d981b11cae397c0f58694863b11c418e46e9911606741b2889c8afb007c0068119127e0d9c2be45198a3218122becbcd063a2f341d883ab0e7e06d40db81b10afa023c04888e7120625cc0b083c520720e7c12b87ab033a0f2c15187f307f2256a2bec3b10b8e26bc081800d002a01dc20d447199e61bb426085508763003400d80ab253a1ba218ec6250c2e240467983c50d5909c66fa8ebc84df232481c895c84cb00340da81b100360684056840304ad069616e8bf5034a0994498826f1eba1d0439f8271128909be13781a517ea099449888c506c2007c006811907e6251439e83ef122a0f341d2815b0366063c0c983b1126e04149298e5b1c8e387c3d4831d257d0ec648082718ede250a137c1a104cb2fd40d28361003e0b740d981b5002a06dc137839f07ca0f8c09f88e104ca2452137c26f0e7e250c3a083b1128909be00a801f027e23840948c74834b069446842658252089e0e98e80834b06d416e81b7003e00345fa811906c2040c62e839f0366396c1d5815b059200540d2822704ca04fc7238129025a0c7c47b8bf711d509961e581b31cb6316c1f783f3032624b470f826f04d21de42384227844e0f941f9896a844f005400f813f1c8e04a447b83e711c90696081801f001a2fd408c8361036a0b740db8c5d073e0f2c0d98e5b0362395462d83ab02b60b2430f86290eb606941328227216a2a443b687a90f5a3cfc3f487d923ca0ba436d827111d223b48e387250e6509c60d9857d1cb509961b0801f001a2fd408c810318b606c472a81b31cb606d416e81b718ba0e7c0d283cb0756056c164890104ca1b6c3aa85ad0b8e321c3d48f3f11021f7c3f491e504e215f61f283ef0326246c1378e1e84e30f2c0d98e5b002a007c09f88e511da391c1f185dd063e09c446e42658756040c16482e91ad61f544ae8f3f07ca47944744227802a007c4b483e5027e15f447a41a587960eac08182c9036a06c43b78771034a1ea43ea87f1190e05a497383f90b5a022c36d82a3044e1d5412b8910834b1dbc1fa83cb0756040c0ad82c91e7e1fa48f28c030f5a1eac3ec87f325ce0fe436d8265180e1d542e381a507de248a603c8f507de24aa601d039134a24044c24bfd8be24ae25fbc70f1cd90ec60ce876d12750c6e1ad835f12610b760068015003e05840af8bf502320ec409f8bf705ba23840948c7c85bb007c00a8161076204fc67f81b303622ff416e8c71063632025fecc53063631325fbc01f076200340af8bf50232231c497810318c9) (q (ReplayFast.packedGroup 6 0x6d400d8627015622dc6fd8c3f031a1fc46ed88810ec21ad413982a112550b7e007801f002a0b7c0a288d1036600340d8850d077a15d44ab8995135a1c040968e7d1d0a07ac03a8d968aeb003c3b7899712b204b42ba913b00da22e22bac1b7036203fc08283130dea2632286c00f003e005416f814511a21434006801500ea15d43b7895723fe22da2bac9ad12b2244c45c83cd12c632fa286c9950ede265a16fc1b306da0b7c1a744d383da2f3a267c5df1fbd105e15383f8835b05840d6440d854e317a16cc5e70c0909be3b6896884571dc44d442298ee61dc44d64223811e05a20d6c74107e63d720b8c75d04f504862ea85748213259413788b28007000c1b8800d002a01d437440038212000a059c9590eda253a001c00307ca02cc1f188dd11b623841f0817111c502ce059812082e306cc0d882a503a606ec74d412180060f9c1f1891307c225641f28015003e04fc094892d002a006c067850d117102ce059800307c60484001801507ca0f8c00d80cf001a05c403a81ad036606c415281d312da3a6c05c81bb112906b6006801500ea06cc663888c82e3000c1f1801500360f9406783e1001a007c0d888ff12ae24bc44c821305524bac1d480b9082e38a408f82d91c39048647c83e107c6245c48a873d02ba0f9400a801f027e04a409087b716f504861f083e3122e0d6c16483a907961f5c3bc8c8f07f63a1a059c00307c60f841f383e5079602cc0848911135a250c47a8957045624aa084c10900060f8c1f083e707961cec090815d0bbe05c44a2891312b224b41d6821305921de43db8fde82e31db408441218212000c1f383e50eda23da084c00f00060f8c1f083e707ca0f2c48589a111da253c491822b127502ce36d8c77001a006c00183810eaa174405985ad003e4bac09083e307c20f9c1f283cb045206b44a2895911ee24b44c088d7131a0ea4164815d042605c404a81090f522fec3f441ad803e0034090822311c224bc49a88c5012a06b498942238e7a0ea411188e711d2238c46e88bd02e20b24109926084470ea439e815d0446233448f894b12e6084c634422382ba0ea439e81b10446245c4a488c7042605c404a81090f5244f46f1422382ba0ea439e81b1059208ac461891d2072042404a87a91bc6088c6f2422b8592057439e92cd0f6e4792114c00307c20f9c1f2891311fa236c47f8907117e40e40d6cdb70f51000e0d680030e7e1d0400782291222244c3b6890a8453000c39f89a5000606b40078741036208a44a281bb190a0acc45c42298c4a187c30b86290eda40a20d6c003071206b2001c00d036a00540db801b04520eec5f9839f004e000c3498fd3016508a611481b5002a06dc1ff86aa84532434114840d099e06cc0d881fb07721a4c115807b08fa11fc26989a50d2e25e203dc00d002a01ea355c39f02be08ac0014627811e22da115c00d003602aa114c4cf081a0ffc1da82290c4e23f2114c3b9001a006c11580ab045108ae0d981b1045a08ac3554229836606c444f82290f1607bc6f7489f836606c46fc8d6303d637c2206c1b5036e10341cf46e9836606c493c44cf804e3d7426786e8911707cc6d048899d4607cc76146e992420ed431388948d57366c3c581f51d35189e1ff83b9076a06cc0d8862706ce1e2c32ecdad03d63b2a313c1b30362189c3c581ef040e3662313c01f001a04640d981bb03ce07f45f88d7e899f009c7ae83b9076a133c490801f001a04640d981b105662fc40368d7d03ce35fa267c6250c2e1aac0d981b11d5e3b4c1ff81e91dd1103600680150036057c0558002863f06d40db83b7259e499c1cf431b8d4e0f1496742eb87ca0eec7ae42df8366005400f81b7028249fc0a242dd914e2692137c2b51219099627090628397170c2908f430e5215c20d2c8b30172249a080c7010f99012e0c081a0801f099430b800d036a007c31481b704de067c0ce8119001e1bf4025840308020ff416e839f0e820b7c4a289371286231447083df0bca1ba4821812502520c7c497404b801e007c006826f033e04640d980150362012c49b88950dd2040403a806d1b0635f40f48d7e8203003400a83fb07fe01d40d2404b801e007c006826f033e0464132801500960fec1ff80750202040c0d2c1b3036a06dc0d8865d073e0bac2068c508203003400a80750c2e18a437e801f0232233444488d50dd21b74481404b803e003408c801500ea040446686e900950406006801500ea040c025c1b303620d9c3c58e6303ce396a007c01f001a09bc0cf8119033a09940d98015036e04040a0831b001e22f447a88eb0b82012c0d288e306de133a0d2c1b306b604b40e5404b8806100418f81a511c5003e00f8015033a04040a0819f0096227c007404b916e22ac44485c126320f7c1eb88b911a62262007c19f033a040402585c308e217a45e6800f0c09012e1c083e11115003e00a81b3036a006c007804b0c4d227e201840107fa0c7c0d282dd118e3d740818c6691170f2c1fd81a5118e255c4a687d58b824c62313c00d002a01dc00d83b7015638f2007c6250c3e185c00680150c52006c056800f00062a947ae44718b8626ba18fc1b3036e133a18dc01f002a04040a085c311c224e409589af112a003400a888b126504062e185e70a4211c430281010a9909be132826f0636179c18f89371262) (ReplayFast.packedGroup 6 0xc465425180060942369c00311bd19760018a9e8c6f000c5e9462b800625ea314c00323e11896001889a8c3f000c3694617800621aa200c00310c90ec600186e486f3000c43142dd80062182141c00310b9094e00182828453000c42d42118006215a0fec00310a907ee001885283cf000c1d841b78006213a0dac0031045030600180c08367000c31241b180060de20d6c0031001065600187ee8247000c3cd410980061df2059c0030ef502ae001874a80f7000c41d402d800618da011c0030245007e001862a802b000c011400f900e1d52001c0030c52003c1fa81fd002a006e52281a8802b003c001862924ed003e00180ab113a000c055873f0802005432e825307c20fec83381e706c22262006d1ad023d000e200800d00060edc007878b001e1004006865d002a419c0f38003076e10141f092cf0d26009c16e83610166255a007c401001a000c1db92cf0d26009c16e878311d10036006801f0ec22272006c02d003e0adc475800f0212003445c876f116d003600681b5002a006c3a083f1112500b600f802d056e0aac448402d9236007c156889c803f00b4200861f0c2e06cc00a81b111d6007c83986831d59007e006801f135e11c42e4811a805b005400f802d00f608a41088195070228620cac211002a007c0d6813e80f700b400a801f001e01ec1b6813f144a065203dc00f080206cc0db81b103f60c2c18883810e4e44a40ca402d836206cc200802d12423ab2016c401036606c47338eab1d9e3a240f581e91b623b9403d872d08a611f423b8ef51dd63bb4016872b1ded08461f682108cbb10040da81b120e2000a084c629021107f61fa8195832a18a40fe42118e421c44604821084570e84115440190be197420088e490bf217c200cf7d0801217e457865d11da07f2200c2c30806100442f878b115d217e42f865d11c9217e42f82c291db100c200878a91d722bc4d2877312c9217e0d981b10806100416e892110bd23a647288ae91cf04a41af8322845308a44ce48e5934a1db44d4478b833e2fd4007478386e2003a32ec6290cba1e0c39f8d5903520b0c1f78f5c8f071cfc3c1465d88020f14162426f87de09ca114c22904de25aa0f3c1b303621e2c0f3865c91b71b9446d44318a4240b4763856e800b0cd4218800491c714842f788e18896018246ec5cf034d236e2e7874b1e85236683b930691af0aec80640bb877602ea1a1c343067a0e7a0f0c1b10046086c36490f503c12356168919291a31c2c169834c919f148c43748cd80e2411a464c3c725e5231e31e863b0ea101460058007028900b60289037005903f619b832d01f923163318fc29187218c61848bf9cd605246dd48bd87d20e4c169829c90c30db443041e78546079a0bcc59b02f122c63a188b08483000412048b58ba622d2136c5bb04d911860b091f283f311840fc48b38716420a337ce2d0cdd22ae2e182d8914f0edc91d48a580162292319c3e10c65228e2d98a26891f1a7c247489f80022f2a44ac001192905d617e8175023922361d78c4a84630ea411843798e7e472213bc37904ed031e1ea80c686330dd418c47ef87d21fba24ec3c309391bde1df86f690c30fa443048578bde215a428cfa91ab519be33792fa90070e548f447e9874224f2313c15f20a5113e30f844e8c4b0db4401460b87ae47b2034c0c900d1131e1e2924a87630fb4428431f87760f9c18dc8d91fb10bae1e38f550d4e02a42de9121195d08460d9821085bb06d40db874107ce0e7a139c73f258109861f8839e83fb0b744b241e7836606c43c581e703fa3692129c31f000508ae1e892c319ad033e1ab82c925cd02ae314873f01560f140678f5d1ab2098418f41a5812215d2067c0ab003608ac17583fb07fa0f8c1f0862706360ec4067904b04e6007c00a813f04a623c40d2860b127d08ae263822a89d70abc2ba44c781560f140d68629098e0f9c0d444c781560f140d68629111905e62d084eb0ad902ae006801b0fd202ac5f9817907fa000a067c0150036064c0674179801a006c3f480ab17e605e41f8822b8c52065611588ae82f318a40d4800d00361fa4057848d01562fcc0af817b02f21cfc312861f035a06540c986c70b5638bc2638fd28fd318a444a889f02221fa40d6822a913f18a40d488958c520bac31383fd111b2fcc0d141a5834a23c23f4c3c7035508ae115896484c306d40db83bb07fa0982074c5df01d11e0e1fe8b551eb91d8615b89648dd3111447946ab87d20d4a314ceb9001d189e0da81b10776095c00142eb82c21cfc175457597b602e43c14293820625c2139c1b703620ef41854109934a003c1398bf5070204243b7829f135109ce149810904e6003c1b688a70bce005400f86590ec604fc5f1427385260d5446883a5001e0db44ab83cd04e60fe415b88b68a1b463c3024273801e04242f388d10fe61fd43d587a104e6148437a91c70ae203fc092815100da22da149c1090e1e0b72139d253131104261fa81a104e60fcc31483f5001e1d0430b861f036e058444b80b511a2005400f88b3144a1c1414983f50212003400d80ab002a01d4486808f113d0b7e28f862e84e70da4007861f036618a40db82df0dfe1c941b68bf507020d2413988a7135909ce00f80150282003c5fa83bd0ede26542f0891111a2003c3b783d317ea0ef41c081b3001a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17540af873f14024bac8e89191124a1b4c63b869d132e047c3df8007008e00cc49f89a107761014977872d13292686201874f224a26760918bc3069d265e29d885f14021a741dd873f002603cc3a78241080a4bbc3969075127e26560ee8eac86370eec2fa831a92cb066429d46ab83b21aaa48dc3650206476a29dc53b179a2592467cf6103b2202229dcb7512ca217c50088cf173e3df45da83d30b8e3ae44d78b31171e14ec52585bf0f66224c5d488f3123514ee75c8b3118ee46b436d8ba9082a041c1b2853b23f60c724c8c3a106ca041c1fc87f90639233e5ba896510be28044678b9f1602264452585bf079e3ae44498b3093230f3c75c80af03362cc45da8a93131b0e841a38f3f0fe20d941fc40af878e240405749898f92497c8cf4985924a06b24c1c5af0b622e5a4c0c0a3002925f616a92f9024125ee49286d31182094c386929a92f3175448649738e0e094a3a5c5b50b6228ea07ac3c507de057c10a88e70e7e2f1c0668c310e960d0c26580a3054222a40908283007e03d437586a30c9d25be036896d86ce055a4b5c6a30d3a007a4b2ca01022225944b4cb750ee22ed24b2c1a90356291442f4963904a250a48dc91b15a1257e1598ad0927f0ab4580491b856a2dd2467cb01055e2dd20d2c5070349108e2fa891b0ece01c435286f3084514963998f050e71102e406848a864b1d042fc886f0a4a233c1f9832484f33eac26b40c783a609e406386b50dfe102a122c239048a0e7a18cc3190126024450843199586023c51d40178632060c37f87bb1e7e005c3e887f10d6a24fa18cc3d106be04a40c187bb0f723cfc3e887e30fe20c6242fc85f1765256e03e8ea491cf1d0c7da485f91ce217c7be8958923b247421c48e790be239c497876f17922ed249bc21706f1239e42f8a01125e24dc47349598ede2ed249bc3a7173e2c048d583cf055e1eac3b787f3176a0fe4469835f16a5239e49b83a715262c041ed80b90ede0abc5da88d311ce228a49bc19b1495217e49b885f16e9254e0378c1490bf24bc5e6885f1496254c5cf8a0117ba02443d48f3f1efa2a4c5da91e516a60dbc45386af01622b4434b8e1490bf2804525892f12a625645498bb510be2c024accb9f0bd63f747ed825114022f743d487df15821bfc2f5917912b2256c598860b16a5256e52b8a6b14c20f541ad82c922952566560807106e2255e379873890bf0d1c3db885f173d254e0ce892e8f67024428287b2929f01bc969494d87ae04a44a5c1052085252628b848a926f24bc0cf8b74925f24dc5d9892f1275185e58283bf05960db48b38975114a185c06089608963022c20984b0927f475c13d493b8ee62dd2497c937125e3df449e491185762442497c92f127a06642fc8e190dfe30245808b53129224fc49d8b30929330240fec8690bf23f7470c83e506e207f40388947228a07047bf8ea4928f0f944a2c2bf081d24f649e8bb29287141c5cf493f966246fc525493d8eda2ed249dc35b05921ea43ef8e78925f06a4497893782222802497c92f126e3df45da4937925e068c5008a93176a0f9c49b82a31276177c58089330a02141c5cf89230152174c612493b94022c04568893997b602e41ed82130f761f44912827a926f0ee41f3926b028647f45808b530252074c1568e7e926b04a4105493381720f6c03682ad182924c60e98320925f2804088876d176524b630a930b0c6524ae3db87b90ef21f8c96b4927924a248e2fa891a92430d9c0dd8c96923f2be47ef491d801614aa48dc7670e0e07f248bc3ef1f0124561508913867a03dc031814492230dc4885490d97c21b4a412c5d50d4e3d542468825015216f42a484d692171b248c444238382108a483c4f30e09240e31f825091ff0f1494e84331f5219243a948fd8c9210ca47cc6f50a1523de31b8d0304a123d63898709003d23ce1e2890091e31c5c30a459f8e823e542cf8381036216ac3b5c6891ee510b63518758864b10ac2168251064a07ec4d1876a91db111424685131f7523ae0c684f8919317cc05981968803144c68640f58c7a18ec46440af8bea175439f815f080231dc8b88be10da61b8c37587610c6e16ac2958019001603d4057812091b7175446d48e98a5204cc08590ea864b23a4437431986320c92474c525036923962e6831e91bf17e440348db8bea0c7a454c3c70baa22a40908041101a10ec32288c89197074c19348c38bce40b245cc9ab0dda153a45bc437264122be7e7911f263522760378dc8913710d4219800726051d462198fa90c921d4244cc1812111224e1d28365213a321a448c3f10c551fa609687e89113171c302486b8b7604140e3925290cb1fec3c2916d07f1218e165910490c34554928485f8f562f7242ec3c70c55216e2e489ae8a33171428c43ed87da18aa42bc5f3229d2156036836702b114f61da8ffa8a7714ec2bd853c90a705cc972811e873b0e74444484f990e48745c8403980724a9408d483b89823ea2411c5dd0bbe2a3a403c3e70776174418d48019e4e157474b41f583ea36ec0f58eb083eb07a40fa8d9e8fdf3a8c1008ed68f3700fc866478b842a0a823c1c38b1ebd1df62f4851521411dee3bd8103020e28d23bdca1f020a2c7a140c68705011d863218689003d000e00188da8177000c05d431b80060c6a18fc003063d1d2e00188c28dcb) (ReplayFast.packedGroup 6 0x23de09a86c90685238605190e1168d237616481032595212e08389950bfd1e163d088548cb716d432d471d820e17fc172878510951afe8d587ab0fe649d207ac0f50d32279c3b88a070d630a7c1c584e70e1e23da34cc9e70ee628120d2c6b10ee21dcc5de40f581ea4a742fd81a5153e1ac20d2c0f5253a1dc43b98bbd0e4219648d0829f16b62a6c583838f07960abc5ed8aa51e7e2cd43f883a1256d03d60d280f50a4217ec47986b10be219648d0870f053e139c2b6838b07020e341c7866d20061a6400f88dd0d191a66378872f0c761904161825889d71afc38e41a58ee61dc407a88f3177a196434c84eb03491a6632c8991034903d634c80f50bf6238492a86b091c317ec54f46b196fe1db45be4699954603d4530910325261a643b685dd16fa2c645b88b6b14ae31dc8b886db0d26041c2ff8843102e209c257853916ca147480f46998cb22dfa07ac7710ee603d447086b109d71dcc3b88bcb1f4a0ef43b98f7d23a20a7c2738b0715362a1c12884eb01161a62470c5ef1f4a19645de8a13149216444704bcba3a22ef2358d227034a2ebc54e8ba714a2177c28386b0834b3df4387829f09ce0e2c0d288f7924a23dc48641a5949e2c1c5d28a9b055e069207ac0f5154526463908f7d17c20a7c27385b307961ae432e8b07166a2a6c1578bdb07424b0a07ac7730ee217ec0d581610cb22cdc5d78bbd0e7e175452b892518ee45c4460869d13222c2407a83ef18620a0c48b874f02660b524c8c10706ca0e8415783cf13220fe45ca87f519261e849324b3f8a42025a59dcb3f167a105459d4bc9890200dc24441b792ba06da5e2c13d026a0282552c5ef1f4a1c3c5e28767071a0e2c1de8be104a2287c0e08699154a3cf25e1d0230ed129264b58bf890a310cc324885093031114450442b8df610aa4b2c5210ada0194816476b8a0e28fa0d8c76b0361013e2d685f302c229248b48521250e26044b2804f076125963898964977f444c12d45339cce14cc775426f842a09ba5dac61b0c1e1c4c37e872e93b700ec80249b1936227ac81c89d8936b06d4050495d82c64822216c3c50dd610b2248c35712b910be21781c30c9d028624880a10029144628889b50206276a5d8d11322c2097a5d5c489090618fc21d4b9784320972130c741042a0982481c44520b2472c481848896ab36e476a81f11dc52be612e825b007e1b22570c05d1f112a963a0824b07e20b0a54fc65903512a1e2838a6a94f704f409a801494d71dcc5d24a618a0e2daa52bc5d50e261b4a412c825217128d616a861b2075218e1b68862944f164487e4a1f8d4a1a7c00f44918922005213cd15104f128668668fab090d13562688bbf09a928461898729061527168a4889686071cbc1818736935b45bc35442f580020bd234cc38d03820b0c12b41f99b9607e434c8f0c8f7f1b1c04d87be93570f7457049a9827202cc364808889db06d429484ed26011b862c885290dc1260e81989830d8d26967d78033090d268e33f8681003d268696486d2933b149c2b849979f5643fc2a5498385aa45ba4c0c68d091d259629083b111ea10ae2158ef289231b2424849638e661cdc31e868292bf4b6c00f493fa0d2121c951482581461f1e01981208f8b047c00a809d02411efe10c825e8f4738fc980474b813a26022bac2d104e5113e2d785b1150d0c6e54e82438eda2a6a0b2c727090d039e364839e81a3281c3b68a04814b1e8c0ac409f90be14ec05292eb14024a7400480d10bf6250c3a5809f176a2ea42ee82ee81a3002452540a590be2494052853a813f292c0488b9e8033004c003811e801314ec0cf896510be175450080090242022c0889191013e250c4b184cd12be2a4c03680d100322c02068cbdb01721f1a04fc85f0a7617548c88c770c8628040cf8111013e0024090815f07761cfc068895f127e02a412183e3001e0a740b28965152a02dc045885f0a76280497587bf108e1e6403680e682cb0f8c18d40d190be31dc29d85d5232228040cf8111013e0024090808b12ca0eec97580d1152a113c1f184050e5a20944238ef10f320594076444f8222022c54985751601034642f88db0a7502961f38922813f2594500853b033e04440688a9510be17548c880090242093c15f808b25d634dc00c8ad10f8a209200cc53b10be280428089430032027c05d80a5089e19fc2238d0f0909034629d885f0baa0ff418d4009932e14ec00483e302e6067c4b2885f0baa057c1dd8a0125d6474463b9121133a257c83c80d1080a1cb47558db1040a3bc2068c6e32322190c1dd912125d60f8c39f840313061a6c05d89a1138a0e7c7cf8fe701a12686091819503b203cc1a78047023d260e36d8111152a1a4c07f89430f7e260c4218817104e2e7c5d48ad10126497425a499d8576085424e49978a7600241f1885f0baa0c6a004c0ff0a76067c4b2885f140200241f383e102222a548e88a93166237cc5a94825975216bc2ff47bf930617fa004c53b12ca217c3df8009104900662848b8e801317540af83bb0e7e4bac8e8919101761a8463b869b0032047c0048047043e0e7c892836f1339006600c80f322352096500853b033e1efc4b2811115262b445cf80e916011efe42f88250f7d26567e488549217043448580aa81a307d46d48dfd01a238ca4a1c94317611efe29d896510be)) (q (ReplayFast.packedGroup 6 0x1520b2d22d1b61026e2ef865117b501e6815840880ab3ab43da888b1b31000e02a85bd01ea000c2e980a906e20edc03c840f20b60e348a48ce704ae1a7c18488f50e6501e60018055160a03d41b887bd1f4a0edc03c8513151501e607a805507fa000c2de810b0c122c141b881990f7a24440af83b700fa01b403c87170c2a3ec45e29055051e0d0c5eb889f04062fba03cc09b0a0203d4036807d054616f407f819902ce01e405b918d0dc216bc07587970f321e8442381590bfe0d842ee85df14e5026e2e980a921624584873407980fa12342de85d30152057c0de80a12346404441e915918923c4c1248ea480ab000c07a8371122218241db85ef00f2103c298838d059e11148f3805502e605dc12e8647093a026c43a8739130211fc03681af1b61015607a8609000624443de8371033201e4298840f071a0b3c222838b241a452421d83b7061e109c0f7900b180601540b241efa3ce07bc85c8497055a1e36583876d1611125e7338ee502963a220f7cde700da380c0f78da8884f11142f7817f0c8e164443a8bd4859f17ec28d932700fa01b48f18daf1b72091e0f78da680f303d415180030f7a0dc40cc8fa51222057c30483b70bf60ff42138079048e05cc5f982f90e2e1c4c5e887390d02268c10c849305ea1efc82c9099127d091e87087bd02be451421d824700ba21d4805871711ee05fa123d14502be324c5ea92c911ea16448b7817f048e093c18882cf0e4e09f203cc0b7173a17ec28d9327249a01e40368dc101d61e6442385ff0bba177c4118a89082a2a12213c0f50c120ff415180030f7a2e741b881991222057c1db8427092e14043c6808b048e05cc18582cb23ce24fc03580ed0f32211c2ff85dd0bbe2a7249fc06d10ff07d46d4478d888a17bc07a800306e23e940af83b70bf61e345f982f90e72268c10c828105ea097a3c6c0f500060dc40cc83b702fe164480f8bd50e2e408c85c8d2b06c216ca370c06d1146482c57e4497888a17bc4c7400381ea000c05485bd09aa125a364c64b11e913561db8bd2892f03d41db815f000602a426a85bd03322f2c24b44d59386238c26a449781ea000c2de85d30152057c4c384970d9201f471e46c9930e100c29244d58e860e6c0008a1f04bd125e24685ef10921b3c7898a1f0d4a238c37e41bd930e12342f784d509ee417c2d1844b1815022629083b707f61ca40de899080bf086400a84970111000e07a83b700be49ac0cc85ef02be000c21384450d9208541f188a7150e407c5ea80610e56408c85c8f7909d21222364c5ef084e111400180f500be06641db926b10ea23bc8708c9317aa453c08f8bd10dc2402c02a86c91432469c6f346c98e562fd2329c489090601c421d44278bf6146c36442119ce237240a48e92800703d41db805f24d617bc0af85fb10fe146c001821507c60ce454388d917a9000e2f785fb10fe146c22292db02be03d430482110a42173c471914f1816064424984950006268c4af8057084e121a108c5ef0bf621fc28d844500be057c07a8609076e0844202838d0c8e028c0bd878d1c7e026c80886528f1b0edc20283910bde111496d806117aa16ac86984931432268c4af878d2281191e323825d05021aa2108c5ef0bf621fc28d844525b603d41db805f24d606640af860907f608440518bf70a521b5c71f874b22de40444ca89a3087623d449f4bf7a14a17ec28d8445203e2f5439590b917eb2864768487f81ea017c0cc85ef02be182443f86c9088a263e3748bf709f23e8c3898c0a90ff0edc93585ef042a0f8c19c8a871eea2364033887e8d934c9c11dc07d00da372202fc0f50bf6017c28d84450576057c30483b703320ff42018a4d0042263c36488750476303a526c4450bde14848a7901f12a229324c7c4450bde057c0108211047605ec543930100c2407c60589510322169c12542118bde111496d815f042205fc00c912b1f1245bc98092c90d8e38fa108c4450bde164491a8061131e407a02fc211047603d415d815f076e06641fe840317ea402c226805f00ba1554607ca8726012fd6108817b01ea100c1fe824704760aec2f7815f0c120edc60387170e262a1c60584f9088a2fd2605c68d0d8d2fd68cb807d1e0a3a92108c21101ea0aec1db819907fa100c364c15f0d9214842e78bf102fe1c5c8bf8a4d919a2fd2364d0e111de057c5e586e102fe16545f88717133629341cf9301089a1b225f8c7330e6e18f45f8421181ea100c1fe82bb02be18241db8c070e2e1c4c3849197131e08448638071119a05fc39c907922423a92603c7330e6e1ba431e86830cc6186c10841af835e36a2601d00b00ba2fee226857297ef16442228bd5203e21f438b8a4c91ef165451388f714992ec647a87369517174c05490b1184a439c34f823d176223d44d1873691ef3ec454588f685f31bcc17c8bf5a2de23d25f9c5ef1f4a1ccc39b86f305f22fc48b785a1003e268c225866324792fc62f787370ada407c225868297bf164451391470ad92f4e10a82bb114e2f3e12b86472219008638b8020979723bc870811e8c8f0974323825680431ccc39b863d0dfa186c01090a911a12d1e3679096931f1efc808898f0d8d2a9620180f4950f168c36b839e811300543a580888a4f149c36b916f003d29262838afa932b004c02b805b0ae6264647a899b22dd) (ReplayFast.packedGroup 6 0xedc027807d01d60342027c5fb011a03d41fe84030bde0edc364929d009e03ac2fd93270a360802027c08d049208e4027875322e22fe4139800b00d2068a364c0f50c1219ba218d0a9086107967bd81e48cdf000c06846518e8a4a5a323c9f525d645722ebc71b255914ce22288110a6515367d38c5904b114ce22285ef230e04d47d18c0a89df16f40548bce89d31cfc8b885d509d1013e39f82490472013c11f44e9801e25aa027c04f0ea5123e1f088e6836f17bc27781b6848f0aec10a83b7048d00960138025085f1a4c3c444298af22bdc499844e873b16d417740778a4200dc1ce8076806f00dc019854c873b015c02d914e826b111443e40898e9605cc09a88d48043408c0088088800703d41db85fb0006008410a82bb24d63f1c0d14247883a276c12c4069a5c64492010c0f500420edc12380030bf6068c03480f5076e05ac010926b23ce0dc494e86090bf605841f284290a36407c14785910dae464412081ed873a3aac76781ed1de110a60b084290da610bc0c68a2682d71c240b5442f8bde065c8638133130510a62f792c9089606347d1806080d303d41db802100d2091e2fd800324f5081e5aa9243040e091a11dc5270e71039e5c9876d1729029e1cf8a87133615c2034c0030bf601a40d14089a54a04fa034c5ef047603d41db802124d6479c1b8860902c20f940348445014e14848a7901f026606344c88089202248d2053c23b004203d41db926b23ce01a428983e502c217bc1b880030c1217ec08e85d701ce137c0c680c90186324c96a80150e521cac053899081cf03d41b88003023a17bc01083b724d6479c11d8069088a4b6c28983e502c218242fd8197026604e416a916f13462ed4363895f0322169c83480e70e52029e0e1842903ee0e742998ef480d303d41f285fb0a3601f403480a70bde13a4272818d091e4b6c9648fcd0ae6287c00f89b50e521cac21740a78bde065c09989b5014e38f211dc0f50042000c2fd823b034611141b883b724d60f94323423b81ea0edc010926b23ce01f411d850915e6331c5a446478c8e1cac14746478902122401b91ea82d71c4c394816a8b2b1a744d145278902077c24444c591ea0ec439944258e6e1b2439c42019d8208046dc81eb1da90806100933483eb21fc0fa87ee85f31db45d240498e260122147c6810cfe407c2d2852683bf00dc987404f85ee0e7a010c02100063afa010c0f5076e05842f983e5154a0084075804e82d725ac3a940eb888a4b6c075867f0da625ac2c887530e4e2fc2075c9250e6e1ce438b871311ea1bbc8b7852712a22f52027c0030042013c07a83e5076e2a942f98161054617ec22292db01d6268c3a2849322de0be40ef8521149a215c82891c50dea0b34092828f10fa140423c91bd0aa226a407f808b00da03b43ca87970f561e840b5815106c2228a17cc493043247ac23f8031006a3ef482c41df8be6008422292db01d6268c3a2816103be144c4c391cb031a10945ea859109d9077e07a85f3004203ac22292db1346124c0ef83b707ca05848b787450d022a9400185fb0bae25742d5806d05f21c5c4c8856703f606fc43f42f980da17cc22292db0e661bf417b887e83bf19bc82a897681d7008455280f507ca05841db873901d61bd452640eb8042111407a8003154a077c1f291eb006e1204280806b0e721b6c39b92170e2e013c151860905f202dc0c680eb17aa1e543cc851d104e211c0fb8eb70a7217fc1b081050bba28a217cc0f5154a00840ef83e5076e47ac01a80310e6e1c4c3048445006e120428987bf0e72485c38b85f325b613fc249876112be4c1475b836706c22c3a0fbcf091759077e39b92170e261ce422285f302c2121c244807b0a261d142498545223a3a92010c0f507ca0edc55285fb00424a7428d892503be3c143418c07031a4b220efc9250e7e17cc0b087370e7240ac38b871311ea1bbc4b5821922de149c54b8ff512a213cc980402181ea01f455283e502c20edc010852111c62fc48e281df1e0a233439c86f51322002c0e68ea480432a9407a83e503ee218c01041f781ea2a9400185fb23ce0be40c692c903ee127678286830c7a1cca0fbc07d00da36ec6e681f71b510be603e83e50be6065c17c8f050e66301c5f8863d0a3620f42b2921285f30f942f9819723ce01a40b086090e6e1c4c2b5856705f216542d38c0b09fd0be61f285f3032e1cdc2b3856b0e2640ac39c8161076e1274379889705f223d417b8493050216ac27b8cb3098a175a24ed02b0e721cdc1f285f3032e04cc0b0811d00f2266c07381c30c92092c0224427a5c2235a204c3ad14410c3e15d8215076e454c20e43098c1e202a073c3b707ca1f0c09982d501cd0b3e30d8682851f06340d1425da20e15ca101c1631f4107be84d85aa837b2a1c2d541af9ef6401c2b9417780224192001c0f500064bac94e8c770baa22a48b88a570dc61b4c34e81771346112424388250ae505de07a8003076e05dc9358c770dc6295c8b8929d23a206640af81af042a0f8c1398a8705aa17bc07b8570835f01f499385fb0a36479c47091510fd905de00180f522e21a742ea86d318ee1b8c94e91d125d61cfc0af83fd0e9e093c090801901e61f140bb89a3089226920bbc0f5000647449759171049e048494e819905762f2c2018a570bf6146c603405580da))) (q (q (ReplayFast.packedGroup 6 0x3bc37586e3101244ac4be46558006271c07480d107764bac39f83e30bf61c5c1b792ef04fe02340d184e9073e45c489782c701de1974343865513be27fc1d481bb06ce1c7232ac92113b9191e7dc926a8bfb294c34b8a9a8b07212c56645818bbe14045038189264d14e653e8771153912d608286d6889f177c32a44299082210c07acf3f0f563f7c28740e981ea182407442ef8a0e2752074c0e915f603a407a82ef16124bac2d885dd15fa000c4ea8aa70a0e090c2ff80931436210c8b88c7723a2205c41386930db62b7425a810724b90bbe3c680e981d217f407a82ef0a7a4bac0cc84290c8d0bbe07485fd0af203d48b48199089e24cc8ae40e981ea182407442438a0e02440b5c105073a09b42c185810f5e1eb440c8829096a0bbc29c40e984862e9c3b080f504861b8400183390e3603a4975816b0b16084c5ff83af070e2ebc3d6865b0d2604144148581234a4c7238dc00302d60ce404d8a550332285c11c871b236d1d861218a068e371e540e787ab0d2609b48c885cd159d1b861218ba70006090c07a80d102d61b8454e8ad90e361d3e0cc8a508e37084c1c386e98d2e2ef2370c0e915b11b5e09489a68b1729440cc8a9c85df1a4c2c5424381ea1cf43b685dd07ba090c0018ba513ee2b1c39f83bb25d60aa41098b9b05de2a240b083e50be6066451f83af070e115c32d8693058e14049939191073e11142ca813485df000c56385dd05de2d3c15f92ee8d93060475f445782b61ec479041d183a218ca177d2eb1736479432a87b716561eac8e88623147d090e07a82430006177415f82ef07ca066497592ef081e19bc28389c713c226dc22b89dc8cdf19bc5238a21109626da337c66f03e2195c557466f96a22cb422b8acc85df000c15f80f504860f742ee875b25d64bbc33786c90a020bbc22290e110ea48ac3298c928d930afc97792eb1d7e47442d98935137e1ac6546884b14c519be2ee93270bfe210442188471e7e1eac3cc850f23ca26fc64c8a528487000c3b6875b01a22b5c07482430eb60344283876d15ae066432fcc99149e3fc43ca41ff83fe253a31bc361119516560438f331a1114f629e91688b171b6c98e456f990e2aaa227c44f25d6273229ed2eb244d10261d984088a671b8c00f450f91462ffc5594503936e2ffc4e34239957626ec04a89ca82d70aa456c40f581ea08e40b58a6a89df0f0c27741cb8bce072a07ac49901e9013e819804e860b0eac46e42f5860a0bd2192c161064913a61f0853c867b06947ea4233867a08ca04fc003013d10c615d910a84cb17bc132442f8c9222ea213c35722d50ff62f48c10870f0ebc416428f8b6a17fa0b5c0f504721dc45d386b10e4205ac14f8659158e2d3c63b838115120e8c1af8129147e24048278b9a81eb03d428182390ee21dcc1478af3172a2e4c1e786b10e4205ac55f8b4918ee0a9c1af8c5f146d0a3e11c80f50a020a3c3b883398a0e281a177d1870a6619ac374428f8bde111496d870f192641a437490591206017435c89a3217d08e611c80f483130f7c0c4423f8206410a0c4c4450bde3cfc4408189030e02dc09291871f461ad49018576847329844f3420d8b6216bc5cd40f581ea2a8a0b5c6eb0c6d03d607a8659034903d607a865902d61dc4584416b8cb203d42fd8771000605ac09d8717192608320b5c16b140d083662782c10a363bba07ac0f515dd07c62d881f081eb440c8b88c770c860f1c2ea80f50e7e17cc0b085fb05821ab450984930d0e1a2c55c81910b5606340c98a870e2e324c28d8eef0552334a103ca510cbe2eba100c5dd03f30ebc32d41f1812a0bba0f2c105162d073e2d887950f32205c42384b50b0617fa0b5c00302d6073c2fd8a9f03ca2dac2d88b7f0e7a26ac55c8aef168a024c10981ab22e231dc34986ef16320b241d4858a83cb17ec54f81a48037006c0d5416b800605ac2fd8a9f15d206943b88ad9174e2c245ae809306be30fc62f87f3131229420e7caef05522ae20dbcfa50de6007a0b5cc4f056a2a9a01dc1cf007e00ec090403180621f1a027d0110dc9000e2fd80f5009e000c15d83b707c6101410a84ef084e068a001c0f5009e0aec1db926b01ea013c2fd816b019a068c06585ef011a0aec1db83e3080a08541b88a87036e000c30e8f7903c641dc30786190aee1aa47c58272800703d4001804f076e0f8c2fd81a31efa023410a86c309d203420dbc3e3057608541db841d041a0964051817b036e4a140e6416b809e17bc07a85fb011a0aec1db83e3080a085425b83390d860f8c1b88a871f8241dc2b740eb804e10bc1c340699ef60794980404f81ea013c8f383e10a1e17ec0468003076e0dbc034816b253a2494075807d11fe4c9c28d89ef0f8207e2075c5ef01d505ae02791e70e4219ba034c5ef11c610c2027c0f5076e013c93585fb00061b2494e892500d207c40b5840524f60f9452b91f5192505ae0f880f5076e000c02785fb011a1b2494e892500d249ac1b883fb02d626541478ec903d907c62f780f5076e000c02785fb0d924a744928069088a4b6c0f8927b15ca16548b841f181ea0edc001804f0d924a744928069088a4bac935837107f605ac1478487223a07b2034d2eb0bf601f4993851b0fda081c1b8910d047e00ec09085111cba36140f88e64809f17ec04680f507fa100c2f786090006) (ReplayFast.packedGroup 6 0xa8c139831101e6046c003805103ba065c05b81d30a0e48142ff41d393aa27841b081d32451126e2ed85b10936141c2878a211096291a287c5070b62090c32b83788937176c2d889b7140e27744fe873d237e195c177c7a909361eb2149c18503320bbc0c280e905261abc42f850f0a0e02c44db89c70ffe025470a450f9812176c2d885ff108621143d587a10a1e13a4281429385de06141f280e90bf624bc2c18507136e2814835892313c204b4149836113ba25c41b892228b0717ec0748185125e176c1778c010dfe16c42ff8841108621143ef87ab0f4230242c1812d09d226dc32b836113ba232c48889d48b0727845ad8bdd11450bbe38e80e9127a176c38d82ef0b6217fc42187ab17fe196a177c71b01d224f42ed85b1076e034428385ff0122210c423884500da1eac3cc87a101da2f7427482a324d62d6a0c2c1851d7e0bbc46d8a7d030a3afc17788db22e231dc32185d502be03a42c186ad0d121a1c3a08b75025617d488b87630b560f2c37f851d1831160e0c28ebf12f20bbe0c28ebf05de29f40748539025616c48358b4507ae082c25bc5070d310bbe07482ef1526176c2d889bf0a0e17fc42287a109d241ac53742ef8bbe16c407485fb125e04ac2c185f51efa41ac70c82ef0b6612dc37f86b186c21ee43f188ca8b0704ac10583d70b0341ac2d9456f9efa2b7229cc93b16ed12de7ef8c0d07b62ab20c2cebf030a12dc5bf833901d215bc0048c770db62a542d885ff1086211c413879923a24bac2d885830b024b4435844b781d215bc75f800918ee1b6c1e385d50b6212dc29c876512021ec225bc0e90ade002463b86db152a16c425b850725d626fc39e815d0eca1edc41389fd0a3e458c3f544b798ee1b6c3c791d125d61e520c2c56f1d7e03a454a85b10012061428384b7140d1ec650987b716e22c6441392d0896f31dc36d89bf23a223cc1ef89dd13fa0a760838940830b31dc36d85d50f6206144798a1316e612dc58d41858f6231dc36d85ff1082210c79f8827030a47444798a6525a22a3a0c2d17118ee190c36d8c0d030a0f2c1ed80b723a223cc37187b50576085414e47b595fe4b4456f47b198ee1b6c3c791d111e61e5653184b715191e3e09583df04151e265d48a4b048628023b0c103229915be0748a950ade1c742d885ff108e1e640688c990cb515be38e85fb067a3afc18d80e9127a04ac54a85b10bfe082c42283db07be1e8458482bb12220344323856e8e3b141c068471b94a21db452742b18dea0ac22c4c8330b121582370c12d0256299a36bc12d0e023d32358cc9913bd160e597858313fd160655885811395089e0958361044d126e414815b09350a561de816107d60db4165916717760c348b7914905ea048c14a4697825a0a4a337c5070bfe211432fc7a109d10a4e1ad8292864f0d7c19345cf855e28122c5c4130039154e1b58ea889ef4cb45d644b187aa13da1bec3bd0e821bbc5fc89250d3a243a158c5cf02fe12c42a941f985960fac0b08273042e0ef48b781f8852b24dc3c741e187420ac40dd829506fa0b920dfcce306da1a2c7cb904c826f080c08f413187d60db41659149077a05848b78123221204c409b81251f6201b40a980ff22ce0c2c37a88b1037e078467145838a0e16c464c858190962b3a2b7c19900da13a45398b11025625b227bc361126113a6096848e896f041c81e44298c2a18cc0318140873312dc30e824703b225aa1bcd2eb165907e61b686ef22922eec0918379221103d636d91a881d303d407491a103f21dc45d341f981ea2dac07a80e9085218245d3800307c617743b68ac7174a4bac0cc8b9b016228fc1cc81f8891f01b41b08156873317cc2809327019a0e64222918711924b6c5e486bd134510a607a85fb085217743b68ba5151227dc975920f17360834595810710962154280932703121e72214c60901ea2e9a1cecc870c462ca20b5c56f141d03d6074816b0a0e03d48d081358caa279a07ac16b0a0e140407a85f302c203a499380cd1efa111409a918701a23e8c27b86c3077606c42b6416b81d203d41f781610bf605ac00181910e7e30c497081ab026631dc8b883c70dd61bbc37180ef224a20220c8c659067905ae07a818101d2000c7be8199073a4bac0c8823902d5064607480f5073a4bac0cc92e1019a000c2d885fb0bba19bc5fc83710dde284c2c98b4303210e76001819901623df435780d10cb6024c1ce86e91c290e763b6865e82d716c42c5816b175d07c62ee89fd03e226da1a8c56b0e5d09fe50a8f9d073a2b320ffc8e3076103d607491a10bf606a407a85b10bf60c6c975920f137e141c54e85dd0d6103d60748f7d0bf603d40d441cf95b21dc455c40f58b02000c07a85070bbe16c421485fe81eb03a407a92eb0e7e160428385df000616c42fd871706de4bbc13f808d034613a48b8869303fe024c28381cf193107fe2c18aae81eb160428385df0006196c0ff8c990bbe1e4c07a879483ff000c32d80930d5e141c2d880e90bf61c5c1b7864704fe0a8c64c81ff0f2a039c3d5887b17fe1ccc39b86db0d0219fc1a88a4f02be0ee4247821d003d196e7c98ad88b0317ec2c081a88cab1dc450345818bbe000c06886550a024c9c2c085ef088a1ea4281917101de42b432e4655800603a406883bb0e7e0f8c2d886551d7e057c8b88c7723a2)) (q (ReplayFast.packedGroup 6 0xfcc401839f044a1c1404380b4844b03e468d86210a5503d607a8225037e14bc3a7876d0332293a112c1bf037306942e8856081eb06fc29780f482630aa429940f581a20e1c1ee85fb034a0dc41f283b5091a101415180f5013e24bc32d91b50aea1ea428487cf044a039a07ac1a5076a0f941b8840505461db41ee873d0b6a03d41d78213236a023c22b87af0f5a0b1c3e58829045e06e4186830b0db61bd407f91a9175903d60d283b507ca0dc4202876d0bba16d432d81310f3a1e7c3d0882f104e21142ff85010a12039c2bf8bad045a03d22bfcd0d049e3f82098c13109d22d6a1c3c52f01a20e1c04f8947034915d68da87af0f32023c2da887701da02dc037898701cd0e1e2468386805f041428f91a90a6e1d240178775107220121c3c5db0b6a06941b883e5076a101415185750cb6084c8da83870f5a1eac3498829108617fc2808509177a039c3a48d0d24822eba2bacbbd0bb616d41d985750f3e1e843d5884517da49442ff808b175e14042848fe101cd15d6274813116b903d65d68ad716b6041407a82948ac3284c0d2453d948a06aa112c987044a23b229cc109148a06fa299c213070d143e3b98b0684d31dcc59a401b80360fd42fd84d90ee2302459b852f037d006e3b9801b140a27741e086ef0caa31dc51e810880371dcc1fa85fb04d22cd43b8801b166d09a6134833d8dde284c63b85d1021109a61fa81610bf6046c5ad8b07079a0abc19e819118021d042fc892f0dfe176c134851d0a3e21bc5d6426986be04b42b088370ff61f9c602426782ba04a4495818304d2099c3f044d998120cf225bc2c907aa4b3426c449b87a21b7a247d3151b91105e0208436862701940a042e99e0e39d40a78dd085cb19ac00f42b180a21aca121c5cd056108b62f086d6819f479474680ce82ab040c0aa822d04fd08c6290854e845b090c3ce42258d6a0c4a0adc3cd07460fe43f9815b02060b243eb87ab02da05a417282e90afe08b41128230880f1254464439d8fe21614581439986ca3d440f8403b878e17548ba803a867315cc51386e51ee50c7e1f8897b0b1e466c3b386bb13090c6649283c517c2249c486838b06323f4429987528633164434e896b0e9a261436c4313816e405a187c3c10c550be638582cb0dce41248b38bbb25ed06262f28188801f00a463c86430776171c39f83e30576085445380eb04e6003c0cf82f305060e6416a800b254e0c3a17ac51723950bbe26d856885630f143ac86f919a10a769088cd08513139414d421b842a0fa42ba420d819a22f20fec641062505ae3878be317b1046e08481bf01e60a245a78f7d03fa066454484cf0f721f8c0948afb0bea386437f8636821306fc07980e902122e7c51f85b520d607f408d83f318021bfc10683a5169e04b41af816b209e2cac3ab8b9a841b16d459e812d02d62c543ab837d16d22ad46468ad50c4507f65358b6a830b0d7c155906d0c6d05ae64387ad0f420a4c0c28b3c823738ac084c1bf01e603a40fe8ebf0bf2300418f88e50dfe16b40848a3b1366176c604876b188a086a084c1fd037e3afc2fc831f0b5a300437f88e501e6302414e811b1fba05ac3778bf906e2042431d873882d7176c0b587a90f5620bc42185ff1efa08345a7812d07aa213c6468b28853b03a407985fb013e28044a18ac306321c8c8da41fd837e3df40df8ebf181207f475f85fb01d224bc8b481bf01e630245958b4f06b604b413f8a3e85270d6c13f4289a0d606fa13fc761190d090e2bd87868437288c1218a38841b29244e84207a5f2333c0a041bf81e62e9c07981bf0ee22daa0dfc207033203a4079827f037e2e7c975853d0bba2d3c51f8b9b025a1c040828f4d106220dc3c087ab0f4e211413681530bfe037c4fb41bf840e09fc1dd873f01e6066451f89f7041a06fc595420da5d62e6c08291bf03f31e143d641bf83f21bbc0df8bf8840f09fc0798ebf040e31dc97591d115121b6c5cd820d04362caa103c2071d7d09fe07982f884931ee43d0848e84370f7c14e420781d200220eed1d3091d074e17a821b002905ae1ce816a81e703a42d880f307ea1dcc10381dd03a6300452286ff176630242ed85b306be04b412485ff1082210c42287df105e205c3d087fd1e9a15840aa8b35175a161c28e80ff077e0ac2124ca45096d090e0968f4c840f1dc41fa85fb12d20cf410385d5078e31dc50989010db62cdc5d78107067240f2103c5db07ea17ec19e87710b6229441218b370eae0ce410342438ee2176c19c865683e30d941d083f883bb03cc1fa910283a703cc1fa8aa2832f0e8c1e78416830b0d9420340f381d20614079819703ba29142ea83c718ee25a450989010db62c645b8810703a640f20eec0e901e614e40cb81670bf60cf40c28c091146176c2d8866f0d31074e28389e6832f440c079c185033203a40c2829301e6046c60086ff0bf223942d88c09032e292c52389b71146176c2838f36832f16c40cb85db03a627f428189e10f5204b44178f4c832f16c450082431751046e1f2892681e703a414980f325d616c408d85db032e26dc50a85071f3a0a220cbc5db0b62065c0e9c5070bfe19f413f41978bb616c44e38a0713fa140c0f8873d05dd046e2d8878881e703a41498185013e176c1f281610b624bac24d891103f20dc450986ef17f2103c2c7823d0492) (q (ReplayFast.packedGroup 6 0x5741f38a050e7606e43bc837d06de3efc38886470d6a0a8c13b4457937e182450089b708ae0eec97589fd19ee0b7c4f086db2039115e4ea89bf0c1228044e3821307b60ea4502873b037241ac4f041b982ba06e212cc8df0a71085e12c825b0c9e085c01e84c3015910c616481dd825a0774258436387420d8c648442b87421b02211c3a903760d9c176440f80064312200c88510e10f960018b1884d309a458c437f92fe2d121beca6f06fa228a149c5b505250df65ad83db025608fa1accb070d2e286a19ec6dd05bd0c362da829316a107960f282dd8206041c517422b99ae04bc0ae83a104560d5c16482dc852704b414943078b5e2502167c079059e1bf214ec393053906c62cd81b0854b0f5415242e38b76490208bc6fb022d086e0b1821a84df058413740f3893203ca16ec3d512550a46429811c851f16bc425427582c213b2129c58f17bd06c62c981b08493132c48542458b3e1d8a120c3bb01761a847e9869b0cfe2ec20fdc0ff208505f60dd82b302f9074e1d481bb03a507de266812083a70d6495541b985920dfc66b41ad847227ea0b2cba3093d023618390c8800702342fd8003035102360b2800305ae02342fd83e3086206b408d8627021106b621882bb048a068a07dc50901f5059619e811b067a0b5c04681651efa06920b2c16505ae0234001833d035a059c0e9888f0372228a0e9c165067a0efc16b808d07c60dc400181ad0ba6057c0dc81d30b6506e67be81b901a1074e16590410dee0b741868dff239d06e60948249099d06b67be831a82cb000c75f410f891a1002074c3d70481026e4c3828d11d9000e04d82d7011a043c48885fb00063334074410f85ae023404d83ef037e0df408d40e987de058410a83bd1af624440dc87410bf202d440f8c0106561a940e080710a564c1425f825e8137026c3ab80e9023503ee07d828e81d30b5c0468b590bf6026c07482d7011a043c0dc40e98b961d5c0b08521032210ac471865106e2131204dc2d7011a033404d80e90211026e04d816503320b120b2c2d7011a2d6429782d7011a1c6c0fb80d1020a196c03686230f5a1e8491881528137026c0e980e9a3a2046a04dc2d7011a0fbc207852f01360db40e98b0507de069434c8705016a3004494806d24da0a443958164813714bc16b808d03a609d404d83ef081e069438280b50d7630047e581ad00e2094c45280e883a70b5c04683ef081e440a08bc117038a36ca087cc31019a1bd41da8371021e074c93e81fb0a49074e1da83ef02c20b2c4ba850b061a2eec0e942538de6094c05a42a988ba3c8a13dcdd51b2a15746e3427585960fbc0b083bf0c2e410416e4245842a13ba0fdc5f71209074601a8f40828b0e4c1c28bba81d3014485c814500c62b92060cf1d0aba3a3a04dc3ef11d22c140608961119102360fd80e9044a006c0468531054617ec835833d0236155c0d18245063603441ed8c0d0172196c04d87bb04261bfc3e881d104e902360fd801b044a03a419e808d06360f6c60687b90f4203442748b5b0eda2d7204dc12b07b6259c60c81f70af6330c04d80e682171b2c6ca408d87ce103c19e811b0bf602340d1810b0e620afa085c5d307ce3f2c2ab810b07ce2512122c2cb06e245241f083b502be16f48b781231259042e2de810b0a561d042fa84fc832f0004122929081d303a419e885e81d30b8c0cb82250c12000c07483db0bbe0f9406891150172196c3dd821305521f4413d86b511da039c284895287cb14bc07442e3832e006c074852f0c120c6a152c213054a45da120c5af1269026e284809a845f0db49384197844a006c0cb8b750ee60cf45d9419781d206e429787410e420a7c1c783cb138608bc120877316b6065c5278bad0bbe0d7c25a41978bbe0d7c0948c21134e3cfc07f87f10b7a065c56b42418a5e08bc0dc829f09ce1c845a286b50796133c3dd87d10006279c4e08ab90172405a117ca7d0ee62a6a112cadd03f6006c19e85fb0f1a296c0d1860913aa160458084cf0cbe1ee20fdc01b154500be17184f4803700bc56e802f003606fc297878c8037006c0cc81090036066412081fa81f720d48da401b805e006c577408781e62caa017c08713ba00bc04380fb180217e404f86ff22f22c3c1b0812d09d2474c465402f810e2774043801b01f60f941f9829f0bf21d6c2fd8109059a108c403892f14422abc2da85db0932084c299808f075e46d434987af0f5a1eac3cc87cb1052210c112822f0bfe1404591802f091a34345964423810e006c88183e583322c6207dc08701f60c941c3d29d037d03ee00d808716320f940b083870e7e0eec0df80bb0ba2186c21185f7091a144c22385ab120a165415f839f25de03ea211c08713ba0b34591806f057e0f7603e8db0870f021c192cb370eda2cd2112c22523650b361548aae844b14244ee41e79aea079a07ac6f304a1021e0438199044a03d408482418bf20fcc1b889191c32108c38689231e0a287c8a49145260a0b341928ff8844b03d404381fb876a0fcc1b88c9e810f03d42fd81ab0bf20fcc3a085fb148a064426c892310d2021c0fd811a810f291408d86f3010e0c9408a855083f70efc0b08b05091a174c05485bd0e6216ac0858803036a14ac0fd839f0c2649f490390191892135c120823d1b79021e2fc848d02c21d042e985ab077e) (ReplayFast.packedGroup 6 0x4b2459585b7082a11a440988270a6a1b6c3978c7721ae11bc78d8b3482ff000c59989930109053e00181cf166e2dec3dc87a10f761e640428b330b92067c58c85e70c0a14044ee806d02ae054c07f8003166617243b78b35078e0fdc38f4085800627740e78b3707be179459985c902be0604598812b181a1eec3dc87990f421e040e98b190ede2cd439f83c722e231dc48086430dc62cb44b3851f045a157c37f875d161e07740fb8047201e05fc045808503fe2b7496f8873055e02e471b8e1d029e03920ffc3e906960b4464185471165021648983430d16065404241f7887a1bfc371834f065220020eec355194d074e001819f1665073e0018b33033e2c640e783c711220fb456e8b0f13ba005e1af812907a20abc05c8016839f27740018b33033e2c644698b0f06be04a459a83a707a2073c59891a115ba0abc05c8322839f000c0e78b2d1666067c58c88d3161e0d7c59a83a707a2026c4b38add0dfe04ba0e7c0031666067c58c88d3161e0d7c59a83a7039e14b459841cf80062ccc2f585c90c0a1d040af870f17fa138445641c9970e2d7c3b78b84837f2e4c5bc8b64837703340d041b98106491a0d3c215257a3d6a0d2c5bf012205ba0d1c63b218106663a18745003d06264d7868112460f9c1f98fb682fb0e9c15583692381046e08d812e826b171c369412f87e244a208dc9732339044632881fe8213234437e40fb8986447a079c48f01e63cac2318f1481e7119c91b40e980062c3206fcdad1dc6037c70040e780062adc15989e481a3173c4eb40c78006280a05dc76f1539026e15783cf1a7633ba043c00302210136001811113c900ee05482eb0d4e107200dc8a313c22d148d58b4e801327f415a8acc800700ec001840f0011000e001801b00760132004c00900760f9200dc009007617ec0c0801b034a021c31890c4810f00ec00d8009163217ec0d291d1213d006e0018009007609a40c081088013000c0048087253a02ec0df40098136002401d8087018e006c0cc80d08037006c28480cd01ce2c8a068c0bb010e00ec5108379166e080455740c78076298a05dcf7d001200ec00d8a62810f002401d8325009b298c05a86c5003500260268009253a06fc00483190099002602686c918ee1bac37186db22e20344063809b00760de459b808707be02ec00485010a120a0c2468b2320b222d433f844701ce2cc441f8307090a03fc0fb400987be16bc074878f041616cc004812506de30ca073c5010a0e2cac05d86c314d903467be80c7813600ec1128bdb0f761f4405c804d057e4bbc55782a5161d01360c085fb018e013415d8215114e068c277811a809b00ec192809b0c12217c1128bdb01720ab43dd87b90fa21f8c026906b00762c3a063c03b064a034401d8325018e026c166893881a33df411240c780762aba04dc03b13b9013609780c6807700ec079804d039e0e1c0d2407386ca2192026c04d01e600ec0d281bf0d42088416b81c9044205f2026c03b01e604d201dc0f3009a026c01d81bf253a0664529803b009a03cc0df929d138e4bac566809b18ee1b6c2ef810715b20f7c1478855060e1404284879d0012062455f403b809a026c0cc8073075231dc36d92eb00762a340dd806d06ce041c0ac91c305d900ee026809b18ee1b6c0b3803b06de228c2678e8d03a500ee1b381bb05ae026c026822100763ac2039c0f3037e013497589fd020e16bc04d8c770db6108c1b387db10561e949688a01033226fc227807313c227bc1b782408137026c02692eb01e6039c0df80d1253a2b3442a85af0f3e1eac94c8a1481cf013497580d101360b5c08e83bb05ae088489781bb06ce0acc5dc8e5281a3040c04fc107148d026e02692eb077603cc16b89b70a2206fc8df929d0ba21eb44e387550fb21b6c211404d834e03cc0268199063501360798367034e06fc2ef804d0cb6027c2de80a9025603fc26a89a707b61e32026c0f306ce034403681bf034e174c1dc82d704420acc0dd80fb03720774280850901ce123445a809b0c1a20fc4c3804c81370f8c2028d9d013620fc02641dd85ae069c1dc80f3037e174c11080fb03760344159806d1d82077489c860c83bb0b5c07981bf0ba6088407d81bb06ce034403691391b3906e60c080f301a201b43c682bf0172366c9158e28834f03cc38d91bf0f5a1e8408180f310aa03420c8ca0b156904c62728676821f0d5c21540fba03644cc0bf40f381f603cc2fd853d021317ec05781a681f73df407985fb01f6064429d8c010dfe302434c8109021e0abc3f4837e821f03cc08485fb01e603ec0c8853b18121a642188b448213143c57740fb954603ce0798199181203ec04f81dd1efa042450d8431114504268df810303f103ee7be80f304b203cc60086ff18120664304885f03ba176c0dc873b021203ec1ac83d5052604b41ad8b91142a12dc2c487e481f7176c55988a315ce04c419e80fb0d260c340878b4883bb26dc14989e081e7182475f800902ce03cc83588a30592176c2fa8f7d1c321bfc48f81dd14b506e6527829316b5057602b814081e7182450085db137e057475f80f302560d9c4fb85bd015203fc26a89a707b627520aecf7d138e275410989bf07b60ea43048a010bb617ec22b8c0d0f6e209c0ae92eb18ee27f436d868482bb182450089bf07b630343dd87d10f6e))))) (q (q (q (ReplayFast.packedGroup 6 0x6040be81a08307079c18689e682fb079c4f380c71d7228148d0818313aa3cfc3f8817c822b031c75c8a0503ce279c1d3818114024c3409587b70f72205c3f181a11f6e0c944f0835f0622126c3b78cfb022a1bd4503808b0aa2436420984c321ba14044fb872f09661bfc3a4832703e63a62192c1e7064a279a188c0c71d7228144fe8a0103ce279c1e889670dfe0e9c1af87010936281c09781fb855627520f3c311024a031c0c081e703f60cf45038a0102862dec496850b11f21edc0cf86db13fa209c17189b68623079c50383df0bca0dc4063834306220d5e0cf89b68623031c75c8a05208603fc08289fd0dea0c442a887330e72042c326847d1df50d0e094812b13c223c450041fb8dfe04940c081e7140e0f7c2f280c71d72281419e8a010286259c4fe819f11f207ec4db433d83ce281c5bd87b70f560f7c2f280c71d7228140cf89b72086311c07f89fd06531bd48e34325848a281c186c0c70ede3ae4502424591a6031a0f3c229137e031c0cf89b7005a28141da8f7d13aa0f6c12289e10e420b2c1b58a010bc604ac82180ff03cd091611489bf018e2b0437f81290d620c32114c19d018d060e66b8a0107ae031c0948183016e08a450282451f4a2f6412880c7077e172438789af0f7a2f3439789ef115e27f44fb863b264509160638fa501ea2f62114c5c90bd631dc2758229048a1d8c2b18e3e86373e945ec870f0e6e1ccc31e8250861b335c3048a0086170abc57e8b0715ce124450d42ff85fe36c2183cdb11dda117c77841f79f522efa006ceb9001905960b28a53060e07dc1868ab9061607dc0cd81f7061a2ae402588d315b20f4c50a89c702060d8c3c287f4861b06740fb430782ca294c0fb830d03ee05945298307033a2ae2183c3070f561fcc55983cd074a328c4e3430795660f341d281f702ca294c568830715ae3ae4025831b025a0d7c0818b910fd205a43f289c701ba1e940a8430795220c1c191c10300950c1e54880ff15660f341d28ad1060e2b1c0828acd0dea32ec55f89c7025a0d7c97487a10fea324218dc6ff0e02300456c430782ce2f74281416595a207dc0428a1502ca2ae4183804b06462acc18d89c6864707dc185ceb906162b5a18dc3a503ee335c3db87ab141a2f34563416583ee0214183804b076a0dc418d83cb07be0f5c1ed840515b22acc0b28aa6863707dc042830700963ae456b837115a204ac50a85e30302410c0b780ff159a23e437a814306221ce4896810a810b07dc042819f1571021656889c703ee021456c88d31566005c191408583ee17241928acd010a0c6a192d1ad067d02161928a15025607dc1948ab9261a1ee43d0833d020e02144e392e906860d7c56c88d30b650d0e0fb8eb9067f1dbc56b433d8bc604ac28f8325142a0ca455c930d0f721e042af87a10f6e209c0fb862d02a60d9422c80850a6e3ae42dc8ad68653067c0fb432583ee059c183804b1d722b5c0b783df07b62b64191cf7d154d0c360cd8a148617234c35b4307942a0c1c56690390f523cfc1858ad119ee1d9455988d315b10c2e81c87a90756179c185812502522acc38b85710a3a0c3456b86dd0c5d0c362f383ab20721ea4185812502522acc38b85710a3a289c8378889061a1b6c317431b935e2afa186c72f08e6231c883430b9e7e2dec56c88d323422acc55382c906b63f7c2c2833e860f285408182d70b860c1c568852106162b641ef85e5061a410c45c8ad6861b049409488c30e2e2aca185c5210bce170c3878bd9053e2ff4456866d071e153c34683b0860f285408185e3060e2b644698df315650c1e09585e30302285408183df208615f456b41f9820607e454842ed8222153a0c3c5e507be2a640c3410f8252043c1ce842685d70d94083862c859b192c63542a581da3ce40b4410b82163a2a149c239011e290a147cad90dd22e9a13bc5fd151109a650a913f147d0966095812d14dd09061cb80010615089608885ef1e8640b44b28f8883ff0b2408192a0834b0c2486b404b83fe012c53181a5039f07fc0e78b350b8e012c531819b13ba28841128b2b0482096459642418096298c0ff89dd033628841128b2b23561ebc3cc8091039e2cd42e388f3155e0ad44a7824084b31ecc120c9af1645073e0ff804b14c6067458c89dd039e2c3c0258a6303fe0e9c1e6835f033628841128b2b23561dbc3d58b370fe60fe4157856e844b2f340ff41cf83fe234c59b804b14c606743b78b18834b067458c416f8bc604ac4a5404b82de0214025416f93ba021451081ff039e2cdc3a085eb005a2b047ed8b350cd610242e08f7d0d722b7405c82ad00da06940b78b2b0116171428a848d0c72309434980270c3d000e00192488447000c21f42138006274a105c00313c90806001877683ff000c59941f780062b4a0eec0031741074e00189ec839f021451081d3165a04140e787a91e7e1d945bd91e51662049458787172592324c1b7896283a7000c599808514424bac5e68b3516562f743d48f3f0eca2dec8f28b31024a2c3c38b88c2839f2a446ec8b3516564a74557814f875e088a042c003039e2cdc0a78b0f23ca1ee43d08b330b9202140cf8b1906be04a42f3860513ba145c9748b2282ff04447a1414f80062ccc04285c90bce181428089dd0e2e053c092906f118615c421e8b2d0a3a05fc591806f0a2a) (ReplayFast.packedGroup 6 0xb0c0bf822b007a07dc4e08eac84570b0c954822993d23ab2113c7c3183a17cc46c82a084270634132420b87860b6a0fdc07d1ae1000e001820b0556084a0f9d08f04bd079e2f3888883c3050c534810a83bb116c6e6418588ce0aa20c1cedb1dc215747414181870246ba0b7cefd1e02129470740bb81762a6a09ec24d135901fe0ee81151d722e9403f8b6b06e206045cf813d151204ac0428ba707be17840cf8a3f02de410c5cd80ff0dea23e42a88739028631cc085418180fe2dac0ee87dd010a2e9c0c18b4f07b206045d281dd022a01fc5b585e50252067c51f894d20862e6c07f8328830706045d28115010a2e9c03f8b6b03ba0dac0ce8a8907be17940cf8717147e185439981250dea410c0828b9a8303077475c8114827b077403f819d16d5045603f8b6b03ba0454092819d151204ac0948b9f169e04f45d281558b8e46442f3836f0e2e1554444818320dd04f60ee811500fe2dac092819d151204ac5cf85e702522d3c3a3836f0e2e1cdc4618a270ae208dc399863d0b4a4b1208ac04b010a2e9c03f8b6b03ba06740cf8a89147e0f7c2f28b7b075608fc3db8ba50f5649449758b9a810b01fc5b581dd033a077403f8b6b033e28fc56086ff005a2e945448085009642043d487df0c16234c5a7408583022a240ee807f16d62b041f3826306e218244698315173e2d3c8fe822680ff01fc02581dd1d722e9408a808515f6059c51f80c703ba066c4698155151101fe063808515f601fc5cf81dd02ce28fc1b283a101363dda042c085174e01fc5cf8167147e07743b78185174a2a2475c91ad00960bac5cd408580fe2e7c0b38a3f02be031c0ee874107e221745d283a7025e1bfc469819b169e2a241af87cd1332126c163804b056a3d24042407f80fe04f45d34155802e2d3a03fc07f02ce28fc8d6815480ff01fc5d28115027b07740b38a3f03362a2406388d323422d3c00b8afa80ff07745cd8167147e0fd40cd83c711523ae403f804b020e0784563869d027a0c645d341e183ba3ae40258365020e059c51f819b15120f442e480c7187e1fd44d787a1063a2e0a09ec1dd1d72012c0b38a3f18ee1b6c0cd8a89019e2d3c2f2836507a21b8c1e385c9018e197409e8b8300de2e64964413d934611248378487027a4a0a0b3c0c703ba059c0f085e703ce2e9475c88890096040c1b281f11736494c3d687a1063a145c5c141f19d72171c29088b883cf059c1fa81a103c2196408a41e183c22e9c1e98155173e031c0ee8eb90096079c563808f056a056a0f3c1dd1d72012c479915f17361b6c16f41e183ba234c5a780c7074a2e7c27487f9021106160cd81dc83033df457d415b874a246a0aac76f174904563b78ba682130f34651409f813e012a063c0c7021226fc0c0810f818e04244df8115140a043c0ce89e702b627f42dd8155140e0f4c28f8eb90096224c31786db22be4bf20aac0c7021226fc08a8a05021e06744f385ed07e61d9c1878a450dfe012c4db8c0913c20d7c0968154821f04244df8a01021e1964503410f821e031c5008115140a171c4d0815b13fa031c08489bf033626dc2dd819d13ce0f4c08a8a051d72012c97e8892821f031c08489bf033a279c0ad89fd033626dc92987ab0fe60e945008115140a04ec4f0835f079a3ae432c83f90096281c5ab82c90e7a1b6c446810e82b7056c08a88f31409056e0638109137e0454502819b136e06744f3815b140e3ae4025810306ca33cc34989c707460f4c97e83f90fe61f243eb81e082b7031c08a8a050b8e04244df85ed11ca0fcc263830f13ce066c4e3804b136e0d9412289e102b63df44e0415582aa15e413f4115818e04244df85ed022a279c3b78a0707e61d9c37f86591402234c4f0812d079a0e9c7be818513a906060cd89b6822b042411489be821f457c4e34109822a031c0398a050e760424500810f13ce1dbc50388d313c2266411586ff025e2752087c1091402178c08a80c7021e281c56086ff123e234c4f0410f821228040398a05022a0f7c08787d5136d043e0cf80c68213031c08789e706ae04244f0812907ae043c4f38073140a045406385c10206213c82186ff0bca2b045034109821e279c06385e700e6281408a82d707c21c8450385e507be1c5c1b7819f0e6e1ccc4db863d0206410c092902d021105f62908529023d043e0398a05021e27843b7817c821f04541b283d100e628141d6873b05921dbc50391a113aa099c087417d8e42281a039c1e713ce0f4408a81810342057c1e391ad18ee27f403f86db0dd6041c0be8a07019e278403987f50f7207c430382a303f60c3405b88bc80e706040f381a1078e07cc500811513ce031c63b86db235a27f4083817d140e033c4f085e71112140403f869302be0d941d085c70fb220a497382c7061a01cc40e89af179a27bc25789f686230fa4467430d8e7e07ec1f4839f042a4bf20fdc1fb13cd05f60c081e70342031c1e381f3140231dc03f86e313ce0454469889113c22754087817d189d07ce0f389e7022a0bac48089fc83cf04540f38a0125d6031c01486db13fa031c0cf82df136d079e0638357018e179c0168a070bca171c8c8811525d627f444490390f523cfc5bd8fdf024a2784837836f0e2e15540c1c73708e61dfa0bec4eb12d504560258325030227840be8143022905f60c18a0703ce)) (q (ReplayFast.packedGroup 6 0x1dea080c09b07be28044f18c0d00524bac3db86db13d6209c0cf82e3146d026e074809b146e0e941b483f5020214ea04dc36907ea1d6c29d809b074204067ab849a81371dbc0d783df181a3cfc3f8876f019e2c9404d8b4902020dd4084409b87be303479f87f10ede30fc55f87bb0fa204ac0af81b3111e2bd45c582af0172026c92d837702e106be4f88eb913b106b62c893288357179c286418f88663ea40c7419386ce0d845854185808e3faa0b4c07d1abe37ac1028de282b739147258e4f1c92088c70d4045808a2162083d171263a375c0d540cf9d721cfc1e883f5172a073c2f2889902be0f1c63b91ad0db61bac3718b8905d6041c29d80cf03ce2d24280815b13d22634579415b8e2e0d941d083d105063d5c0368399182a206c16380b7024a0c4200bc19b11a62d245418017018d046e51b844102360c6428a815b11a62d241ea8eb906be05a4554840d163905a62e388d3169205a43aa838122520a7c37f8b8f02ca0a9c3f441698db61bb40648b570b7e2e020adc02d16c9046e016811b1efa2baa08dceb9005a171c4698a3703423df42638adb139e046c5504155824a04a40aa8b488237040c1d082b5011e05a40ad87af06f62b8c0c287cb046a046c349818f8dd6375a0c2c3cd07a62d2a043c08703a501d603a807d00b61202017c2cb07c200ba0bac3b50aa504ee092904e822b023c0ad40e7856e039a064cf670609030e7eb818503ba371a059c19910110236083885480d3088414981ac808b08841148419011e28ca011c023116d005600a8045031e1e8a022c193002b005402280c3036a02cc2949300808b00542f9840709fd005600a8389070a0e0c074877d0be60584064819d033606c428b813b011a06bc02283bd078a047438b80690c22124c34884ff027a09540c681750e56125c4f48a31022a043a034c0c901d2066c00a8045077a04740d78389036204ec28b819d07061df40b0871711ea01c40e1911f049609541b98068838700541c481b1027623d403880450e2e06bc06480e903360ef41e2808d0a2e06743be82c302eb07dc0ba811d047e278c3bd8a2b1bc906be00a8389036204ec1c285f31862033497082a10ace2362046c015071206c409d80451ffe0324074819b002a01141de811d038a0e240d8813b0a2e06741c283830efa17cc0b0808d035e1c5c39c807111ea124c34884ff027a06340e1822b092d070e08e877b13d22d241af8e62835f03a400a8045077a0e240d8813b033a1c5c1b94175845627a2046c015071206c409d8729011904ee074860302c2084c2b9408d8192071400a8045077a03a40d885f325b61bf431e81c30a2e001c1c18737220a401c4ad4069800e06bc10f8de6808b071407481b10a2e066c0ce80c9002a0e143be85f301620f240e4813b031a38fc046822713820b04034804500fa379a022c2fb00fa01147e28eac811b00541c480e9036205841c2819b033a0f2428b80c9011a05d429241c9802a0e1407481b1033606741e4851701920e240b08c3113820b040fd808d02ea099a0e2c0e90362145c0cd819d019200541c2838302c20f04139811d038a30c44e082c103f5071600a838903620f040b080e90c0606742f9813b031a13fc132849311ea1bac46381b786e61ce20d8c4f9031a22820c8cf9d0322023c516413983ca0b7450e411793820bfa064c0e90046170c0b0811080474c8402091c6802b03a42f98161002a008c96d81c909fe38fc91a8495092601840cd88c9003e032408b82ec819300541cd80e902c2008c0e49235019209942f992db1c7e018427f8493003e01c424a88c90362066c0ce8517027204ec1c9877d036e07140e88218847b28c4528876f149d027e0258103013d08a67ce8418843303a42f992db003e01c428b813b1f1e0dcc4ad41d186e610920e2c1c5142106de038839320e6010401f811d255206dc5dd864f0d5e08f40f18215045107260c68022828b170c82840c991d6008e45080e9016a066c3e180c9018630c40ce801507361df40b086030a2e137c828857304ea051410c81c90e26008a0e4c01501d21df40ce8c310f86030c064819b016a180c28b839b09be05848288275028a08641c982c30ae617cc4ae80b502c207247d486a90c8618ec0e881bf047f3bc41998eec83a327a495481d10e2e08ae06381150616012a08aca31022a1ecc5b841c9835e07246b889e904561994038861e845708ac88f92a8845707dc10fd2a913d1072601c8af8835f419486f41458ae60e4c16089c1043e1a2c7b9906f039206bc0a2872700fa2b920a2c145023a125a0e4c9c1058215cc83787290e5606bc11f81c91ae200fc75641c98162074401981c90ef608ac7ce8de4847f02c41838e0503a200cc1158f9d00fd08ae3ff85111cd100562f980150b46169c27f818d260100560b0839f0be600540c688a10ae63f3436a822b0e2e0b52115c015031a03a44508161073e15cc28b85f3229e0334064819d0efa338c0d7822b04ce01f4178857300920b0c6b8823f10a22702133c739009215ca126ce7b1d6205346cf42459d223bfc0a68dc6847f1ce4178807d05864aa44f48d7084570bcc17b872712b50056074819d02c20e7c3be85f3183a13fc27c8e3f0f8648d424a849320d2145c0998139002a254436a822700d21c4c00f81b7038a01c439c82f100fa) (q (ReplayFast.packedGroup 6 0x90615191a7017e41dc81f872b04f5085e68986f50b860a8c19485210f7a2cfc01180af05fa3f8c10b821e8363086406e806f00fa0a8c10f81b1047f088c03f423980fa08a40378dba846b1ce47a180af264108c628d80dd85460374001822b81ce08540d4cfc70351037628a821f02aa0854114807d054603747e381a081bb13bc05480dc84530fdc6fb40df81be364a113c0b1042a262a111c0851b850886048807e843f0adc1598ab884330adc5b84213979a03a2102c19b01d107fe2f3868e83fb06b41ae41fb9d163bfc2ae8f0a822f045c5ba40e581e60104085407580ea03ca052c0a501c907de222817083e348ac1fe41e7a6661a520f2ce951d1e07546ca41e18d9a0b920eec3c512d632ba05ec5c3017903060608f0e802f11ac00b41d588ca005a0e9c505002d07462318016839f117c00b41c988ba005a0e2c459002d070e22a8016837f0db417c4069847201a20dac36924dd00be1b5802e80a7198402941b1a23e07da0d7d1ad03e1067e1c1829c822b045445f4187871209020bcceb901d105ae0cc880e80a7014c22181d4822f25645d940af8c7e105a04cc0470d6501160c380af008a061c2e48099135e005a04cc0450be2061c2e48605053e0e3c32c8bd911a60264387874108a605ac0bc811709c60894811842f168e3fac95441878cb218240d04117808a234c04c86090e1e0dcc3994099813203a207ad2331fd9026618d870f01ea0c0c0c4801717b2198c14f838d0cb2468446985f10c12061c16186830132094c31f8f3d0c0a05ac27191f5022d03d6387829f07160e045ec8fa501ea062433186830de607f20c3c3010e5e062446240f581ea1cba0bdc709133905c628b887d135d046608c90bd02e22f3428b840a82e31ce41b7837102f5046608c8727033e05c438b8187033a011a0c3c4710ed105c60cf8171033a050c5e185c3115611e459f411982320dbc1b8872d02f7067c0b8c11d0562170c1184119833a2f3408c8733101a42f417a4119808e03c40a1819f125a04620b6c5e70a3211144d7851710fa16440b68bd5203e1c5c81186528237005c03e8505113901be03780168217042c08d40df81b635ba06ec0df01ba3592085c115021505b680f8bd50e2e06348fa416982f602c2034c0691595059e6c08d8501b635b20aac2b7055a2bba0a7c54511f9046e45f810a81e703cc2458016822b052c0a68d86821f129c77c410986123de2080d0ab1699037607180dd1c15010e021825a818712240618016813705bc70484a31c15021e9548016810b105400b40458c122a7a00bc01716ca021c0ce80450136040408492eb010a26c2084c10125d6021c080809b008a021451b81091bb2053c08a929d157a40e45544101813601140438085146e0404592811b17ba043a08dc09b13b104060228085146e42040438c870b7e040204dc09b1d72021a04dc09b008a021451b8b93188e2e2204dc085146e011404d80ff15221d5c04389f11bb204065e68b848137021c2e186f506e223e47a1807d03c1011604380450202067452f80871d72026a080c0870136171c5098087013600b402287a91e7e2c9c5bd876502aa2c8204dc087008a1ea479f809b02d2040404387a91e7e026c0b487ad1052067408d83710a49046e0428a370db61bd408d409b8136059a080c19d14bd026e3d48f3f10be182404d8b4923ca2e5204dc36f0e2e1cdc399863d01361f04319409b8e2e182404380450f523cfc5938b7b024a230c08040458f523cfc04380450136059c42f816999ae1d940b4416782ce021a0b4cb4911a62e5204dc0450f5a20a40438085146e00a40ce92eb0db6026c540811b85c629fa04dc087005a026c5ca4045808a2d24043811b02cf0674541411b8f5a1f640428a37075607fc1ad810305921e843d487df02520f5c19081eb02a101160438bcd06de1c5c39b87330c7a0f8416b87c10e2e1cdc399863d0696175c1ca80450b860442022c085002e011437e41018bce0dbc38b8571046e289c2d280c8819f4a9c958408580e6005c5b24073833e03a200bc0cf002e28dc1d28101010e01cc4698ae316920fd44f489ef0d7e021200bc11b00e6005c043411b82022bca039c073172904060398f7d172901ce03983f50eb606fa039c08700e6033e5e6808681931ccc5a3873680e703243ad819b1506033c03940c987ea040408d81a0808b046c51b8eb90ef604740228b61163e29fc5c08029005a0eac2df86db171a05b406483df0f522d2498c8f3f25de05c415d8166808b28dc0228169034240e43d688290f523cfc2dd8029005a1b6c9688b9502e305c4541834716f605545784171805a27cc4de8a0102aa2dea0b4ceb90095011675c874702d22c4c0078045016206bc03e841a82d328dc2dd85c720721ea43d68f3f1052059c8af842d078a04d4460800f063e1b6c53a8b6701924b443038b7b16922d8c05b81250e2a076419c8f6082cf3ae45b28c79005203bc3758045016245ec3418168823706745b28b89146e059c2db8eb9039e0d940ce811b172a0f4c4498f5913d2457c173826e822b2c7481c8b8082033ae4080804a821f2f3458e410196ca46b408d81f1172a28dc8b283d302ca043c7ac811481373ae404d83df020201b40b88b63162604ac1b3818682e301b475c92eb02122e3c606812b0f721e840a94109833e) (ReplayFast.packedGroup 6 0x8542e4815f051613740de400381d2002c0cd83c300e600c4043803b013a04342e485e70c0a014c81180c7042a0a6c14b8391025a000c6f3412d81d201cc1e1819b20ae05f47ad8209034d014e2ab810b20ae042c063821504c6064c0c1824d04be01b40f48ea51b4a04a4029886d04890436074809d008a00c4039819b00e902a604e803b00160f0c10a815f0e261c248bf8a1f073e060c0c0409d81d2066c005814300e600ec04380310786057c08580a30a760274096812b0dc229c43b78a72813b050c04e810b0326060c74081eb0499028e074812f22fe098204ec1931b1d00ee005807306e500ce2718288806303a4039800b026a00c4338866706e61cda018c0e9026a186401d91ad11521724460915f0e7e002c039819b010e010439686630cca268c01881430bce41a44ae927309fd00c62b982450a7609ec0e280c0801703a41e182150b92057c1f4800b007609cc10d91ad026a22a40198031041600fc148809d0542198c3368040813b03a409a915f051a027419781f4813b03a42f48715069e22243968130806703a40058135007646b4454917104360fa41e18215001a1f1498d824f05323e6c0d886630081002e074800b07864c6c04e85c9041600cc0448a7b0e2e2fea019c0e911a60f0c00585bd2636022c0af821507d2239c039819b0a7600cc05491950546031c051806d01da1e4c3cb8f3f0f4201d4095930d0eca25bc58d40a98a8e068c14c40a3835208744d140338066021e03e885b01d101d605d8a7c806700cc7d58ed08067002c0198041890e021a019c0e9042a1724105807507d2138c23d400b81d2057c10a83e90786239c0cd85c90152002c0038113014600fc019804104be1b44086819f027a14ac0f781ff8e5e1c5413c41ef81d217240af872b0c760d4c1cb81ff04ea180410481ee84eb03a430284830b3613440d241ff81d226bc15c413d8e2e15cc39786670279067e074804706760cbc1cf85a3033e1cbc0e9c63b0c5104f607482f521ad043607489af0a4902a61f483c302be02a415580e9015208541e185c9021a060c0e981ff04be04f44d790d683d3031c0368d8f03d2362a0ffc0e900e6066c82b41d381d202a40c1807303361cdc39c87150a92150c1d8807520ae03a40af82150786172412f86010d3e423a0c1c79b22421ce209ec0e907d21c541a787330e6e150c3318667033e074a054c0e9042a0f0c1f4815f027a0e7c1978137066207fc05480730336172482b827503061664300854b0e5a01d213ac7d30f361cba0c1c0e92122230c29d83c30b92057c12f908f0a861cbc0d2847f08e6060a09ec0e903fe02a41f48073078608540cd85c902be168c1cb800104ea152c82b813d055109d63a2839720f20064807827506a6183c038871704f309c4228808684e326bc07441ff81d202a403983c3042a066c7d58271087619140ff427181d21504054815f0b9209c42f4908e84e303a410a83c31f5601cc0cd81ffa0ae097a054c0e902be08541f483c311ce01cc054827904be287c38a82b1055a13042108849097a01f4159839f03fe0cbc29d872f08de060e13d818303d609c2159c0e90b3a4242158c137201e0e5c35542ad81520ab2104c0e90b92057c25d820884f303a405483c30b92057c00087d31f5609e49978136855b3e6407442ab826e403c1cb8348855308548a98f5a83e703a41e185c902be179c0be899703e50a9e7d5879b01e5038e037815881b301ac10880e31ae1035e15380d701b23992153ce2101c6387206fc0df1b190a7e92c8bec853b147c43540d181a20abc58342938352031a10bc36f033a1bd447c8217125a1ce438a88cd08e21a0a141c20f20e505260a48dec812b27e44dc8095139109fe83284108433221c10c413d84be190c09e427582460d4a133cbef09a6227a0c9c3690325095600892a70281094e7888dc9038a3c7a0f3c1e71dd9092e53c81291681090e1d0849a84830e9c24d823986ca012a118cf2f1e4a073c6e7416f8bce41dc46c835c821f373c78b81c51e49026e0b7810f013508ae2c891c51f6d08a638b84aa843313d48468632842f0db437a92c6841b01bc0ab4137842a0fa47a5813683f313cc846870483cf36c40e28eea83a7320c15041b187d20854927419f8bce4c5a09dc06f0445013610f82b7009a066c51882b7009a0554151813b03622df42e3826f078a067a0d8c13b056e055400182a303a62df209dc15502c2000c0d981b1076605540258367027630c20cfc19f0eb1074e0e9826e809b0adc02641b1856e013410f81e70006055410682b7036207e4025420d82c206ca0f3c21f056e2df40aa821500060a8c10c826f0486074e351820c8363066c51840038546055411580030546055410f82151f8e039e7db89ae81bb05cc085400380fa08a40378dbb0362000c1b9817901ce037411482b716d22db451683b303cd06c60d8811a80070adc03e80dd0362000c1b9819b01ce0efc457806f0462370410b81d31b222cf40948a76846301f406e81b100060dcc0cd80e700de2cec0d482171b2604a453b80851519085e2e482d911f506a60e9807e81cf085c001c0e70006085415181a8842f01f40378229042e0dcc6dd421780fa01bc1148dbb036203746898217115614ea10bc06f00fa09020d8c07d01ba01bc11c823103620dcc68982170a76)))) (q (q (ReplayFast.packedGroup 6 0x17c06141cf9a922fac0e78d288467351c69381cf17cd078634381e0845f01f402041f38a7600a442f404380820b1402181ca83d7444c42481f283730ecc5be41ad86d237da0d1c6e10495010e02180c6824f099c093889503d632e20aac2591b29000e1618003028f05540634083801e068201ec0890269003e0418073042606e4056803d01e6084c039806324ae02c415d800e81d7120c0d6400f80c601cc04480b10022495c1db80eb001e3f9412388a70c760b840d186a90c3a3ccc0a390768313002c0c44229a26a096a0b3cd71042203840a440d781ae059a047c907016901a6034808e81eb0ed41b883e105961c5c117822901ea1f0210ec6a911e61ab210dc3650485085e00580f283c3190c0f04013985a004c8c14209866a3f3a101c7150e6d019603280c283ff11b481a41fd80fa030a0f3c179023904a603181428043067c883849903fe07f403183b7114e10141c683e10a9a07240f380211ad2095c6bc809121a221d450488a3143604a41358d8a8043022492b802109fe1e4408541ff840645f428082a31ad2242486e8f05014607246ea81ff0eba0a7c5de4203893202447828dd5033e07fc20b8fc521da042c03180dd008d07fe8be81c90eba29420fec49901623e746b441fb855e2c22054d0dd015e02a204ac6ed1f8a1d740e4408f812a07ec7ce808f148107ee04a8f9d1591010e0aa8043043d071e00182b903cd036e04485aa81ab0f3493a40d381aa034c70980db1bbd034e06980e11c8103567778e0501aa38ea0a4cde9029235a20d2c51f020a09b42dd81c6822f09645a98129152501d603a811681df18ec0d28683014203ba0fbc051028608143b44075825601d20f9c11d1ff20ed48ee41f18582270400141d597ce351c0ea8d1683df0b143c582c283d30c4c0a182d1231507769998dce83b7021c003911e83b3014c2d541d7882e10dc811810a83933c9c0e48f1883a7022402c41d19f3a031a0e5cef11b62073c77641c39baa3cc40e78f288007000c7784077813a021c03b41ad84a606b46e181c31b8d07260e28dd0837b19940d8c07d035f4ccc6ea41ad84a607240e88f0e8357014c17740498092067c12e406980d21dbc0c841a98a42063a0cfc63d00e21cca074c21701d1067699580e8833707f407440bd817a03a20c9c23501d1063e87b80e8831307c4074418383ee03a2073c0e701d1060652c80e882330464074416d82da03a20bec51901d105c60b880e882df06b40744023804603a20a2c14501d104f60d580e8826f063c0744135a12203a2098c1af01d104be0c480e8825b2224074411f826a03a2007c00f01d1044e45780e8821b436407440fd918603a2078c47101d103960e580e881bb22b407440c987fa03a2055d32101d100a601480e881534c6c07440a398f203a2050d15f01d100b601680e8813b179c07440898bd203a2043c5c301d101ee2f580e880cf17b40744063833a03a202fc51501d1016630280e880a7180c074403f8c0203a201dc5c901d100362e380e8800f171407440039dd607546d8400181d217240af819b042a0f0c0398003000e0034941800126361d2c01d83e911ce076416880b3073e168c87480fd1f1e455a01dc37302860372000c0e90b920f0c0069283000e000c039803b06e603a41e1821502be051c0ec819b20ae03a40cc800102be08541f483c311ce172412f8a1f05c2191432181fe807703a40cd8007001a404c2e483c32506000c039821502be00ec0c983e911ce076401f834504061d2c043828700a6060c12f405381d204d4029801f00be044c368873280a718ec3218734807f03a41cb800103320d34038803f12920f0c322803104bd00fe0cc80710e8a221c020807b0e7100ee074819b000e003480985c907864a0c039853b000608540af803b0bd241dc44383e911ce2f1c28b80ab20ae0a9c12b825f1e8a0a1c98484fb026e1a244d180e4807707ec339903b1a020d12006c0e9001a01cc00181d703260dcc0ed805900c6019c00980070a760f0c0cd815f014600c40fd80870e4a45fc3a18f9e801b03a4039800303ae0dcc02c80630786066c018931a800f03a400180730786066c2e480072636082c85b800d03ae018c1b98030801b03a43a580890a5205ba003c0e900060034003806700c605f41ae400d81d200ec00182150e96021c143803f023e028400681f2807f03a40af819b078601cc001803b0e96021c14285e700a60854089803f04be02747cf82730b461d0c0b785710ada1b4419b81d30e690276074821504be179c0298f45050e0e5c51a82d30466051c0ec81dd0da208dc39a89770efd021e1e182150552044c14840538ce61c5c81d403b8006004c29480f1007640ec38b80e90bce15c201dc0e90bce19cc33a85768063415c085400b8a2e03a2001c0e9021a02742f3803b010e00c400580730786066c2e4815f0c0a014c811800324e62b8428a817f135e137c2728529019210d44ae8061008201c40cc400381d2002c0cd83c300e600c4043803b013a04342e485e70c0a014c81180c7042a064c0368bd70006415c7c4900f12ca02a40f9400381d2021c039800b0006064c01d809d008a066c1e185c90bce1814063806d17ae0a8c0868053024a140410a931b011603b43c987991e7e1fdc5bd812d05420f2c025836316fd04b607485e70786) (ReplayFast.packedGroup 6 0x1cc01f80ff0086217c35780331c2a031c147826904ee1d943db87ab1bb201fa021c07325d6079a01fc08900c6006c039810b006e04b4005807c806f217c35780331c2a09dc0958dec8067074403f401b808e0f84109801b03d206140198043086e00dc41e804080370224109800b01e2013409680c90036010c860803e809b0224109805d028223bc4538033001603c409686af003600fe0398255008e010c21d801d00fd00ce044805d028223bc16880f902c6084c019804707c207a40c280bd008610ec07584df00a616ac3a18745032900de1098033008e0f84064800b03d2061402182e9086e00dc020803f0016127433481f480870f840cf87390e6e19241a0804101e6002c8c5403f859a073201bc6b50066011c1f083b50a620b2c6ba8175006e1a4c0cb80890b4a165c0b185a910ce048c21440378112061c0ba82cb076a35d403988f9037e14c41f0803702fa10ec10b867f21c620846a589c4806f05d410c84391042043a019c04700e602640748768804b022409a807d1a1e11fc040901480470224096401b9a1e0572003c0031f8a23f439c400580060014003837106de100c94f807300c6006c063811701b2059c04180de803703c408e4007800e001400180e701e6104c0018067040a04b402c813502fa08f4063802b0b5a01fc0828dd90f5a20a4123929f0a75001e00280c3000e023c03d90f8800f043401d807b026a41ac022837100c6100c8be811d09e6031c08b80d901bd0016002804520d6001c03181170045001e0028045000601ec83590f90e0a0fcc05a84f317920402002c00506da0dbc035800306aa001c033820507d604b409a817d047a027c3e180c700fe024405b804d0149001e002836f01ce000a002c0030302000c003885f000a008c10980f1000601ac1aa802b02ae1e743cf80e7105e1eac1028243045a006a011c16f00060dc420180731a1e405401191f720ce3cec2ec805b013e056a011c0c71a1e4054011809f010e00dc41f80d28047392c72280e11bc1001e0b78bd500050016035800306aa217c12c806700c6081409a817d018e08f4015807f0122041492240038046000c0fe807d000a000c0118355004a00fc003805f03420fbc3e1812500a601040198f7d008601fc063806f02ae1e7c3d5823d03722832021ccf30ea1001e01f80250006008c03e800506de0f8c2018043044e001a021c0410986001a01fc0730006008c03e8235004a01f40028f7d008600ec0118003046601040bc836d077e044c01f91cd02fe30a429191d51c7d010e001802300fa010401280330462001400082c50396087c8b887fe806702241408645043a20ea012c003004601f4002802500e6073c02f803b046601047d3808909be032c0628209029e31dc019800104161892019c0410d5e4b74021402580be000c011807d0066010401283711f5600140e782330112137c065814f0e5e078c0f64033880600960dd8005800a0dc4001802300fa01047d58403018e01bc05f40079c7a031a002c07d0006008c16181470395000e0028055004a01f400384e5110e008c0938003013a0dcc0bc84e30066029c3c182c508c223ea053cc31004d0276272888707d2138c0f7803280ab01f4002836f00c6050c99981171b29009e42f825903c90096002800700fa008c443805f1f4e3b42003c089004a001c02c4025804601f40798005007a226a00fc0c700fe04ec015400580fa0274011802506e20dbc039800501e6016409a8063000e047414980550421001600f802506de41dc039837100fa008c109844d09b6018c0138fa700aa01fc002811d01f605241ff8403018e08a47ce4005813a008c0728417024e001202ac3510aca408c8a380bd11f9009e012806309b611341b7807d013a009c09f80c700de2fac029895c804f02740bd8053004a007c1b7907706e201f40118403024e01f40ea84db028a15a439786fd0c960154063401f804a0dbc1b8809d0e7e003401480a307760fec37586e30e521a4c37280270896136c2728265003e257434580a6804b01f404e8023042600940798059026a01fc26481db11fa3f3c0ee83510422129c0a440258896084c03e802309ca009408f817902620b141b981370e2e30740ea81f10e5e068401983e90dd61b8c1e3832d01650096022807d0426136c0129333083e038c04381450222049c76f872e81c723f43978beb0355009610981d500fe4ccc5f58223028a00aa011c72b0e5a01f408d80c7042601bc11280ef03ba041c0d7835500fe0094029824b0046152c2a8824d0a3a03fc39e875f01c6370c5f2879d09524bfa011c63f08de13c4011820d03e50936083806f1ba62ef2125c07f1f8a088c015422581121d8c88c804509c630040f9814304f50096039872b158a0dbc1b8872d042601fc03e80c700de046c0298063080600940aa82251f8a088c125415580c607cc094815484972a340258baf16a21c64523411b818e084c08d807e848f147c29b41b9874a06e20d5c05f0356226a121cbaf16fe494c528423796fa28c490f8b7083872184171403f81ba073c04380c30466010401f872f046e12e406180dd0e5e1cdc1aa80c700821924278853f007e217c04381c3046601fc84781dd041b01bc6e38be517d235a42ac855d0ab612b4250820d0f4e163211bc6cf0c9216ac2a2891c846b)) (q (ReplayFast.packedGroup 6 0xc40858671023e074c27293330426007c124844d00ea3652000c037007609c40018737033e441c01b803b04e201f402e8d21006e00ec138821303620f0c0e980030e6e02a400781c90eba01840bc8021000200fc16181c680c300dc1e1803b03a6084c13880030e6e02a4399815f001e02ec00f86f50052000429d80670482086c59c405d806e00ec13880030e6e067c41e404980a6036a01cc00f01cd00d6109800f040a019401c807100c2047401a800b04e2008c03f823d00ce00ac04f804900ba0e943d587f301aa01bc115853b053a39c47338de90946093c73940358006027c08e80350095018601c8065040a084c00788f301e201fc11e806705264ccc02483a506460182038c3f31802248c03880f100062332038cc0107e6248c038906b04260c6403f80b5008a00e41028073057a1924394807703f208ba03bc00b04fa149c382927d254e08e404d4073801e30041f9892300e241ac0db403980ca0ef4039807707e641ac01c8c011246000c394872b0382002c078800503ee015c7a98a2480ef003c03280730a76084c0bc807f040a08f4033805d074a1eac3f980d500de0a5436d86f5038600aa039c21302f201fc102800f008a218c11e805d074a1eac3f9806701aa01be4aa8b5a80cf00fc3b780d080cb08140b08213001e033461883ef1efa0494037806702f206cc11e804900ba1ebc3d687990f4201cc0c1800305264ccc02382a307ee245c0a886bd0d8603fc03240738426014468d80ad00ee42ac19580271781019e10a83ef186203340398067023e09bc361891480cf01bc61881251efa0814007823d00ba1eb43d0832300cd01de903927d02e24ccc6b4407380de30c40928f7d019a081400792e1030604cc9998073047a01743d6804b0f420d94081815080e70284892826e80df084c03f4065a28a05aa027c04f02c9015e02b806480db11d4063406980d2031a017c02f018d01ae10f80c680cf06d40634063811a031a030c2a5018d017e044828080bb46ac063405b9a56031a02cc08910f1013e15a80c6809b024c06340498122031a023c0ed018d010e04484fe807f07ec0634039a246248c0388956806f003c0d0403586ca39aa019c18d17a900be110823c805b021c0c94029810e0442012c087012d004e2b180128043003433d401d8076082a00dc191018d003e00d800306e20dbc039800b01e200a40318403023a003c012801d2456059c063401d81120094007801b0006002c1ff840300c604b41b780f1005200740be837100e603240b88021025e0012010c66d009e00845cb86c6804b0224007807300360dc400180f1023a002c201806302fa495c8fb80c7013e035a007c0890036000c00583fb080605f41b78073004a003c11340258112006c001800b07f60ffc2018063025a0dbc0788029003a05f41b88073004208540d381090839008642f811d0066027c12c8de0803b006c001801d00c605b200ec0890036000c09a801d205a0674394846d015500760448521026a021c00d8371000601cc08c854f03521ca40ff401b8112007409a80870036084c00580c700de00840c9807d02a900860448213003a04d400592eb0042031c03780630036009442f825900fa3652012c6f1010e03f403b81110e4e075c0ea40218112007409a800b0426018c043801b00e604a48118521032602f437a92ae803b02240128739004205f4039801d041e203483a8216803b02240128737004205f400d801d007209c200ec089004a1ce40168643004205f403991f703be01fc005801c805b022401a802102fa01cc8fb802f005a009439b873900f20ed4031863503160afc12f81e1031100d601080351d9220fc02d8170805f02240128737004205f400d802f006e00e6085806300a604a4811856b175500de044802102fa009439c81df005e00b445386af00e602c403f8053003900be1388020805b060401040258042006c012802980c605b4094402581120094010817d00e6018c085847f08ee47dc096819b008e00dc453922b00990096010806302da0224010817d00860464039820f20ea018c01c801b10be096401380251ac1009e03680c68043006c039802700520084141820f03d6018c7c480491e0a217c44180c104f607141224021804e067c00d8073005a00bc109829300fe031c0378dc9107a0082017c05700c6267a014c01b00c6010c0148143005b01f408540298112009c0148727025a018c006873f003600b4331866700c200bc2d2852924e60992016c02721ae028a013c08900361ce439b80270146018c016812d008620ec02a8fad00fa00fc08540558ce208ba013c01b0e6e084c03e8089000e03cc0ea8041211a136c0638063004e01bc2b18beb03b100fe811856b109a010200dc01b0e2e1cdc0cf87330aae0c5c03983f5007e03d403e86830cc6199c06e81bd023a0b3c17487470eba1c0c2008200807f022400d8063001604d40b6402f8ae604f423980488037084c01f8063003601cc0588011114e00bc83380cf021500fe0448063003601cc01f88a7008e0094085922b00fa0134096811f08fe080a026c07310be01fc02680c70256024471380b9143500960398043004a217c026812b018e01b46ca404d80fe031c0488a08808f37b40238de9004a38340a68d68808f052c7064025804a38c201fc06320d6) (q (ReplayFast.packedGroup 5 0x3812002c213001e004429d8013001609c4011803b02d21abc03f801b20fa005405a83f320d63df409782c113820014703803309ed0056011800f005608f42c581a48027084c03e80148023084c0078011002601fc0268ab8802b003c5b89333000e08fa008c0110072003c0228b7104264ccc83e8007000602c497c8ccf25b200c401d815f003e088c5f5813f09c231dc5db8b6f0e2e010404a8dd48027004401c80248023084c00782050162006c008800b02de009a008c213008a003c0038049001e05e408e81391bd10006109800f0002004c0b08205003a000c01b8011002e001c5b88029023e008422587370cc60052014c07f005e00fa00bc003042600a40164011806e084c1498003040a003c29d803511e601fc11e802f266616fc00887370e6619e437a804b02064a643d787ad102a1e8400b81530aba06c2008c213007a00dc0018205119a00940bb8011031a409c0854025a66601f46b4401189e2004401285a10a4630b411780430e4e47542a88295019d009601280cf031d00d600780370426081400380350042012603f802f005600fe0428e110022419400f4035807e084c003800f006e081401a800f02f2047409c933300fa361a01ac07f0056021478c80351e3900fe1098007001e14ec01b8293000608140b0803f00a2198c08f819900fe00bc01580851e22384427184dd254e012439980c100a60162024c4dd02c2460c0244051806e000c1178737205619c484684f321e61c9201fc0370006067c808822f0e6e423461840378006084c05a8c010e0e09440fc819f119a001c117401d802608140008213001e002c13880f1004605bc2d680270a76007405a83f320d63004383812f04a2001402b81f7144a03dc01b80730db608da01bc6f3038241fa002c0f10016084c3e1800509e608ea019c1f700a2346c0568de9020a28c200ec02300fe003c00e802a804f00cc0c1401d801e008c102823d00da1eb441481050a7646a436d806d0f5a1e84082800f004e018c0ac81ad052a012a009c00f01ce0004109800f0006004c39b8037015e43b400e81a0806f000403e800300261cdc0cf800f0d062f84333866303924ccc6ea80358eba2dfa010c0a1023e1c9c02a4013806e084c007805b266601f4009908d0042011483581a31b29004e109807d00b600fa000c213006a00dc01d82710002016c03e801280b7000c1e181130996233421b4013800200dc01d8271002600fe78280408027000401b803b04e24ccc00181d302be003c271908d09b6139401880210e820114835911701b614ec02d8d950716004c1af836502562bb452e4021807609c4001800f211a) (ReplayFast.packedGroup 3 0x8003001e03c4999806b058a0f72001c001042601fc002800b001a09c49998213000e000c0118501001e107c0bc873f0022004c05892d902e6081463b91710446042c08a8a8d0dd61ab4004820709c20f44023805f0f2602dc6e24013800a002c0bc800d04e2084c0038011000608e47064011a666003404581d1009a0f1c090801904fe088c566400b80220014109800f0d5e01fc015800b000e007c04292d91e2e3844147804d067d002e109807f0d5e0044007800b04e205bc83e803b02d2009c03480150a7500460028213001e01147be804f0582004c008807e80274ccc1ee4011842609c401d816903a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33616 : (runProg 6 (evenMask 217) (s33616,get4 s33616 0) p33616).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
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
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  intro h12 h20 h44 h56 h64 h72 h76 h80 h84 h103 h108 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33616 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3633,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z1003 20),(R (R (R Z4890 u56 56) u72 72) u120 120),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u80 Z1646 80),Z6050,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u80 Z2470 80),Z6971,(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨(R u1 Z195 1),Z3880,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1177,Z5271,Z1177,Z1177⟩,⟨(R Z1865 u108 108),Z6350,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u124 Z2668 124),Z7321,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u12 Z460 12),Z4333,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1348,(R (R Z5573 u56 56) u120 120),Z1348,Z1348⟩,⟨Z2030,(R (R Z6508 u44 44) u108 108),Z2030,Z2030⟩,⟨Z3018,Z7707,Z3018,Z3018⟩⟩,⟨⟨Z724,Z4618,Z724,Z724⟩,⟨(R u93 Z1484 93),Z5754,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2302 45),Z6752,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3690,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1095,(R (R Z5123 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1749,Z6082,Z1749,Z1749⟩,⟨(R u113 Z2515 113),Z7045,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z283,(R Z4012 u72 72),Z283,Z283⟩,⟨Z1200,Z5421,Z1200,Z1200⟩,⟨Z1934,Z6404,Z1934,Z1934⟩,⟨Z2777,Z7492,Z2777,Z2777⟩⟩,⟨⟨Z510,Z4400,Z510,Z510⟩,⟨Z1381,Z5611,Z1381,Z1381⟩,⟨(R u109 Z2110 109),Z6554,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3044,Z7770,Z3044,Z3044⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4706,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1501 29),(R (R Z5807 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2322 109),Z6800,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3758,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1128,Z5163,Z1128,Z1128⟩,⟨Z1789,Z6148,Z1789,Z1789⟩,⟨(R u113 Z2552 113),(R (R Z7145 u44 44) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z340,Z4132,Z340,Z340⟩,⟨(R (R Z1251 u72 72) u120 120),Z5474,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1962,Z6436,Z1962,Z1962⟩,⟨Z2831,(R (R Z7539 u44 44) u108 108),Z2831,Z2831⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4456 u56 56) u120 120),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1402,Z5657,Z1402,Z1402⟩,⟨Z2171,Z6616,Z2171,Z2171⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z927,(R Z4799 u72 72),Z927,Z927⟩,⟨(R u93 Z1533 93),Z5956,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2339 45),Z6840,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3817,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1147,Z5241,Z1147,Z1147⟩,⟨Z1830,Z6200,Z1830,Z1830⟩,⟨(R u49 Z2591 49),Z7224,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z369,Z4202,Z369,Z369⟩,⟨Z1323,Z5521,Z1323,Z1323⟩,⟨(R u103 Z2008 103),(R (R Z6468 u44 44) u108 108),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R Z2970 u60 60),(R (R Z7616 u44 44) u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4534,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u20 (R u12 Z1421 12) 20),Z5710,(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨(R Z2212 u44 44),Z6715,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3237⟩,⟨⟨(R Z985 u84 84),(R (R (R Z4845 u56 56) u72 72) u120 120),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u93 Z1580 93),Z5998,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2394 45),Z6901,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z1007 20),(R (R Z5069 u56 56) u120 120),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6058,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2495 49),Z6982,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z244,(R Z3978 u72 72),Z244,Z244⟩,⟨Z1181,(R (R Z5281 u56 56) u120 120),Z1181,Z1181⟩,⟨(R Z1869 u108 108),Z6360,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2713 113),(R (R Z7336 u44 44) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z478,Z4348,Z478,Z478⟩,⟨Z1353,(R (R Z5583 u56 56) u120 120),Z1353,Z1353⟩,⟨Z2048,Z6518,Z2048,Z2048⟩,⟨(R u124 Z3028 124),(R (R Z7715 u44 44) u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4666,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1488 93),(R (R Z5770 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2308 45),Z6761,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3710,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1108,Z5137,Z1108,Z1108⟩,⟨Z1754,Z6118,Z1754,Z1754⟩,⟨(R u113 Z2519 113),Z7083,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z293,(R Z4024 u72 72),Z293,Z293⟩,⟨Z1204,Z5433,Z1204,Z1204⟩,⟨Z1941,Z6412,Z1941,Z1941⟩,⟨(R Z2781 u120 120),Z7502,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4408 u56 56) u120 120),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1385,Z5618,Z1385,Z1385⟩,⟨(R u109 Z2122 109),(R (R Z6576 u44 44) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3082 124),(R (R Z7780 u44 44) u108 108),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4718 u56 56) u120 120),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1505 29),(R (R Z5839 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2326 109),(R (R Z6811 u44 44) u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1134,Z5176,Z1134,Z1134⟩,⟨Z1799,Z6156,Z1799,Z1799⟩,⟨(R u113 Z2556 113),Z7179,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u103 Z344 103),Z4146,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 Z1255 29),Z5479,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1967,Z6444,Z1967,Z1967⟩,⟨Z2893,(R (R Z7550 u44 44) u108 108),Z2893,Z2893⟩⟩,⟨⟨(R u12 Z567 12),Z4478,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1407,(R (R Z5668 u56 56) u120 120),Z1407,Z1407⟩,⟨Z2182,(R (R Z6632 u44 44) u108 108),Z2182,Z2182⟩,(R u64 Z3169 64)⟩,⟨⟨(R Z931 u84 84),(R Z4811 u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1552,Z5974,Z1552,Z1552⟩,⟨(R u109 Z2359 109),(R (R Z6856 u44 44) u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3528⟩⟩,⟨⟨⟨Z139,Z3830,Z139,Z139⟩,⟨Z1154,Z5248,Z1154,Z1154⟩,⟨(R Z1840 u44 44),Z6210,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2605 113),Z7233,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4226,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1330,Z5531,Z1330,Z1330⟩,⟨(R u103 Z2013 103),Z6476,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2979,Z7638,Z2979,Z2979⟩⟩,⟨⟨(R Z692 u16 16),Z4546,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u20 (R u12 Z1430 12) 20),Z5718,(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨Z2232,(R (R Z6724 u44 44) u108 108),Z2232,Z2232⟩,(R Z3261 u128 128)⟩,⟨⟨(R u20 Z991 20),(R Z4859 u72 72),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u93 Z1590 93),(R (R Z6003 u44 44) u108 108),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6910 u44 44) u108 108),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1042,Z5096,Z1042,Z1042⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6066,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2507 113),(R (R Z6994 u44 44) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z262,(R Z3994 u72 72),Z262,Z262⟩,⟨Z1187,Z5298,Z1187,Z1187⟩,⟨(R u109 Z1906 109),(R (R Z6374 u44 44) u108 108),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2731,(R (R Z7363 u44 44) u108 108),Z2731,Z2731⟩⟩,⟨⟨Z502,Z4362,Z502,Z502⟩,⟨Z1357,Z5597,Z1357,Z1357⟩,⟨(R Z2056 u56 56),Z6536,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u124 Z3032 124),(R (R Z7741 u44 44) u108 108),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4678 u56 56) u120 120),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1492 93),(R (R Z5779 u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2314 109),Z6769,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3718,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1117,(R (R Z5144 u56 56) u120 120),Z1117,Z1117⟩,⟨Z1758,Z6126,Z1758,Z1758⟩,⟨(R u49 Z2524 49),Z7095,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z297 u72 72),(R Z4032 u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u20 Z1212 20),Z5442,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1946,Z6420,Z1946,Z1946⟩,⟨Z2785,(R (R Z7515 u44 44) u108 108),Z2785,Z2785⟩⟩,⟨⟨Z550,Z4426,Z550,Z550⟩,⟨Z1390,(R (R Z5639 u56 56) u120 120),Z1390,Z1390⟩,⟨Z2145,Z6588,Z2145,Z2145⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R Z7821 u44 44) u108 108),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4758 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1509 29),(R (R Z5853 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2331 45),(R (R Z6822 u44 44) u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3793,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1139,(R (R Z5189 u56 56) u120 120),Z1139,Z1139⟩,⟨Z1815,Z6180,Z1815,Z1815⟩,⟨Z2575,Z7185,Z2575,Z2575⟩⟩,⟨⟨Z354,(R (R Z4174 u56 56) u120 120),Z354,Z354⟩,⟨(R u93 Z1292 93),(R (R Z5495 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1972,Z6452,Z1972,Z1972⟩,⟨(R u113 Z2928 113),Z7572,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4496,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1411,(R (R Z5689 u56 56) u120 120),Z1411,Z1411⟩,⟨(R Z2186 u108 108),(R (R Z6640 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R Z3205 u128 128)⟩,⟨⟨Z936,(R Z4817 u72 72),Z936,Z936⟩,⟨(R u29 Z1556 29),Z5982,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2363 109),(R (R Z6865 u44 44) u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3540⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3853,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1161,Z5256,Z1161,Z1161⟩,⟨Z1848,Z6238,Z1848,Z1848⟩,⟨(R u113 Z2615 113),(R (R Z7265 u44 44) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4238 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1336,Z5545,Z1336,Z1336⟩,⟨(R u103 Z2021 103),Z6488,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u124 Z2986 124),(R (R Z7667 u44 44) u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z696,(R (R Z4576 u56 56) u120 120),Z696,Z696⟩,⟨(R u124 Z1452 124),(R (R Z5734 u56 56) u120 120),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R Z2238 u108 108),Z6735,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u64 Z3274 64)⟩,⟨⟨(R u20 Z995 20),(R Z4866 u72 72),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u93 Z1594 93),Z6012,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2420 109),Z6947,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3675,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1077 93),Z5110,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1734,(R (R Z6074 u44 44) u108 108),Z1734,Z1734⟩,⟨(R u113 Z2511 113),Z7022,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z270,(R Z4002 u72 72),Z270,Z270⟩,⟨Z1196,Z5306,Z1196,Z1196⟩,⟨Z1924,Z6386,Z1924,Z1924⟩,⟨(R Z2757 u56 56),Z7385,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z506 u76 76),Z4376,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1362,(R (R Z5604 u56 56) u120 120),Z1362,Z1362⟩,⟨Z2067,(R (R Z6544 u44 44) u108 108),Z2067,Z2067⟩,⟨Z3038,(R (R Z7750 u44 44) u108 108),Z3038,Z3038⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4694 u56 56) u120 120),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1496 93),Z5797,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2318 109),Z6793,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1122,Z5158,Z1122,Z1122⟩,⟨Z1762,Z6140,Z1762,Z1762⟩,⟨(R u49 Z2532 49),Z7110,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z308,(R Z4046 u72 72),Z308,Z308⟩,⟨(R Z1225 u56 56),(R (R Z5460 u56 56) u120 120),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z1951,Z6428,Z1951,Z1951⟩,⟨(R u103 Z2827 103),(R (R Z7524 u44 44) u108 108),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z556,Z4446,Z556,Z556⟩,⟨Z1395,Z5652,Z1395,Z1395⟩,⟨(R Z2159 u44 44),(R (R Z6604 u44 44) u108 108),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩,⟨⟨Z883,(R Z4766 u72 72),Z883,Z883⟩,⟨(R u93 Z1529 93),(R (R Z5865 u56 56) u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2335 45),Z6831,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3810,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1143,Z5230,Z1143,Z1143⟩,⟨Z1822,Z6190,Z1822,Z1822⟩,⟨(R u49 Z2579 49),Z7212,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z360,Z4188,Z360,Z360⟩,⟨Z1315,(R (R Z5505 u56 56) u120 120),Z1315,Z1315⟩,⟨Z1976,Z6460,Z1976,Z1976⟩,⟨Z2942,Z7582,Z2942,Z2942⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z4510,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u20 Z1415 20),Z5700,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2203,Z6658,Z2203,Z2203⟩,Z3209⟩,⟨⟨Z980,(R Z4828 u72 72),Z980,Z980⟩,⟨(R u29 Z1566 29),Z5990,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2382,Z6889,Z2382,Z2382⟩,Z3566⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3868,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1171,Z5262,Z1171,Z1171⟩,⟨Z1856,Z6258,Z1856,Z1856⟩,⟨Z2628,Z7309,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z447 65),Z4314,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1343,Z5554,Z1343,Z1343⟩,⟨(R u103 Z2026 103),Z6500,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2991,Z7689,Z2991,Z2991⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4606 u56 56) u120 120),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1473 29),(R (R Z5743 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2297 45),(R (R Z6741 u44 44) u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3317⟩,⟨⟨(R u20 Z999 20),(R Z4874 u72 72),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1627 u16 16),Z6034,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2424 109),Z6959,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3635,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u20 Z1004 20),(R (R (R Z4894 u56 56) u72 72) u120 120),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u80 Z1649 80),Z6052,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u80 Z2476 80),Z6974,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨(R u65 Z221 65),Z3881,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1178,(R (R Z5273 u56 56) u120 120),Z1178,Z1178⟩,⟨(R Z1866 u108 108),Z6354,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z7325 u44 44) u108 108),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u12 Z471 12),Z4334,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1349,(R (R Z5577 u56 56) u120 120),Z1349,Z1349⟩,⟨Z2041,Z6510,Z2041,Z2041⟩,⟨(R Z3022 u60 60),(R (R Z7712 u44 44) u108 108),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R Z745 u16 16),Z4620,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1485 93),(R (R Z5757 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2303 45),Z6753,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3691,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1096,Z5129,Z1096,Z1096⟩,⟨Z1750,Z6084,Z1750,Z1750⟩,⟨(R u113 Z2516 113),Z7056,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z290,(R Z4014 u72 72),Z290,Z290⟩,⟨Z1201,Z5422,Z1201,Z1201⟩,⟨Z1936,Z6406,Z1936,Z1936⟩,⟨Z2778,(R (R Z7494 u44 44) u108 108),Z2778,Z2778⟩⟩,⟨⟨(R Z511 u76 76),Z4402,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1382,(R (R Z5613 u56 56) u120 120),Z1382,Z1382⟩,⟨(R u109 Z2115 109),Z6560,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3045,(R (R Z7776 u44 44) u108 108),Z3045,Z3045⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4708,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1502 29),Z5809,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2323 109),Z6806,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3759,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1131,Z5164,Z1131,Z1131⟩,⟨(R Z1791 u39 39),Z6150,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2553 113),Z7175,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u103 Z341 103),Z4134,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),Z5475,(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z1963,Z6438,Z1963,Z1963⟩,⟨(R u103 Z2832 103),(R (R Z7546 u44 44) u108 108),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z561 u76 76),Z4462,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1403,Z5658,Z1403,Z1403⟩,⟨Z2172,Z6620,Z2172,Z2172⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z928,(R Z4803 u72 72),Z928,Z928⟩,⟨(R u93 Z1534 93),Z5958,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2356 109),(R (R Z6841 u44 44) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3818,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1148,(R (R Z5243 u56 56) u120 120),Z1148,Z1148⟩,⟨Z1831,Z6204,Z1831,Z1831⟩,⟨(R u113 Z2602 113),Z7227,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z372,Z4206,Z372,Z372⟩,⟨Z1327,Z5522,Z1327,Z1327⟩,⟨(R u103 Z2009 103),Z6470,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u124 Z2973 124),Z7635,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4536,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u20 Z1424 20),Z5711,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2229,Z6719,Z2229,Z2229⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z986 u84 84),(R Z4849 u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u93 Z1581 93),Z6000,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2395 45),Z6903,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z1008 20),Z5091,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6060,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2496 49),Z6984,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z247,(R Z3982 u72 72),Z247,Z247⟩,⟨Z1183,Z5283,Z1183,Z1183⟩,⟨(R Z1870 u108 108),Z6362,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2714 113),(R (R Z7346 u44 44) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z491,Z4350,Z491,Z491⟩,⟨Z1354,Z5587,Z1354,Z1354⟩,⟨(R Z2052 u39 39),Z6524,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u124 Z3029 124),(R (R Z7716 u44 44) u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z750,Z4668,Z750,Z750⟩,⟨(R u93 Z1489 93),Z5772,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2310 45),Z6766,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3713,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1111,Z5138,Z1111,Z1111⟩,⟨Z1755,Z6120,Z1755,Z1755⟩,⟨(R u113 Z2521 113),Z7085,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4026 u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u20 Z1206 20),Z5434,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1943,Z6414,Z1943,Z1943⟩,⟨(R Z2782 u120 120),(R (R Z7505 u44 44) u108 108),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u12 Z519 12),Z4414,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1386,(R (R Z5621 u56 56) u120 120),Z1386,Z1386⟩,⟨Z2133,Z6578,Z2133,Z2133⟩,⟨(R u124 Z3087 124),(R (R Z7797 u44 44) u108 108),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4720 u56 56) u120 120),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1506 29),(R (R Z5843 u56 56) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2328 109),Z6812,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3764,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1135,(R (R Z5179 u56 56) u120 120),Z1135,Z1135⟩,⟨(R u103 Z1808 103),Z6158,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2557 113),Z7180,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4156,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1281 93),Z5480,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1968,Z6449,Z1968,Z1968⟩,⟨(R u49 Z2895 49),Z7567,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z568 12),Z4486,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1408,Z5671,Z1408,Z1408⟩,⟨(R Z2183 u108 108),(R (R Z6634 u44 44) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3183⟩,⟨⟨(R Z932 u84 84),(R Z4812 u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1553,Z5976,Z1553,Z1553⟩,⟨(R u109 Z2360 109),Z6857,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3531⟩⟩,⟨⟨⟨Z141,Z3843,Z141,Z141⟩,⟨Z1155,Z5252,Z1155,Z1155⟩,⟨(R Z1843 u44 44),Z6218,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2612 113),(R (R Z7241 u44 44) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z378 u16 16),Z4230,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1332,Z5532,Z1332,Z1332⟩,⟨(R u103 Z2015 103),Z6478,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u124 Z2983 124),(R (R Z7645 u44 44) u108 108),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z693 u16 16),Z4550,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1440,(R (R Z5721 u56 56) u120 120),Z1440,Z1440⟩,⟨Z2235,Z6726,Z2235,Z2235⟩,Z3263⟩,⟨⟨(R u20 Z992 20),(R Z4861 u72 72),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u93 Z1591 93),(R (R Z6004 u44 44) u108 108),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2411 109),Z6911,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3653,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1044 29),Z5097,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1712,Z6068,Z1712,Z1712⟩,⟨(R u113 Z2508 113),(R (R Z7009 u44 44) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z263,(R Z3996 u72 72),Z263,Z263⟩,⟨Z1190,(R (R Z5299 u56 56) u120 120),Z1190,Z1190⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6378,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2734,(R (R Z7370 u44 44) u108 108),Z2734,Z2734⟩⟩,⟨⟨Z503,Z4366,Z503,Z503⟩,⟨Z1358,Z5598,Z1358,Z1358⟩,⟨(R u103 Z2057 103),Z6538,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u124 Z3033 124),Z7742,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4680 u56 56) u120 120),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1493 93),(R (R Z5784 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2315 109),Z6771,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1118,Z5148,Z1118,Z1118⟩,⟨Z1759,Z6130,Z1759,Z1759⟩,⟨(R u49 Z2525 49),(R (R Z7100 u44 44) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z298,(R (R (R Z4034 u56 56) u72 72) u120 120),Z298,Z298⟩,⟨(R u20 Z1213 20),(R (R Z5450 u56 56) u120 120),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1947,(R (R Z6422 u44 44) u108 108),Z1947,Z1947⟩,⟨(R Z2786 u120 120),Z7516,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z551,Z4430,Z551,Z551⟩,⟨Z1391,(R (R Z5643 u56 56) u120 120),Z1391,Z1391⟩,⟨Z2156,Z6592,Z2156,Z2156⟩,(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4759 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1510 29),(R (R Z5858 u56 56) u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2332 45),Z6823,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3794,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1140,(R (R Z5218 u56 56) u120 120),Z1140,Z1140⟩,⟨Z1818,Z6182,Z1818,Z1818⟩,⟨(R u49 Z2576 49),Z7203,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z356,(R (R Z4176 u56 56) u120 120),Z356,Z356⟩,⟨(R u93 Z1293 93),(R (R Z5499 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1973,Z6454,Z1973,Z1973⟩,⟨(R u113 Z2933 113),Z7573,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R (R Z4498 u56 56) u120 120),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨Z1412,(R (R Z5694 u56 56) u120 120),Z1412,Z1412⟩,⟨Z2187,(R (R Z6644 u44 44) u108 108),Z2187,Z2187⟩,(R Z3206 u128 128)⟩,⟨⟨(R u20 Z941 20),(R Z4821 u72 72),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u29 Z1557 29),Z5984,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2364 109),(R (R Z6866 u44 44) u108 108),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3547⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z3854,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1167,Z5257,Z1167,Z1167⟩,⟨Z1850,Z6246,Z1850,Z1850⟩,⟨(R u113 Z2616 113),(R (R Z7273 u44 44) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4240 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1337,(R (R Z5547 u56 56) u120 120),Z1337,Z1337⟩,⟨(R u103 Z2022 103),Z6494,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u124 Z2987 124),(R (R Z7668 u44 44) u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u80 Z708 80),Z4594,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5737,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R Z2239 u108 108),Z6736,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u64 Z3280 64)⟩,⟨⟨(R u20 Z996 20),(R Z4867 u72 72),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u93 Z1595 93),Z6016,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2421 109),Z6948,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3677,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1082 93),(R (R Z5111 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1735,(R (R Z6075 u44 44) u108 108),Z1735,Z1735⟩,⟨(R u113 Z2512 113),Z7037,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z272,(R Z4004 u72 72),Z272,Z272⟩,⟨Z1197,(R (R Z5308 u56 56) u120 120),Z1197,Z1197⟩,⟨Z1925,Z6392,Z1925,Z1925⟩,⟨Z2768,Z7489,Z2768,Z2768⟩⟩,⟨⟨(R Z507 u76 76),Z4378,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1368,Z5607,Z1368,Z1368⟩,⟨(R (R Z2082 u72 72) u120 120),Z6546,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z3041,(R (R Z7751 u44 44) u108 108),Z3041,Z3041⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4696 u56 56) u120 120),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1497 93),(R (R Z5798 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2319 109),Z6794,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1124,Z5159,Z1124,Z1124⟩,⟨Z1763,(R (R Z6142 u44 44) u108 108),Z1763,Z1763⟩,⟨(R u113 Z2549 113),(R (R Z7111 u44 44) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z322 u39 39),(R Z4048 u72 72),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1229,Z5464,Z1229,Z1229⟩,⟨Z1953,Z6430,Z1953,Z1953⟩,⟨Z2828,Z7525,Z2828,Z2828⟩⟩,⟨⟨Z557,Z4450,Z557,Z557⟩,⟨Z1396,Z5653,Z1396,Z1396⟩,⟨(R Z2160 u44 44),Z6606,(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u20 Z894 20),(R Z4767 u72 72),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1530 93),Z5868,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2336 45),(R (R Z6832 u44 44) u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3813,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1144,(R (R Z5231 u56 56) u120 120),Z1144,Z1144⟩,⟨Z1824,Z6191,Z1824,Z1824⟩,⟨(R u49 Z2586 49),Z7216,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z363,Z4194,Z363,Z363⟩,⟨Z1316,Z5511,Z1316,Z1316⟩,⟨(R u103 Z2004 103),Z6462,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2946,(R (R Z7598 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4518,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u12 Z1416 12),(R (R Z5703 u56 56) u120 120),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2206,Z6666,Z2206,Z2206⟩,Z3211⟩,⟨⟨Z981,(R Z4831 u72 72),Z981,Z981⟩,⟨(R u29 Z1567 29),Z5992,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2383 45),Z6890,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3569⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3874,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1172,Z5263,Z1172,Z1172⟩,⟨Z1857,Z6264,Z1857,Z1857⟩,⟨(R u20 Z2644 20),(R (R Z7313 u44 44) u108 108),(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩,⟨⟨(R u65 Z452 65),Z4316,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1344,(R (R Z5555 u56 56) u120 120),Z1344,Z1344⟩,⟨(R u103 Z2027 103),Z6502,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2992,(R (R Z7690 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4608 u56 56) u120 120),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1474 29),Z5745,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2298 45),Z6742,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3318⟩,⟨⟨(R u20 Z1000 20),(R Z4875 u72 72),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u80 Z1638 80),Z6035,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2435,Z6960,Z2435,Z2435⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3637,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z1005 20),(R (R (R Z4899 u56 56) u72 72) u120 120),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1654 u128 128),Z6054,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R Z6975 u44 44) u108 108),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z226 65),Z3889,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1179,Z5276,Z1179,Z1179⟩,⟨Z1867,Z6356,Z1867,Z1867⟩,⟨(R u49 Z2682 49),Z7330,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u12 Z472 12),Z4336,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1350,Z5579,Z1350,Z1350⟩,⟨Z2043,Z6512,Z2043,Z2043⟩,⟨(R Z3024 u60 60),(R (R Z7713 u44 44) u108 108),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4658 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1486 93),Z5759,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2304 45),Z6756,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3339⟩⟩,⟨⟨⟨Z35,Z3707,Z35,Z35⟩,⟨Z1101,Z5133,Z1101,Z1101⟩,⟨Z1751,Z6090,Z1751,Z1751⟩,⟨(R u113 Z2517 113),Z7057,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z291,(R Z4016 u72 72),Z291,Z291⟩,⟨(R u20 Z1202 20),Z5426,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1937,Z6408,Z1937,Z1937⟩,⟨Z2779,Z7495,Z2779,Z2779⟩⟩,⟨⟨Z512,Z4404,Z512,Z512⟩,⟨Z1383,Z5615,Z1383,Z1383⟩,⟨(R u109 Z2116 109),Z6562,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3051,(R (R Z7777 u44 44) u108 108),Z3051,Z3051⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4714 u56 56) u120 120),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1503 29),(R (R Z5812 u56 56) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2324 109),Z6807,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3437⟩⟩,⟨⟨⟨Z87,Z3760,Z87,Z87⟩,⟨Z1132,Z5173,Z1132,Z1132⟩,⟨(R u103 Z1796 103),Z6152,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2554 113),Z7176,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u103 Z342 103),Z4138,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),Z5476,(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨Z1965,Z6440,Z1965,Z1965⟩,⟨(R u103 Z2833 103),(R (R Z7547 u44 44) u108 108),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z562 u76 76),Z4466,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1404,(R (R Z5659 u56 56) u120 120),Z1404,Z1404⟩,⟨Z2179,Z6624,Z2179,Z2179⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z929,(R Z4804 u72 72),Z929,Z929⟩,⟨(R u93 Z1535 93),Z5960,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2357 109),Z6848,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3820,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1149,Z5246,Z1149,Z1149⟩,⟨Z1834,(R (R Z6206 u44 44) u108 108),Z1834,Z1834⟩,⟨(R u113 Z2603 113),Z7230,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z374 u16 16),Z4210,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1328,Z5527,Z1328,Z1328⟩,⟨(R u103 Z2010 103),Z6472,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u124 Z2975 124),(R (R Z7636 u44 44) u108 108),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4538 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u12 Z1425 12),(R (R Z5713 u56 56) u120 120),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2230,Z6720,Z2230,Z2230⟩,(R Z3259 u128 128)⟩,⟨⟨Z988,(R Z4854 u72 72),Z988,Z988⟩,⟨(R u93 Z1582 93),(R (R Z6001 u44 44) u108 108),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2398 45),Z6905,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3645,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z1009 20),Z5092,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6062,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2505 49),(R (R Z6985 u44 44) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z255,(R Z3990 u72 72),Z255,Z255⟩,⟨Z1184,(R (R Z5294 u56 56) u120 120),Z1184,Z1184⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6366,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2719 113),Z7349,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z492,(R (R Z4354 u56 56) u120 120),Z492,Z492⟩,⟨Z1355,Z5593,Z1355,Z1355⟩,⟨(R (R Z2053 u39 39) u56 56),Z6526,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u124 Z3030 124),Z7733,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u80 Z755 80),Z4670,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1490 93),Z5773,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2312 45),Z6767,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3715,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1114,Z5139,Z1114,Z1114⟩,⟨Z1756,Z6122,Z1756,Z1756⟩,⟨Z2522,(R (R Z7088 u44 44) u108 108),Z2522,Z2522⟩⟩,⟨⟨(R Z295 u72 72),(R Z4028 u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u20 Z1207 20),Z5436,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1944,Z6416,Z1944,Z1944⟩,⟨(R Z2783 u120 120),Z7506,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u12 Z522 12),Z4418,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1388,(R (R Z5634 u56 56) u120 120),Z1388,Z1388⟩,⟨Z2136,Z6580,Z2136,Z2136⟩,⟨(R u124 Z3093 124),(R (R Z7798 u44 44) u108 108),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4730,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1507 29),(R (R Z5848 u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2329,Z6818,Z2329,Z2329⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3765,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1136,(R (R Z5183 u56 56) u120 120),Z1136,Z1136⟩,⟨(R u103 Z1809 103),Z6170,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2558 113),(R (R Z7181 u44 44) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4162,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1286 93),(R (R Z5490 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1969,Z6450,Z1969,Z1969⟩,⟨(R u113 Z2921 113),Z7570,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z573 12),Z4490,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1409,Z5675,Z1409,Z1409⟩,⟨(R Z2184 u108 108),(R (R Z6636 u44 44) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3201⟩,⟨⟨(R Z933 u84 84),(R Z4815 u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u29 Z1554 29),Z5978,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2361 109),(R (R Z6863 u44 44) u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3533⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z3847,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨Z1158,Z5253,Z1158,Z1158⟩,⟨Z1845,Z6224,Z1845,Z1845⟩,⟨(R u113 Z2613 113),Z7246,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z379 u16 16),Z4234,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1333,Z5537,Z1333,Z1333⟩,⟨(R u103 Z2016 103),Z6480,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u124 Z2984 124),(R (R Z7653 u44 44) u108 108),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R Z694 u16 16),Z4556,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u124 Z1443 124),Z5723,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2236 u108 108),Z6731,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u64 Z3267 64)⟩,⟨⟨(R u20 Z993 20),(R Z4863 u72 72),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u93 Z1592 93),Z6006,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2412 109),(R (R Z6925 u44 44) u108 108),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3656,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1070 93),(R (R Z5098 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1723,Z6070,Z1723,Z1723⟩,⟨(R u113 Z2509 113),(R (R Z7017 u44 44) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z267,(R Z3998 u72 72),Z267,Z267⟩,⟨Z1193,Z5302,Z1193,Z1193⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6380,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2742,(R (R Z7377 u44 44) u108 108),Z2742,Z2742⟩⟩,⟨⟨Z504,Z4370,Z504,Z504⟩,⟨Z1359,Z5599,Z1359,Z1359⟩,⟨(R u103 Z2058 103),Z6540,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u124 Z3034 124),(R (R Z7748 u44 44) u108 108),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u80 Z760 80),Z4686,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u93 Z1494 93),(R (R Z5785 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2316 109),(R (R Z6772 u44 44) u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3722,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1119,Z5150,Z1119,Z1119⟩,⟨Z1760,Z6132,Z1760,Z1760⟩,⟨(R u49 Z2528 49),Z7101,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z299 u72 72),(R (R (R Z4036 u56 56) u72 72) u120 120),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1215,Z5455,Z1215,Z1215⟩,⟨Z1948,(R (R Z6424 u44 44) u108 108),Z1948,Z1948⟩,⟨Z2787,Z7518,Z2787,Z2787⟩⟩,⟨⟨Z554,Z4434,Z554,Z554⟩,⟨Z1393,(R (R Z5648 u56 56) u120 120),Z1393,Z1393⟩,⟨(R Z2157 u44 44),Z6596,(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4761 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1527 93),(R (R Z5859 u56 56) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2333 45),Z6824,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3795,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1141,Z5221,Z1141,Z1141⟩,⟨Z1819,Z6184,Z1819,Z1819⟩,⟨(R u49 Z2577 49),Z7204,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z357,Z4182,Z357,Z357⟩,⟨Z1304,Z5501,Z1304,Z1304⟩,⟨Z1974,Z6456,Z1974,Z1974⟩,⟨(R u113 Z2934 113),Z7580,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R (R Z4500 u56 56) u120 120),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨Z1413,Z5697,Z1413,Z1413⟩,⟨(R Z2188 u108 108),(R (R Z6648 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R Z3207 u128 128)⟩,⟨⟨Z962,(R (R (R Z4822 u56 56) u72 72) u120 120),Z962,Z962⟩,⟨(R u29 Z1564 29),Z5986,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2365 109),(R (R Z6867 u44 44) u108 108),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3563⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3861,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1169,Z5258,Z1169,Z1169⟩,⟨Z1851,Z6252,Z1851,Z1851⟩,⟨(R u113 Z2617 113),(R (R Z7274 u44 44) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4246,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1341,Z5549,Z1341,Z1341⟩,⟨(R u103 Z2024 103),Z6496,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u124 Z2988 124),(R (R Z7670 u44 44) u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u80 Z709 80),Z4604,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1469 29),(R (R Z5739 u56 56) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2240 u108 108),Z6737,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u64 (R (R Z3286 u56 56) u60 60) 64)⟩,⟨⟨(R u20 Z997 20),(R Z4869 u72 72),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1606,Z6020,Z1606,Z1606⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z6952 u44 44) u108 108),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3679,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1083 93),Z5116,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1736,Z6078,Z1736,Z1736⟩,⟨(R u113 Z2513 113),Z7041,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z281,(R Z4006 u72 72),Z281,Z281⟩,⟨Z1198,(R (R Z5309 u56 56) u120 120),Z1198,Z1198⟩,⟨Z1928,Z6394,Z1928,Z1928⟩,⟨Z2769,Z7490,Z2769,Z2769⟩⟩,⟨⟨(R Z508 u76 76),Z4386,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1374,Z5608,Z1374,Z1374⟩,⟨Z2083,Z6548,Z2083,Z2083⟩,⟨Z3042,(R (R Z7752 u44 44) u108 108),Z3042,Z3042⟩⟩,⟨⟨(R u80 Z813 80),Z4702,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1498 93),Z5800,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2320 109),Z6795,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3741,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1125,Z5160,Z1125,Z1125⟩,⟨Z1765,(R (R Z6144 u44 44) u108 108),Z1765,Z1765⟩,⟨(R u113 Z2550 113),Z7112,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z323 u39 39),Z4122,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5466,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1956,Z6432,Z1956,Z1956⟩,⟨(R u103 Z2829 103),(R (R Z7532 u44 44) u108 108),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z558,Z4452,Z558,Z558⟩,⟨Z1400,Z5654,Z1400,Z1400⟩,⟨(R Z2162 u44 44),Z6608,(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z908,(R Z4774 u72 72),Z908,Z908⟩,⟨(R u93 Z1531 93),(R (R Z5871 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2337 45),Z6833,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3814,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1145,Z5235,Z1145,Z1145⟩,⟨Z1825,Z6192,Z1825,Z1825⟩,⟨(R u49 Z2587 49),Z7219,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z365,Z4198,Z365,Z365⟩,⟨Z1321,(R (R Z5517 u56 56) u120 120),Z1321,Z1321⟩,⟨(R u103 Z2006 103),Z6464,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2965,(R (R Z7612 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4526,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u20 Z1418 20),(R (R Z5704 u56 56) u120 120),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2209,Z6713,Z2209,Z2209⟩,(R u64 Z3216 64)⟩,⟨⟨(R Z983 u84 84),(R (R (R Z4834 u56 56) u72 72) u120 120),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u29 Z1568 29),Z5994,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2385 45),Z6893,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3570⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3875,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1173,(R (R Z5264 u56 56) u120 120),Z1173,Z1173⟩,⟨Z1860,(R (R Z6266 u44 44) u108 108),Z1860,Z1860⟩,⟨(R (R Z2649 u56 56) u60 60),Z7318,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z455,Z4318,Z455,Z455⟩,⟨Z1345,(R (R Z5568 u56 56) u120 120),Z1345,Z1345⟩,⟨(R u103 Z2028 103),Z6504,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2997,Z7692,Z2997,Z2997⟩⟩,⟨⟨Z714,Z4614,Z714,Z714⟩,⟨(R u29 Z1477 29),(R (R Z5748 u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2299 45),Z6750,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3326⟩,⟨⟨(R u20 Z1001 20),(R (R (R Z4885 u56 56) u72 72) u120 120),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u80 Z1640 80),Z6038,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u64 Z2449 64),(R (R Z6964 u44 44) u108 108),(R u64 Z2449 64),(R u64 Z2449 64)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z1006 20),(R (R (R Z4900 u56 56) u72 72) u120 120),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6056,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2490 49),Z6977,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3890,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1180,Z5278,Z1180,Z1180⟩,⟨(R Z1868 u108 108),Z6358,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2708 113),Z7332,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u12 Z475 12),Z4342,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1352,(R (R Z5582 u56 56) u120 120),Z1352,Z1352⟩,⟨Z2045,Z6516,Z2045,Z2045⟩,⟨(R u124 Z3026 124),(R (R Z7714 u44 44) u108 108),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4660 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1487 93),Z5760,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2306 45),(R (R Z6757 u44 44) u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3708,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1107,(R (R Z5134 u56 56) u120 120),Z1107,Z1107⟩,⟨Z1752,Z6114,Z1752,Z1752⟩,⟨(R u113 Z2518 113),(R (R Z7061 u44 44) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z292,(R Z4022 u72 72),Z292,Z292⟩,⟨Z1203,(R (R Z5427 u56 56) u120 120),Z1203,Z1203⟩,⟨Z1940,Z6410,Z1940,Z1940⟩,⟨Z2780,Z7501,Z2780,Z2780⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4406 u56 56) u120 120),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1384,Z5616,Z1384,Z1384⟩,⟨(R u109 Z2121 109),(R (R Z6574 u44 44) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3080 124),(R (R Z7778 u44 44) u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R Z4716 u56 56) u120 120),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1504 29),(R (R Z5813 u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2325 109),Z6810,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3761,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1133,(R (R Z5174 u56 56) u120 120),Z1133,Z1133⟩,⟨(R u103 Z1797 103),Z6154,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2555 113),Z7177,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z343,Z4142,Z343,Z343⟩,⟨Z1254,(R (R Z5477 u56 56) u120 120),Z1254,Z1254⟩,⟨Z1966,Z6442,Z1966,Z1966⟩,⟨(R Z2835 u120 120),(R (R Z7549 u44 44) u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z563 u76 76),Z4470,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1406,Z5666,Z1406,Z1406⟩,⟨Z2180,(R (R Z6630 u44 44) u108 108),Z2180,Z2180⟩,Z3158⟩,⟨⟨(R Z930 u84 84),(R (R (R Z4809 u56 56) u72 72) u120 120),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1536 93),Z5964,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2358 109),(R (R Z6849 u44 44) u108 108),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1151,Z5247,Z1151,Z1151⟩,⟨Z1837,(R (R Z6208 u44 44) u108 108),Z1837,Z1837⟩,⟨(R u113 Z2604 113),(R (R Z7231 u44 44) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z375 u16 16),Z4218,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1329,(R (R Z5528 u56 56) u120 120),Z1329,Z1329⟩,⟨(R u103 Z2011 103),Z6474,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u124 Z2976 124),Z7637,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z671,(R (R Z4540 u56 56) u120 120),Z671,Z671⟩,⟨(R u20 (R u12 Z1427 12) 20),Z5716,(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨Z2231,Z6723,Z2231,Z2231⟩,(R Z3260 u128 128)⟩,⟨⟨(R u20 Z990 20),(R (R (R Z4855 u56 56) u72 72) u120 120),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u93 Z1583 93),(R (R Z6002 u44 44) u108 108),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2409 109),Z6906,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z1015 20),Z5093,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6064,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2506 113),Z6987,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z261,(R Z3992 u72 72),Z261,Z261⟩,⟨Z1186,Z5297,Z1186,Z1186⟩,⟨(R u109 Z1905 109),Z6368,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2720 113),(R (R Z7355 u44 44) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z495,(R (R Z4356 u56 56) u120 120),Z495,Z495⟩,⟨Z1356,(R (R Z5594 u56 56) u120 120),Z1356,Z1356⟩,⟨(R (R Z2055 u39 39) u56 56),Z6534,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u124 Z3031 124),(R (R Z7734 u44 44) u108 108),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u80 Z756 80),Z4676,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1491 93),(R (R Z5775 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2313 109),Z6768,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1116,Z5141,Z1116,Z1116⟩,⟨Z1757,Z6124,Z1757,Z1757⟩,⟨(R u49 Z2523 49),Z7089,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4030 u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1209,(R (R Z5439 u56 56) u120 120),Z1209,Z1209⟩,⟨Z1945,Z6418,Z1945,Z1945⟩,⟨(R Z2784 u120 120),Z7507,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z531,Z4422,Z531,Z531⟩,⟨Z1389,Z5637,Z1389,Z1389⟩,⟨Z2144,Z6584,Z2144,Z2144⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R Z7818 u44 44) u108 108),(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4755 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1508 29),(R (R Z5849 u56 56) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2330 45),Z6821,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3767,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1137,(R (R Z5188 u56 56) u120 120),Z1137,Z1137⟩,⟨(R u103 Z1810 103),Z6178,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2574,Z7182,Z2574,Z2574⟩⟩,⟨⟨(R Z347 u72 72),Z4166,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1287 93),Z5493,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1971,Z6451,Z1971,Z1971⟩,⟨(R u113 Z2927 113),(R (R Z7571 u44 44) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z579 12),Z4494,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1410,(R (R Z5676 u56 56) u120 120),Z1410,Z1410⟩,⟨(R Z2185 u108 108),(R (R Z6638 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3202⟩,⟨⟨Z934,(R Z4816 u72 72),Z934,Z934⟩,⟨(R u29 Z1555 29),Z5980,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2362 109),(R (R Z6864 u44 44) u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3536⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3848,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1160,(R (R Z5254 u56 56) u120 120),Z1160,Z1160⟩,⟨Z1847,Z6226,Z1847,Z1847⟩,⟨(R u113 Z2614 113),(R (R Z7250 u44 44) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z406,Z4236,Z406,Z406⟩,⟨Z1335,(R (R Z5538 u56 56) u120 120),Z1335,Z1335⟩,⟨(R u103 Z2019 103),Z6486,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u124 Z2985 124),(R (R Z7660 u44 44) u108 108),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4574 u56 56) u120 120),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u124 Z1446 124),Z5724,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R Z2237 u108 108),Z6732,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u64 Z3268 64)⟩,⟨⟨(R u20 Z994 20),(R (R (R Z4864 u56 56) u72 72) u120 120),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u93 Z1593 93),Z6008,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6946,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3672,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1076 93),Z5101,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1733,Z6072,Z1733,Z1733⟩,⟨(R u113 Z2510 113),(R (R Z7019 u44 44) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z269,(R Z4000 u72 72),Z269,Z269⟩,⟨Z1195,(R (R Z5303 u56 56) u120 120),Z1195,Z1195⟩,⟨(R u109 Z1917 109),Z6382,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2754,(R (R Z7379 u44 44) u108 108),Z2754,Z2754⟩⟩,⟨⟨Z505,Z4374,Z505,Z505⟩,⟨Z1360,Z5601,Z1360,Z1360⟩,⟨(R u103 Z2061 103),(R (R Z6542 u44 44) u108 108),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u124 Z3035 124),(R (R Z7749 u44 44) u108 108),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z776,Z4690,Z776,Z776⟩,⟨(R u93 Z1495 93),Z5796,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2317 109),Z6777,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3724,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1121,(R (R Z5153 u56 56) u120 120),Z1121,Z1121⟩,⟨Z1761,Z6136,Z1761,Z1761⟩,⟨(R u49 Z2530 49),Z7107,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z300,(R Z4042 u72 72),Z300,Z300⟩,⟨(R u20 Z1218 20),Z5459,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1950,Z6426,Z1950,Z1950⟩,⟨(R (R Z2810 u39 39) u56 56),Z7520,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z555,Z4442,Z555,Z555⟩,⟨Z1394,(R (R Z5649 u56 56) u120 120),Z1394,Z1394⟩,⟨(R Z2158 u44 44),(R (R Z6602 u44 44) u108 108),(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4764 u56 56) u72 72) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1528 93),(R (R Z5864 u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2334 45),Z6826,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3799,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1142,Z5229,Z1142,Z1142⟩,⟨Z1821,Z6186,Z1821,Z1821⟩,⟨(R u49 Z2578 49),(R (R Z7208 u44 44) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z359,Z4186,Z359,Z359⟩,⟨Z1307,(R (R Z5504 u56 56) u120 120),Z1307,Z1307⟩,⟨Z1975,Z6458,Z1975,Z1975⟩,⟨(R u113 Z2939 113),(R (R Z7581 u44 44) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z4506,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨Z1414,(R (R Z5698 u56 56) u120 120),Z1414,Z1414⟩,⟨Z2189,Z6656,Z2189,Z2189⟩,(R Z3208 u128 128)⟩,⟨⟨Z979,(R Z4824 u72 72),Z979,Z979⟩,⟨(R u29 Z1565 29),Z5988,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2381,Z6887,Z2381,Z2381⟩,Z3564⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3866,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1170,Z5259,Z1170,Z1170⟩,⟨Z1854,Z6254,Z1854,Z1854⟩,⟨Z2626,Z7290,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z446 65),Z4250,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1342,Z5552,Z1342,Z1342⟩,⟨(R u103 Z2025 103),Z6498,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2990,(R (R Z7671 u44 44) u108 108),Z2990,Z2990⟩⟩,⟨⟨(R u80 Z710 80),(R (R Z4605 u56 56) u120 120),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1470 29),Z5741,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2241,Z6740,Z2241,Z2241⟩,(R u64 (R Z3287 u60 60) 64)⟩,⟨⟨(R u20 Z998 20),(R (R (R Z4872 u56 56) u72 72) u120 120),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u64 Z1624 64),Z6024,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6953,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3689,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1091,Z5117,Z1091,Z1091⟩,⟨Z1737,Z6080,Z1737,Z1737⟩,⟨(R u113 Z2514 113),Z7042,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z282,(R Z4010 u72 72),Z282,Z282⟩,⟨Z1199,Z5420,Z1199,Z1199⟩,⟨Z1930,Z6402,Z1930,Z1930⟩,⟨Z2770,Z7491,Z2770,Z2770⟩⟩,⟨⟨(R Z509 u76 76),Z4394,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1380,Z5610,Z1380,Z1380⟩,⟨(R u45 Z2084 45),Z6552,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3043,(R (R Z7769 u44 44) u108 108),Z3043,Z3043⟩⟩,⟨⟨(R u80 Z819 80),Z4704,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1499 93),(R (R Z5803 u56 56) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2321 109),(R (R Z6799 u44 44) u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1127,(R (R Z5161 u56 56) u120 120),Z1127,Z1127⟩,⟨(R Z1788 u39 39),Z6146,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2551 113),(R (R Z7121 u44 44) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z325 u39 39),Z4130,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R Z5469 u56 56) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z1957,Z6434,Z1957,Z1957⟩,⟨(R u103 Z2830 103),Z7533,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4454 u56 56) u120 120),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1401,Z5656,Z1401,Z1401⟩,⟨Z2170,Z6612,Z2170,Z2170⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z926,(R (R (R Z4780 u56 56) u72 72) u120 120),Z926,Z926⟩,⟨(R u93 Z1532 93),Z5954,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2338 45),Z6835,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3816,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1146,Z5237,Z1146,Z1146⟩,⟨Z1828,Z6198,Z1828,Z1828⟩,⟨(R u49 Z2589 49),(R (R Z7220 u44 44) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z366,Z4200,Z366,Z366⟩,⟨Z1322,Z5520,Z1322,Z1322⟩,⟨(R u103 Z2007 103),(R (R Z6466 u44 44) u108 108),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R Z2967 u60 60),(R (R Z7613 u44 44) u108 108),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4530,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u12 Z1419 12),Z5708,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R Z2211 u44 44),Z6714,(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u64 Z3217 64)⟩,⟨⟨(R Z984 u84 84),(R Z4837 u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u29 Z1569 29),Z5996,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2386 45),(R (R Z6894 u44 44) u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3572⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3877,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1175,Z5270,Z1175,Z1175⟩,⟨Z1863,Z6270,Z1863,Z1863⟩,⟨(R u124 Z2662 124),Z7320,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z459,Z4322,Z459,Z459⟩,⟨Z1347,Z5571,Z1347,Z1347⟩,⟨(R u103 Z2029 103),(R (R Z6506 u44 44) u108 108),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2999,(R (R Z7698 u44 44) u108 108),Z2999,Z2999⟩⟩,⟨⟨Z722,Z4616,Z722,Z722⟩,⟨(R u29 Z1483 29),(R (R Z5749 u56 56) u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2300 45),Z6751,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3328⟩,⟨⟨(R u20 Z1002 20),(R Z4888 u72 72),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u80 Z1644 80),Z6046,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6966,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3632⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33616 ok33616)
