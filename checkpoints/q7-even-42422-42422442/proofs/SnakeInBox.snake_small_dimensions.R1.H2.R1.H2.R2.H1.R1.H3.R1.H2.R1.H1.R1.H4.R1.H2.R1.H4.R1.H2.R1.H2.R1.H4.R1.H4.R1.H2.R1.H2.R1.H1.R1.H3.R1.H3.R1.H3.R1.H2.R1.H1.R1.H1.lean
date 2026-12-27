import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s22320 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7896026213243641315372) (lf 57349) (lf 57349)) (node (lf 15637733513) (lf 108860778528776) (lf 15637733513) (lf 15637733513)) (lf 128106595147913) (lf 135256306680024)) (node (node (lf 13490004103) (lf 116560447045686) (lf 13490004103) (lf 13490004103)) (node (lf 35737416622097) (lf 7305793440084505690132) (lf 35737416622097) (lf 35737416622097)) (lf 119311441748119) (lf 3162407)) (node (node (lf 114910844559503) (lf 1098963530625744908) (lf 114910844559503) (lf 114910844559503)) (node (lf 35737953558553) (lf 14497218640) (lf 35737953558553) (lf 35737953558553)) (lf 123710025179345) (lf 3252619)) (node (node (lf 31337759301641) (lf 792724804284579878) (lf 31337759301641) (lf 31337759301641)) (lf 8523341855) (lf 7449976939) (lf 86871619387416))) (node (node (node (lf 2483134469) (lf 9371900847131911159852) (lf 2483134469) (lf 2483134469)) (node (lf 1044936280432214152) (lf 8560172030501967134728) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 15705137290) (lf 140204243271902)) (node (node (lf 3020005387) (lf 7896161332227578953792) (lf 3020005387) (lf 3020005387)) (node (lf 1466419) (lf 7305739397988488773654) (lf 1466419) (lf 1466419)) (lf 14564384969) (lf 3211577)) (node (node (lf 7748434236364146507923) (lf 1107970730014720014) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115288703129) (lf 16375611508) (lf 106115288703129) (lf 106115288703129)) (lf 1876069) (lf 7822104113566684741648)) (node (node (lf 1302683) (lf 1071953478740197424) (lf 1302683) (lf 1302683)) (lf 11806492703664705601584) (lf 131407344877742) (lf 117657945423896))) (node (node (node (lf 1006706695) (lf 9371810776238875213870) (lf 1006706695) (lf 1006706695)) (node (lf 97318390243469) (lf 129751768203276) (lf 97318390243469) (lf 97318390243469)) (lf 15034097808) (lf 3211529)) (node (node (lf 9961448974183116652550) (lf 139652204838996) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 101716973740197) (lf 127554489745446) (lf 101716973740197) (lf 101716973740197)) (lf 1810635) (lf 3162439)) (node (node (lf 954862087049461892) (lf 882790749182656534) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1548459) (lf 891813889879621688) (lf 1548459) (lf 1548459)) (lf 16443547845) (lf 6641611572038928285712)) (node (node (lf 1351717) (lf 118760544624710) (lf 1351717) (lf 1351717)) (lf 1026937276696404100) (lf 2007269) (lf 7084369466302363254814))) (node (node (node (lf 13355835527) (lf 7822284277342989189172) (lf 13355835527) (lf 13355835527)) (node (lf 61026049777679) (lf 127552879132686) (lf 61026049777679) (lf 61026049777679)) (lf 134704738771155) (lf 3375389)) (node (node (lf 26939175854093) (lf 1071941932593037320) (lf 26939175854093) (lf 26939175854093)) (node (lf 93696104730988573316399126) (lf 129754720993336) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 8523604055) (lf 3408225)) (node (node (lf 100615985504407) (lf 15838961772) (lf 100615985504407) (lf 100615985504407)) (lf 12953559221) (lf 16040911047) (lf 9371765723749927010320)) (node (node (lf 12282355879) (lf 76974940848136) (lf 12282355879) (lf 12282355879)) (lf 57729796874311) (lf 16577781943) (lf 117658348077086)))) (node (node (node (node (lf 1138821) (lf 105564659515436) (lf 1138821) (lf 1138821)) (node (lf 12416491657) (lf 135249057988616) (lf 12416491657) (lf 12416491657)) (lf 128107668906181) (lf 135255501242552)) (node (node (lf 13490004101) (lf 7896161326730020814902) (lf 13490004101) (lf 13490004101)) (node (lf 1369129474381414416) (lf 7674737328758622568468) (lf 1369129474381414416) (lf 1369129474381414416)) (lf 122609976533143) (lf 3309863)) (node (node (lf 114910844559497) (lf 10403037198) (lf 114910844559497) (lf 114910844559497)) (node (lf 1405158271937314840) (lf 13959692368) (lf 1405158271937314840) (lf 1405158271937314840)) (lf 123709958095056) (lf 3416479)) (node (node (lf 84122774184073) (lf 936839992360697894) (lf 84122774184073) (lf 84122774184073)) (lf 17114341567) (lf 16040943787) (lf 95667712540696))) (node (node (node (lf 4630814725) (lf 6715425586424339398702) (lf 4630814725) (lf 4630814725)) (node (lf 15772000427) (lf 8560226073697495678984) (lf 15772000427) (lf 15772000427)) (lf 5436383245) (lf 1148553160883421374)) (node (node (lf 368653) (lf 9371909865326282195008) (lf 368653) (lf 368653)) (node (lf 12148170899) (lf 8560226081394077073430) (lf 12148170899) (lf 12148170899)) (lf 14564368585) (lf 3473723)) (node (node (lf 46732801155093) (lf 747682760227078164) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622745) (lf 1062968270456193062) (lf 12416622745) (lf 12416622745)) (lf 7047258149) (lf 6715326490739862650896)) (node (node (lf 19059408916) (lf 891813891691561016) (lf 19059408916) (lf 19059408916)) (lf 869299194305118384) (lf 111830139851395719213236274) (lf 6715389548831227346974))) (node (node (node (lf 1543626759) (lf 117659421818926) (lf 1543626759) (lf 1543626759)) (node (lf 6936768500368374268044) (lf 7305739392490930634764) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 7718215763) (lf 3326217)) (node (node (lf 96216999387271) (lf 698136016694919176) (lf 96216999387271) (lf 96216999387271)) (node (lf 103915996881045) (lf 108863462883376) (lf 103915996881045) (lf 103915996881045)) (lf 1826971) (lf 3342663)) (node (node (lf 47830433718291) (lf 1044920335768289302) (lf 47830433718291) (lf 47830433718291)) (node (lf 1564827) (lf 8560181070686570725444) (lf 1564827) (lf 1564827)) (lf 7449944167) (lf 95667175669776)) (node (node (lf 1315106070263537668) (lf 1107994370387132486) (lf 1315106070263537668) (lf 1315106070263537668)) (lf 12027736550504451858438) (lf 16443416757) (lf 105563719991326))) (node (node (node (lf 7305658333200028598407) (lf 116560312827956) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131403519221927) (lf 1062968268845580302) (lf 131403519221927) (lf 131403519221927)) (lf 134704738771141) (lf 3490077)) (node (node (lf 44533509398543) (lf 698140415009931276) (lf 44533509398543) (lf 44533509398543)) (node (lf 135801968418967) (lf 14497120324) (lf 135801968418967) (lf 135801968418967)) (lf 17114603743) (lf 3539297)) (node (node (lf 100615985488019) (lf 1269888) (lf 100615985488019) (lf 100615985488019)) (lf 1548469) (lf 15503777959) (lf 9371810759746200797200)) (node (node (lf 100617059360903) (lf 7231790284410349322248) (lf 100617059360903) (lf 100617059360903)) (lf 44535120437257) (lf 140204310192311) (lf 7822203208151649861676)))) (node (node (node (node (lf 1204363) (lf 9371810775139363586092) (lf 1204363) (lf 1204363)) (node (lf 15637881009) (lf 7231952413996934955016) (lf 15637881009) (lf 15637881009)) (lf 119311039013001) (lf 16376496348)) (node (node (lf 13490135177) (lf 9371909859828724056118) (lf 13490135177) (lf 13490135177)) (node (lf 12953460911) (lf 96767089967126) (lf 12953460911) (lf 12953460911)) (lf 9076798002144061571222) (lf 3359023)) (node (node (lf 936845489248256136) (lf 828747553117241358) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12416639157) (lf 1769600) (lf 12416639157) (lf 12416639157)) (lf 1594336947366314084) (lf 3441023)) (node (node (lf 119309428007061) (lf 1098969578946330662) (lf 119309428007061) (lf 119309428007061)) (lf 12819226783) (lf 15906726061) (lf 7896017195049270280216))) (node (node (node (lf 13221568645) (lf 98967723868206) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131661) (lf 6789068428839538032652) (lf 26941055131661) (lf 26941055131661)) (lf 1712209) (lf 3187075)) (node (node (lf 774698310208405636) (lf 1736788) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1089971177462849682) (lf 129753378816036) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 14564270233) (lf 3375425)) (node (node (lf 117108257235091) (lf 936833944576983060) (lf 117108257235091) (lf 117108257235091)) (node (lf 1515673) (lf 891809491833110576) (lf 1515673) (lf 1515673)) (lf 7852564517) (lf 9371657637358869921808)) (node (node (lf 1288081174635470870) (lf 891820488761327684) (lf 1288081174635470870) (lf 1288081174635470870)) (lf 106115490054320) (lf 1108019665060905138) (lf 94568603549726))) (node (node (node (lf 4764917767) (lf 116559910174766) (lf 4764917767) (lf 4764917767)) (node (lf 8707709976289488437388) (lf 82472901722126) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 16309215443) (lf 3408145)) (node (node (lf 6420178585566483398790) (lf 738675560167014408) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9002857885867424759956) (lf 129754184122416) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 999920077649821850) (lf 3539285)) (node (node (lf 47832447000599) (lf 11812429872) (lf 47832447000599) (lf 47832447000599)) (node (lf 855787295240175770) (lf 1071975471724216388) (lf 855787295240175770) (lf 855787295240175770)) (lf 7449927751) (lf 7084360451406527102992)) (node (node (lf 12148056197) (lf 127557845606504) (lf 12148056197) (lf 12148056197)) (lf 117661167575174) (lf 69826975031351) (lf 9371810767442782191646))) (node (node (node (lf 9739988966106397196292) (lf 7896161325630509187124) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8781505959783715651750) (lf 108861583835156) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 134704470204565) (lf 3440927)) (node (node (lf 44533509398537) (lf 792718755963994124) (lf 44533509398537) (lf 44533509398537)) (node (lf 9076653869361651925158) (lf 135253084520516) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 17114587295) (lf 3228009)) (node (node (lf 7895918115861830975622) (lf 828752501791981604) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4362592303) (lf 1621353597059760200) (lf 116557896908816)) (node (node (lf 12416508069) (lf 82472499068936) (lf 12416508069) (lf 12416508069)) (lf 119310502125765) (lf 16577896633) (lf 6715425585324827770924)))) (node (node (node (node (lf 1409359877) (lf 1409068) (lf 1409359877) (lf 1409359877)) (node (lf 1044936280432230564) (lf 828737106817253384) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 8560226109437932765320) (lf 134156258083004)) (node (node (lf 13624254603) (lf 116561118134336) (lf 13624254603) (lf 13624254603)) (node (lf 11879686289) (lf 114359276273686) (lf 11879686289) (lf 11879686289)) (lf 14564384981) (lf 3244337)) (node (node (lf 12013707411) (lf 118757658837006) (lf 12013707411) (lf 12013707411)) (node (lf 12416639129) (lf 15570305128) (lf 12416639129) (lf 12416639129)) (lf 1925351) (lf 6420151563962208682000)) (node (node (lf 972878684850667668) (lf 891809493645049904) (lf 972878684850667668) (lf 972878684850667668)) (lf 1581121) (lf 1648378493627318318) (lf 117657945423896))) (node (node (node (lf 11074183301) (lf 9371765740242601426990) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416781) (lf 107761535320076) (lf 59926672416781) (lf 59926672416781)) (lf 123709085524113) (lf 3350935)) (node (node (lf 1171471) (lf 1835104) (lf 1171471) (lf 1171471)) (node (lf 31339638464533) (lf 107763280150566) (lf 31339638464533) (lf 31339638464533)) (lf 680011) (lf 3547567)) (node (node (lf 810731505810817156) (lf 10403102742) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1007679) (lf 7674728341350577111096) (lf 1007679) (lf 1007679)) (lf 15638241477) (lf 94567664025616)) (node (node (lf 999886538786652302) (lf 1071964473856475204) (lf 999886538786652302) (lf 999886538786652302)) (lf 125908377215173) (lf 16443662549) (lf 9371729702649489375262))) (node (node (node (lf 11208302727) (lf 7896026217641687826484) (lf 11208302727) (lf 11208302727)) (node (lf 61026184060967) (lf 107761669537806) (lf 61026184060967) (lf 61026184060967)) (lf 64327135043605) (lf 3162391)) (node (node (lf 783713206245908614) (lf 891797947497889800) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 31339772698647) (lf 108863999754296) (lf 31339772698647) (lf 31339772698647)) (lf 1826911) (lf 3359067)) (node (node (lf 84023517546404981246148614) (lf 13288824902) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 532541) (lf 1062968272603676742) (lf 532541) (lf 532541)) (lf 16040927463) (lf 9371756716550672252944)) (node (node (lf 1368103) (lf 1071984265065775208) (lf 1368103) (lf 1368103)) (lf 1646665) (lf 17114783975) (lf 1294366))) (node (node (node (lf 9740205143287027277830) (lf 139650057355316) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8781505959233624260750) (lf 135249863294996) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1761367) (lf 3227941)) (node (node (lf 97316511015053) (lf 936833944040112140) (lf 97316511015053) (lf 97316511015053)) (node (lf 9076653868811560468630) (lf 127556637229126) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 193520556818512) (lf 3285391)) (node (node (lf 7896026205551422750854) (lf 1044925283906158628) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4228309023) (lf 15638257865) (lf 116557896908816)) (node (node (lf 11879637129) (lf 8559964864919107715080) (lf 11879637129) (lf 11879637129)) (lf 128107132035271) (lf 16443580633) (lf 9371756731943835041836))))) (node (node (node (node (node (lf 90117) (lf 100067101294636) (lf 90117) (lf 90117)) (node (lf 12416589989) (lf 114358336749576) (lf 12416589989) (lf 12416589989)) (lf 119311039013061) (lf 135256306679992)) (node (node (lf 84122371432581) (lf 117659958689846) (lf 84122371432581) (lf 84122371432581)) (node (lf 35737416605713) (lf 7674728321559367811092) (lf 35737416605713) (lf 35737416605713)) (lf 122610110881991) (lf 3211559)) (node (node (lf 97316510998665) (lf 1107970729880502284) (lf 97316510998665) (lf 97316510998665)) (node (lf 35737953542169) (lf 127557308317776) (lf 35737953542169) (lf 35737953542169)) (lf 123709890961617) (lf 3449251)) (node (node (lf 31337759285257) (lf 828753601303609382) (lf 31337759285257) (lf 31337759285257)) (lf 12953575607) (lf 16040960235) (lf 94568200896536))) (node (node (node (lf 4630618117) (lf 117659287601196) (lf 4630618117) (lf 4630618117)) (node (lf 3154485291) (lf 7674737322161552801800) (lf 3154485291) (lf 3154485291)) (lf 5436432453) (lf 140204243271870)) (node (node (lf 3020038157) (lf 116561118134336) (lf 3020038157) (lf 3020038157)) (node (lf 3691421747) (lf 7674674279463350894614) (lf 3691421747) (lf 3691421747)) (lf 14564384921) (lf 3277113)) (node (node (lf 1220629) (lf 698140415546802196) (lf 1220629) (lf 1220629)) (node (lf 12953526453) (lf 16509829238) (lf 12953526453) (lf 12953526453)) (lf 7315726437) (lf 83572547584016)) (node (node (lf 1269907) (lf 1098975076504469552) (lf 1269907) (lf 1269907)) (lf 11806492703664705568816) (lf 139654017663150) (lf 139648178307096))) (node (node (node (lf 1543577607) (lf 109962840309806) (lf 1543577607) (lf 1543577607)) (node (lf 130304007577765) (lf 135249326424076) (lf 130304007577765) (lf 130304007577765)) (lf 123159329702032) (lf 3227913)) (node (node (lf 87420906365067) (lf 139652339056726) (lf 87420906365067) (lf 87420906365067)) (node (lf 99517816152213) (lf 130853024677926) (lf 99517816152213) (lf 99517816152213)) (lf 1810587) (lf 3211591)) (node (node (lf 954862087250813060) (lf 891797948437413910) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1548443) (lf 8560226100085774745656) (lf 1548443) (lf 1548443)) (lf 16443547813) (lf 6715398548333900709904)) (node (node (lf 1315079681447600132) (lf 1044943975603830854) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 125358554259588) (lf 2007253) (lf 7822239229252087496734))) (node (node (node (lf 11208417415) (lf 7896071253637961613364) (lf 11208417415) (lf 11208417415)) (node (lf 91276186993368266130636814) (lf 129751902421006) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 134704470319301) (lf 3391773)) (node (node (lf 44531361898509) (lf 85221279006728) (lf 44531361898509) (lf 44531361898509)) (node (lf 105015777091751) (lf 135252279214136) (lf 105015777091751) (lf 105015777091751)) (lf 6376054815) (lf 3473761)) (node (node (lf 118208171548823) (lf 15973179502) (lf 118208171548823) (lf 118208171548823)) (lf 12953559213) (lf 16040911015) (lf 7379562399781945344016)) (node (node (lf 15503581351) (lf 6789032397843495747592) (lf 15503581351) (lf 15503581351)) (lf 44535120453641) (lf 16577650871) (lf 9371909846634584522782)))) (node (node (node (node (lf 1204357) (lf 7822284272944942678060) (lf 1204357) (lf 1204357)) (node (lf 15637880997) (lf 9127854088) (lf 15637880997) (lf 15637880997)) (lf 119310502109321) (lf 134155989614776)) (node (node (lf 10268844169) (lf 116560447045686) (lf 10268844169) (lf 10268844169)) (node (lf 11879702701) (lf 8560181044298291658772) (lf 11879702701) (lf 11879702701)) (lf 135804116066455) (lf 3326247)) (node (node (lf 792713258540826760) (lf 738675560569667598) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 106115288719541) (lf 15571026024) (lf 106115288719541) (lf 106115288719541)) (lf 123709958062288) (lf 3359103)) (node (node (lf 119307280507029) (lf 118758397141030) (lf 119307280507029) (lf 119307280507029)) (lf 12819292335) (lf 1941613) (lf 95667712540696))) (node (node (node (lf 9463472261) (lf 7084360467899201519662) (lf 9463472261) (lf 9463472261)) (node (lf 11745452171) (lf 1044953869933412360) (lf 11745452171) (lf 11745452171)) (lf 7315431437) (lf 70927023611969)) (node (node (lf 95117487743115) (lf 139650862661696) (lf 95117487743115) (lf 95117487743115)) (node (lf 16308936883) (lf 96768029491236) (lf 16308936883) (lf 16308936883)) (lf 14564368537) (lf 3506491)) (node (node (lf 5704687637) (lf 792718756500865044) (lf 5704687637) (lf 5704687637)) (node (lf 12953526425) (lf 7305739412282139934768) (lf 12953526425) (lf 12953526425)) (lf 7315693637) (lf 7084261372214724771856)) (node (node (lf 19059408908) (lf 936849887965347896) (lf 19059408908) (lf 19059408908)) (lf 106115624304824) (lf 16577896691) (lf 7084324430306089467934))) (node (node (node (lf 2617368583) (lf 1425454) (lf 2617368583) (lf 2617368583)) (node (lf 8707709976289488486564) (lf 7674674273965792755724) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14430150867) (lf 3162383)) (node (node (lf 96217938927759) (lf 698139315229851656) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702322458773) (lf 114361021104176) (lf 134702322458773) (lf 134702322458773)) (lf 1728715) (lf 3457357)) (node (node (lf 30238650343447) (lf 1071941933532561430) (lf 30238650343447) (lf 30238650343447)) (node (lf 1466539) (lf 8560226106682844512324) (lf 1466539) (lf 1466539)) (lf 7986815079) (lf 7895990169053459496976)) (node (node (lf 12148121765) (lf 118761215713360) (lf 12148121765) (lf 12148121765)) (lf 1468229559387742214) (lf 16443547829) (lf 7822284265248361283614))) (node (node (node (lf 1122313) (lf 117659824472116) (lf 1122313) (lf 1122313)) (node (lf 131403519221903) (lf 82473304375316) (lf 131403519221903) (lf 131403519221903)) (lf 119311307415701) (lf 3522845)) (node (node (lf 26939175837705) (lf 10403020812) (lf 26939175837705) (lf 26939175837705)) (node (lf 135802505322647) (lf 127556503011396) (lf 135802505322647) (lf 135802505322647)) (lf 15101321375) (lf 3162467)) (node (node (lf 100615985488007) (lf 1048699) (lf 100615985488007) (lf 100615985488007)) (lf 1548461) (lf 9076870068535266164902) (lf 109960827043856)) (node (node (lf 127005875364007) (lf 7305577260705321746440) (lf 127005875364007) (lf 127005875364007)) (lf 57729259970569) (lf 9372058511608756486326) (lf 7895990184446622285868)))) (node (node (node (node (lf 80273610948740) (lf 109962706092076) (lf 80273610948740) (lf 80273610948740)) (node (lf 15637815433) (lf 7305739390291907379208) (lf 15637815433) (lf 15637815433)) (lf 128107132035209) (lf 16376496316)) (node (node (lf 7379382255801213173892) (lf 139650191573046) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879702673) (lf 101165136543766) (lf 11879702673) (lf 11879702673)) (lf 9076770979996205891734) (lf 3457327)) (node (node (lf 936845489248239752) (lf 882790748645785614) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12953526455) (lf 129757942218856) (lf 12953526455) (lf 12953526455)) (lf 1892581) (lf 3539327)) (node (node (lf 119309428007049) (lf 1107976778201088038) (lf 119309428007049) (lf 119309428007049)) (lf 17114325167) (lf 15906676909) (lf 98966247473176))) (node (node (node (lf 10000375941) (lf 7084369475098456277038) (lf 10000375941) (lf 10000375941)) (node (lf 59926403964965) (lf 82472767504396) (lf 59926403964965) (lf 59926403964965)) (lf 6510223433) (lf 3195139)) (node (node (lf 94567664820362) (lf 139652204838996) (lf 94567664820362) (lf 94567664820362)) (node (lf 1482805) (lf 135250937036836) (lf 1482805) (lf 1482805)) (lf 8265118743802991411352) (lf 3408193)) (node (node (lf 99516071190661) (lf 118757658886164) (lf 99516071190661) (lf 99516071190661)) (node (lf 516157) (lf 1044953872617766960) (lf 516157) (lf 516157)) (lf 6778560549) (lf 6641602564839673528336)) (node (node (lf 1288081174635470862) (lf 936856485035114564) (lf 1288081174635470862) (lf 1288081174635470862)) (lf 1613893) (lf 2007157) (lf 9371720695450234617886))) (node (node (node (lf 4765048839) (lf 117659421818926) (lf 4765048839) (lf 4765048839)) (node (lf 1433647) (lf 90169483231246) (lf 1433647) (lf 1433647)) (lf 14430134419) (lf 3457297)) (node (node (lf 711647915559436422) (lf 747682759421771784) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 9002839869819446395028) (lf 130853695766576) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 15101305045) (lf 3359063)) (node (node (lf 30238650327059) (lf 12349300792) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548349) (lf 1108004268743245892) (lf 1548349) (lf 1548349)) (lf 7449927719) (lf 98965710602256)) (node (node (lf 99517413499013) (lf 130856380489838) (lf 99517413499013) (lf 99517413499013)) (lf 126457260597382) (lf 17114783987) (lf 109961766567966))) (node (node (node (lf 79791760533807327459983364) (lf 116560312827956) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8781442908838841073806) (lf 114359142055956) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 9003002018649834406084) (lf 3473695)) (node (node (lf 10035389090457605750796) (lf 828747552983023628) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 9076653869361651925142) (lf 13154385988) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1843297) (lf 3260777)) (node (node (lf 7896026205551489900690) (lf 882795697320525860) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 4362592287) (lf 1621353597059760200) (lf 117657408552976)) (node (node (lf 11208532105) (lf 7231799291609604079624) (lf 11208532105) (lf 11208532105)) (lf 128106595147973) (lf 16577798361) (lf 7084360466799689891884)))) (node (node (node (node (lf 2483101701) (lf 139649520484396) (lf 2483101701) (lf 2483101701)) (node (lf 1044931881714614408) (lf 7305793433487435923464) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 8560262138234951729288) (lf 70927023792239)) (node (node (lf 11476787339) (lf 117660629778496) (lf 11476787339) (lf 11476787339)) (node (lf 106114751766673) (lf 14496743446) (lf 106114751766673) (lf 106114751766673)) (lf 119311441764505) (lf 3359031)) (node (node (lf 14161191059) (lf 1044920335231418382) (lf 14161191059) (lf 14161191059)) (node (lf 1515703) (lf 135255768875116) (lf 1515703) (lf 1515703)) (lf 1990887) (lf 6641512492847125954576)) (node (node (lf 7969822186296669536392) (lf 936845489918836784) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 70922862534705) (lf 140203773485231) (lf 1245208))) (node (node (node (lf 13221666949) (lf 105564793733166) (lf 13221666949) (lf 13221666949)) (node (lf 59927477723173) (lf 108861046964236) (lf 59927477723173) (lf 59927477723173)) (lf 15034097864) (lf 3449251)) (node (node (lf 25840603766799) (lf 2080894) (lf 25840603766799) (lf 25840603766799)) (node (lf 64325255864357) (lf 108862791794726) (lf 64325255864357) (lf 64325255864357)) (lf 1558312547588390986) (lf 3178821)) (node (node (lf 954846693886673028) (lf 738675561106538518) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11585104751533025017898) (lf 8560172056890246201400) (lf 11585104751533025017898) (lf 11585104751533025017898)) (lf 16443613413) (lf 7822194185559232315408)) (node (node (lf 999903581552459926) (lf 1098986071620747332) (lf 999903581552459926) (lf 999903581552459926)) (lf 125358554284229) (lf 16443662517) (lf 7084360459103108497438))) (node (node (node (lf 13355786375) (lf 100067638165556) (lf 13355786375) (lf 13355786375)) (node (lf 61026184060943) (lf 108861181181966) (lf 61026184060943) (lf 61026184060943)) (lf 1531270608053633044) (lf 3277079)) (node (node (lf 783713206178758790) (lf 936833943771676680) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65424767508503) (lf 114361557975096) (lf 65424767508503) (lf 65424767508503)) (lf 6510338135) (lf 3391835)) (node (node (lf 87421443301523) (lf 13959913552) (lf 87421443301523) (lf 87421443301523)) (node (lf 4094074925) (lf 1062977069904658536) (lf 4094074925) (lf 4094074925)) (lf 15638257863) (lf 7084369458605781860368)) (node (node (lf 1324087980348203014) (lf 1099005862830047336) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 44535120453701) (lf 17114783959) (lf 139648580960286))) (node (node (node (lf 9740205143287027277828) (lf 105565330604086) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1450033) (lf 9933160468) (lf 1450033) (lf 1450033)) (lf 65426780905495) (lf 3260709)) (node (node (lf 114908697059469) (lf 118757658820620) (lf 114908697059469) (lf 114908697059469)) (node (lf 1515577) (lf 129755660517446) (lf 1515577) (lf 1515577)) (lf 193522637217886) (lf 3342703)) (node (node (lf 1253401) (lf 1071946881670430756) (lf 1253401) (lf 1253401)) (lf 8523341879) (lf 1908967) (lf 9371900831738748370960)) (node (node (lf 15637815463) (lf 96766150443016) (lf 15637815463) (lf 15637815463)) (lf 114912455614601) (lf 16443580601) (lf 7084369473998944649260))))) (node (node (node (node (node (lf 1161938600137375748) (lf 9371765739143089799212) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 11879620745) (lf 14496628744) (lf 11879620745) (lf 11879620745)) (lf 128107132035269) (lf 135256306548920)) (node (node (lf 9731907717) (lf 1490998) (lf 9731907717) (lf 9731907717)) (node (lf 1369121227842879504) (lf 8560172037099036901396) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 135804250415303) (lf 3227943)) (node (node (lf 114908697043081) (lf 698139315632504846) (lf 114908697043081) (lf 114908697043081)) (node (lf 1405154423445291032) (lf 134154378182736) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 1013431976714764496) (lf 3187075)) (node (node (lf 1261038683667218452) (lf 882796796832153638) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 12953575599) (lf 15906726091) (lf 94568200896536))) (node (node (node (lf 2483200005) (lf 9371909854331165917228) (lf 2483200005) (lf 2483200005)) (node (lf 11745468587) (lf 972886380290555912) (lf 11745468587) (lf 11745468587)) (lf 5033730061) (lf 140204243140798)) (node (node (lf 139277) (lf 9371900858127027437632) (lf 139277) (lf 139277)) (node (lf 7717953587) (lf 7674728322658879438870) (lf 7717953587) (lf 7717953587)) (lf 15101272277) (lf 3359035)) (node (node (lf 3556974613) (lf 10403086356) (lf 3556974613) (lf 3556974613)) (node (lf 12416622745) (lf 1062968270321975332) (lf 12416622745) (lf 12416622745)) (lf 7852597349) (lf 6346391609265000529936)) (node (node (lf 1269899) (lf 1107982275759226928) (lf 1269899) (lf 1269899)) (lf 11806492703664571351088) (lf 139654017630382) (lf 6420241643651337650206))) (node (node (node (lf 2617319431) (lf 109962840309806) (lf 2617319431) (lf 2617319431)) (node (lf 130304007577741) (lf 9396289548) (lf 130304007577741) (lf 130304007577741)) (lf 123159329702032) (lf 3260681)) (node (node (lf 96216999387275) (lf 107762542403652) (lf 96216999387275) (lf 96216999387275)) (node (lf 103916265447589) (lf 135251071254566) (lf 103916265447589) (lf 103916265447589)) (lf 1827027) (lf 3227975)) (node (node (lf 1237015) (lf 936833944711200790) (lf 1237015) (lf 1237015)) (node (lf 1564851) (lf 7674737355146901635140) (lf 1564851) (lf 1564851)) (lf 15369543845) (lf 7084333429808762830864)) (node (node (lf 1315106070263595045) (lf 1071965573368102982) (lf 1315106070263595045) (lf 1315106070263595045)) (lf 1630279) (lf 2007221) (lf 100066161770526))) (node (node (node (lf 13355901063) (lf 9371810779537410097204) (lf 13355901063) (lf 13355901063)) (node (lf 91277957943850287122169870) (lf 130851414065166) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 121510599237829) (lf 3440925)) (node (node (lf 26939175854089) (lf 698136016963354636) (lf 26939175854089) (lf 26939175854089)) (node (lf 101717107859607) (lf 108864805060676) (lf 101717107859607) (lf 101717107859607)) (lf 8523603999) (lf 3490145)) (node (node (lf 100615582834823) (lf 16510050422) (lf 100615582834823) (lf 100615582834823)) (lf 1581245) (lf 16577781959) (lf 105562780467216)) (node (node (lf 15503646887) (lf 78074452492296) (lf 15503646887) (lf 15503646887)) (lf 57729259986953) (lf 140204310421719) (lf 139648580960286)))) (node (node (node (node (lf 1138823) (lf 7896071249239915102252) (lf 1138823) (lf 1138823)) (node (lf 15637717129) (lf 972874285662470152) (lf 15637717129) (lf 15637717129)) (lf 128106595131529) (lf 1040507)) (node (node (lf 110511187435657) (lf 9371900852629469298742) (lf 110511187435657) (lf 110511187435657)) (node (lf 106114751783085) (lf 8560226080294565445652) (lf 106114751783085) (lf 106114751783085)) (lf 9076798002144061571270) (lf 3375405)) (node (node (lf 7674638247921714299016) (lf 747682759824424974) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 12416639157) (lf 16376332404) (lf 12416639157) (lf 12416639157)) (lf 123709823844560) (lf 3383707)) (node (node (lf 119307280507017) (lf 1044926383417786406) (lf 119307280507017) (lf 119307280507017)) (lf 12819292319) (lf 7315742765) (lf 6715425574329711493144))) (node (node (node (lf 10000343173) (lf 98967723868206) (lf 10000343173) (lf 10000343173)) (node (lf 15772016811) (lf 1062968268442927112) (lf 15772016811) (lf 15772016811)) (lf 1495254455284219916) (lf 211114890608736)) (node (node (lf 95117487743109) (lf 1638472) (lf 95117487743109) (lf 95117487743109)) (node (lf 12282388627) (lf 108862657576996) (lf 12282388627) (lf 12282388627)) (lf 15101272265) (lf 3522875)) (node (node (lf 83418980840614172431630340) (lf 882790749048438804) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1581241) (lf 972885283463266352) (lf 1581241) (lf 1581241)) (lf 7315693605) (lf 7379409277394614468624)) (node (node (lf 156134677839884) (lf 118759605100600) (lf 156134677839884) (lf 156134677839884)) (lf 106115624304816) (lf 16443662547) (lf 94568603549726))) (node (node (node (lf 4764852231) (lf 139649654702126) (lf 4764852231) (lf 4764852231)) (node (lf 8707655931444491223180) (lf 828739305840508940) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 16309199059) (lf 3244303)) (node (node (lf 96217938911371) (lf 698140414741495816) (lf 96217938911371) (lf 96217938911371)) (node (lf 6936804533563976614036) (lf 14496956464) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1728667) (lf 3391829)) (node (node (lf 47830836387863) (lf 11007123492) (lf 47830836387863) (lf 47830836387863)) (node (lf 1466523) (lf 1044953873959944260) (lf 1466523) (lf 1466523)) (lf 7047274567) (lf 95667175669776)) (node (node (lf 11611185285) (lf 1044949473161969744) (lf 11611185285) (lf 11611185285)) (lf 127008023060679) (lf 16443416757) (lf 7896071241543333707806))) (node (node (node (lf 13745036271623) (lf 1474612) (lf 13745036271623) (lf 13745036271623)) (node (lf 131403384938639) (lf 7674521155976508391444) (lf 131403384938639) (lf 131403384938639)) (lf 134704738771093) (lf 3359007)) (node (node (lf 44531361882121) (lf 738675560435449868) (lf 44531361882121) (lf 44531361882121)) (node (lf 135801968320663) (lf 129755526299716) (lf 135801968320663) (lf 135801968320663)) (lf 17114587351) (lf 3178857)) (node (node (lf 118209782210711) (lf 747687708499165220) (lf 118209782210711) (lf 118209782210711)) (lf 1564735) (lf 1908841) (lf 7896107262643771342864)) (node (node (lf 1035927981531652230) (lf 7674512142180183867400) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 57729796874249) (lf 16577896681) (lf 95669054717996)))) (node (node (node (node (lf 1089541) (lf 116559775957036) (lf 1089541) (lf 1089541)) (node (lf 15637880969) (lf 7674674271766769500168) (lf 15637880969) (lf 15637880969)) (lf 8560262142083443769540) (lf 16376365244)) (node (node (lf 1006739467) (lf 109964048269376) (lf 1006739467) (lf 1006739467)) (node (lf 106114751783057) (lf 107762206408726) (lf 106114751783057) (lf 106114751783057)) (lf 9076798002144061472918) (lf 3178801)) (node (node (lf 1543675923) (lf 891797947900542990) (lf 1543675923) (lf 1543675923)) (node (lf 106115288719513) (lf 130857453863016) (lf 106115288719513) (lf 106115288719513)) (lf 1925349) (lf 3178881)) (node (node (lf 828746454143238280) (lf 91269868027942) (lf 828746454143238280) (lf 828746454143238280)) (lf 17114325151) (lf 130307833233580) (lf 100065759117336))) (node (node (node (lf 11074117765) (lf 7822239238048180518958) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 90169349013516) (lf 26941055082509) (lf 26941055082509)) (lf 5436416017) (lf 3219847)) (node (node (lf 94567463469188) (lf 1753174) (lf 94567463469188) (lf 94567463469188)) (node (lf 31339638579237) (lf 11006902308) (lf 31339638579237) (lf 31339638579237)) (lf 778323) (lf 3506497)) (node (node (lf 117108257235077) (lf 1044920335634071572) (lf 117108257235077) (lf 117108257235077)) (node (lf 1007677) (lf 1062968271127281712) (lf 1007677) (lf 1007677)) (lf 15906709733) (lf 7084324422609508073488)) (node (node (lf 105014031999119) (lf 118760410406980) (lf 105014031999119) (lf 105014031999119)) (lf 5704851525) (lf 64329148440629) (lf 95668115193886))) (node (node (node (lf 9597689991) (lf 139649654702126) (lf 9597689991) (lf 9597689991)) (node (lf 61026184060971) (lf 91268994875406) (lf 61026184060971) (lf 61026184060971)) (lf 1089988771796639890) (lf 3522833)) (node (node (lf 783705509597364358) (lf 828747552714588168) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9002857885867424645268) (lf 135251742343216) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1843421) (lf 3408215)) (node (node (lf 47832447049751) (lf 12349038648) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362575925) (lf 8560226107782356140102) (lf 4362575925) (lf 4362575925)) (lf 7986798663) (lf 7822230214356251344912)) (node (node (lf 125906229502117) (lf 134154915373172) (lf 125906229502117) (lf 125906229502117)) (lf 1035945575462789254) (lf 16577880279) (lf 116558836432926))) (node (node (node (lf 9740205138888510980100) (lf 117659824472116) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8781505959783715651726) (lf 14496727060) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 8117540287063797563540) (lf 3178789)) (node (node (lf 10035389090457605734408) (lf 882790748511567884) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 9076626847213796245654) (lf 114362497499206) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 70925010329681) (lf 3309929)) (node (node (lf 7896026202252887867526) (lf 891802896575283236) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 8523358271) (lf 197919140266056) (lf 1179664)) (node (node (lf 15637733541) (lf 7305586267904576503816) (lf 15637733541) (lf 15637733541)) (lf 110514274869385) (lf 16577798329) (lf 98967589650476)))) (node (node (node (node (lf 4630585349) (lf 7896161321232462676012) (lf 4630585349) (lf 4630585349)) (node (lf 1044936279761125512) (lf 7674728314962298044424) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 8560262142083443769480) (lf 115457138711704186634616894)) (node (node (lf 13624270987) (lf 1572928) (lf 13624270987) (lf 13624270987)) (node (lf 12953460881) (lf 135249997512726) (lf 12953460881) (lf 12953460881)) (lf 15101272279) (lf 3424567)) (node (node (lf 12013723795) (lf 1071941932995690510) (lf 12013723795) (lf 12013723795)) (node (lf 12416639129) (lf 135255903092846) (lf 12416639129) (lf 12416639129)) (lf 1990891) (lf 7379382255796850196496)) (node (node (lf 972878684850667656) (lf 118759068229680) (lf 972878684850667656) (lf 972878684850667656)) (lf 11806208975238779568176) (lf 140203773452463) (lf 139648178307096))) (node (node (node (lf 13221798021) (lf 7896071250339426730030) (lf 13221798021) (lf 13221798021)) (node (lf 59926403915789) (lf 114358605185036) (lf 59926403915789) (lf 59926403915789)) (lf 123159329702032) (lf 3547567)) (node (node (lf 25840603750411) (lf 117661971955796) (lf 25840603750411) (lf 25840603750411)) (node (lf 64325255864341) (lf 114360350015526) (lf 64325255864341) (lf 64325255864341)) (lf 1827037) (lf 3195205)) (node (node (lf 954862087250813074) (lf 747682760361295894) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1564861) (lf 9076680890955053170744) (lf 1564861) (lf 1564861)) (lf 15906676933) (lf 94567664025616)) (node (node (lf 999903581552459918) (lf 1107993270875504708) (lf 999903581552459918) (lf 999903581552459918)) (lf 116561655931012) (lf 16443662549) (lf 98966650126366))) (node (node (node (lf 10134610055) (lf 9371765743541136310324) (lf 10134610055) (lf 10134610055)) (node (lf 25841409253391) (lf 114358739402766) (lf 25841409253391) (lf 25841409253391)) (lf 1531287650685304852) (lf 3408153)) (node (node (lf 1187857) (lf 118757658787848) (lf 1187857) (lf 1187857)) (node (lf 65424633159703) (lf 14497022008) (lf 65424633159703) (lf 65424633159703)) (lf 8523620447) (lf 3318163)) (node (node (lf 118207768879251) (lf 1769627) (lf 118207768879251) (lf 118207768879251)) (lf 499765) (lf 15638257831) (lf 100065222246416)) (node (node (lf 1324114368627269638) (lf 1108013062084804712) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 57729259987013) (lf 17114783927) (lf 116558836432926))) (node (node (node (lf 9731907719) (lf 105565330604086) (lf 9731907719) (lf 9731907719)) (node (lf 35737416622125) (lf 7674674278363839266836) (lf 35737416622125) (lf 35737416622125)) (lf 12618104422856248672278) (lf 3309861)) (node (node (lf 97316511015049) (lf 1044920335097200652) (lf 97316511015049) (lf 97316511015049)) (node (lf 35737953558581) (lf 135253218738246) (lf 35737953558581) (lf 35737953558581)) (lf 1585337444088922192) (lf 3482023)) (node (node (lf 13745439023113) (lf 1098968479434702884) (lf 13745439023113) (lf 13745439023113)) (lf 4228243487) (lf 1908965) (lf 139647641436176)) (node (node (lf 12416508041) (lf 101164197019656) (lf 12416508041) (lf 12416508041)) (lf 128107668906183) (lf 16443449529) (lf 100067101294636))))) (node (node (node (node (node (lf 1106053) (lf 7379562415175108132908) (lf 1106053) (lf 1106053)) (node (lf 15637815461) (lf 127552476479496) (lf 15637815461) (lf 15637815461)) (lf 114912455598217) (lf 1108019664322756792)) (node (node (lf 10268778629) (lf 139650191573046) (lf 10268778629) (lf 10268778629)) (node (lf 1369129474381430800) (lf 9076680871163843870740) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 119311441649815) (lf 3260711)) (node (node (lf 114910844559501) (lf 698140415144149006) (lf 114910844559501) (lf 114910844559501)) (node (lf 1405158271937331224) (lf 135253889826896) (lf 1405158271937331224) (lf 1405158271937331224)) (lf 123709958095064) (lf 3219847)) (node (node (lf 1261038683667202056) (lf 891803996086911014) (lf 1261038683667202056) (lf 1261038683667202056)) (lf 12953575583) (lf 15906726059) (lf 6715398552731947221016))) (node (node (node (lf 4630683653) (lf 139649520484396) (lf 4630683653) (lf 4630683653)) (node (lf 11611234443) (lf 8560181037701221892104) (lf 11611234443) (lf 11611234443)) (lf 7315529797) (lf 140203706269886)) (node (node (lf 3020038157) (lf 117660629778496) (lf 3020038157) (lf 3020038157)) (node (lf 12282405043) (lf 8560172038198548529174) (lf 12282405043) (lf 12282405043)) (lf 123709622493337) (lf 3391803)) (node (node (lf 5704458261) (lf 738675560972320788) (lf 5704458261) (lf 5704458261)) (node (lf 1515701) (lf 972885282792177702) (lf 1515701) (lf 1515701)) (lf 7047258181) (lf 6420178585559972954128)) (node (node (lf 19059081228) (lf 882806692436803640) (lf 19059081228) (lf 19059081228)) (lf 869299194305118384) (lf 1144045712696983726) (lf 6641602572536254922782))) (node (node (node (lf 4764803079) (lf 116559910174766) (lf 4764803079) (lf 4764803079)) (node (lf 130303739076749) (lf 7674584201973245181964) (lf 130303739076749) (lf 130303739076749)) (lf 5839167571) (lf 3293449)) (node (node (lf 87420906365063) (lf 698134917183275016) (lf 87420906365063) (lf 87420906365063)) (node (lf 101716973625493) (lf 107763951239216) (lf 101716973625493) (lf 101716973625493)) (lf 1827019) (lf 3293511)) (node (node (lf 17044108140563) (lf 118757658902550) (lf 17044108140563) (lf 17044108140563)) (node (lf 1564843) (lf 972886384317087812) (lf 1564843) (lf 1564843)) (lf 1892455) (lf 7379481334988652527632)) (node (node (lf 1315106069726666756) (lf 1098987171132375110) (lf 1315106069726666756) (lf 1315106069726666756)) (lf 1468229558448218118) (lf 16443547829) (lf 9371765731446508404766))) (node (node (node (lf 13356032135) (lf 109963242962996) (lf 13356032135) (lf 13356032135)) (node (lf 97318524477583) (lf 135249460641806) (lf 97318524477583) (lf 97318524477583)) (lf 134705007239381) (lf 3473693)) (node (node (lf 44531361898505) (lf 698139315498287116) (lf 44531361898505) (lf 44531361898505)) (node (lf 135802102669463) (lf 114362363281476) (lf 135802102669463) (lf 135802102669463)) (lf 15101321431) (lf 3514795)) (node (node (lf 118209782161559) (lf 16509788278) (lf 118209782161559) (lf 118209782161559)) (lf 12685058221) (lf 16577781927) (lf 105562780467216)) (node (node (lf 15503515783) (lf 81372987424776) (lf 15503515783) (lf 15503515783)) (lf 57729796874309) (lf 140204310323415) (lf 6715398563727063498796)))) (node (node (node (node (lf 1204359) (lf 105564659515436) (lf 1204359) (lf 1204359)) (node (lf 12416589961) (lf 792708309798223880) (lf 12416589961) (lf 12416589961)) (lf 128107668971721) (lf 1007731)) (node (node (lf 13490069641) (lf 117659958689846) (lf 13490069641) (lf 13490069641)) (node (lf 97318524526737) (lf 91269531746326) (lf 97318524526737) (lf 97318524526737)) (lf 8191327264458147414166) (lf 3457325)) (node (node (lf 936845489248256140) (lf 792718756098211854) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 101717107974297) (lf 16510550134) (lf 101717107974297) (lf 101717107974297)) (lf 843877) (lf 3408255)) (node (node (lf 119307280490633) (lf 1071947981182058534) (lf 119307280490633) (lf 119307280490633)) (lf 17114325175) (lf 7315693613) (lf 98966247473176))) (node (node (node (lf 11074084997) (lf 7896017207143898185774) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 78074720927756) (lf 1417261) (lf 1417261)) (lf 1495254455284170764) (lf 3162371)) (node (node (lf 79174300680324) (lf 139651399532616) (lf 79174300680324) (lf 79174300680324)) (node (lf 16308953267) (lf 114360215797796) (lf 16308953267) (lf 16308953267)) (lf 15101272217) (lf 3350935)) (node (node (lf 99516071190675) (lf 891797948303196180) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953526425) (lf 882802292578353200) (lf 12953526425) (lf 12953526425)) (lf 7852564549) (lf 86871082516496)) (node (node (lf 1288081172555022350) (lf 1071957876786708536) (lf 1288081172555022350) (lf 1288081172555022350)) (lf 106115624272048) (lf 16577880243) (lf 7822194193255813709854))) (node (node (node (lf 2617434119) (lf 7896161322331974303790) (lf 2617434119) (lf 2617434119)) (node (lf 8707709976289488486540) (lf 118756652089356) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14295916691) (lf 3326223)) (node (node (lf 96217938911367) (lf 10402988040) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857885867424759972) (lf 127555160834096) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1663131) (lf 3424597)) (node (node (lf 47830433718279) (lf 11141341222) (lf 47830433718279) (lf 47830433718279)) (node (lf 1400987) (lf 1062968272469459012) (lf 1400987) (lf 1400987)) (lf 7047274535) (lf 9371729694952907980816)) (node (node (lf 15369347237) (lf 1071971070926241872) (lf 15369347237) (lf 15369347237)) (lf 126458200129735) (lf 2023543) (lf 105563719991326))) (node (node (node (lf 40133315338247) (lf 139650057355316) (lf 40133315338247) (lf 40133315338247)) (node (lf 7010555477762724118670) (lf 101165002326036) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 134705007206597) (lf 3408159)) (node (node (lf 44533509398541) (lf 747682759690207244) (lf 44533509398541) (lf 44533509398541)) (node (lf 7010591510958326464662) (lf 130855037943876) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14967038111) (lf 3211625)) (node (node (lf 6715326495144419672198) (lf 792723704772952100) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4362592311) (lf 197919140266084) (lf 109960827043856)) (node (node (lf 11879637157) (lf 8559955857719852957704) (lf 11879637157) (lf 11879637157)) (lf 114912455614661) (lf 16577896665) (lf 9371729710346070769708)))) (node (node (node (node (lf 872488965) (lf 117659287601196) (lf 872488965) (lf 872488965)) (node (lf 828759099600830600) (lf 8560117987306438590472) (lf 828759099600830600) (lf 828759099600830600)) (lf 7969930299079227113608) (lf 15839494332)) (node (node (lf 9597722763) (lf 9371846814931498893376) (lf 9597722763) (lf 9597722763)) (node (lf 12953460909) (lf 108861718052886) (lf 12953460909) (lf 12953460909)) (lf 123709622509781) (lf 3211569)) (node (node (lf 10134659219) (lf 936833944174329870) (lf 10134659219) (lf 10134659219)) (node (lf 12953526455) (lf 135255500439656) (lf 12953526455) (lf 12953526455)) (lf 1990885) (lf 6346364587667236257808)) (node (node (lf 972861642219094152) (lf 882802294390292528) (lf 972861642219094152) (lf 972861642219094152)) (lf 9371810785588483047582) (lf 1957999) (lf 105563317338136))) (node (node (node (lf 13221601413) (lf 7896026214343152943150) (lf 13221601413) (lf 13221601413)) (node (lf 59926672416805) (lf 96766418878476) (lf 59926672416805) (lf 59926672416805)) (lf 6510223377) (lf 3285391)) (node (node (lf 94567664820356) (lf 139652339056726) (lf 94567664820356) (lf 94567664820356)) (node (lf 33538930286629) (lf 96768163708966) (lf 33538930286629) (lf 33538930286629)) (lf 778315) (lf 3522881)) (node (node (lf 117110136316053) (lf 1071941933398343700) (lf 117110136316053) (lf 117110136316053)) (node (lf 516139) (lf 7305793459875714990136) (lf 516139) (lf 516139)) (lf 16443580645) (lf 7379472327789397770256)) (node (node (lf 855771350710796430) (lf 1044942876092203076) (lf 855771350710796430) (lf 855771350710796430)) (lf 11953940565910847266820) (lf 2007283) (lf 95668115193886))) (node (node (node (lf 10134560903) (lf 7084369478396991160372) (lf 10134560903) (lf 10134560903)) (node (lf 26941189316623) (lf 96766553096206) (lf 26941189316623) (lf 26941189316623)) (lf 1744981) (lf 3277077)) (node (node (lf 783713206245908618) (lf 882790748243132424) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1499191) (lf 107764488110136) (lf 1499191) (lf 1499191)) (lf 1810645) (lf 3424599)) (node (node (lf 84022336846697872777953286) (lf 13154607172) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4362575917) (lf 1044953874094161990) (lf 4362575917) (lf 4362575917)) (lf 6912794663) (lf 98965710602256)) (node (node (lf 1026919682631049348) (lf 14496563323) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 126458200121478) (lf 16577880247) (lf 117658348077086))) (node (node (node (lf 9740205143286557491204) (lf 9371909858729212428340) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8781505959783715618958) (lf 127553281785876) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 9003002018649834406036) (lf 3195173)) (node (node (lf 79724190736521) (lf 891797947766325260) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653869361651826838) (lf 14497136710) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1585337444088922192) (lf 3342697)) (node (node (lf 7896026205551489900678) (lf 118758262923300) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 4228309039) (lf 197919140249672) (lf 139647641436176)) (node (node (lf 12416589991) (lf 7674521149379438624776) (lf 12416589991) (lf 12416589991)) (lf 119311039013063) (lf 16577667257) (lf 98967589650476)))) (node (node (node (node (lf 1409392645) (lf 116559775957036) (lf 1409392645) (lf 1409392645)) (node (lf 1044936280432230536) (lf 972885280778911752) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 8560262142083443753096) (lf 115457138711704186097745982)) (node (node (lf 1155085) (lf 139650862661696) (lf 1155085) (lf 1155085)) (node (lf 864788446912544912) (lf 10067378198) (lf 864788446912544912) (lf 864788446912544912)) (lf 123709622509721) (lf 3178809)) (node (node (lf 14161207443) (lf 1098963530759962638) (lf 14161207443) (lf 14161207443)) (node (lf 12953526453) (lf 135256305746036) (lf 12953526453) (lf 12953526453)) (lf 133056612319460) (lf 83572547584016)) (node (node (lf 972878684850651272) (lf 1044931880975925296) (lf 972878684850651272) (lf 972878684850651272)) (lf 11806492703664705601592) (lf 139654017663206) (lf 116558433779736))) (node (node (node (lf 1105927) (lf 105564793733166) (lf 1105927) (lf 1105927)) (node (lf 90673421238059478307651596) (lf 127552744914956) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 14027391120) (lf 3178761)) (node (node (lf 81604190059559036492267526) (lf 9371909876321398472788) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 64324987297813) (lf 14496874534) (lf 64324987297813) (lf 64324987297813)) (lf 1810643) (lf 3342661)) (node (node (lf 7822230218758660702340) (lf 792718756635082774) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1548467) (lf 882806690624864312) (lf 1548467) (lf 1548467)) (lf 15906676901) (lf 9371720687753653223440)) (node (node (lf 8191210140077751713934) (lf 936857584546742342) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 125357748953220) (lf 16443662517) (lf 9371756724247253647390))) (node (node (node (lf 11208351879) (lf 105565196386356) (lf 11208351879) (lf 11208351879)) (node (lf 34637770711055) (lf 14496677902) (lf 34637770711055) (lf 34637770711055)) (lf 119311307530437) (lf 3424537)) (node (node (lf 9346855575561) (lf 1044920334828765192) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104730989123407855638) (lf 127555697705016) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6510338079) (lf 3375457)) (node (node (lf 87421443301511) (lf 15570526312) (lf 87421443301511) (lf 87421443301511)) (lf 499757) (lf 16577847527) (lf 100065222246416)) (node (node (lf 1324114369164140550) (lf 1108016360619688046) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 40136939708425) (lf 16577781975) (lf 9371900839435329765406))) (node (node (node (lf 10268778631) (lf 9371810780636921724982) (lf 10268778631) (lf 10268778631)) (node (lf 26941189365777) (lf 828743703887020052) (lf 26941189365777) (lf 26941189365777)) (lf 119311441748167) (lf 3326245)) (node (node (lf 114908697059465) (lf 1071941932861472780) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339772813337) (lf 13288603718) (lf 31339772813337) (lf 31339772813337)) (lf 193522637217872) (lf 3539315)) (node (node (lf 31337759301653) (lf 1107975678689460260) (lf 31337759301653) (lf 31337759301653)) (lf 8523341871) (lf 1908937) (lf 6641539518842936737816)) (node (node (lf 15637880999) (lf 107761266884616) (lf 15637880999) (lf 15637880999)) (lf 119310502125705) (lf 15638143161) (lf 7822239236948668891180))))))
set_option maxRecDepth 524288 in
private def p22320 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bde35786f70add291e00d8017148d307e2aa847b0791307660680470dea191e03b82f78dba191a17ac2f5068a0bda380c02b01ee2ff2326c7010c99306e24383d49833002c003816e982f001c0b846f983ba2f8403b46878a9e013c0ef465b822a05fc16c81df02b21a1c37c865a85ab01841e942d385aa0cfc1694c1582c613bc2484c13890a0f3a590c4bd156b0e3c312417795ba060c53a417382ee003c0b9446f8bba11ba53dcb21156a0afc53d4c1194ea2b740bf8a9a981f045c09c468f8dfa1a3a606c54d0ae506f61a1833d09d606f2605c38d072207b2604c38b05dd301e08b8170980b1abc37b4c038ae61b0637687050d820f1a600c021047a071a5ffc09701a92ff604b80b097f7159c0f64bf9852e143619683ae8a17143425e850a8d5b0cec35c86ac8e071c4434ec7030d392fde19683a697eb025c0574bf3834a02ba226c44d0b612fc604b80d297af011c5eb4bef8aae0f1a5f6c05307912fae153835097d30d0c1a7824897cf00ec09d4be58ac6147a5f1c1df17c3169431f4481823e120422a4bdf84120922383c0750cef19dc38386408de31bc434cc7010d312f762b88bdb83ba2f662d286ec8d2b1c1434a4bd7878e01d45eac6c10e0a18fa367c7030d9d2f4e205803107812f461ac839e979f19d45e6c7050d812f0e02b80928b5b16b42684b9d857214a401281c88d3f0c1434087050d3d2e162e68614960b045c09d40b789e20e5431340b38166002405b40f3886e03ca375c38d0dd52ab655684fa959b13b42f4862495830de40a581b0957b174c3124abb89fa2ab61d08a918dca1b9c35a41bb834206ea547c38909d218942af836509aa298e30b8a618b06050a52dc4e90c75294e26b85c30c3118ee1c48626876311f431d86708287185430b85ab0a76147a09ec13d0016050a1d7c3b1067a0eba528c03b077918d63208633800a18d431946f3813202c20c5c06503151a8e2e98625098a16c233fc70b0dbd197e1468b84860f1c0c32f418b891615941eb40d98a720eea037c5490ae901b60218045008e010406e806f00da03ac5ce80d914b62a5c5648abb04ce0c1c2a3818a8c6f14a40e3418b83f62be400081ef03ee2ab456c852903150c1e01f81fb15f200040fb81ed15b207bc1768aad15fa14a42a5818b8ae61bbc37986350c6e19dc35181c7060e08bc1cc829e81b303ac06e8043008a010401f818b127229445478a9104ce15a406c83d7172a13bc1c681ba831703ac07680dd008a010401f818b0cfe2b2c52e8abd14a62f3a33fc18b01d603740228041007e19fc5298bc3007e15a45e78a6507a616841f7858314b210ac5314a5394a629541358ac294a709a41338a648cff295c55b8ad304da2f3a0c5c0eb01da01bc0228041007e00045298acb14ba2af413381fb172a2c0c17282ed03de152456d8aaf0a5219fc2b98ae70dde18d433b81c905660ae415d8a73160a045c01d8471027e062c3044a5381ba0114020803f159a294c5608bcd03f62f3c5304ac197562b025e6c26703f62982529cacd00de01140208bcd1786037401f856914a62f3e5ca856901b205b41eb4bcd959a01bc02280411786099c2b4803f14a70f4c1f78a590cfe07bc5294acd81d600fc5d68acc88df0e3c311446388c611bc2684bcb855e0d425e4c3f9178f156c1ea46a1975e1a825e2c6f90d452e760758043008a010401f82d7178a2e745288a8f1522099c5ca4bc585ae03ac0378045008e010401f800114b62b2455d826703da144c28c85470aba07bc57c8aad0a5215cc37786350cee071c117823d0b2a2bea5e1c03f17852e765ce8045007e03b455e8bc3975a2afa5cec2d701d603b4020803f172a2e74565826714b92e7601f82d7172a15a4075804500822f0c5ce83ef07a52f0e16b803f172a01bc0208bc304d2099c0fd81ef14ca298433f8a52978715a4075806f008200fc52b826d17560f4c1eb8ad3159e0fdc245867f155607c43044bc1807a004a5dfc44b09a12ef629e83ba97770fcc5d44bb9976615ca5dbc22504912ed648e84d097672ebc3774bb18a8a00f41df4baf8e0e19da5d6c48707ee0f425d5c3f91753156c1e94ba7890e0fdc1ea4ba580720b2c09f467f8a92149c0008573014e1bdc0e386398c7219fa5d1c56904e119b65c6890e826b04d43364ba18b2e09d25cfc5830b3d2e7652c8ac704ce2ae25cdc1ed0ac6159c3144b998ad20f4a09ac70d0dbd04c6098813500252e5e2b483d6972b15a40f64b9386ca0eb232bc6f90cad1af638386bc8da71c3436946d78cc61b8231dc63b0dad2e462bf841e971f0cb42bf8608971b06840d280d2971708941384b898a3614742cf4b878a2614542cf4b8586c60e9a5c1c32b074d2e061908b6484f30d2c13c4b7f844a093a5bec6b30cc71c243314b7b83960d9c1244b79888e11f25bbc2a716eb08941b3835086330c640ce46eb834205840dd46b78a820f0231ec6750b4b1c1434045a38b4614642d240d781ae003406c46318c7a1ada288c6310dd61442349c6fd0d251a46386869096e7045c0094b71834206f25b7c44b08ed2db60e8821c96d706cc5b4c6b116cf1c34336470b8e1a1c2a18fc31f16cb0d841d34b638a221bb438286ea8ca31c2c38686b0874b028c0d580f30cc61c2432843a3874a0ccc1d14b6186b206a25afc4df06e606c25aec091033d) (ReplayFast.packedGroup 6 0x46608c82b0974b017c669446d88da2e92349c5290036190431f8baf0b4a18dc0e48c7906b6088c132433b803603ac3838d1a80db01dc036800084cb153c0228c7903be0a8c1bb82650d260cea695c5290ae134a606e8bd69a4f13a43124cb980c2324a352c45919711a362a2840318b109762a7857282af14a400d854f0082190431f8baf0b4a18dc0e486db18f2077c151835b04ba097c352868d047d02f631f86590b4a190416c811503b602f40ab4d258572070a682c5451a09348e29882bf00e219dc0e44c8f8a66323a690c11101650c261cd83089a3f00dc1de4cb587e232d268ec0e517ad1b9e00c81830dcd346e2948ce49a33151401e83c29a2f1cb40004d1580ea1cb617b872c9a2715341f2801b1a2314a42414d0f802e2f5a686c01d00ed342e268811b08a9342629485491772339263bc017008231da683c48707e21bf2682c03d0781301600b854901da120e602807488ff120c23f84d0825b04b40e44d0387de3162528c46b14a1300e2a48c029a0314cc0e3822f17f933fe29c840518b132ae01d8caa892b154c24a4cfd80ce2eea67dc5530db133de15d8cf699f301945d44ced8ab633b2678c553002e037c6784cf78a620722350c551002e03b45eb4657854e0bca182c6a1060904b632b812c99eb154c0ee4cf38aa601140738cf184c233be03a8be103b933b61fc82d497ab040406a4073808231445ea807299d70f842b84ce9831a2f0a673c05501ee025c62b4ce5804208d40e34027804e338e15c81c898b7013c62d4ce1890e32a2378c2850de215d266fc4bd0921337609b8b6e82bb0574090476d8ad23272396c6f50ae918e635f86390391051e0a380048e3b1db438e814d0e59336e5ce8cd98a522ee233dcbaf0391195e32b867a99af00a429485710dde2ebc0e38cd5845e1c02647c029076e072422b8c8e97b3153c5ec4cbd8b4a315c6208011197930762ab805304b2307262bc55700a6169462b81dc99a709b42b181ec82af04540bf81568c9b0134628825b0c9908b6116851e88e311c41e14cd184b61d22667cb890bd5333626a86109997198c5b04cc9863605ca5eccbd918e515de2bb8c72998f2f345f745778b4a15da662c395198713c45b84cc18dda303265fc583184932f616b8174997714942b94cb98a5e0eda65bc151079132d623583c09967149c3724cb1867a0be2657c0310a720efa61ac2d9186915de37685758aee143c2ba4cad89d606e2319c115003e02543194cab88e21ada654c05b07a1329e02d8bc6994b13c40df4ca392ea13425eccbd918c5322e6318527004e1bbc35e83b698e7012c6394c798a9e0772631c5270ae130ee2b083d4986b2fbc61a8c408dff013437f4c1d98762fba547c53d077d1c361c6870989d62dc2382c4c508ed1bfe5f7855704ae30ea37ec56907a902f605e86328df3011437c46e787ca30721d2c35f07491b962a78c8a8dbb154463c46db808231ca36cc04518790b7602982dc8d97014c63146b9951e296a30ec60d0c39187e306861e8cd71ae433546558d721952357c6e70dc9193e357864e8c931abc32446c78dba1b1a354c6fd0d95194e37e86528d4f1c24353462f8e1218ba25dc70d09751a6e386869a800b1c1400245a98dfe16a225dc6d909751a9e36d84ba86771aa419d462f8d4e0cea002c62f000931460268c509883014c6204c018a5a30025f7c05317dd197e1c2865e975b01945d64ba780ca2e9a090c1a3024106e60d081b8837f06840df41b7834206da245c56509152b361c78acc972b019c5ca4ca186960d1c1784c9f88961232128c15b00250936126834104a132761fa83d29937016c1eb4c998c661bba64bc0950181325602d8c938ac20f4a648c53d18b12dde1c58b768d5704740ba46698cd20cec37386aa991f0acc09f4c8d8dc213e25edc06f04b22f6a645c25917b932261cc8308990f2f642b94c8580120352641c5270a9a300a609c56518251b3638486cc99032df41ce4b9780ca2e5a08fc5ad09a2047c22a4c7f80ce2e5a63ec11b09a131ee2a683c698f331441308c3a98ef037c03a4c7580c60bb45fd4c738a9e30f2638c5270a9215c2602c649180a15c2637cc050c9131b65f0807098d7156c1ec83d287fb01941fe448b80ca122c1ea465b809e196a634c55b00b60f4a325c7050c951a063408284987f14e42358c3e8d4b1c34352833a98cf0e241d64c658a6a01e2631c2d9188131860c78c5f805a024a62ec55b08020f4a362c5e305e91936060864d0d891a5628a85a08d031a5434046598e0a196262dc2d903bd316601b83be983704540ac43fd8ab60ff460d4c5784a6035216ec2dd183e310461acc350d8d315629a803718a70fcc1df4c518aa20f1a03dc5d30a3d01e62c18594800301e4000807a989f00741db4c4d8b061682625c5590b4131261178594988f198c3374c45845a0d42621c55b07fa0f4a61fc03b187d31062ab81de987f10241e04be383020b645f18078987b095c0ee4c3b8d8e30d40ee46f780662c1234fc39509e206ea345c6f70d151a1e16c82bd0d3e1a1a61cc0070a8211a41e04c3788d604ea61ac6dd0d1130ce12280b09863148c2b94c2f8c921abc36483c6985b2f34376449584b20772249c493098a1252615c067173130a624d8c2788961242612c5ab0a82147a611c54108d22f4a610c2dd0d0d)) (q (ReplayFast.packedGroup 6 0x31262c180eb0a7e378c70385470a9e16844c3825304da245463b86430d3231241424dfd936a378c4d84cd3919e25442908b8501d634225c2c8fb12a236fc5c28e1093bf14f403c452180de2544467856d13be005c075852119a638246fe89769c130fdc5cccb99043514862a680471a2601d44bb82f70dea15c463185210a4a25cc4be8deb880636d623483ba93bf254447d88ed0a52006c4ef8e09170b03745c68e0493bf25446f188ff0626152406e857118de2e12037c951119e36fc7068e0f12a2233c70a8db5034a068c70a8dbf0a7e004c03785831bd501be0d281a31c2a2f044a888cf1c1a277c0378429136901be4a888cf1c1a01bc70a49df834a068c5e089cb13be26ca70ac951119e38346848cd3129a38546fe4d09802e3862669c56d099e132426184cd19460cec68480450082010c4e28987122a250c6698e1d85ca088270dc9b11a2625ca6dac0171c1a068c0d28bc11b6a26c470cc54d17ad36d600b84291b6a26fa6fec33b1a12011402089d31316374448c493b81420012037ce15034606945e080130072277c4dc892d00de005c37a82f700da37840bd8df51275277e00b89df0dea0bdc70c842900da37840bd8df51289277e6388c630a8e152c6fe89de9c33068c0d28bc1002600e44988429125924ee0d181a5127625145e08e178852250270ac017046a346c19d86790cfa0104021869905ee0a14036825302f637d46e189069c1f23ec7078e1111da006c3968b85970a01d40bd80431c25384670781a3034a14fc5e0801311ea005401c88e71c222e146f0817b1c2737d44744e118c820bdc35e86f50d4a31c4631890111fe152c2a78583120623bc2d58be49c1f068c0d288f71c1215340238bc111ea00746d94e0d81e203ac47c4e0b81d623aa704c8ed11ee344e0238d129c0f005c63186f505ee1d8e03a804712b10c4e5c683f712a20d3c1a18349069a09d470287471b8a15a40f686fd174e121417981f1062609243b1827d0e6d381607280eb11c9380e02986e49c030254070864c9bff18942cf4dfd890a0f5a6fdc03b181d37e60d18039027537de2c18be49beb068c0d0848702e137ce2938529132e00f44b74df183a609226f7c53d08060efa6f6c27101b537ae0e685949bd30d0c26185f90c29379e2e184769bcb19dc0384de387ee324a6f0c04302fa01c26efc95907ba257a6eec3d90ae9376e023852307ca15342414dd985ca26a26ebc3d907da32e44e14dd593820f8c4e54dd38736203a6e8c1a5034209b406d4697975e1a5a6e7c2e5183137360d181a102f6060c0be897112760b940b74dcb89be366a6e4c0450929371e12d80e1050937166e2825b04ae263a6e2c4cf0992130c266890d04b22ed26e1c1a50342036a6e0c98504ae244a6dfc3430986185a6dec1a50342036c5c6825301ba33ba6ddcbe100e936e61b9839e9b6f068c0d280129b6b011c2a68db38a4e120a6d8cbb90c6d36be5d786ef0add2e160d281a1000234d406e80d311c906be0a681ae96c7135c1b48b848d4f02a40d5454389ba183435342cb8596150a2e5c22b04e916fe2df85cb0a3d163e2c7858d16c536b61c684ef02da06ea6d5c4db09ba22a26d4c38d02c206da6d3c4ef02c606e26d2c4ef02c606ea6d1c38d02d606da6d0cb4b0dae13ea6cfcb4b1b3b1b5c27e4d9b83662d5609a84fa96970d7c05181aa94532d2c51483df16a9043e04f80b9021d2d8e5b185709b330a4c0884d97888e11726c8c35704fa36422a1c54303ad12e625c842308b536562d9845c9b270e4c13bc5db09da1892139c277068e09ca6c8c223047d363e0f082f49943078465082709b1b0e4c3134d8b852603ec13a4d8989aa185a6c3c32f075536161b286169af70e146bd4d8381761daa245c48b0dfa0bc230fc38109ca187a6c0c38907552e061c28b80823316bc08c4ba181722e826bfc323075535f62ee86249a8b134c6a24d7b85220eb25c0c295170135e6257850a9aef07a46044d7586ea1872055c0ad0156004a6b9c53d078135c61b58d6f89aa1852381c7030c3935b609b84769ad713a42834d698d3a19c26b3c70b0c3d048622781209acb19ac3684d6383960b3a6b0c4d51ab5357e19783ae999f157c6674d5787060c5c1d34d5387060c5c1d54d4b86ca354a5a9c3911a9515962b283ce8d7334ec4428b5311621ae41b18d5696a71ae41b1829b18ce22ec35c84d5053610e41d78363115a185430b859308ae0eec1da8d5b0be217f445a85d116a5357609281a89ab313a46a44d478b8a185235ccd3b110a1ae445d8365087234ec26a86150c2e14ec2ca851d0d7214646ac83bb1ab617ac6a388b50ba222b445883b516a5351e1b284d50c2a17f46a34d5b89ce12742834d5986ca355e26a8d558b8618526a9c295070a0eb26a8c46109a1353e2e8861c9a8b139c6a24d4d86b602a409581ac9a9312946a44d4b81961c226a4c4d30a0d0cae1958d47853a0eba6a2c4970a0d143614e850c9a87032c13a4d418842134232ec6630cb934fe23b8d3d88e62d9601d8a8e86170e0c1858b649a770a7418b83ae9a7302a440c467380ca0f42079c0a7017609fc0d980f30ca619ca69bc53319c9301e0c48c06994f1004653430599ee0aec1824d35808203940384d338306009c33b800096e701745b94d3181e20002697c55703b934b667280eb0e0d) (q (ReplayFast.packedGroup 6 0x1a5c142495798de30c247ac3e30d411a0612c86810929236e5d8821a8e6f08e41424089884a12ea036c02312a223ac07080eb121201544674023804601b40448db680db008c6db806d010a10fa38bc9b513a20f744e045558a7a00c420383be810f377c4ab406d80461cdc03688f912a20d3c0d18343034a07f40f9824911b6021c009454787ba15346314087955e26ac1a1834d005a021449882cd05720294399406d80461cdc2a38951069e068c1a1834d034a23ac077820103fa07cc1248013005a02140448087059a155447a83e700da24b438b81250e6523d621489b691db336468d48df87c20f9c4d848db91f208d4557406d80da23d2403c9690736254a39bc737100e2e3246bc3f51971201e403802291ab133c26484c3099a23dc11a8ca2900f02146db473792b6008c4a888070e6e151c2148dc091a3246c12b898c919725b412b890a9193160c625473792b6254440380ef06920d3c13787370045201e1a4834f04de256c011895111de239407482570e6f068c0d28749010a004a2aac0a90e6d151e0d181a50062004a0e9c34f06922322036c23512e5008e4a8834f069206940d0880703a6236c706806d139e008c138898901b6096420bc10d0e91008e40381d311b623544df8047082e254470688f90046237c0d181a50a8e2abc11a81ff1356232c00980470aaa00ec1ef89b2919726ac49888ed118f37946924555846a01d469686410a662ebc4d98d2512b9151e4a88807004623540fa88de8513155c5eb41d38512074c20bc1a3034a0c4c5e0883e83a70a2446a81d311ee0f8c4a888071c1a36fc1a184c317ae151c2a8855511fe298448141d385122544011880711aa237c6df8429118e26c41f18b8511aa10a4463828913620f8c1a1834f0492201c46a81a3034a22b400984170072074c496886d096204943cd48c7869e068c1a181a51782092469c428983460694463842911ae2f0446880130076232c1a1834f038209244638951046a008407788d50046201c46f8349034a06840918ba30e720a246f6810c97470d0c1a781c1049225446df8023100e235463288de8c6b0d0c2618635042d2e1663286a11371237e47e88df139a270c706804707c6005c0d181a5085226dc5e089791a5a143c5eb48d5804623544af4a478b6e16c2471c9b507d2272a46ac57f17510a2646581ff11aa349433c869905120e6c471497180ea2f8424a495d807624c2476c931030626aa470c04518da125246ec5b70c29201e011880712bd06460d18039058e064409c48cd91de263c4c38e011219201e1a1834f100e09240d181a5039a004a464c2711b8520fe00b801d11e9201e4a8883f1c1601b46df88c9107e15fc4a8834f06922374138827503ea33b418981ff11c223b4466894d11d625a411a839b100d23b64ab83df12b123861a18349074d237646e834306922fda46ecdc312a2042c3a6876711b309f439e48d38aa22f5a466c8f31352269c4b880470a6634b2464c535098613342028b65077637a46f3483f92a201b446388e1069e0d2446481f504e2082c0fa88d304b223541a1834911c60ea41cd883e91932324468823503fe23541a1834911c60ea46e948c991a208d4470834f0692234c13882590fd918d62fd8614890b27041ef89b48627006c00b88ec85970f641ef8c931385051e01c82ca80db008c4af85591b7e160c26483491bfe0d0c26185ed0c29008e6df834f03460d0c0d2806d0046051c1898bc10492277a189c3d919260c4c1f583e51bf90c4e46c83dd11ad051e6df80230b0601b41ec834d099a148429e814711b60f8446c88dd0ac230ec242851f077616f42d8414786860d3c0d281a300da14845e0824900460f644a881a107da0f9470689cb11f2291c55789bf046a346c65c8c3b0cea19f40868917090e0bdc3928095008225140a38d34804701b40d181a500460c4c5e085218a420fac1f689b28a43236c1f388d68627008c0368951034a068418988c711c2234446d82351a3603bc33c86991b8e0a14464825302260342189c1a3034a0fac1f683e51c1a26cc4e588f9148e273c55789bf046a346c33c867d0d320bdc14282591312341c009894500763784498402380da0f644a88dbf00460c4c1f583e50a4223ec47688f511ee006c29e8b65077601bc47384691c0a239448080411a4605ec0be8e128a4301242b68b988093133c26484c3099a328c02489c48627008c4a888c711c22344024c5490a5236bc68d402380da0f640d181a517820c4c46388e111ae15241ee88d911ba01bc46481a50346004c01c88cb012a2f0446b80230a4e2eb44668049022a32642b74313834a068c5e083d912a20fac1f289b511ea26c400b80eb002600e4496806f122602540208bad1282378408a863480df0d3c1a481a50342036c5d182d480db25444678521170a005c0758c4900de3864036406f9892233c037895d069e0d240d281a107ee0c4c1e9856904e2036c085494b923a24dc4a586db022a05f44c7815905ae07b26ecc9d318e226d2669c041008624645d3890680db03ac00b81a503462f040d089c5136231c429386ef0dea1af417b83b700da01d422b817b008a010c6fc8987128624bc0b781831bb13126037852119a6233c4a88b851b7e06940d18bc11bfa160c29f84c9069231244e085610a3e0f5c2cf85e50c49) (ReplayFast.packedGroup 6 0x130c26680e500d2079c5da8bf3000e2e32350c637179e0f1a0f3c54d03ce2fcc0598015006e00d411789730a5236c20f3c54d008e1b046384069938a2fcc64c80b3002a00d44d8822f12ea31c45d98636800701240d181a100d2079c0018e19138a15243508c710a4e1bbc37a86bd05ee0edc03a800108ae00fc021817b128605bc17289a903061bdc49746a192c2068c0d289b1006e004c350803f1a21193611780b48c97091c557400392c2068c0d280150006006c32586a10c9a0b7436ec05f00251a8626784c9098613340d281911945192e0d2819112f50b760d281911215079e0248961034a33c4064c01503cd02fe07d8b8c80d301244b081a500d201142a780bf1332268436e890f01922f5c0f3c01b12de064612380b48193011400380151b7902fe03489630a9e01145ed4069809225840d289871a2625b41238035016901264b0802300da001c01f80bf00d2017c0648049032223bc4c3898f002e1a8403a898905ee1bd46b98def13150646011806900be03244b080bf0092064402e803f00da153c16e801711e223dc47481e711fe380c5f1852511e617c448042dd8a9e008c01f806d00ea18fc2d28c7905ba09645eb899885bb153c0368bd713890646011803f00da267c47e898d13b2005c4b840498046001c02481911b7e270a0c8c3e50c95032605f8023000e25840648191009236cc32589c2832301a44b085830046017402f80bf007e01b40c882dd11ee261c4a1801700ea18fc2d28c791842094c6e189c885bb01b4011803f017e01a402f805d12c2160c0c88d0911d506464e188fd131a252400b855705ba01d44ee863f1b82370a064c9610b06008c034805d00be02fc4bc80c90322270c4c6894905ba370c4ee4191817e01a44bc8023007e001c03681910d120bdc03a8001107e005c00c817b11ce256c47d4191817e01a44bc80c912c2160c011805d00be370c0c88987128630844e44191804601a402e805f007e001c03689028193008c02e805f007e094c06481911386261c4d28c788323008c01f806d032223f44c680170aae33ba0c8c023007e01b403589a518f22604477893d0676005c4b6876f00ea087c20e863f0c86064434c8929050a045449d49a5804600fc036868905ee01d400b88ea92f330144e683e5137d240e4b081e7002e240c6df898d12920b744ee490387ca34520f3c8fd11d223bc48183e505b901a605f81e700d2270c48a88f70c961cb463b4143828613241a486248c970f641f58bb1136101a6011803f00da01a41f2854d1a1e15341f288e5185e2692034c023007e001c0368961133e23f448d80171b7e01d431f85a500d22524031898d0627155c36c406992c2267c48d88fd0046001c6df8e0113b2160c036803f002e01d431f8bcd03ce14fc05f806b028a307c03489dd0ac62f9418982530ba6169a189c961000e36fc01f801700ea18fc3258c9683cf02fc011803f00da2584189804900ea19045d781e71386266446a863712e9079e036831312c202fc0248e19004601ac10d81e700c601b401f831312c202fc02480750c7e2f343208baf133e25e447e891b129234dc6968e01183e26dc29889d913ba32fc4ed404997d2008c0038b8500920f946dfcdb307c62732024c9c311ee0fac4d889df009136ce1f283df13a237bc4db4cfb921631444bd4cf1970a26644cf89a10a922f5a05fc02300d6019c05f821a99670fbc5474a61933e0fac4cb491f8aa612540ee8261121d02fe1a4802300c20d3c033826f00ca00fc036806b12c2087c05f89a314c2247c4d089971302243c4cf88f107d633c248fc91f19f6247448d890d1966244a67dc9a50c7e0bdc2d286f51ae61b6c67d89d89ae726344c78c71130929861f78bb09347160c2b085a0923f0f645d8883f123e268c1f58a61130a25040c886db125a1a2417b8de09347247c41f88fd129226344688db2923f246c1f58912817f01ac0118067043e0d24030834f04de019401f800700da04344d1891f017e246c1f68916817f0f6403589611b7e0fb4290894511f226246b989cb002e025412b846b017e24c431f8de09b7f23f44a4898d11a2005c6d9c095017e274431f81911bc224d248fc06100ca019c01f891f11fa252448d898d11a236fa48fc06700c2247c3a44c25922e251447c8989134a005c04a82571b65247e4b085830a7e158428f806100ca019c01f8c25121a241c472854f002e01d431f82f70b4a1bd46108571124214942d5891e984b019c4d2863f0b4a31cc4a749a598ee23aa4d1c02300c2019c03289611302243c4cf88f1127e266c2a7801707da33cc63b89a10c7e0bdc2c185610b4a1bd42148c21132e26946128cbb134537964c48257122d233646689809bbf00ec4ad4dd78bfa18526e9c3430986165429d86149b87157c2d04dc184a63702096c531057e04b26e0c5a503b936fe00b8c77012a36ce05f863e9a73095c0c082d91a6a2f840ed4cd98cee2e7264cc03717e5324e1ef83c698db068c0d280670025312e29980290e0f1c1c0e34153808a01d205fc64b0b4a076c05f8153000931261f6854f1a2130ee27281b2986f01846e14c0587c6375a5fbc00701b52eb62908db313652e8e5b4839e970b267c1f2899894c30fac4da49ab8d660e724b4c3ed0a5230123a4cdc50e9125760a6894692b7068c61b46979a36)))) (q (q (ReplayFast.packedGroup 6 0x1c01181d9006a000c0358634817f1564037c5830686130c0a1859e8093001c011800300d601240ec806f188600dc4da803711c6011401a801512c202fc31f85a5092a272c078897713a6312c1178c64817f032403a40498006001c5d58003017e0124064c0f1139501260018007004600d4024894f017e00dc06481ff136a25dc4d681598a6634ca013c533004d055e09581270e35032600380230066249205fc007188501be0038023006a068c26484cd03422f2410b83310bea0c6c2ff816f092101a633a865902b101260038c6b000701ac4b0804900060f646488a6100d20f941f58521136201bc0038035173101be4b081a518da2fcc05a898501f608bc123854f122625cc36c801b0c7a18da034c003009225841ec8c9114c201ac0d289b707be270c0348c6d03cd01a64e883e9139a0f7c4e1801d07b20d3c1a48007006601a4165893513b201bc48d8275008202fc03888e10c7e263432c85690dfa2e545d3847905ae306c4a440bf82f605f46fa894880d303740728b8d1235000e4af804900d625840d28003019202fc00a801d003600646368069016a19b432540bf8192000c024896105ba055c16380bf02ae0f1463680371bfa26ca163c0490006032416e8157058e31b401b8033006a265c2bb80dd01ca2e3448942c78092000c06482dd02ae25840d181a5058e2f043368aaf139e266c4c4852907910b1e4c282c7008a265c48980e5099e01d2336c53d1a05133e4cb8dc5099d055e4b0809f034a001c01f806700c202d45f986c1048e0374659897300ea23144c2815712250b76001804912c20d3c1a481a507660b743368007007e018413789a317e602d406e822f048e01d4625896f1196133a360c99b0db6262205fc0bf1312011436040bf869e0d244d180bf04dd1b062a786c08db7245c0728dbb0db51b064b0834f0692268c6de826e8cdb0b74024806b1b6e00d410d45ab81ca01d2267c63f05ee169437a8c791ae50f2602286e4858f01ac05c8b8d058e037407d8549131201145d642dd8192000c024806718da00cc26780dd12a2039416e8b8d12090b7633680dd18da00d42b480670a4e039416383c90a921bbc37a8c8b175e0bdc2d58077171a0b72336c0671ba219b44cd867781ca245a336cde3123203944ce454b9256039448244cf8092000c63680350066019c29389610cda133c4938c71126e160c6e889050082312c1178dd2899f000c6368049006600d4293866d00ce032403584cf0c8218fc35e8baf0b4a19641db86a50a96374433b8aaf0c6e08bc690467792c2378c4bb89d50c6e14ec11780788a97019c63680350a4e00cc035834f0692152c13a8b9504420b9433b896f0256072233bc56905ba019c1d98c711bb2273c4a583f708f21bf22a5c0b90791133e6368033006a149c336856900ce01d402082dd1ba20f2663882c685bb01046698916858f133c26484c3099a2ed405f89ce8193000c02480c9058e001c01b8033006a0b741e4854b1ba215dc29385750cdb001c37786f50d7a2ebc17b83b700ea0004021817b0b56248c6fa89328b5719b46e64577834225cc4968529137215242b886ef0dea2ebc17b8b9d000237844d3817b1b9e25022a5c007006e0f2401a803312c216ac4b9892d122614a402080750c820bdc5d786f5039215c415f854b0a9226ec4de8577137116ae00383c9006a00cc218806b12c219dc08880b3045e1b0432082f7175e1bd431b8c7118c6249c2a586a50b551b0603a8041121119de0d086bf0d7a192437780750002318c020804302f6152c483892105da3062336c129039116ae4bd897f12fa15de2c185ab0a762f921e4c1a101ba03c40738bf1121d0b76163800705ba037407880e70cd90b7616380070192000c16e807500020114021817b127a37d44c542dd80920b1c01a8033006e032400182f70dea0b741e4804518910f2617b86f50c821af44b089851ae624a42c185610d4a318c4c8854b0a76264c2d5851e85bb25cc4b6825d8a4e0972163c00318da01240358961034a079e05a824704350326001804912c2069400a801b019231b407880b5045e091c4b685770de20b741298c3680d325cc496853f048e075c163821e800701240358961000601a40f38015003a006c00c83c90862069405a824712e6249c29e8c91078611ac20e43c992c2069405a8247155e25cc6f7897683cf06940f383c901ba02ba1e4c3c903ce38644b081a5137e2fcc07d80b5122a08bc123804112ea01d433b86368793079c07883c90c821d8a1e4c0f112c2133c26484c3099a06945d780b5045e091c31b8e191945079e1e481e68d4303c468943c9806a00cc003822f015a0f245d7863712990f2635081a303421904361807500ee03940bd89590a9a0f2423c8b8d02e224140be89068d4306940d08047008a01044c3891504da03420f3c035006600dc0d080b301ba079c32080750002011c022804302f626c44978975130e250c2938d331b9e26a20f3ce1b0d7a149c70c892f12ea34cc35289a9138e17f44e0406992c206944cc804700d2032403a864105ee2ebc37a81e7016a37cc60641e792c208bc123863712dd03260d280c880d3011c0d280dd00d20054057406981ba069405780dd03cd000e024800301ba01a44cc804717e600540f3c54d006a25bc059822f0d4101a606e84cf0992) (q (ReplayFast.packedGroup 6 0x37d231ac3651b0118ce02b8c068c5313546b54599807632d22c0c0651a0d15462a8825b0b02166205fc541017d186e1b28d888beb1034657406780ce1bf2248c38116ce1c2c248455d870e3692248c4e50aba06c42e78145092115de1cf8b7d0d4d15761c0861c89c313846a7454b89d22ad216dc4e516ce1c2c0d882db0c39148631584dd09f5133e0a58b5e8993136c27d43b1876206c2242c4e3029a06c2238c29b0759105e27d83cb8cfe18721e4c4f1072a18921e3c4bd098a17246b643b782c20e3417743a98b8a184a17cc365070e361a163c5db0c090afe02f8bfa84e302940d5407b8bb201ea0f3c3951949075e29d8df683a7302c0dd4191808a31e20a1c6bd175e323a05fc03b08e102062068c6880ff00a429983b680fb015c08b818902e901be15f81c880db14f46f5401580a6300a001c003119e0054138807d1b6d0056138801517e6008a00ac08100de26740378143004601b41a48059069e015413780bf002a016c26484cd00ae123c4b081a111a206440e9807f0e39074e49e8257120d064638b855503a60f844e040bf80b613242668057091e06843a5872700fe257438c40158286008c4b080bf03220d2402c834f00aa09bc02d899913020b1c00a4191804601541a48059069e09bc0368748828709c45f940878a6600a40f3406f80de021c02d82711b6d032604981930431021e00188cf04e236dc043827105f206444b08343069a016402a80c90752261c4df891518e6095c074868502861a6446f82850a7a308c5e98c91045e235423581d704120b421d4c0551212064417c80870192016402b803f04e206941d4814300fa02bc03643a992c20f741f089b31312251429e8bd3192231cc23588f90d0618cc498414380fa1daa064c34900b20d3c02a826f034226644cd890f07c2210c3e9807d1b05021e13881911bd225841a783490aaa03240a1802300b2015413783a9010e25421d4c0551211021e02c8087129e095c03e874685f337a44af4271800e00ac01141e78d4a0afc31c41918006233c0c880810045074e6f2899a832300ac0478bf2819304145f9406f8006233a024c0290a66071a00ac99900a626840d0805500ae243c48f893f04c21a243da86c700fe0f2c0a6878880072584001801500de03246f48485009237520a1c0dd17e601b2064c951002a000c0358961069e0d2463680c9004601b4030826f03ce371420b801518da0324011806112a225840018349069e09bc0f38dc500ca13241a68143127a263c4c585f30bfe18a417c8993132a260c16d861b1071050e001895100de005463680c900da008c032806112c20d241a7826f03ce050c2ad83d90322371401f84c9099a074c13885f509220f3a138c9471a7226b20e9c06d00d60d0c1a485ff0752042c40387448323243448e890711c2060448c85ff1221032600a806f07b2000c0c880c9007e2ea20c8c0dd17e5032600a81a3034a032403080128193258400a8c6d00060d3c1a4826f03ce258400a8c6d0006254403581a5016a08bc12382170bfe262c34089d280df254400a896100060d3c1a480c900de31b41fc8ced04de268c6e2884481930324037c06f12b1032600a81a50346004c064800312c2315400a8c6d12a20d3c1a481a5007e018413781e70322074a0f3c55b1899074e0e981e7034a25ec4dc864d1895079e0d2864d0d0225b462589848193254400a8961000601ac1a78349004601b40648c6d00c2079c137810d17d231943a440c992a201bc011806d007e2584001853500d623dc00b80750c7e1694138805f130e125406489c484e301b41a78349122a043405f89c504ea33420f3c01512a201bc011806d03ce00fc4b080030a6a31b4032806118a620fc105827111de23a44728d3911e509c61388429130909c61e382711c2d0f1e21489a684e334e4214891283cf00fc4df8c6d00ca0184612406f800601bc00b801903ce20fc4738c3f11f5079e037801b129a258400a81a50321050e00d801d034a012441f819112e501be0238015000625840d2814300de079c0248bf301f602d406e822f048e01d431f8bcd19f6312c4898c511371079e037814312a20054001827103ea0f1c0e9804700ea069432681e6878f068c0d286dc84e30d3c1a481a104e20b1c1e38d2901ad0f1e1638bd703a703c433b406f800615644b085830286011c00a8535069e0d240378bf301ba01d431f85a50b42094c69781d317ca09ba0e9c26d129d01be2ac858300dd050e4b08003017e011c03680750c7e2f342d289510006050c0e98bd70a1e154447f8d2d03ea33ea0a1c06d0046017c0a142c78aa2155c4c741d3878a23346e28d2e82870a245eb8551131d03262c185590a3e01be2cf84c906922af2024c405151d00564a88007004600d40198037002a000c02480c900de050c0e981ff058e011c1e383c90306133c03b82cb0c7e2f3467d44cf9372244c07280728793001c0118033002a24dc2a588d2878f26bc48882dd8aa23472165c0270306191c33e42c7936224bc4ba8915135214cc0728d3283cf190431f8baf179a0f1c2878551038e25ea0e9c003009201bc0a18007002a2e3406e895911a6258a0a1c007004600dc6f4848480df000c064855d00de2582064c0c90092258400180bf000e008c01b8985130e0f7c00a898f03a6154468e890c8193) (ReplayFast.packedGroup 6 0x74e17281d296af18ac6ba4b558a9e2f725a6c62b0a422a444a243b7824e0edc4884abb86e6137c55d4b4786d213546a34b2187121892569c14b15820bfc4904ac381fe10fa55ec23710312ade01d83be956b16946204aaf803601d2530c04300ed28be2ab8bec945730ac13748d191a22d82512c43708661dba1e5c4dd079524d6007893493cb134c4f24a23834e287e36b84f893cb11cc262850693c30d9430949dd82960de416249db988e06c24ecc67f188e1212311c3930c4526162ad83ce91e70cc4479432586d626120e8c32503a101be012806e849f0d3c001858b0686093a4eac053185d274e02e8cbc93a300a4680448b80ca122a419c37b1065210e1ac8842937713744dd84fa939f121c4e049cd86ea0dc41b7883893970d7c0d549c9801a001c05a4843908606aa0aec12f02b91f8e26e84df09b61f8a4e3c5410785266e05d899a938b0dcc24249c386e62f42471c0bb11c5270603283d49363137c330866316ce1b840d980e909f926be4d789b0937f137455d49b1943e26c451549bd86be06a21e5c3cb09f926ee6b386de93730d1419e82ce936f046c09d409b81360d42393c1a10e4d15de1af8576936b027c4d9c359035526be4d78b4d07be2d5a4d8c3dd144926be1f283eb168d26b602386d882bb114c0ae47038a720f02170c37b0e060b823b4c73f0e9e09f43b449a986fa20e220bc4dd082d1eae5018b0315ea344c55742a98c961eaa0aec2a902b9119e2338d508ec714f43b149a5934a26a451e80df140526a607180e713c1269e09a81b0934b297451780ed13c90b1626f8b5503610b0616282c09343096c12b8ac2933f137c1b984fd026a06ca058c097005602c24cecba30365266e1be8dca9333154c32d499789be0dcc6cd474b801a1d2a4cac9471327311c38e4991801e001c0a0498f8c962df4491498d8116366248fc4d7123d11c61c4836308e125c60d08971037d262e2558131033d2626151835a930f14d429d86028597007416549718b5e0d42008c01112350ac64b882b08b5f0ba42d749278012249a069c2291b850346004800701a50046008800f01a126162c985c10c2516be08e82b18b5e0ac2271c2a306f2138a4c1c331033926061b18d5292ff0d944a5497d807209221adc22306b618ba4bdc4a1171d25e619683aa87470c0c1d1867e91bb0dac46e465d8ba61d140e7836b0b2619724bbc1cf049125d61b5835092e7110452e49718022003c06a495f8bb6257a4b7c2ff05bd25b61b1829718cd17a62f48c2891ff0e0447f428b851607841c58b8a91cb2d9c38588e484e30d7413849638606210c33f4961870e2e0a1d6c297070e0eb24afc499184d0eb61b183ac92bb0c6c178495b888228f249fc5c3127d25662558198929f0d946bd494b89ae35524a4c44708b5247e2e18610922f0e3448b45b98be2184a1dbc91f0cc9098e111837104c618bc0ec82a1076d0ab61568350889b16e4226402f805e066a4a3c35d025606a24a2c36f073d23961c088e4928700b409c471d86f21c724a0c44b182924fe255860489c7055427182df1ad206c249ec38512770da46bf4937870a1a1a3a2c59b0e8924d6003813a92670b4401c82ce9263003400380b089cb13941c081b0925f0da42e684d70c310b6e1c082da925b0e0461d48ff873e2da447f492b86de0e720b5c16b02d2004a494c06304dd249e00380d492470d5c1d049218ce2247e183818492030e34480438f871e35f2393c2a70e4d016610c822100b207b248ec02d0275236646c823e83a304cc0e8491b80ba05ba48cc49916dd245e277816d037d24560ec821690872df41cf43b1888e138c1d8465d844a210a0c3c65d030d244e1ac8911824e06a20b2c1651aed243e05281a6855711442ea85bb055524361ee8a22921706ec02e8b7092132adc52b826115a5241e01580928d371a6c33048fb91f6241602b8174863f0e1414b831e920717741e449018bc605b417948ff89ca2b0247ec36f06020e7a466c4f1072a233247dc2a9022e0b3247cc2a9059d23de1b48d4691e712c447548f18bba2c8430a41d183a20b4a477c35904e123ae2bf860a91d312c40cd41378cc60a0c4734121826e0aa409048e78d660e82472c61f174230ea114c22906a107561b381d50b8e0b3a128c15f04a104860ad812091c70df40d948e183460aa45ba48c5819e231246fcd9111b31a3c33348d589e21baa468cb7d074123365cd805f19851a56289869491970d2c1a082ce918b033400945b1854e2112155c2ab0b6121160f082f08d470aac2dd86a290870a2c125483f8952182a1d1cb7d0745201e15583508fa706ec5b8805d01a91dae5b4839c8ec700dc1e1474b802205d23a4c4411611105620f8c9b08291d1e1e48dc3016d0b0616083508e8b167428f4727871a0d4238ec15509c606c238cc2a70ced17862eb85e10a3d02f602780bc81e70df40794717804a348a00ac3e100291bf60228d388def153c61846f187c2300a36ec54d19d51b6e1f38bd88db30f7464146c1808a2f8a298c4db16f101be298806e8d4f0a0446c46a5808e324a343c3651b0d06be27181ae8d0300646f0467f86ba357233bc3671ac519b60128d248cb300dc619460f809630f22d4c60f0b5119360bf86868c970d7c35344e186f613821e3c4ab078d0ea61b483a88c8f014c697463980ca))) (q (ReplayFast.packedGroup 6 0xaee29486ed0ae1077e2948cc1038b16946738c7314cd050e2ab86ff14ce050c58b85290dba23b43768ce71485050e37f8a670286290c0158ce701ee19d44e88af1081a324458d82150a5a2dd411b8ae3004a071453c82bb19562c7a0a1c4290bea2bc2010c557020a03fc5218a67046a0084307863d0d062bc45d785f50c6e2c5a043c14314f2021c58f85f9161d050e2ab805302861a0c36181df178228ba634cc69186a33a45874c3595fa085454e8c3515c534760788be1955e2f846e44b9781f602ca241c54901e20fb4469848315fa010c54e8b97193f121c5874c9594f2050c3774c2188520b2c5e5ca4316e629e244acae315aa2c8c1d7839b11292dfe00383d09547002c0038174855b2a8c33f41e98716089413781e906d62dfc05581a305592dfe1b5838b044a093c5e58b7e98330d645564b8b865230a22f4c4ed0bd1173624d85cc96d70d8460c490d87ce24322f4c1670bd12da62a48b8a81e7137c0794aab863a2aaa48cc4d71231125e24b8c9e95230f845b44a6587f63252131c27d04c529560108d2c8bcb13b42f2862488eb0e2413b444f889e11d24d0ca9109f5187e496825b0c3d24264d0890914ca096452a4b15809e125458e8c211629038e1ac837309be2aec1d080e316d5345e26e8d9c9a2318ac09b48d186b223424dfc3750c5626fa687c4551a8128c60928a309863117c2404aa38cc6290637084c88b63111c618430d861a16c251acaa3148208e611c8a35046e28da684c4df15810e7613e839c8367137c1cf88430d621ad404f8b670d5e06cc27e80b908620432680c4df11c533763348d4c95a30cc46844ab1828a1392555c1670d8924662e18918935718bc4d5496386ba258a4afc4ed12bd2a8e11c8ab1046a2b4211cc23d04722aaa178c5ed05e129f619e82ee92df0a8c4b744e385fa138a2e6c5cd19b927964f289f71546060c53649e593ca27b40c08a7c93cb05fc0be8a1484eb09d46fb826e815f003400380ae8e0b134c2e186110e0a2d944f2498f86e209f44c749cb87221c222f3c14d058906de1c880cb036d17962f385e50a3d2366482800b19d1028e05188d9169504de1ac80a3026e272a65bc62b192d19c66cb8671090932663158d0096ff089464c828f04de2dfc65b824888ef11dc6fd84729a1b0dcc490c92103613426045819e9a0f0da430a4d0389d2135431285bd0c4d34061ba8416986304ac61843b1829a0ec2338c6cf0ce11dfe15c877e99f7185425e807b0c492dce04b803316e5322e02a80f718c1298e1b588dd064a185c33dc5910a3d16f62af8a628a9717742a541d78b7a075a094c0250ae2322c37781290cf516ae02085aa91ff05f447f4cf180c20f42677cc7317c234d2675c5830ac2147a670cb0714ce039c5044c9f89ce327a382cd49094a1c124d3c4df134e13e22dac52f009207242da858e97fb03ec5fe4cd38a821862643c585013302642104ba187c634c2244c529190d09161228ba088c70f4c1e8851909120efc5de80090842118a349c0450d262aba310c4ed0bb6188264ec05b19392f5e0738bd699a303c468b4a6180620ef247fc01b14c1050e08b8189005a050a3c8c2fd12891e3618088fe8eff05fc3c6877f02aa1e42557c045155d332e1ad86b299871534695470787c61c1a65fc1fd04dd14ae2958029046e36c2483c105120d32f6070869693630dcc1ac81ab0cc626c44734a93824e069a34bc2350d2d29be54989fd02fa29ba65bc53f1bed305e0058c16996b10cc4564caf88f62bda649c225192532960658da8994702944ad4c9b99961b8264cc225051e09d264bc35506060e7a649c3911a85314e2f18c52991f13bc5f84c898cc6244a641ca0315b6060c53949a181722682130cac5163a098453349a1934224225abc4dd16ad31e609181a898e30e042424a1b87c20fb450d4ae195a20e6c5704c6f888e049c636c4b909751dae3b589c497e3032c5f84c6b86e20e82633c123013e069a62ac0cb1989314e18d8d8e95770d6455d4c51943e251a50ec3e5143931262f983c8830f24440938186988f1aa43714a9195220e7a621c359187b13e436b891098770e5413b4ad382522b4a61bc4f90dae19fa09ac13509f130ce0a883b6830b04940c24c31928e359422e4c2f872a3692614c5c5184f0da41684c2595b227f41f28ade983f0f7c5034c1b89ae11d260cc3871afd2d5e21b84fc944705145af46fb89ba2d5a327c127144503060528a44812b025437d864f0181302e198809295930e6c5644c0795ae0e6c5634c05846e0122601c3911b492fce58583dd15d12fc61c88b7097db049c53a490d87d624325f4c6650d9e116a5f2c5130a32165206fc0df00e12f8e02080e707da01d25edc04317b52f762d28bcd196e077a383c04700361c1a5edc01b030201da5e8c4eb0a0d2dd62968b748d83155c1f180f10d812df626a8b7c9747153c0788ba296ab01145aa4bcf84b206425e4c0eb008a33ba5e0c2d708f201f25dac6ed179a15343524bb3808e00640c18076975b002c00382e502e92e9e021818117312e8e2b88c6f02a5090601a8241174303e45fe4b9b99120a7a00bc01701da01d25ccc3eb1a192e3661685469717148c2b74b85890e19ca246c5df09192e0e1ff8ce08c7b155c307863d00912df61b2861496eb08dc0e34b6f8d1631ca5b4c04d18f5) (q (ReplayFast.packedGroup 6 0x143c5d781ff03ea2b8c6718ab28057037c53c803f161e021c5838a6701ce00640208211040e07ec5718ab3158a00ac15c80710c8202f45d78a9d03920ff42878afd01ef0f8c5eb408799fe17fc5218ae3003e084c504802b040e07ec55982b9010d037e1098a08810f2b14533804119fe290c06f86410c7e2ebc2d281c303923004117850f163607744ef8260807f29e4043805d00aa018402f8a9d14122bf456280f7156603e401f8b0f081230e458f814300320af43608191160d021e53c8087156607d45628bbb15fa014c58784091a0a11a458f820715aa08341058a0915c6006401582bd03222c1c0968ba0832300ac67f8a4301d601c4096c645178a0c2459140f9840e2b52043ca79010e2b140fd8ad501f22c1c67f8ced14862bf407ec235004a080450480eb008e07fc571802b118d03e653c8087158a07ec56a853901f22c3c2048201141203c40ff8ae3005636d453c8ae3057228240e08b1f05a61c5c38d8047032a0ff457e40f983f62c3c06e843115aa10241008a090226324467e8b1b15fa14b411b8706810f008456a808715fa0fcc5e38cb908f22c742a9821115c6196c64f8a9c810f008456a8025010e2c1c2028101087d021e0108ad50426282404383e301ba03e455788d31486190458e8baf04d623246008b1a81ef008456a82131412006c29c800700ba2a745878409187e30e41e08a79163e115c0be81150259021e0108ad5002a2c5c1098a0904222b8c04383d907c62bf45878bc7197230fc2438479163a29e44cc8a9c810f005458b802115aa084c504821115c600ac00d804500ee190431f8baf179a33dc58f808714f232ac1f980b197de2bf2043c015162e008456a821115c6084c504801b008a00ac03b8645178a19045d782b90cda0724117850f0df2094c5cd402b83062c3c61f8a78802b008456a80b1148600dc07c8015141200ac1ec8b0f041e308c6748c8b010e2b8a015c05500422b5407c80370a9e14a42b886ef0dda2ebc2d28ce715fa0fd4049820f15c62e7462d802a802b02c4521802115aa03e404b8659163614a405c896700360fb437b8b550dde1bb41298baf0b4a18dc0e4823b0466099400a8afd00c22ffa058c0b90042259c0588a09008a0fb407689690d2502c60108ad500aa03f405880c988162c3a058c03100422b541078ae3161e308c6748c61010f2c7c54e864d14f100ae53c8189153900860108afd010e28240158af101022c5c0588a6711ae2c7412c80c901ba03dc34b8a42819300ac57880871412008457e808100620fd402d827b038207640648b0e8163021c504802115fa00ac5788081162e02c458383f504ae31cc65e80e90d0a290c34c8c91050a08dc58d40b1810e28240108afd00562bc40408b170a9e14a40588b6f14cd02c60438a0900422bf40158af1010200c41fa805b04f607040ec80ff18160862015c08714120644533802b160e03fc058402b8322299c0438a0900422bf40158b1d19720f642008429162e290c2a78cd68057064453380871412008457e8553057610a4521802b01ee335c58b840118d10aee0108afd010e282402d83d907ce2ea458b40b18322299c01480871412008457e8ced14ca2c5c05886370cea169458a81df953a2e0c58740b1845e08d40588a428323021c504802115fa016c0c88b070db6317458b4191810e28240c88a430096008457e8a65020a2c7424a8683175e012411780b28323012c0438a0900422bf469b86750b4a10a424a8b07015f299458e408780422bf40c88af1015e2c5c0ef83e9160e33b40438a6683bf02bc58b819115e201140108afd010e299c6768b0701e234746258b1d084e08bc6328b1a815f06445788533008a008457e854f07d614ac05786e51636094c4d18b1c8323006c022802115fa064458b85290a9e077c24a8c73163a299c65c83d907de2e8c58341df80361a0c2d28baf0576346c5ba83d91486324458d419180422bf41f985390ab601140c88a6719da32e45838b1d01e2125458786890b32273c17b8a790d022a720c8cb0f00422bf41f9855b0036273c54e86fd028717fc571408784ae02bc0438b16815f153c1f584890321021e035827b0382076410b85ff161d00860e080af00422c3c2ff827b1229008604383d9015e155c029814315e200a41ed8b07161e008410a8ae303be1a0c189cbaf19ee17e458f41df83ba183c62d825314ce2a7402a8c8519d1050e2fa80ae810f02bc13d81c103be28240a18b070826021c578855519fe2c6c12682391025021e05781df14120f140438c3483bf02bc2ab805300360c4c58381df148629540758bc90a5a2f841298b1b11922c72189c01b015e155c0298c1d01e22c7455785590c8218fc5d785a516ea077458d82531899077e00d80af19fe2bc429981df0c7e19d42d581c714ce08bc5cb41df8aae014c2d2849503ba183c58e825314ce168c07d809701ae315c02e869e815f014c58b8529062602bc504801b174629540ef8b06815f2c5c1898143160e02bc68d8cc70ce90c4e58b855704f607040ec83d907ca0f841ee8a09160e2bc45878021015e00c40648d1b00aa19d453385a50c1d02be58b827b0382076452181df07b20f945048b0f004200ac05780c883bf290c2ab805303be282400d82bb0b4a0c4c0c88a6704a603ec04b80d500ba2a745ee89d500ed) (ReplayFast.packedGroup 6 0x4587846b1a3101be17b80bf0dea32ec58f406980562bf42a6802500d22c7413481ef1566006c5878403160e03dc5338d1301ba03b45ff8a4280d300ac57e8b0f008e0094000846b08062c1c37888f50a46290c3b18b1a805700941f88b0e804b00045288b0e800301c457e808700d22a74040802515c6000456a802b162e29e404d8b1f0dce19340378a088137021c0388afd004a2b8c587802b162e29e46118469141234141f28bb319b22aca043c07115fa00945718b0f00562c5c53c83d9081628243968bb280d301a4040cb0f00562c5c2948525156602f458f406980e22bf40128ae3161e00ac58b8a7901022acc5ce867d05ee01a458f8c2314120f945d94069804a2b8c0158b1714f202045598b9d175e1bbc0388afd00d22c3c0008ad50dce32ec50483e1006233a40848b06810301c457e802515c6000456a802b162e29e43738205141101c60128ae3161e000456a802b162e29e41f88071156607bc6828ac508d22c7c3268073970a2a72038c069004a2b8c0158b1714f214a46d78b9c80df07e45624069804a2b8c587800115aa00ac58b8a790a9a153c2a48afd158a2c741f881ef0b02019c0fc826915662a7423c8a09172a2e74021817d022a0b5c034402580022b540158b170082000456a803f14f201c4559802500e6282402280810012001c01b8a43010e2c7c03786750cfa169417b81dd155e31dc12980dd01aa299a043c5fd161d02060388ab300562c5c012852914f2020458f8bb900dd0206587854108d20f0a039c001041e2b52012c0711566000456a8025041e2822012c3d900562c5c0ec8b0f00022b5402283e507da2bf458380250012001c01b8de3148601cc33a85a503ba094c5ea826080e72c3c53c806f18022c7c0368b1a804b2c3c0008ad512ca32cc58d8025045e08f45218c59020e144c68f89310de6119423f83d4804b00ac58b8a79004a076431b86750b4a0774129807304c2021c28983be80e715842d08515077d01c6000820315a901062a7803f83ee2b1201ecc2b158900060008b0f007e2acc2058bb0803f03540da809a80332fbc5624001807e2acc00f8a67005629e45048019000200f457e804107b22ec2020cac514122c5c020808700e6158458e404194122b140228041162d00f65048001158a01140158b1714f200641f2803d00832c1c0788d14807b00ac58b8a79003200fc559803d1636376c0758070807b00f402040738a9e011401e82590dca2f242918a431636091c5fe400180562c5c53c8019007e2acc0398b1b00022bf46ed80f101d62c1c038ca430d1a2c3a000c02b162e01c458e854900e62c6c291803f1566007c5338a790ad202040438571160e1bd417b800080e301cc58d802b162e00fc559801f14ce29e42b181f115c6060c06f8afd0102021c03840df87ca15344ab8bb2810f0fbc16a407380562c5c01f8ab300e60bdc37a8086817b11a468240879bba2ec2039c02b162e00fc559803d14f2000458380419bde2c3a000c3ed01e200040c181f115c500fe00f8a6700562c5c53c8025004214a4562803f1412021c58d853d00821bbc5d78d1b0c6e01bc521822f163e00dc3b18bfd03ae2c1c2418b1c8083282458b807300822bf2039c021158a2c5c0e0827b0ad20204039856900be2e94136858304420b8c1eb85e50b4d021e5048021158a2c5c01281c104f62dd433e8baf05ee1bbc0208afd0ad2020469588ff0a922a7458e8e1d174902061ec82d480830f94661403f80422b1458b803f175e1bbc020808715f9010602f876c807f346c31b8cd51485007e0158b17003e2acc294803f008228241fa840715fa2c1c5488c2d0db9010601f83d9003e2acc0108ac500562c5c53c8025008203942d5833b0102190417b8a4316362ebc37a876300de2c7c0eb8073963a1524695403f803e2acc0108ac514f2009401f8b1b16ea2ebc377802b162e01cc043c5290a9a15ba040c02b162e007c5598a79004a2dd433e82f700422b143408d13153a2bf42c08b0e807f007c5598021158a00ac58b8a79004a00fc12d8b1d0ac6094c13d853d1922290c0708d1b0cfa0bdc1df8007006207b450482210d020b9454e403f80422b1465e8a43007e01ce6158afc807f15342948c91163636bc5ba401f817200ac58b8a790a8a00fc00f8019148628240f98ac504ae31cc34485a50d8e1bb40398afd15222c1c2038c58807f00fc50481f3007e282405c802b162e2b1412b8c730d12169436386ed00e62bf45488b07080e2ec2039c02b162e2b142a7854504f6259464e805b07ea158458e8273041201cc2b78b690a4a2c6c2318b1e80e72b8c562802b162e29e454e82f502fe0b643268787163e308c0cc403f8a8a00f40158b1714f2039401f818315c607c45628c730d120bdc0a983d9077d00fe5d883d9007e2bf41f7807199a22c1a01fcbb107b234d431f8bcd19de2b14072806b007a02e413d8ddb00e62a4458d8b1d160e277c2c185631bde091c2cf810b0c521102015ca79007e299c0158ad500e22bf40408a09003233f4562802115662eec0328a9d0dfa082c571407180562b5453c8071160e33fc2028a43010e2b145d880fd1565021e202802117622aca038c02b15aa01c41008ac500420834559407194f200ac56a803f14ce03a4504801907c60a245628b0f0bfe2b8c5d980f70c82))))) (q (q (q (ReplayFast.packedGroup 6 0x1bd417b85ab14ce017c00f801100962c1c20c841f01e215a4028404b808228240008af1003a013c37a82f70b56299c3778baf009610ac6028a43156603ec01a8bf480972c6c00d8ac5008228240008af1003a013c37a82f70b56299c0088b170dda2f3400f805d163a1524352804a80bb158c1368c4c80a301d4021c04307ae121c54e404f802215d458b401b808228240008af1003a004458b852717462c1c00f801b00972bf4024c3f7161d01060088b17003e01042a68afd07fe2c3a020c01f00022bc40088b170a4e15c43768bcd00822c1c21384291636290c58783ff15fa2a445338cd70e02091c5594041803e1044587401f8082012c57e804900022bc400f8a09003a004458b85270dea0bdc0278a4300a22c1c2138be31636299c65c8b1d0a92014c56a8ba309062b12029c00115e2004458b8527005209041228b99156600cc0948a7880a3013c521805115aa041c21f40518dea0bdc37685a500962bf40008af1003e282400e8011162e16ac5338cb905aa2c742b48bcf1589013e0008af1003e282400e86f505ee012c57e842918ee2c1c53382d50ad22b14022807501ba10fa025c00115e2007c5048011135a2c5a024cae300022bc400f8a0900222c5c02086f5176a2bf417b8ba7153a2e14304404180022bc40088b170a4e30342b9802b15f900fe615821e8057004458b854f007900a6022803e804b00440208b16803f004458b802515fa153400f8ac500022bc40f981fd15662b8c014854719b63252014ca9d00a2009e0088b1700021b645784025807a007e00f8ab300022bc40088b17040a2b540128bd914cd009600f8ab3040a2b540128afd004e2b0c583402780222c5c0008af10a4e1b743768429038a290a012c01f1566081456a8027004a299a013c00115e2004458b85270db6012c58386e5015d009600f8ab3040a2b540088b1700022bc42938cb9163a1b9402781de803f004458b80250dde007a012c01b15fa008456a800115e200a40088b17175e18dc11780250dda16940138b1b17ca00ac58384291486040c059402b83b2299416a8a6700960202013c011162e0004578852700522ebc0e486370d7a01fc0108ad50a9e01ac213858f085616d45838449054a16a4084865501ea1dba012c011162e007e000825d15e1006e0008af100222c5c5c68011162e014c63d4019831a2362008c0111412009400d8ac480230044571801904162aca00cc025158a0044571802104222b52008c025158a01140008af1003a0064008868905ee1b1c03b8b0f03022a741fe80b08033009c559800115e200740128ac507be0fa457e8b0f160e0ff4676820700322a72008c025158a01140008af1003a004435d86bf179a192403b8075161e05ec0c080dd003e2a741fe8afd145e11e44e9401180222bf40158a9d07fa2c3a015c01115fa009c5598025158a01140008af1003a0b6462d81db0aa6094c58e88c91636109c583820719da006656a86fd14cd00460138ab3004a2b14022800115e200744b286cb0c8e310454e825305ae0064364864900de01dc03a8b0f14f205ec06e8039022e11b458f852f189e115c09f82c30592004400fc0271566299c07280f88023017400f80108033009400c4027804a2b14022800115e200742998027059629e401586410c7e1af45d78bcd0092072467b822f056a0adc0388b07010e33b40584087963e14dc117800115e201fc5e685a5004a2b140108ad50a66259c533808100f22c6c21582330b1a290c083893117562bf42ab8647145e144412f84470d5a16a2040cac5163a098467a407180022bc40128ac500422b5400e8429084e290c58d803318ca091458e8cf314cd00ae0128ac5008a00045788027003a01ac5ed8075161e2a7406e802b160e3084670402b881e10fa013c025158a0004578801d07be2bf458783fd153a17e40c082d9060a2c7a012c00115e208040fa81fb03fe28245598ad515c6007401283df07d22bf45878b0707fa33b454e8a67030234d41898640804b009c53c800115e207d455985330402282400e81ff15c607ec56a802515fa011c52a8a43010219045d78b75009201c458d822f005631944698b1c81030004578801d0b562f6c043407180022bc40fa8ab30a6607ec56a82011412009457e804714aa290c00e8b7500922c6c1178c65172e2c7416e8a66804b00045788201141200740ff8ae303f62b540fa8ab300e219043218baf0d322dd40248b1b045e31945918b1d073600941fc8894804b07ec56a81f5156600045788d371486009c53c8201141200ac012825b050d01c60138a7900022bc41008a09003a07fc57181fb15aa07d455985ab17b6299c54e8ced16e62c1c2148a42804f00045788201141200740ff8ae303f62b540fa8ab30306009c33e82f71a6a299c0378afd19da2c1c01583e902b101be1ef8bb280d312c40cf402b960e282407881fb15a900960008af1003a14cc0e3822f0066299c04b80b48037084c1068ad500422aca000c02500020324504401583e62b12000c001002a2c5c61f8b0e802b0094040802b004a15b40358001160e107400a846b1a322aca00ac015158a00ac57e854d003603dc533805f00d21a8456a401580de00941ec806b00e22acc5578081160e0054670406f8a9e00941ec806f0001021e54e8b7314cd02062018b0e80e3) (q (ReplayFast.packedGroup 6 0x258c4c7878d04c90ad6566879b0fb227744424289886e1dda142c359134107be61d889d050e07bc3cd420386060d544d041ef98760814277884b06b2263c4b18289103221b435981ef0cc6080a12fc30104bd09863258808836306c444e862b050a215444e828504c22b3413b833d06da252c3c587b509be269c27c814b0dc2322441a42858362098444e862b056a1f6c3d182850326247c0788826850b137c14242b5959a1f6413b833d12961e6c26f8371134e13e40a586e10cc6244c44042838c9620420d8c2bb056a06c414142bb856a20ea15cc35916c205fc6dc42b5913a0dc43cd82610fb2137c27e86df0dd22d9c3188ac104f2325c132c88510da04a440c41b1856a0ae41b984df09fa1b7c3708b670cc606c40a2879b099e0994566895f122620d2132c2b50572137c27e86e90c6209e41b9879b192e1b7c5b384cf159a200c2768264857309843ec42b5959a0ad215bc67f0f750ad613082af0f2e13f436f8b6710f62b043e442af89be1f22152c223048d0a5e325867f0fe50a261b8839f06022214037886c84c322741308c3b050f18ac45d42859886230213cc3710509098661d889d04f20a0c130898f1036137427e86e10cc62d84489812312322052142c27d124509e661d889d09de081413c42838f12213426e84fd0dc2198c5b089130246246442342798f36258c132826989ba22ea132c4fd0dc221b433181ef122622c2130c98f0f05097e1ac894484bb02a4327424786be0a8c66e423585820922119c55b043d06d60da8233046909160cf80bf817e106a121c18113cd05de0bb8a04848329d4586845915d108f65f98af684770b6c56e42378396232c5bd4235875e0cb40da413589be04d46804233852e06d210cc66304e2217a0dac775113a086431588bb09e6110421b8c3b1b26012c0da41df83be2c62117c4f30e9108663ba84f3086e1d22108c4d70b99083e1a2867684170dbc1b88742841304b41d441ef89320aac225892f03de04b41e6848c840f0dd41b787c683ef07dc359420586ea0dc44264203922222c20ffc0a5147907ee1408c6a83ef198c47741f18f96251c3dd41ef8932112c26b836b0b86246469e8a5283d3251c42f41df87ba2bfa03bc16309de01da0eec1dd03be0f7460f41df95f20fac50041dd95ca2bac1f289fe83b73094018802882af055c39081250ea9046604e842081a71894313811901a501be188806e83af12fc66f41c986ea32da0e3ca29121a28745a241c586ea0dfc4194049872201220e1c30106062172049c3550f2101560498ce900aa06e20e0c321127617141d48d5f048626e20dfc43309ed06d606b8a5c827f003c003813e83330c04181885883270dac4a54191876a13e4623842e82eb02945ab86e10cc626ca0acc0b30181045608a88a682870c9405b81430791054e1928a6311ba1d142ec86228287174c3a2412d8b2619ea094c31b0b8a1c6208ac62b1185041e1ae81aa82071b5c47740ef86e203ba07ec37506de224207dc125024e21c2077c36f106d007e141801e81c723845bb817481c326c407180e101de267a07cc3891afd03de2578d6a802f135400b40f18b160042076c55f189a0ea2075c08b021903a61b583bb177a150430940e78116066a072c29b1abd037e14a8d5e81ab0abc52340c98bbe181205ecbe5189902ee04d8b70816b173c59040b1918a2dc2057c08b0329026e06380c30025025e0638da2810f0cf44a540438622010a040c62b073d01fe1e783d10a26001c1df4077982a123c2ef82d480eb2dfc1de407386b20c0c640867e80e3049c5f4891280df0a9c480405f89d61354284405d851e07a2029c08d032d01461b08bea809f0da42e288f08097212c05d87d8809323140df404786ea18341118357135501165b3870b0c3d010e1538c2680832d5c36b8270807b19fc34d896e80570e2c650402995ae2b7c1ee8ad8804f01845e3402589aa1862010c4dd09be1f7a00fc357137d006e1a28278802f12bc5e840158a76161428f40118152237c325400180222c5c0008af1002e0f7457e83d90056149c3458011162e0004578801707d628241f38b0707ba2bf400d8ab3040a2b545328b0f003e121c54e8b150029007e0088b1700022bc400b83eb14120f7457e83d91951006e00f8ae3002e0f640008af100222c5c1ee8afd00562c3c1f58a09003606340c78a9d14f22e7433a85a518b600f200dc01f15c6005c1ec800115e2004458b83e7160e0f7457e802b07d6282402d8b0f120e290c00d8ad5185604245628c6114f22e7433a85a518b601ca00dc011162e0004578801707d628241f38b0707ba2bf45328b1d07b2149c00d401f80222c5c0008af1002e0fac50483e7160e0f7457e8a65163a016c58783d90a4e064c107890715aa290c1048ab30037339401082350cf22b1434c85691b8e0b54533401780222c5c39680110002010400f8027083e10645838af11412007458b8be314ce018400b8045158a15a402140178022000402080271412006c5718af1162e2e9c54e801d160e2f8c5338077002e060c5e5401b800201040138b0700362b545788a09003a009401480470dea0bdc213842900ea2c6c521805319c1011e008800100362b540128af118c62c5a013c0411412012457e8047004d0126024801e8037006c562804114120004578801d009e) (ReplayFast.packedGroup 6 0x56614c8327025b17140ea4129825200ae07a802b16ae1ba431881c910d900ae07a801f02b2080c3ab8c990ba204b401583570fe900ae29086e90c620dd44dd85971932173c26e89a1155a0bec13d87f704f2216c0158830825b0d6426e8375155a09ec64c89bb0b2e148437486e1034e0d8c3de8c9303de17442e7812d1052198c2cb828b070504b61b58a530c1a095442d86ad071a0a844ae844d03ca04b2101c86b02b30dd426e820281eb056407a889e85cb1b3c25c421989f61b84331829681eb007c07a8159116a36ac27d86df0dc21c2c33184e10ece243c091821905bb21ec021c5c50085056607a815917f202cc16e408988b60cd4044415981ea0b9426e84fb0dc2198c1d2815905ca0e9c26e84fb0dbe1c2c27086e11b3e0d8c1fb897f0ffd0e9e26e84fb0dc2198c26e8c370c961ccc1b18b630e750d8e3668663088e049c5498543084a116a172c3ad05c9056600f81588617192c3f542e5803e05640d382e5018302cc06042e5803e056426e84fb0dbe1c2c27086e10cc6069c4c08729014a2a4c4bf87c285970c5c32f41598ee60ad40ac41d5839608dc63382d282d70c442e281d5126617840b5865685131b84331867f05961efa11ac8930e3a1f9207ac0f5045e08d4144889e85c724a4071428989b613ec37086630cfe0e1c144893b05fd0a261c3836305360e9c191886e846b08bc44e84db09f61b7c38584e1110a136c27d86e10cc6192c1e6881881eb007c3f18289118613ec11a86df0dc21f4407a8b670cc606bc4ee82830172017443f42358fc60b8c0b982350f8e0b260a88a9e846b13ec37086630bce020419d82cb06660b2411a81aa85c71f8c3f284fb0dc2198c0408855052a19fc1858878858725fc4274289845e069c3ec422f803e22d20d3c3810bcd03d63e88841010222a2053c4db116d02061be85e6807b0d6426f837309f6268416182c4803f007c11784ef007a2fc415d401f8f3613cc00f8081082206d401e84411b26103c0598a3d014e102a040c03d045e13bc5f881b509e6110423a897f0166020407a842709ba0b8a040c73d0eee13740d3401f803e10441f8808081eb029c51e4081845e30ec00f8411036a1e7468b82e4803f100c00f8411051203d41178411003e10a41ab808106ae10dc3ae8301169902061ba84dd086e01bc3a983031341007e45d80f50822137427e86e90c6210741e28357003e0204180875e878b03d426e84fd0dc2198c20888ef078903d620882bb01e905b60b68c5281eb03d420881b5016613cc65142e3814a193c40f40f588221d9c20881b512fe0b8c16c80f50ef50b8e0da84dd09fa1b8433182e2885310dc1e2442785b203d4410441f8cfe1cca20ecdad045d104611784ef17e200f2204c3010aed0f563318308845f08bc3cd42b988a2291a117c03d1b260ae4117840907f90ae601e8d93045e0ae40da84f307aa10dc204840f014e02cc4ad440f904e18ac40743d5845e0ae40da803d08120f54206c62b0ef9102e05487350c561cfa204c94f0079100e6c9803c845f0ae415d82b9045d10060f0821c87eb0e2c5f540c1818229140548724874b10dc171427592ee09d215cc2b9074a0fd21fec7c90c561f6a1fac3f500790f566c988ab09be203c325866116ce2b0427283d510f90fd66c983f3850e22721eac14518a50ae61d287d909be227427d86df0dc21ba45b386630c620ae45af43a59a9600f21bfcac111090cee36f86e116ce198c5608308862719fc32587a685ff19fc32587f885971b7c3708b670cc62b0412ec67f10b908d604f8234848f10dc3a6403d807a212a0d8c64b0866287a01ec1b108ea00f207ac1270c9e2a4c25b84b50cce199435486cf085a03d422e403d807a1e8c0d8803d06760a2412e81b5059625fc12382230c960d7c05188c10cca30f42c581270d9e12d46ca89e084bb0cec3ba4247836a206a07ac58b07a900f61bf860d03620cec0da803d070e25fc5c982bb04f603d4391879f0f0a088c1d280a30172162c48b83a90f2a091c3c940f583620e1c5c9827b12fe0cb415d81b50166137427983f301ea128447585c5027a0974052864f111621cc17f8a3084bb1cf40d3c25d0ef103d605984f3088a13e437086e30cc6194c171831301ea292c0c181a687e70cb42f1806f02da25ec09e86c5088a07e44f2403d867606d415d83f507fa06c419d81b5065a25fc1bf84dd080212844bd88eb0b9e171409e8c1107e605143e2803d0f79100605984f3088a28f427c86d706250ff60d883f786ca354a1fac7230f0203cc3c243f397da1de4079881e87e310dc38f43d986fe18344c443d58b6627821e6c3630536355a1e2c1b50e710e0e33f8830867714340d84313814a0b8a186c43b16110c263258804860b192c3d942f78c961ec2172c64b0f050b8e325873885bb291416cc0a501521cfa165c27f104d0b2641c89dd0f710b0e0bf8c9a85830c041db42bd886e1d92040c37501010aee21b877480a30e0c028420786e6081a15ac1b5116903562eb80d481f30d8407c428d87160c3211ac65f044a0e14146824f06c608d2131c35704c5028e1af80a284cb0dc41b987b6840b0dc41ba874e83df258c43941b1836207bc44e820509ea18ac3cd88bb159a09dc19e894b0fb2221445883010296049c686420583de227415a879b040a1f6445d884b06b2))) (q (ReplayFast.packedGroup 6 0x7be24981d719d6185a05ac36b034202d20f3c08b0526042a034c08d00d104be09781330025054e0a984bd1b1a197431240d5871e1774237831d098a12f42ce859b01aa147c2e089870c21032625182ab0b8a0ca4064820883cb319430041cb9326192a0d7c3691a0506662758d48830b02ac126404586ea1984331804511cd05d62e884e282870dc417e82a31996050a023c27d05fa0a8c023412d80c60872040c6b1028501ee19686348057007c0158081050e05d41ca83c90b9e08bc03d890316c6070c09684db0cc21b4c458888502a22de2096c9130c96207a03dc903025a10cc03d835910da22c44428303186501ee05b83c90abe064c48f8c650b0601ec29e8431115a12a420a412d86b2136c61b812d10b6064c1808151076e21ca0bac0810056007c14388b502ea2d8c02787d9116222141ac814d058105d63ec886d06e627620a1c35706e20e7209ac303030903b61808c32816b050c1ca80b707921a7c0768dc30b5e08a2040c0811139022633086d30a6102061b2805d070e25e203cc04b0e99017602e889d0fb208bc26f808900f20dfc3378663110a0de44bf80810c9623dc40f84bd016a0ec203cc365071e23c423784bd0b8201e46c240898fb204d41c481c31302022209ac471056904b627c86e10cc630dc071c64b0fed022626d837f0cde198c040c67f10d9017600f802b0fc6017445a808101121f9445588270c9619843328b670d9e121419c8c6f12fe2302044c60d01120ff417b897f0cc2199407187dc811331c43378663011225fc5b182968113198c3258363103d020604084f90dc2198c141830506ca354c19d408181120ff44bf8080811305341c089a680bb007c01587e306d6022402e83fd0fca252c4c087dd0f8a111c1b181510ba21b5423e405d803e00ac02e808906d604b4455894b18e2228c1b1866e825b007c0158089029a10dc1b587e3025a1df414d894b130223044498235024e26541bc866f124219c443c866305f616cc0ea412d86d6252c638866f06c622c2044c7e3022a0ad43f088c312fe260414d8381117a223c0938d0915a6052c490866f10ea0bec331812c80bb1f8c09a805d07fa25fc04087df09f21b7c37086630d9a0222040c7dd06c6323202ec14d09f2269c36f86e106660e041bc8b670cc605d443f8081063e01720bac36b1296260448888a4826b1f8c08a898109f21b7c5b3888f1a121f8207dc3611aa502064d38381010103be21b813481c71b3c63740d38cc2199417284ba81030a2427c405d958226a4242403d8b9220fa015c08100ba00ac00f8359007a240c06984c90dc21ba433186310c9619fc48988fd0fe22d8c3ff40d386b2205c32586630d6623f4441403d807a1f5c26486e10cc6192c489831316c61eba040c01f0056017404084db09f61b7c37086cd0cc619fc0c98b67138a034c1ca81c3122621ca069c0890fb902060698081072a240c0a181c301de258c41740d383260dac129808103420e542788903016e0f240e1819901a6157c07d8c4d0b7229fa040c03d0fc10176279805d086e03743a4405d80ba007c04080e31136136c27d86e10cc6192c1b484db09f61b8436686630dbe02244a5880a82b3192c39d40e382b2020602e801f01021dcc26d84fb0dc2198c325841e8103017400f850d1136136c10c405d80ba02040ac802b003e05d43ad89dd0e5606841ca84f10d3e242c3a580e30fa505d6015801f02ea1a7c14c8395034206bc11280cb05c506be1b388cd03960c9c0d741c386ce17141d483250b2233ea0d7c8fb042d05d600f8173114e0b243e0814d153d056607c802a81030174015801f038605d444d808109b608941c9828f09f61b84331815913ba0adc0d080cb03ce09bc03186ab12e905d645a82ad0ea1020644d84db010213ec36f86e10da6198c0ac815103260f242e78b790cfe21820acc67f10ad017602e804f005501760ac801f03ca226c26d84fb0dc2198c0ba84db09f61b8433186df16ce017405c80cb035e0ada0f2c2cb02b1070e4b6802a82b300ac0ac81c31206020626d84fb0dc2198c33f808083870f343ba4159803e0562040c7bb010220aa0bac67f0ea1022622389111526049c04441598ee60f3444d412984560fd2081c093110d03d64028279107100ae07a802b086e040c27f402b805603d400f812902b20d640ba84c90dc21ba4331863111fa0c220bac0fd112210244124159805603d400f8129116e136c27d86e10cc6079417f412982b204a446184db09f61b84331836706b206ac488809f02ea0db41b789cd040e1d84446822501960a3c0d0892f100e09d20bac35909f61ba431886e10cc60e7c55682fb04f604b2094c1c30252136c27d86e10cc60a141b7825c825303f4094415982b222dc26d84fb03de1b820b5c2a7071a06844ba822706ce08a40b54159916e136c27d86e10cc619fc437412992c621da015c0f502ea00ac00f80f5025232642e88159110907261a5834105a1056664c85cf09e60c442e28b630c0a180c2bf84b2825304a407a801f02b2072435a86af0a4107260e4864b04ab198c101c6e10a41072612f880082b300ac07a801f0392056435981ef8cc607965b081230085072664c85210b9e1b84331828d0615056613c8816825300ac07a801f025222d464c85d10eba1484370866302b1069e14c832703a9) (q (ReplayFast.packedGroup 6 0x198c6a64045888e136c23c802f102221946a6812b0cc2199433186cf0dc2011427b81bf0846225c25d84b113ad03360178752818b173c058c31d1b1d01260b0822e808b22944a488a88087079c45a402f808a012402182b3005e004426d806f109613ec37086e90cc618c413c82a8808b143407c8043056600bc00884db00de13ec3708663008a08b2024c2b3005e010c03787b080870acc017801110960124021837d09b60b1427d81550dc21ba4331863104f226f409182dc80870acc017801109b613ec370866310960df416281550092200c021812316c2203a024c50d0091014647b84c3097a0ea42e286050c1615f4632863b17ca165428e858700a217aa024c049056600bc00884db019d0126017884b13361cf2017c121018a137c090802f051613ec36f86e10dd22d9c331863106521714066804902520d644cb8b5f16c202c405c8145024609ec61482d303920d14472826f100a07cc38e819b09462092094c28b0092033426f84fb0dbe0484094880306522d9c38e8825101a0b6c5c080b30ee6029452641298516012406684df09f61b7c090812910221fec14584a30652137c27d823b0dbd04a62518b8111ee02cc25f84bd149e124416c4121824204a401780cd025f192c33182030fc904a6090802f0f9e24dc145404986520da402480428243137c067c4fb0dc2198c32540cd87260a2c27983290b8a23dc1d484bd0c4e319430584b1196a0c32062c02f0f5902c610383a080930a9c0b2812f034a04a2017c28b09e60e440178da518aa32940db815f01160ca414981e307ae01240cf812f018a333c12240498516032c4c684f3041100be145802f0652048466280cd019e04bc1698049041a02c43054049805e012466241218b760892024c02f05160ca40248c49016e09ac136821e8163063434f4049819a033c0b5402f85160da401782a702c20c3c0b28727181208ac0f5812f038500be14584f30652171401781d1016204840248210824323cc21e40b1872204841e380b0809312c4048857f1722181c0c883c2805f0ca42778163094605740248133005e0b4a116c73116961eca053c4dd014d08962e38745016d078e0f1857b043d088e27984430423289458441f58bf20b4a0eac17f048506d663f81b504e5070e1c881a1188a16fc16841b584de2e245c38561045906ae147822506ce37c20c8c5170a2617aa079c57f044101760158780802301bc00880c901e6017407282b480bb0e6402e879881e7212c037801101921f5c41180f30a1a1dca08ac66318f202ba064c011003e0c8442580c9032204540da41918a1a007c10884df075217142c581ab0e7a207c052819111e6204a0d5c0f30ee90326008884b00de007c28683a901921cbc2c580a30f61045614d83ae808b13743978da10f610046425806f008a06ac08a88a70752162c008882303860ca401587a08357007c0ea837d09460ca415583690b8a23dc1d480c903ea08c430584c30b162f941cb840f0a6a147c111858706a20a8400888ab015218341af86690355075619483fd0b8a08c2022c8b5109601bc44e87d9003e128c19485c5046209f415a837106b20a3413d88bb008a075213ec7d9003e0ca4251837104fe09f4146c35911a22aec1d08123196a1ac40468b671446066a13ec27d103109fe353829f01ae295c11bc04b0ee9070e2e281c2841f171419481c3841e070a0c8c433032107d625185c506d20ca415385e3155607d4167423189460b1a0b5c12f033d025e17c883a80df01bc0b58096841736843fa41e789c221f20b5c16b00df0be403741a789b6368440c406f80de22720b5c06f16d600ac3cb40bd9b5a226a051c27f014501be037886c812f00ac3c7406f817a01bc0f3823704160ca404b89cd02d617140d388490992136c60c86e104f6198c0ea41a790a621540b58097139a0d643068a410cc606ac5b0812317160a8431781a7046232642e887e6846f00ac3c541e783ce007a0fac1f50c0d05ae3158854817b05ac14683690b8a184c05e80b684171a7c66280c304a2020c1ca84f1121604bc46a88cd0652067c6248b6c82d701bc14388bb055a05ac1b8820b0b8a0ca40d3827b046d069e26e8c1882d705ac2e2802b003e1e543d084e10e1e198c0d3420b86b2082a156c399055a03c420742ad855a263c41342ad903213741ac837104fa2ab2105c09f04aa06aa0f3c4a303ce04cc0f381630106065a037c06f056a0b04164874102d60a341058743081a1d3c12382ac859301bc160875302d60a342068371056a1d7c3be85d1082d0b0603782b509b610dc50f88ee80df01bc3a6806f0ea61cf4078c0f107510ab62e883ca80df0ab4416806f116a136c15b87ec80df30ec03787ed10aa273468842b79696198c370843709f10ab6059828107320a7c0528a368147088c0514297899222d2146c39503850a2e015879a851300cc016810a848b032c045898d087615fc25882450c0d0a0e1b9876a828f067c0a3860a84eb0cfc65841798016001c0bc425f80122fda12ecaa3181d04e6003813883cf369c0ae809a812f36a40b08097061e079a062c0c50b9508d619f8a7c845f022c18c4227889611da10cc8c90c05085e198895480ef01dc6d341e78186022c0978194839f15f40e7822082b706dc065815b02be02ac0f34209896210ea0a9c39302a5) (ReplayFast.packedGroup 6 0x42a021c31b0c1100be145802f01ca22740178045051e011c021837309be012404684b1019a0bec02984fd086201a2029c6df0dc22d9c3318b5f16c20514091805280930114021802f051e137c279843b196a267c27e80b90dc2198c05489b2808b010c023807708f200441b983590092011413d83a10d66198c458894710d901de1ac804906e6011413d83a10d6a1abc14b4045996a12c40468431005e0114034c1cf01e62e440e683c280a70234474404989be13f437086631366027c55d827b133e02e40294047812e010a022c37306b2137c17d899d021e210a021c043053200ba021c043005e056c3ec4043808603843ec4043805e010c15980c30fb1010e3ec8043113a12c4024802f01860d744e6804504d213ea022c6e10dd2198c3188b61073e048c17d8068808700bc02284f3087632d4053804700ee010c36f84f680871c2c021889e80ef00bc061835d009212ac27b88990dc204ac33181ad013e022c0894047805e030c02380aa808b128c03b8da7008a114c04d40ab939a029c14282fd1109011e6d680a7015d011625180771b4a369c277804701c612fc2658453067a0d1c0638045015625f2057c31d02c213ec3708663015e2d82071c163032d038605a802e817b0c6c05e40d3815a06aa064c4790191033e2ea82b880230acc008402b82f600aa066c3590365030e0ad806e80830cbc0ce402f808225fc0618041005e12c419783650d0e354c1c28091171e15fc5ae8147043a26445fd40c38186088a065c4df13b6251a061c50d008103060b38318817b0e4c2ee88448083010444e4093833a021e08b81408107022c4c140418082021c05c89968083010404180930082020c01780c101c21d4c07084df057613f436f86e10dd22d9c331863116be2d844a389c3028a048c0ac82fb12b1024e15e82af09fa1b843318260810722740418097008200bc3de87b1025e192c33186b30dc2024c26487c50bd21f8204bc4ab012d020e04188990106030c26f80bc8187010401781f10cc61b8415784fa817b13ec3708663005e07a2041c083012e021a054c09f01d5025e1ac837309be0a1416284fb05f6051437086630352048c0734083808200bc04b808309be13ec37086630151020e3dd80830cc61b8425184c90f9902a6325880b128e1fca04bc08709be0dcc27d86e10cc613cc60c89b304f6027c04582090219021e02087d88107251c3e540538116042a022c141034631f2020c0410956011415d84f308822c02022c0450d3e3314061825101060e54278890b00820cc44c540479b4e031c061813102c6126c0298046808b011402084ab00922212022c041008a22ec054809712fe021c4064097812e0bf407c88228153011445d84dd012e0dec02084ab017a02a406583d90e1e18742e7894112fe229a065c457010e0b0c41e40a985ae13cc64780a9113502f61bd80ce810f021c6d2409780de323c05e4045812e094c03780cb09c21c4c31880cd01260112066c0cb09c21c3c306809704a601bc151837706b5032e40d809704a601bc195889f12d6050a062c2fd042e050a04bc8bb09c21c4c31880c50126025c06282a309c21c4434e85d106f6010426d8391036e032c045814502be0b7c17082fb03b2262c115829304dd0316270870f0cc600bc07140a98116032c1c88295065e25840da811102160d041228ccf1b15011e2258076808b0be44044041808230ec45a8045008e069c3b84047808230ec02388b509b613243708663128e0312023c0450ee613243708663005e251c3ab4041916201140548047019a251c33186e1099222d42ae80410ec90336023802f0ea61374062c02f0415011e023855d113d011e01780470cc61b8414b40a9808a02a403789470cc61b84290806f128e198c359812b06b203140fd884c818b0e64102876911a102a602280a902c2034c06689470cc21c2c06286fa81a700bc02386630dc213240b688b4815302a40668255128d03361ba802f019a04dc3fa40a9805e011c33186b3020600bc4374047928e1d645a587f8808b0cac02380451132315403788d50152263c40a40a98fd203d441a4047808a0be462a806f128e198c35988d5185e1b8426480d311350116054806f06ba011c375816109b2011418a84fb022a1b82057c123015d011602380a9008a03f444c88471b5202e440a860d04f21ac43598691063a098a07ec0451165011e02280a905f2011c44c806f116603e417e888081f313746d2836d0509011e037889901f222fc444881d008e213a07cc8b3110213843288092815301140178c030116032c65280a701520a544348111021610c404f84fd0dae041a054c02f10d202a4444881d114203f406740a9913203e426486df0dc21c2c33184e1136602a43ff40f99042223407ac36f019f0bf42bb4045819e01bc4a386630d661b8407a82f9008903d6264806f01ea034c37584d909f503d66d6806f0126148407a409b8106026a069c093106e09e440040cf85f2300c0538ca50196022c02280cf017a251c33186b30126220a067c4c9019e1b841ba836f07a9033e1ac84c9155a1b8413d8663136a042a05ec02f10d50116022889f01a602f401780cf10120714306887b054a20ea069cc031135033e0378c0310c50116022802f10be04ac306844709b6033c40480d31a99033e27b86e11012)))) (q (q (ReplayFast.packedGroup 6 0x2ae1f688ac80f701ec01040a3835e008204ecb470041025e0128594812714e455b404b801e04e201ecc17181d00060008a9a805f129428185011a1500a608b857f005206241968943007a2472014c4ad005202fc08b818b00ca18241978317064605bc0cc813c8053182c1978317064604f412e84d3044d0096010804b087200bc0128d61195100960108025095e0dac4a58021168e0dac04f80250c2a17e4012809d0042012c3cd809f06d6185421c850d00522274028c30310d900a601488ac804b0dac4a5802f011600840128b47027900960108d61005e022c04f836b0c2a1e6c02880250bf63042012c021009600bc1b58439004a015e11e88ac80a30084025879b005e027c28384eb06d6185421c802501fe22b401c8173023a01441a3823d042a08041784051809600bc04f836b0c2e164c14c8105049e0924028820d0155009601880248073015c482870d02e100be1b5894b012e00bc010836b019613ac0668039168e024c05140cd833e05dc3cd40cb813e00842838097809e00bc010804b013e0a641b585010c2e18542c585910006017426884670b5a120422a811b032a01dc3cd404f9ac20082017c0211ae20dac4a5802e80730a6401c804f051100be04f8021009610e41b58097013a032c27388ad168e17ec4d783d10ce600bc058c9350161032e04f8021013a141a064c1970161027604f836b1bad01766438421013a042a028c299020a2f7a027c299015a2edc12f404b80420dac04f804b1bae142a025c02103260dac02582990042027c2bd850b009e2d1c25784ad0f3604f4456809700a232a402e405181360142012ca8f004a0efa063c8ad03be2bca062c1dd1159030e5a980208103106404088ac817326bc45640b7876a22b2006c3cf0a36146400640a987762ef4054400d87a200340078d0e8163021c3cd407794de075403b40518162014200fc275003d02d62638506816302c454583db150902c61f083e7150102be09e8c108157182460885e105d20bac11440a98b823332053c20104e500a601481db0d6d028e3cd813d02ed027e26a802081370494436409787762ef4669404f89ce1274027408d87fe32a2040c081038e243450d40898c7201a2043ca75140a05f454d4083975233e40078007033a065c1948140804b1504012402b89aa2d1c6ad802a8103071c04083e907b6289a040ca2107c62d2200dc1e10716139400d892c80f71354683401b8172051405882ef067e16f400d4079894a1c1203bca6f13e2060c535406f829a05443e24069924a233c0be893880bb0f3c033823280230044316405195062a341ee8a88809f1354282404b89aa298a024c3931a4d00ae01084af0c52005e015801711761f64257864b0cc2020c5b38ab0805700ac45a402f8ce60f446548991032d00ae25784d50a16141c21c84c5009600bc4608827005622ba017c4af0a1610e401780491031012e2e18d3f123d012600b80490fb205d4442404989aa298c28c84af064a15ec025402f8fee219c0c98873005703a41da8ae8800332bc0004021802222e200fcdd705e90046008802f09e6110415d8b0900230044143801e8023008400882ba80430044279807700420a2c10780b31945007e44e8021003e00ac5b5805c8057007c17c87d8803f008449e801f01de212a00fc021127a0044010828b09be007c06481c105160c8c02884b10e7a06c43b7402190da007e010862b003e2272010c0491175007e01583651af600845fc804f00d21e143c580a30b1627842d9801f0b621e82034c97f00421e7a027c021005600443914021926e01dc024801112fe0be403c80210256251c33086650cc61b3c370806f0c1a137402787b100d20ad2027c9470cc22d9c6808247009e1fb2037c7d9128e19845b38d01048e1fbc027c04f05690086024802110a209c43308b6700dd01e63ec8b4b0cc22d9c0088d0100f601e4496407b80922152037c8e30fb901a62238c6d09f1012e18e85e10c11012600884f30092054c05982bb088207fc03b40498022012c61d88b5016e0f24481839509e2068403b806f05661d1c2c480690092212a025c077002213cc06b804b057625ca03bc0110ee901be03d889c80d30dac4ba82b112e1018602b8170809f136c628404989b6012415b87fc80930a0417e81f706aa24aa008c50d113a0a1c02780491b260044436804f04ee0cf44a5889d1b2630ec132801f094601840a287d9019622c2030c277068a033c19e85db0c4207bc0eb85c10c29013e45a80498a1a0fcc145806100920e4c06e84f318aa054c06a87d9009e23dc1d485c50d460ca425e8d8d0c4a31943a2860b0a7e12c460982d3196a10ec0c787aa80c30a2c02480df0092315406a815300d21f64037806080d303542e1891f09561f6403485cf110a138c44e406982a60794311406191161f640e5881e80931434145804907e5013e42d81cb0fed0126024846f063a0e3c2ee804f097a24fc03085b3116216c443640498092135c0c985c3123e252c2558be5067a313431384c511e634fa024c89d00d2212c024820f0fb221b4458806f932a2212024c7d9009221b4078881880930124442406980de0f2434f80b50b9e051403488511116031440f40698112251a030c2190c21014e0bc808680931c7417e899516ce211c0408814808f32a41e8804580c2) (q (ReplayFast.packedGroup 6 0x140858119005600fc289812b00c615ac05c83bb156e0efc02e80c9019a0b9c55140638a32000c002810b023200ac01785130256011c02e83bb02420614458405d828604cc5df403f800604ac00280f9007e011a017c02b00ba03fc095802f01fe04ac00288da80bb0014139884a804705040928009000e108401184d0806b144c08b83ba806728d440c402b805600cc07f8201000a242442540338256000c002810b19da00d43cd8103006500d60a4889d02f6000c002810b19da15f4095805d02120eec55b83bf019203340a8816a805704ac002811b001e00d4015805d822e17fc06c80bd01da2b6460380cf01dd00ae002812b001e00d408d80c300ba00ac3cd405d8afa05ec08483bb156e0efc0648151182d00d600280ff014d00ce56880930211000e095810500fe000c0a181410066261408440338006050403f8105002704ac017400380fe04140958003026604940848013005f281458580e915d1004e5d48cf9010602c2007c1491139000e09580030132146405a800f026a0f3a007c003016a0014082805d00fe04ac06285f90c21000e0a9800f0026000c03f8105025626140848033005e1842019c00f025601fc08289850212040c095807f020a003c4c2810900061e6c0a785ff00ee00cc4db400f8006133403f81050256049c062847f001d00be2668034801f0f3c1e8851b001e053c22a40138006049c00981050a6a040c2ff879b005e147404b402f822e04d4266802f090201da009c063023a04ac1e7812b0025018e09a8126806b118408f4013820a01fc0624003824e00142688003002602b401a8951157a2532009c14f09a206940d18013020a040c3cd813b00d201f40318349069a068409a85f312ba05ca03ec12b09a201fc082807d018901fe095800518b2347c5d8803719221454099809900fe050422f84d106860d3c0c68db680ff04ac03f810502da33fc585407f9a3e054403f418d8496272209cc12b027203e20c4ca99152e02fc54a4169822e04a2044ca85015627a203ec0890f3500b6319807d005a02ee1c68169017504460888a8c830f27dc4f980e313f1061605b8b2704b22d420bccc17178504860908b3282df305c064416d940a038457b416b86362a8a088ca8901962a0a013c005194e009c08841679956067a01fc137007d022e0028184807f022c07c8331000a00fa07cc08b000a02e45d880f8815302dc451402181520082014c029004100e601c8020805f00bc01041659ade008205ac0b5004100ae0158020809301240104163892e00820b0c9cb0041057e5be802082bb35e4010415b8c3600820accd7100410556384802082a7356c01041519a8a00820a7cd490041052635c8020828f32b4010414594b600820a1c4e70041050628080208273129c0104137893e008209ac49d004104ce2698020826313a4010412f89d60082095c439004104a62858020824f141c01041258a060082081c4af0041014e0108439000a02e40298bbd16ca32440058087019a042c60b81031235048e0658c0682432cb40748a0c823b00945f2405d8b0a017208dc55b18560b541394117894a008207bc0f70041044e5898a3f08562baa086c4ad004102e620d80b880b71584022c3d3000a016c0224109940a2bdc0678ae881e71c0c042c005010a03ca081c2e7092d040656e81811535039e073877481e700dc08940ef93fa17fc50240ed9682043459f40bd817a0e6c07740bd820602f460380cf13f502f65958ac91661023e047820d14ca041407f8201000a02f42fc80a0817b2cd451a80bc811f299404780eb95da2c4c0658afa8183278c0678a4880f301e457340bd969e2c945ac8a690c7a2ca2050cccd004101e650180cf15e901ce4ff80df15c90016002804f116901c64ff80e3140d01464f780d513d500765398a770156279a00bc01d002e03940718a16803b2ce450a80e91685005e50880ab1675005655480e5154d001604e8004802317fc0fa40058202001400b827b06b201441414005813a030400a80790faa005c08b886d0042005c48986650d9e365c2d98d6f067e0c1c333868f088e01c41ac80ed01d6162c00a829904f60c0c03981350746061c19b837106ea05240a7801d017a08fc05080050e2a004205ec7b30f4a02f43d440eb802e008426a8ccd0c2e16cc1a98d970da219ac4884079804211e403c85c3004203cc25282990afe23ac300831b01d503ce6ac80208183005414e87c880a702e454780f2802f027401080530a961e6c0298021095e040404580210182005a080c29d113903ce5ad8b5901c228b2054c0790151014e079805281df282c57980cf15fd014e3cd804f004212bc00a809d1af203bc0848079033a014c066401580420a6402f8101195a06f402784eb034213544a586170c2a2f942db8015023d017e02f8020822f049c3ea411595e62c2405f8afe821f347c530811281fb03f40878aeb017e2be2087c0e301aa2b92086c0cf1431041e56c8ad701962b7a081cb2f1662033c50740fd95ea2b9c0658b0281f30cc411040f584be0efa079c3310f3503c66548cf1022103be21c8d7881d706442f88ccd17ca165428e85ea816b130405a40e987d622b2073c435115903961f488ac81c70f9c45640e187ca22b206fc3e3115903561f088ac819f0f7c45640cb87ba22b205fc3db1159) (ReplayFast.packedGroup 6 0x26140044011801200140868135022e004400a8141024a24e40064011801204d40464009821a00fc004800503120044081879b026a006445a85f3000a003c0094019826a22d4081879b021a045c0a68019016e1f5200cc03f00bd004e009847b166e05fc5404013967a05fc5434011807e001408680fc801304340048003800610fa004c103021a04d4004801119d2017c60b401180320434009400f8206045c0034009821a0014017810d00f2001608681350206045c528800500121e6c53080768013305c1de4005800a050401c810d022e003c1c680090375003e00281410006043409a8103022e003c0108702801f040c086800500060504007803100a9003e002810d022e341409a8103043a08840078011028e2a8c63a80328023000c0868117057e180c49386b6801f099c0b04005820604d40078011025e00140238021954606e40dd8391124d00460078021000a043408b80108043043408b80d880230ef4018838d02aa34142008926800b003c0978085000a0e3405d81ba800b003c002810d022e3414079802d0a26030c02c400f82060084011810d022e341409a8047006e00c401d8c1701a22694007801114e2279c06f8a72801f0434081800f0f35011e08680468043043408b8020807300e40818ddf021a045c6828135034205cc1a1834d059a24e4492894d0efe254a01cc1a30342043408b8d05026a040c01c8c1700c205c4381812c80730d0c1a4834d05e617bc0b24023826a045c08680748033043409a8117007201d40298023003200fc086804d0029014e01c8135021a2612026c0390046006401f8103026a1e6c086811702be02742fc801702fe060402689e500a327a407189ee809b04fc1e84039804600fc01c804d010100e601c804d8bf2057a01cc10d022e34140118019007e040c3cd800f195604f45f3836111f1008e1d78023021a040c01f81350f36045c1488213013a00e4046804c80470064011404d827a011604d802480470ebc0fc8022803300fc0818135021a045c022804d070e0ebc1d58005067e0064530848b042603f2026cc1702e634ec6744045820600fc0868117075e0114002813d006901261fb8172808b04d40818b6b01f605ca01fc003021a10fa01cc135022e2f4c61185170a261a5430181450bd5008e11a8d52801f008c00740338d6e180a011c02313ca05f40c180df1541008e007803313ca05fc4fc80d513e9003e011800f1516037c54640358f36039c641400f8046003c0558a88804b00940884015830e005407480ab154900ce50a8a1301aa285a017c073017e0394500402d800602141e0402b956a1bb2008c01102ad00260928141077a0eec00485170a2a30c46a04025804a03540718a80804b2a2c05f8a84804701444f640138046000c002800b026a03c40b4811501fa17fc012889d0026301a012c003000a2b9c5658adb073602a2011c00302d20086002810e8027002c0018005076602fc08a80fd159217fc56c400f81c203544f6400b800604a2003c09d0279000e0058021001e001c001812b000a008c00980250056001c01080050256000c007802300260094047802f005a044c0918038805f001c002812b0006003c01080230026009404780ff01ba044c01c80cb158e28e452c802f03fa2ae2017cc7304ae1a1434c8736804b00942ff80c4804b02f40768ae1180e10ac0604023804600bc0108003000a0094015c20d0065009609581090047004c0034021800e04ac002811d189a2e7c1c98049004a31944ef809f0b7a0d04010802f197228aa010c007023a2e7c6268393004a028c436812b0092027c2de834113be31940078005182603dc3cd8303018a041c07f8cbe8027000c095805a800f001c005c12b0041001e095802b002600d40028007001e031407f800b121207f460380b7007e045c458400b802600d4015812b018a052444e884b000a03fc1398007001607f4603400b8016001c015812b000a032c022802315bd01161cd8ace8047212c00280ff03fa09ca005c84b000a03fc1398013006a001c56481fd15b1001e0158045002600d4011879b02562ec40018005009a00c401d805d000e002c4368819146a08e4029806d00f5002e00180230f3604ac5d88149000a002c51a880f0f620dcc4b1400b80461e6c0958bb100c5001e00180050062042c004800701b600ec00580230f3604ac5d880d3011621b4031c58b00a601b453d405d808a0134002812b0056004c5d88031000e030c097821b0442074c0f6404d800a04ac0228bb100062a3c019c24d0065001e588812b000e011e08b83bc8047000c095800501f204e409b83bb077a145c28a800b08aa008a022c013005604ac01a80c6807f00ac0174035800604ac02240138256004c01a811d005600fc001812b000a04d4023403f8006044c095800501ba031407580ff0072032c52c8ac714722bbc12d804d012a154201cca3b08562b92016c11315fe032c57940138026159c0958c2b0a2600ac07c802d005e0eec55b83bf02c600c40b7402f8256015a016c12b002630ac01585670a2600b41dd8056805b04ac61580f902c600b405c8ab7077e03245d680cc805b04cc097812b01fe06e4016803900160efc2274013800a00bc00980ff1211004e015802f04a6144c001812b000a042c01f81a101ea004a01fc5190006))) (q (ReplayFast.packedGroup 4 0x4a40a1812f182e2c140b9879b000a00640a1812f182e05cc008801505ae0014209831b15ee18241768ae9157e2c2c0158546802b001400a89c70c020b9c30540118016050c0978c17000a05e408480050e06004200cc31b02ed005e00580a50ee9005620280d8800700140018128802700343cd400f83261652006c00502ba003c6af804f02b6155410980910019003e1978013002a013c0074013865e004a00ac015002e0cbc302819f033a00a46558108802f17b40af4015802a0fe40ae40158ab6013c4e080408027067c014819c802305b4585400b800a002a007c6090c1615940b380b8801b32a402b40098252001601f80050bfa17fc086811700120274050800f001a026c29e8bd300390036002800f013a002401f85ff021a04d40068011011a0112008c01101360142008c06b01ca026c044400d801200fc02f800d000a003c04e809f007e17dc2ff810d026a026c0128a6d00ce007c00c400d800a04d40818cc88013040c3cd4005800a043409a81030f36002400a8011001a0494009808d002e06040388a02801b002408681350aca0054008810d026a002403381030f36045c01081a1025e0032010c2f5003301bc447814b0fc100560868b850011004e086813500122f1c6538103022e049449a80270069004609a8011021a) (q (ReplayFast.packedGroup 3 0x1425e84c500120fbc23985c3001f0274000879b000a050c09e800f025e0004002814302e601940c5867307ae15e4021400f810e32a41fd80088003002c3cd8005028622d40978011001e002404e80010142056409e80870aaa09043ea8017016605345194001813a050c45a8011000a0004007879b0be202ba007c0110f3600140078101140a0274005879b002200140078c110096317c2e188ea801f000c2628005097a050c45a8011000217c423983b90262064c48f800f17ca147418d85ea8023050c09781730022002418d812f0f3600140a18015013a00f200ac00b028604bc2628c1b02ee101c0bc4011800a) (ReplayFast.packedGroup 2 0x2027c0028126800300044bf80010006050c006812f009200040048141002600340038c1080070cb4000c12f0fb2002c000812f046e035c0028a5e800304c445d800b0eea027443682710002050c45a889d013a21b40ba8885063a12f43308b6700350006000800f0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22320 : (runProg 6 (evenMask 217) (s22320,get4 s22320 0) p22320).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h14 h16 h39 h44 h56 h80 h84 h102 h103 h120 h124 h126 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u17 := (R (R (R (R Z4633 u39 39) u56 56) u103 103) u120 120)
  have u81 := (R (R (R (R Z4634 u39 39) u56 56) u103 103) u120 120)
  have u33 := (R (R (R (R Z4635 u39 39) u56 56) u103 103) u120 120)
  have u97 := (R (R (R (R Z4636 u39 39) u56 56) u103 103) u120 120)
  have u38 := (R (R (R (R (R Z5792 u39 39) u56 56) u102 102) u103 103) u120 120)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u46 := (R u45 (R u38 (R u14 Z2338 14) 38) 45)
  have good : Claims4 f s22320 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5448,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1025 84),(R (R Z6784 u16 16) u80 80),(R u84 Z1025 84),(R u84 Z1025 84)⟩,Z1854,(R (R u124 Z3099 124) u128 128)⟩,⟨⟨(R u84 Z177 84),(R (R Z5680 u39 39) u103 103),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1209,Z7248,Z1209,Z1209⟩,Z2219,Z3498⟩,⟨⟨Z389,Z6090,Z389,Z389⟩,⟨Z1419,(R (R (R Z7461 u16 16) u44 44) u80 80),Z1419,Z1419⟩,Z2466,Z3854⟩,⟨⟨Z573,Z6402,Z573,Z573⟩,(R u29 Z1569 29),(R u49 Z2682 49),(R (R Z4933 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5493,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1041 84),Z6842,(R u84 Z1041 84),(R u84 Z1041 84)⟩,(R (R (R Z1920 u97 97) u102 102) u103 103),(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u14 Z255 14),Z5732,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1254,Z7344,Z1254,Z1254⟩,(R u124 Z2276 124),Z3582⟩,⟨⟨Z455,Z6162,Z455,Z455⟩,⟨Z1451,(R (R (R Z7487 u16 16) u80 80) u128 128),Z1451,Z1451⟩,Z2522,Z4744⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6478,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R Z1630 u16 16),(R (R Z2836 u103 103) u120 120),(R (R Z5043 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5541,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1133,(R (R Z6941 u16 16) u80 80),Z1133,Z1133⟩,(R (R (R Z2080 u102 102) u103 103) u120 120),Z3352⟩,⟨⟨(R Z323 u39 39),(R (R Z5849 u56 56) u120 120),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1335,(R (R Z7417 u16 16) u80 80),Z1335,Z1335⟩,(R u109 Z2315 109),Z3642⟩,⟨⟨(R Z510 u78 78),Z6254,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1486 93),(R Z7704 u128 128),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2556 113),Z4813⟩,⟨⟨Z883,(R Z6574 u44 44),Z883,Z883⟩,(R Z1762 u97 97),(R u126 (R u124 Z2983 124) 126),Z5247⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5601,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1167,(R (R Z7076 u16 16) u80 80),Z1167,Z1167⟩,Z2165,Z3451⟩,⟨⟨Z356,Z6014,Z356,Z356⟩,⟨Z1386,(R (R Z7439 u16 16) u80 80),Z1386,Z1386⟩,(R u45 Z2394 45),Z3759⟩,⟨⟨Z544,(R (R Z6330 u16 16) u80 80),Z544,Z544⟩,(R u93 Z1527 93),(R u113 Z2613 113),Z4848⟩,⟨⟨(R u84 Z967 84),(R (R Z6716 u16 16) u80 80),(R u84 Z967 84),(R u84 Z967 84)⟩,Z1824,(R u124 Z3034 124),(R (R Z5299 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5456 u39 39) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1029 84),(R (R Z6791 u16 16) u80 80),(R u84 Z1029 84),(R u84 Z1029 84)⟩,Z1858,(R (R u124 Z3103 124) u128 128)⟩,⟨⟨(R u84 Z183 84),Z5687,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R Z1227 u20 20) u56 56),Z7257,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,Z2233,Z3505⟩,⟨⟨Z398,(R (R Z6110 u16 16) u80 80),Z398,Z398⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R (R Z7467 u16 16) u80 80) u128 128),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,(R (R Z2485 u80 80) u128 128),Z3875⟩,⟨⟨Z593,Z6418,Z593,Z593⟩,(R u93 Z1583 93),(R u113 Z2720 113),(R (R Z4971 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5509,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1077 93),Z6857,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u38 Z1937 38),(R Z3263 u125 125)⟩,⟨⟨(R u38 (R u14 Z267 14) 38),Z5742,(R u38 (R u14 Z267 14) 38),(R u38 (R u14 Z267 14) 38)⟩,⟨(R u93 Z1286 93),Z7371,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u124 Z2282 124),Z3594⟩,⟨⟨Z475,Z6182,Z475,Z475⟩,⟨(R u124 Z1455 124),(R Z7613 u44 44),(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u49 Z2526 49),Z4772⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z6498,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,(R Z1654 u128 128),Z2916,Z5210⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5560 u39 39) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1142,Z6983,Z1142,Z1142⟩,(R u45 Z2089 45),Z3359⟩,⟨⟨Z332,Z5958,Z332,Z332⟩,⟨Z1350,(R (R Z7425 u16 16) u80 80),Z1350,Z1350⟩,(R u109 Z2321 109),Z3651⟩,⟨⟨Z516,Z6270,Z516,Z516⟩,⟨(R u93 Z1491 93),Z7735,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2576 49),(R (R Z4818 u39 39) u103 103)⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z6594,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,(R Z1789 u33 33),(R u124 Z2988 124),(R (R Z5260 u39 39) u103 103)⟩⟩,⟨⟨⟨Z139,(R (R Z5625 u39 39) u103 103),Z139,Z139⟩,⟨Z1181,(R Z7153 u44 44),Z1181,Z1181⟩,Z2176,Z3456⟩,⟨⟨Z363,Z6038,Z363,Z363⟩,⟨Z1402,(R (R (R Z7446 u16 16) u44 44) u80 80),Z1402,Z1402⟩,(R u109 Z2411 109),Z3764⟩,⟨⟨Z550,(R (R (R Z6346 u16 16) u80 80) u128 128),Z550,Z550⟩,(R u126 (R u93 Z1533 93) 126),(R u113 Z2617 113),Z4858⟩,⟨⟨Z979,Z6754,Z979,Z979⟩,Z1831,Z3044,Z5424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5463,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1033 84),Z6829,(R u84 Z1033 84),(R u84 Z1033 84)⟩,Z1862,(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩,⟨⟨(R u84 Z187 84),Z5697,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1232 84),(R (R Z7295 u16 16) u80 80),(R u84 Z1232 84),(R u84 Z1232 84)⟩,Z2238,Z3536⟩,⟨⟨(R Z404 u80 80),Z6126,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u124 Z1443 124),(R (R (R (R Z7473 u16 16) u44 44) u80 80) u128 128),(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3883⟩,⟨⟨Z607,Z6438,Z607,Z607⟩,(R u93 Z1593 93),(R u126 Z2769 126),Z4985⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5517 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1098,Z6906,Z1098,Z1098⟩,Z2030,Z3318⟩,⟨⟨(R Z296 u102 102),(R (R (R (R Z5819 u39 39) u56 56) u103 103) u120 120),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1304 u81 81),(R (R Z7406 u16 16) u80 80),(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R u124 Z2288 124),Z3614⟩,⟨⟨Z489,Z6202,Z489,Z489⟩,⟨(R u124 (R u84 Z1459 84) 124),(R Z7659 u128 128),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,(R u49 Z2531 49),Z4783⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z6534,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,(R (R Z1658 u80 80) u128 128),(R Z2942 u125 125),(R (R Z5218 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5568 u56 56) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1147,(R (R Z7053 u16 16) u80 80),Z1147,Z1147⟩,(R u109 Z2121 109),Z3393⟩,⟨⟨Z347,Z5974,Z347,Z347⟩,⟨Z1356,(R (R Z7429 u16 16) u80 80),Z1356,Z1356⟩,(R (R u109 Z2328 109) u125 125),Z3715⟩,⟨⟨Z522,(R (R Z6302 u16 16) u80 80),Z522,Z522⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z7750 u44 44),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u49 Z2587 49),Z4827⟩,⟨⟨(R u84 Z923 84),(R Z6630 u44 44),(R u84 Z923 84),(R u84 Z923 84)⟩,(R (R Z1813 u97 97) u103 103),Z3018,Z5267⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5632,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1196,(R (R Z7193 u16 16) u80 80),Z1196,Z1196⟩,Z2182,Z3463⟩,⟨⟨Z372,Z6054,Z372,Z372⟩,⟨Z1408,(R (R Z7451 u16 16) u80 80),Z1408,Z1408⟩,(R u109 Z2424 109),Z3795⟩,⟨⟨Z560,Z6358,Z560,Z560⟩,(R u29 Z1555 29),(R (R Z2651 u20 20) u56 56),(R (R Z4876 u39 39) u103 103)⟩,⟨⟨(R u84 Z1017 84),(R (R Z6764 u16 16) u80 80),(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z1846,(R u124 Z3082 124),Z5431⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z5484 u39 39) u56 56) u103 103) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1037 84),(R Z6838 u128 128),(R u84 Z1037 84),(R u84 Z1037 84)⟩,Z1867,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨(R u65 Z227 65),(R (R Z5725 u39 39) u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1239 84),(R (R Z7299 u16 16) u80 80),(R u84 Z1239 84),(R u84 Z1239 84)⟩,(R u124 Z2271 124),Z3547⟩,⟨⟨(R u65 Z440 65),(R Z6142 u44 44),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 Z1447 84),(R (R (R Z7478 u16 16) u80 80) u128 128),(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u113 Z2511 113),Z4737⟩,⟨⟨(R Z614 u80 80),Z6458,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1606,(R (R Z2810 u39 39) u56 56),(R (R Z5030 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5531,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1111,(R (R Z6936 u16 16) u80 80),Z1111,Z1111⟩,Z2074,Z3328⟩,⟨⟨Z300,(R (R (R (R Z5828 u39 39) u56 56) u103 103) u120 120),Z300,Z300⟩,⟨Z1321,(R (R Z7413 u16 16) u80 80),Z1321,Z1321⟩,(R u45 Z2306 45),Z3620⟩,⟨⟨(R Z506 u78 78),(R (R Z6234 u16 16) u80 80),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u29 Z1476 29),Z7689,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u113 Z2551 113),(R (R Z4805 u39 39) u103 103)⟩,⟨⟨(R Z772 u80 80),Z6554,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1752,(R u124 Z2975 124),Z5234⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5592,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1155,(R (R Z7072 u16 16) u80 80),Z1155,Z1155⟩,Z2156,Z3422⟩,⟨⟨(R Z351 u103 103),Z5994,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1368,(R (R Z7435 u16 16) u80 80),Z1368,Z1368⟩,Z2382,Z3733⟩,⟨⟨Z536,(R (R Z6314 u16 16) u80 80),Z536,Z536⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z7777 u44 44),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,(R u113 Z2602 113),Z4837⟩,⟨⟨Z936,Z6658,Z936,Z936⟩,Z1818,(R u124 Z3030 124),(R (R (R (R Z5288 u39 39) u56 56) u103 103) u120 120)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z5649 u56 56) u120 120),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1200,(R (R Z7200 u16 16) u80 80),Z1200,Z1200⟩,Z2189,Z3491⟩,⟨⟨Z382,Z6070,Z382,Z382⟩,⟨Z1412,(R (R Z7455 u16 16) u80 80),Z1412,Z1412⟩,(R (R (R Z2457 u16 16) u44 44) u46 46),Z3823⟩,⟨⟨Z564,Z6378,Z564,Z564⟩,(R u29 Z1565 29),(R u124 Z2662 124),(R (R Z4885 u56 56) u120 120)⟩,⟨⟨(R u84 Z1021 84),Z6773,(R u84 Z1021 84),(R u84 Z1021 84)⟩,Z1850,(R u124 Z3092 124),Z5442⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5450 u56 56) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1026 84),(R (R Z6785 u16 16) u80 80),(R u84 Z1026 84),(R u84 Z1026 84)⟩,Z1855,(R (R u124 Z3100 124) u128 128)⟩,⟨⟨Z178,(R (R Z5681 u39 39) u103 103),Z178,Z178⟩,⟨Z1215,Z7249,Z1215,Z1215⟩,Z2220,Z3500⟩,⟨⟨Z391,Z6094,Z391,Z391⟩,⟨Z1425,(R (R Z7462 u16 16) u80 80),Z1425,Z1425⟩,Z2472,Z3861⟩,⟨⟨Z579,Z6406,Z579,Z579⟩,(R u93 Z1580 93),(R u113 Z2708 113),(R (R Z4958 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5495 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1044 29),Z6848,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u38 Z1925 38),(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u14 Z261 14),(R (R Z5734 u56 56) u120 120),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u29 Z1255 29),Z7345,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u124 Z2278 124),Z3585⟩,⟨⟨Z459,Z6170,Z459,Z459⟩,⟨(R u124 Z1452 124),(R (R (R Z7488 u16 16) u80 80) u128 128),(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u49 Z2523 49),(R (R Z4747 u56 56) u120 120)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6482,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R Z1631 u16 16),(R (R Z2837 u103 103) u120 120),(R (R Z5053 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5543 u39 39) u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1134,(R (R Z6944 u16 16) u80 80),Z1134,Z1134⟩,(R (R Z2081 u103 103) u120 120),Z3353⟩,⟨⟨Z328,(R (R Z5859 u56 56) u120 120),Z328,Z328⟩,⟨Z1341,(R (R Z7419 u16 16) u80 80),Z1341,Z1341⟩,(R u109 Z2317 109),Z3644⟩,⟨⟨(R Z511 u78 78),Z6258,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1487 93),Z7706,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2557 113),Z4814⟩,⟨⟨(R (R Z904 u17 17) u20 20),Z6578,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,(R (R Z1763 u97 97) u102 102),(R u126 (R u124 Z2984 124) 126),Z5251⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5602,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1169,(R (R Z7077 u16 16) u80 80),Z1169,Z1169⟩,Z2170,Z3452⟩,⟨⟨Z357,(R Z6026 u128 128),Z357,Z357⟩,⟨Z1391,(R (R Z7442 u16 16) u80 80),Z1391,Z1391⟩,(R u45 Z2395 45),Z3761⟩,⟨⟨Z545,(R (R Z6334 u16 16) u80 80),Z545,Z545⟩,(R u93 Z1528 93),(R u113 Z2614 113),Z4849⟩,⟨⟨(R u84 Z969 84),Z6720,(R u84 Z969 84),(R u84 Z969 84)⟩,Z1825,(R u124 Z3035 124),Z5302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5457,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1030 84),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u84 Z1030 84),(R u84 Z1030 84)⟩,Z1859,(R (R u124 Z3104 124) u128 128)⟩,⟨⟨(R u84 Z184 84),(R (R Z5689 u56 56) u120 120),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1228 84),Z7259,(R u84 Z1228 84),(R u84 Z1228 84)⟩,Z2235,Z3506⟩,⟨⟨(R Z400 u80 80),Z6114,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1440,(R (R (R Z7468 u16 16) u44 44) u80 80),Z1440,Z1440⟩,(R (R Z2486 u80 80) u128 128),Z3880⟩,⟨⟨Z595,(R Z6422 u44 44),Z595,Z595⟩,(R u93 Z1590 93),Z2734,(R (R Z4975 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5510,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1082 93),(R Z6863 u44 44),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u38 Z1943 38),Z3274⟩,⟨⟨Z276,(R (R Z5749 u56 56) u120 120),Z276,Z276⟩,⟨(R u93 Z1287 93),(R (R Z7399 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u124 Z2284 124),Z3595⟩,⟨⟨(R u14 Z478 14),Z6186,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u84 Z1456 84),Z7634,(R u84 Z1456 84),(R u84 Z1456 84)⟩,(R u49 Z2528 49),Z4773⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z6502,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,(R (R Z1655 u80 80) u128 128),(R u113 Z2921 113),Z5211⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R (R Z5562 u39 39) u56 56) u103 103) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1143,Z6984,Z1143,Z1143⟩,(R u109 Z2110 109),Z3382⟩,⟨⟨Z334,Z5962,Z334,Z334⟩,⟨Z1353,(R (R Z7426 u16 16) u80 80),Z1353,Z1353⟩,(R u109 Z2322 109),Z3675⟩,⟨⟨Z518,Z6278,Z518,Z518⟩,⟨(R u93 Z1493 93),Z7742,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2577 49),Z4820⟩,⟨⟨(R u84 Z920 84),(R Z6602 u44 44),(R u84 Z920 84),(R u84 Z920 84)⟩,(R (R Z1791 u33 33) u39 39),(R u126 Z2990 126),Z5261⟩⟩,⟨⟨⟨Z141,(R (R Z5626 u39 39) u103 103),Z141,Z141⟩,⟨Z1184,(R (R Z7173 u16 16) u80 80),Z1184,Z1184⟩,Z2177,Z3458⟩,⟨⟨Z365,(R (R Z6042 u16 16) u80 80),Z365,Z365⟩,⟨Z1405,(R (R Z7447 u16 16) u80 80),Z1405,Z1405⟩,(R u109 Z2412 109),Z3765⟩,⟨⟨Z555,(R (R (R Z6347 u16 16) u80 80) u128 128),Z555,Z555⟩,(R u126 (R u93 Z1535 93) 126),Z2626,(R (R Z4860 u39 39) u103 103)⟩,⟨⟨Z980,Z6755,Z980,Z980⟩,Z1834,Z3051,Z5425⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5469 u56 56) u120 120),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u84 Z1034 84),Z6830,(R u84 Z1034 84),(R u84 Z1034 84)⟩,Z1863,(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩,⟨⟨Z189,(R (R Z5704 u56 56) u120 120),Z189,Z189⟩,⟨(R u84 Z1233 84),(R (R Z7296 u16 16) u80 80),(R u84 Z1233 84),(R u84 Z1233 84)⟩,Z2239,Z3540⟩,⟨⟨(R Z405 u80 80),Z6130,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u84 Z1444 84),(R (R Z7474 u16 16) u80 80),(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u113 Z2506 113),Z3886⟩,⟨⟨Z611,Z6442,Z611,Z611⟩,(R u93 Z1594 93),(R u126 Z2778 126),(R (R Z4987 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5521,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1102,(R (R Z6917 u16 16) u80 80),Z1102,Z1102⟩,(R u38 Z2041 38),Z3319⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (R Z5822 u39 39) u103 103),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1307,(R (R Z7409 u16 16) u80 80),Z1307,Z1307⟩,Z2290,Z3615⟩,⟨⟨Z499,(R Z6206 u44 44),Z499,Z499⟩,⟨(R u29 Z1468 29),(R Z7667 u44 44),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u49 Z2532 49),Z4800⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z6538,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,Z1712,Z2946,Z5221⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5573 u56 56) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1148,(R (R Z7068 u16 16) u80 80),Z1148,Z1148⟩,(R u109 Z2122 109),Z3395⟩,⟨⟨(R Z348 u103 103),Z5978,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1357,(R (R Z7430 u16 16) u80 80),Z1357,Z1357⟩,(R u109 Z2356 109),Z3716⟩,⟨⟨Z524,(R (R Z6306 u16 16) u80 80),Z524,Z524⟩,⟨Z1500,(R Z7752 u44 44),Z1500,Z1500⟩,(R u49 Z2588 49),(R (R Z4830 u39 39) u103 103)⟩,⟨⟨Z926,(R Z6638 u44 44),Z926,Z926⟩,(R (R Z1814 u97 97) u103 103),(R u124 Z3026 124),(R (R Z5269 u39 39) u103 103)⟩⟩,⟨⟨⟨Z163,(R (R Z5634 u56 56) u120 120),Z163,Z163⟩,⟨Z1197,(R (R Z7194 u16 16) u80 80),Z1197,Z1197⟩,Z2183,Z3464⟩,⟨⟨(R Z377 u16 16),Z6058,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1409,(R (R (R Z7452 u16 16) u80 80) u128 128),Z1409,Z1409⟩,Z2435,Z3797⟩,⟨⟨Z561,Z6362,Z561,Z561⟩,(R u29 Z1556 29),(R (R Z2652 u20 20) u60 60),(R (R Z4877 u39 39) u103 103)⟩,⟨⟨(R u84 Z1018 84),Z6769,(R u84 Z1018 84),(R u84 Z1018 84)⟩,Z1847,(R u124 Z3086 124),Z5432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5487 u39 39) u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1038 84),Z6839,(R u84 Z1038 84),(R u84 Z1038 84)⟩,Z1868,Z3216⟩,⟨⟨(R u65 Z232 65),(R (R Z5726 u39 39) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1241,(R (R (R Z7300 u16 16) u44 44) u80 80),Z1241,Z1241⟩,Z2272,Z3572⟩,⟨⟨(R u65 Z441 65),Z6146,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u124 (R u84 Z1448 84) 124),(R (R Z7481 u16 16) u80 80),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,(R u113 Z2512 113),Z4738⟩,⟨⟨Z615,Z6462,Z615,Z615⟩,Z1624,Z2828,(R (R (R (R Z5032 u39 39) u56 56) u103 103) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5534 u39 39) u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1113,(R (R Z6937 u16 16) u80 80),Z1113,Z1113⟩,(R (R (R Z2077 u102 102) u103 103) u120 120),Z3333⟩,⟨⟨Z308,(R (R (R (R Z5834 u39 39) u56 56) u103 103) u120 120),Z308,Z308⟩,⟨Z1322,(R (R Z7414 u16 16) u80 80),Z1322,Z1322⟩,(R (R u45 (R Z2312 u13 13) 45) u46 46),Z3632⟩,⟨⟨(R Z507 u78 78),Z6238,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z7691,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,(R u113 Z2553 113),Z4806⟩,⟨⟨(R Z773 u80 80),Z6558,(R Z773 u80 80),(R Z773 u80 80)⟩,(R (R Z1759 u97 97) u102 102),(R u124 Z2976 124),Z5236⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5594 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1158,(R (R Z7073 u16 16) u80 80),Z1158,Z1158⟩,(R (R Z2158 u44 44) u46 46),Z3427⟩,⟨⟨(R Z352 u103 103),Z5998,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1370,(R (R Z7436 u16 16) u80 80),Z1370,Z1370⟩,(R u45 Z2383 45),Z3735⟩,⟨⟨Z539,(R (R Z6318 u16 16) u80 80),Z539,Z539⟩,⟨(R u29 Z1505 29),(R Z7818 u44 44),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2604 113),Z4838⟩,⟨⟨(R (R Z957 u17 17) u20 20),Z6662,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,Z1819,(R u124 Z3031 124),(R (R Z5291 u39 39) u103 103)⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z5655 u39 39) u103 103),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1201,(R (R (R Z7201 u16 16) u80 80) u128 128),Z1201,Z1201⟩,Z2209,Z3493⟩,⟨⟨Z383,(R Z6074 u44 44),Z383,Z383⟩,⟨Z1413,(R (R Z7456 u16 16) u80 80),Z1413,Z1413⟩,(R (R (R Z2458 u16 16) u44 44) u46 46),Z3825⟩,⟨⟨Z565,Z6386,Z565,Z565⟩,(R u29 Z1566 29),(R u124 (R u84 Z2663 84) 124),Z4888⟩,⟨⟨(R u84 Z1022 84),(R (R Z6781 u16 16) u80 80),(R u84 Z1022 84),(R u84 Z1022 84)⟩,Z1851,(R u124 Z3093 124),Z5443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5453,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u84 Z1027 84),(R (R (R Z6786 u16 16) u44 44) u80 80),(R u84 Z1027 84),(R u84 Z1027 84)⟩,Z1856,(R (R u124 Z3101 124) u128 128)⟩,⟨⟨(R u84 Z179 84),(R (R (R (R Z5683 u39 39) u56 56) u103 103) u120 120),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R Z1224 u20 20) u56 56),Z7251,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,Z2223,Z3501⟩,⟨⟨Z392,Z6102,Z392,Z392⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z7465 u16 16) u80 80),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,(R Z2482 u128 128),Z3866⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z6410,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,(R u93 Z1581 93),(R u113 Z2713 113),(R (R Z4962 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5498,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1070 93),(R Z6849 u44 44),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u38 Z1931 38),(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u38 (R u14 Z262 14) 38),Z5737,(R u38 (R u14 Z262 14) 38),(R u38 (R u14 Z262 14) 38)⟩,⟨(R u29 Z1261 29),Z7354,(R u29 Z1261 29),(R u29 Z1261 29)⟩,(R u124 Z2280 124),Z3589⟩,⟨⟨(R u14 Z471 14),(R (R Z6174 u16 16) u80 80),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u84 Z1453 84),(R Z7547 u44 44),(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R u49 Z2524 49),Z4769⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6486,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R Z1632 u16 16),(R (R Z2838 u103 103) u120 120),Z5208⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5547 u56 56) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1137,(R (R (R Z6945 u16 16) u80 80) u128 128),Z1137,Z1137⟩,(R (R Z2082 u102 102) u120 120),Z3355⟩,⟨⟨Z329,Z5915,Z329,Z329⟩,⟨Z1344,(R (R Z7421 u16 16) u80 80),Z1344,Z1344⟩,(R u109 Z2318 109),Z3645⟩,⟨⟨Z512,Z6262,Z512,Z512⟩,⟨(R u93 Z1489 93),Z7733,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2558 113),Z4815⟩,⟨⟨(R (R Z905 u17 17) u20 20),Z6586,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,Z1765,(R u126 (R u124 Z2985 124) 126),(R (R Z5254 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5607,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1172,(R (R Z7078 u16 16) u80 80),Z1172,Z1172⟩,Z2173,Z3454⟩,⟨⟨Z359,Z6030,Z359,Z359⟩,⟨Z1394,(R (R Z7444 u16 16) u80 80),Z1394,Z1394⟩,(R u45 Z2398 45),Z3762⟩,⟨⟨Z546,(R (R Z6342 u16 16) u80 80),Z546,Z546⟩,(R u126 (R u93 Z1530 93) 126),(R u113 Z2615 113),(R (R Z4851 u39 39) u103 103)⟩,⟨⟨(R u84 Z971 84),(R (R Z6733 u16 16) u80 80),(R u84 Z971 84),(R u84 Z971 84)⟩,Z1828,Z3037,(R (R Z5309 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5458,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1031 84),(R Z6822 u44 44),(R u84 Z1031 84),(R u84 Z1031 84)⟩,Z1860,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z185,Z5692,Z185,Z185⟩,⟨Z1229,Z7266,Z1229,Z1229⟩,Z2236,Z3527⟩,⟨⟨Z402,Z6118,Z402,Z402⟩,⟨(R u84 Z1441 84),(R (R (R Z7471 u16 16) u44 44) u80 80),(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R (R Z2487 u80 80) u128 128),Z3881⟩,⟨⟨Z600,Z6426,Z600,Z600⟩,(R u93 Z1591 93),(R u38 Z2744 38),Z4979⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5513 u39 39) u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1083 93),(R Z6864 u44 44),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R (R u38 Z1948 38) u46 46),(R (R (R Z3285 u56 56) u60 60) u62 62)⟩,⟨⟨Z285,(R (R (R (R Z5764 u39 39) u56 56) u103 103) u120 120),Z285,Z285⟩,⟨(R u93 Z1292 93),(R (R Z7402 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u124 Z2285 124),Z3596⟩,⟨⟨Z483,Z6194,Z483,Z483⟩,⟨(R u124 (R u84 Z1457 84) 124),(R Z7645 u44 44),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,(R u49 Z2529 49),Z4774⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),(R Z6506 u44 44),(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,(R (R Z1656 u80 80) u128 128),(R u113 Z2927 113),(R (R Z5214 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5565 u39 39) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1144,(R Z6991 u128 128),Z1144,Z1144⟩,(R u109 Z2115 109),Z3385⟩,⟨⟨Z340,Z5966,Z340,Z340⟩,⟨Z1354,(R (R (R Z7427 u16 16) u44 44) u80 80),Z1354,Z1354⟩,(R u109 Z2324 109),Z3708⟩,⟨⟨Z519,(R (R Z6294 u16 16) u80 80),Z519,Z519⟩,⟨(R u93 Z1494 93),(R Z7748 u44 44),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2578 49),(R (R Z4822 u56 56) u120 120)⟩,⟨⟨(R u84 Z921 84),Z6606,(R u84 Z921 84),(R u84 Z921 84)⟩,Z1799,(R u126 Z2991 126),Z5262⟩⟩,⟨⟨⟨Z146,(R (R (R (R Z5628 u39 39) u56 56) u103 103) u120 120),Z146,Z146⟩,⟨Z1193,Z7180,Z1193,Z1193⟩,Z2178,Z3460⟩,⟨⟨Z366,Z6046,Z366,Z366⟩,⟨Z1406,(R (R Z7448 u16 16) u80 80),Z1406,Z1406⟩,(R u109 Z2420 109),Z3793⟩,⟨⟨Z557,Z6350,Z557,Z557⟩,Z1553,Z2628,Z4862⟩,⟨⟨(R Z988 u81 81),Z6756,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1837,(R u124 Z3080 124),(R (R Z5427 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5481 u39 39) u103 103),Z35,Z35⟩,⟨(R u84 Z1035 84),Z6831,(R u84 Z1035 84),(R u84 Z1035 84)⟩,Z1865,(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩,⟨⟨(R u1 Z195 1),(R (R Z5713 u56 56) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1235,(R (R Z7297 u16 16) u80 80),Z1235,Z1235⟩,Z2240,Z3545⟩,⟨⟨(R u1 Z408 1),Z6134,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1445,(R (R Z7475 u16 16) u80 80),Z1445,Z1445⟩,(R u113 Z2507 113),Z3887⟩,⟨⟨(R Z612 u80 80),(R Z6446 u128 128),(R Z612 u80 80),(R Z612 u80 80)⟩,(R u93 Z1595 93),(R (R Z2783 u102 102) u120 120),(R (R Z4998 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5525,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1107,(R (R Z6932 u16 16) u80 80),Z1107,Z1107⟩,(R u38 Z2043 38),Z3320⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R (R (R Z5824 u39 39) u56 56) u103 103) u120 120),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1309,(R (R (R Z7410 u16 16) u80 80) u128 128),Z1309,Z1309⟩,(R u45 Z2302 45),Z3618⟩,⟨⟨Z500,Z6210,Z500,Z500⟩,⟨(R u29 Z1472 29),(R Z7668 u44 44),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u113 Z2549 113),Z4802⟩,⟨⟨Z767,(R Z6542 u44 44),Z767,Z767⟩,(R u38 Z1723 38),Z2956,(R (R Z5227 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5583 u56 56) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1152,(R (R Z7069 u16 16) u80 80),Z1152,Z1152⟩,(R Z2133 u97 97),Z3399⟩,⟨⟨(R Z349 u103 103),Z5986,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1359,(R (R Z7432 u16 16) u80 80),Z1359,Z1359⟩,(R u126 (R u109 Z2358 109) 126),Z3718⟩,⟨⟨Z531,(R (R Z6307 u16 16) u80 80),Z531,Z531⟩,⟨(R u29 Z1501 29),Z7770,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2589 49),Z4831⟩,⟨⟨Z927,(R Z6642 u44 44),Z927,Z927⟩,(R Z1815 u97 97),(R u124 Z3028 124),(R (R Z5285 u39 39) u103 103)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5639 u56 56) u120 120),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1198,(R (R (R Z7195 u16 16) u44 44) u80 80),Z1198,Z1198⟩,Z2184,Z3488⟩,⟨⟨(R Z379 u16 16),Z6062,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1410,(R (R Z7453 u16 16) u80 80),Z1410,Z1410⟩,Z2443,Z3799⟩,⟨⟨Z562,Z6366,Z562,Z562⟩,(R u29 Z1557 29),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R (R Z4879 u39 39) u56 56) u103 103) u120 120)⟩,⟨⟨(R u84 Z1019 84),Z6770,(R u84 Z1019 84),(R u84 Z1019 84)⟩,Z1848,(R u124 Z3087 124),(R (R Z5435 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5488,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1039 84),Z6840,(R u84 Z1039 84),(R u84 Z1039 84)⟩,Z1869,Z3234⟩,⟨⟨(R u65 Z233 65),(R (R (R (R Z5728 u39 39) u56 56) u103 103) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1244 84),(R (R Z7305 u16 16) u80 80),(R u84 Z1244 84),(R u84 Z1244 84)⟩,(R u124 Z2274 124),Z3575⟩,⟨⟨(R u65 Z446 65),Z6154,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u124 Z1449 124),(R (R Z7484 u16 16) u80 80),(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u113 Z2515 113),Z4741⟩,⟨⟨(R Z616 u80 80),(R Z6466 u44 44),(R Z616 u80 80),(R Z616 u80 80)⟩,(R Z1627 u16 16),Z2831,(R (R Z5035 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5536,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,(R (R Z6938 u16 16) u80 80),Z1114,Z1114⟩,(R (R Z2078 u102 102) u103 103),Z3339⟩,⟨⟨Z314,(R (R Z5839 u56 56) u120 120),Z314,Z314⟩,⟨Z1323,(R (R Z7415 u16 16) u80 80),Z1323,Z1323⟩,(R u109 Z2313 109),Z3633⟩,⟨⟨(R Z508 u78 78),Z6242,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u93 Z1484 93),Z7695,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2554 113),(R (R Z4809 u56 56) u120 120)⟩,⟨⟨(R Z774 u80 80),Z6562,(R Z774 u80 80),(R Z774 u80 80)⟩,(R (R Z1760 u97 97) u102 102),(R u126 Z2978 126),(R (R Z5243 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5597,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1160,(R (R Z7074 u16 16) u80 80),Z1160,Z1160⟩,(R (R Z2159 u44 44) u46 46),Z3433⟩,⟨⟨Z353,(R Z6002 u44 44),Z353,Z353⟩,⟨Z1380,(R (R (R Z7437 u16 16) u44 44) u80 80),Z1380,Z1380⟩,(R u45 Z2385 45),Z3756⟩,⟨⟨Z542,(R (R (R Z6322 u16 16) u44 44) u80 80),Z542,Z542⟩,(R u29 (R u14 Z1506 14) 29),(R u113 Z2605 113),(R (R Z4841 u39 39) u103 103)⟩,⟨⟨(R (R Z959 u17 17) u20 20),Z6666,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,Z1821,(R u124 Z3032 124),(R (R Z5294 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R Z5659 u56 56) u120 120),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1203,Z7240,Z1203,Z1203⟩,(R Z2212 u44 44),Z3495⟩,⟨⟨Z385,Z6078,Z385,Z385⟩,⟨Z1414,(R (R Z7459 u16 16) u80 80),Z1414,Z1414⟩,(R (R Z2459 u16 16) u46 46),Z3830⟩,⟨⟨Z567,Z6390,Z567,Z567⟩,(R u29 Z1567 29),(R u124 (R u84 Z2669 84) 124),(R (R Z4900 u56 56) u120 120)⟩,⟨⟨(R u84 Z1023 84),(R (R Z6782 u16 16) u80 80),(R u84 Z1023 84),(R u84 Z1023 84)⟩,Z1852,(R u124 Z3094 124),(R (R Z5446 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5454,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1028 84),(R (R Z6787 u16 16) u80 80),(R u84 Z1028 84),(R u84 Z1028 84)⟩,Z1857,(R u124 Z3102 124)⟩,⟨⟨(R u84 Z181 84),(R (R Z5686 u39 39) u103 103),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R Z1226 u20 20) u56 56),Z7255,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,Z2224,Z3503⟩,⟨⟨Z395,Z6106,Z395,Z395⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z7466 u16 16) u80 80),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,(R (R Z2484 u80 80) u128 128),Z3868⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z6414,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,(R u93 Z1582 93),(R u113 Z2714 113),Z4967⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5505 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1076 93),Z6850,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u38 Z1936 38),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u38 Z263 38),(R (R Z5739 u56 56) u120 120),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u93 Z1281 93),Z7356,(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2281,Z3591⟩,⟨⟨(R u14 Z472 14),Z6178,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u124 (R u84 Z1454 84) 124),(R Z7590 u44 44),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,(R u49 Z2525 49),Z4770⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z6494,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,(R Z1653 u80 80),(R Z2839 u103 103),Z5209⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5559 u39 39) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1140,Z6951,Z1140,Z1140⟩,(R u45 Z2084 45),Z3357⟩,⟨⟨Z331,Z5954,Z331,Z331⟩,⟨Z1347,(R (R Z7424 u16 16) u80 80),Z1347,Z1347⟩,(R u109 Z2319 109),Z3649⟩,⟨⟨Z513,(R Z6266 u44 44),Z513,Z513⟩,⟨(R u93 Z1490 93),(R Z7734 u44 44),(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2575,Z4816⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z6590,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,(R (R Z1788 u33 33) u39 39),(R u124 Z2987 124),Z5257⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5613 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1180,(R (R Z7080 u16 16) u80 80),Z1180,Z1180⟩,Z2174,Z3455⟩,⟨⟨Z360,Z6034,Z360,Z360⟩,⟨Z1396,(R (R Z7445 u16 16) u80 80),Z1396,Z1396⟩,(R u109 Z2409 109),Z3763⟩,⟨⟨Z548,(R (R Z6343 u16 16) u80 80),Z548,Z548⟩,(R u93 Z1531 93),(R u113 Z2616 113),(R (R Z4855 u56 56) u120 120)⟩,⟨⟨(R u84 Z972 84),(R (R Z6749 u16 16) u80 80),(R u84 Z972 84),(R u84 Z972 84)⟩,Z1830,Z3042,Z5419⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5460 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1032 84),(R Z6828 u128 128),(R u84 Z1032 84),(R u84 Z1032 84)⟩,Z1861,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u84 Z186 84),(R (R Z5694 u56 56) u120 120),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1230,(R (R Z7294 u16 16) u80 80),Z1230,Z1230⟩,Z2237,Z3531⟩,⟨⟨(R Z403 u80 80),Z6122,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1442,(R (R (R Z7472 u16 16) u44 44) u80 80),Z1442,Z1442⟩,(R u49 Z2490 49),Z3882⟩,⟨⟨Z606,Z6434,Z606,Z606⟩,(R u93 Z1592 93),(R u38 Z2753 38),(R (R Z4983 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5515,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1095,(R (R Z6886 u16 16) u80 80),Z1095,Z1095⟩,(R (R u38 Z1950 38) u46 46),Z3317⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z5785 u56 56) u120 120),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u93 Z1293 93),(R (R Z7403 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u124 Z2287 124),Z3613⟩,⟨⟨Z488,Z6198,Z488,Z488⟩,⟨(R u124 Z1458 124),(R Z7651 u128 128),(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u49 Z2530 49),(R (R Z4780 u56 56) u120 120)⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z6518,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,(R (R Z1657 u80 80) u128 128),(R u113 Z2934 113),Z5215⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5566,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1145,(R (R Z7021 u44 44) u128 128),Z1145,Z1145⟩,(R u109 Z2116 109),Z3390⟩,⟨⟨Z343,(R (R Z5970 u16 16) u80 80),Z343,Z343⟩,⟨Z1355,(R (R Z7428 u16 16) u80 80),Z1355,Z1355⟩,(R u109 Z2326 109),Z3710⟩,⟨⟨Z521,(R (R Z6298 u16 16) u80 80),Z521,Z521⟩,⟨(R u93 Z1496 93),(R Z7749 u44 44),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2579 49),Z4825⟩,⟨⟨(R u84 Z922 84),Z6614,(R u84 Z922 84),(R u84 Z922 84)⟩,(R (R Z1812 u97 97) u103 103),Z2999,(R (R Z5264 u56 56) u120 120)⟩⟩,⟨⟨⟨Z148,(R (R Z5631 u39 39) u103 103),Z148,Z148⟩,⟨Z1195,(R (R Z7191 u16 16) u80 80),Z1195,Z1195⟩,Z2179,Z3462⟩,⟨⟨Z369,Z6050,Z369,Z369⟩,⟨Z1407,(R (R Z7449 u16 16) u80 80),Z1407,Z1407⟩,(R u109 Z2421 109),Z3794⟩,⟨⟨Z559,Z6354,Z559,Z559⟩,(R u29 Z1554 29),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R Z4864 u56 56) u120 120)⟩,⟨⟨(R u84 Z1016 84),Z6758,(R u84 Z1016 84),(R u84 Z1016 84)⟩,Z1845,(R u124 Z3081 124),Z5430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5482 u39 39) u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1036 84),Z6833,(R u84 Z1036 84),(R u84 Z1036 84)⟩,Z1866,(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩,⟨⟨(R u65 Z221 65),Z5716,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1238 84),(R (R Z7298 u16 16) u80 80),(R u84 Z1238 84),(R u84 Z1238 84)⟩,Z2269,Z3546⟩,⟨⟨(R u65 Z434 65),Z6138,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u124 Z1446 124),(R (R Z7477 u16 16) u80 80),(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u113 Z2508 113),Z4736⟩,⟨⟨(R Z613 u80 80),Z6454,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1604,Z2787,(R (R Z5004 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5526,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1108,(R (R Z6934 u16 16) u80 80),Z1108,Z1108⟩,(R u38 Z2045 38),Z3324⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R (R Z5827 u39 39) u103 103),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1318,(R (R Z7411 u16 16) u80 80),Z1318,Z1318⟩,(R u45 Z2303 45),Z3619⟩,⟨⟨Z501,Z6218,Z501,Z501⟩,⟨(R u29 Z1474 29),Z7688,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2550 113),Z4803⟩,⟨⟨(R Z771 u80 80),Z6546,(R Z771 u80 80),(R Z771 u80 80)⟩,(R Z1736 u33 33),(R u126 (R u124 Z2973 124) 126),(R (R Z5231 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5587,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1154,(R (R Z7070 u16 16) u80 80),Z1154,Z1154⟩,Z2136,Z3417⟩,⟨⟨(R Z350 u103 103),Z5990,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1360,(R (R Z7434 u16 16) u80 80),Z1360,Z1360⟩,(R u126 (R u109 Z2361 109) 126),Z3719⟩,⟨⟨Z533,(R (R Z6310 u16 16) u80 80),Z533,Z533⟩,⟨(R u29 Z1502 29),(R Z7776 u44 44),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2591 49),(R (R Z4834 u56 56) u120 120)⟩,⟨⟨(R Z934 u81 81),(R (R Z6651 u44 44) u128 128),(R Z934 u81 81),(R Z934 u81 81)⟩,(R (R Z1817 u97 97) u103 103),(R u124 Z3029 124),(R (R Z5286 u39 39) u103 103)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5642,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1199,(R (R Z7196 u16 16) u80 80),Z1199,Z1199⟩,Z2185,Z3489⟩,⟨⟨Z380,Z6066,Z380,Z380⟩,⟨Z1411,(R (R (R Z7454 u16 16) u44 44) u80 80),Z1411,Z1411⟩,(R (R Z2456 u44 44) u46 46),Z3800⟩,⟨⟨Z563,(R Z6374 u44 44),Z563,Z563⟩,(R u29 Z1564 29),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R Z4882 u39 39) u103 103)⟩,⟨⟨(R u84 Z1020 84),Z6771,(R u84 Z1020 84),(R u84 Z1020 84)⟩,Z1849,(R u124 Z3088 124),(R (R Z5439 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5490 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1040 84),(R Z6841 u44 44),(R u84 Z1040 84),(R u84 Z1040 84)⟩,Z1870,Z3235⟩,⟨⟨Z247,(R (R Z5731 u39 39) u103 103),Z247,Z247⟩,⟨(R Z1251 u120 120),(R (R (R Z7306 u16 16) u80 80) u128 128),(R Z1251 u120 120),(R Z1251 u120 120)⟩,Z2275,Z3581⟩,⟨⟨(R u65 Z447 65),Z6158,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1450 84),(R (R Z7486 u16 16) u80 80),(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z4743 u39 39) u103 103)⟩,⟨⟨(R Z617 u80 80),Z6470,(R Z617 u80 80),(R Z617 u80 80)⟩,(R Z1629 u16 16),(R (R Z2834 u103 103) u120 120),(R (R Z5038 u56 56) u120 120)⟩⟩,⟨⟨⟨Z88,(R (R Z5538 u56 56) u120 120),Z88,Z88⟩,⟨Z1119,(R (R Z6940 u16 16) u80 80),Z1119,Z1119⟩,(R (R (R Z2079 u102 102) u103 103) u120 120),Z3351⟩,⟨⟨Z321,Z5842,Z321,Z321⟩,⟨Z1327,(R (R (R Z7416 u16 16) u44 44) u80 80),Z1327,Z1327⟩,(R u109 Z2314 109),Z3641⟩,⟨⟨Z509,Z6246,Z509,Z509⟩,⟨(R u93 Z1485 93),(R Z7696 u128 128),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2555 113),Z4812⟩,⟨⟨Z776,Z6570,Z776,Z776⟩,(R (R Z1761 u97 97) u102 102),(R u126 Z2979 126),Z5246⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5600 u39 39) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1165,(R (R (R Z7075 u16 16) u44 44) u80 80),Z1165,Z1165⟩,Z2164,Z3434⟩,⟨⟨Z354,Z6006,Z354,Z354⟩,⟨Z1383,(R (R Z7438 u16 16) u80 80),Z1383,Z1383⟩,(R u45 Z2386 45),Z3758⟩,⟨⟨Z543,(R (R Z6326 u16 16) u80 80),Z543,Z543⟩,(R u29 (R u14 Z1508 14) 29),(R u113 Z2612 113),(R (R Z4845 u56 56) u120 120)⟩,⟨⟨(R (R Z960 u17 17) u20 20),Z6694,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,Z1822,(R u124 Z3033 124),Z5297⟩⟩,⟨⟨⟨(R u84 Z175 84),Z5662,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1204,(R Z7247 u128 128),Z1204,Z1204⟩,Z2217,Z3496⟩,⟨⟨Z386,Z6086,Z386,Z386⟩,⟨Z1416,(R (R (R Z7460 u16 16) u80 80) u128 128),Z1416,Z1416⟩,(R (R (R Z2461 u16 16) u44 44) u46 46),Z3841⟩,⟨⟨Z568,Z6394,Z568,Z568⟩,(R u29 Z1568 29),(R u124 (R u84 Z2674 84) 124),Z4924⟩,⟨⟨(R u84 Z1024 84),(R (R Z6783 u16 16) u80 80),(R u84 Z1024 84),(R u84 Z1024 84)⟩,Z1853,(R u124 Z3098 124),Z5447⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22320 ok22320)
