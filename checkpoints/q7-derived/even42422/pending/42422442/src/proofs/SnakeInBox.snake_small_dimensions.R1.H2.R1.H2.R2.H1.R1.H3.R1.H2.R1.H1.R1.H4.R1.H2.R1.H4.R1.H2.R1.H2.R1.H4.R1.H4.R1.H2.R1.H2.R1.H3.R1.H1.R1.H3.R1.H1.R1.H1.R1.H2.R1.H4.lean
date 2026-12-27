import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s32487 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244369) (lf 9003083046053221351444) (lf 57349)) (node (lf 3020251173) (lf 954858784151683088) (lf 3020251173) (lf 3020251173)) (node (lf 128107132035269) (lf 1144030862041055272) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751488355205487591464) (lf 891803996086911014) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 2751602697) (lf 136352529055760) (lf 9076734934150581715000) (lf 2751602697)) (node (lf 93089501971846011145191444) (lf 7895981168451274506268) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 101553901283135817486237712) (lf 8855392018564662329398) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856913489) (lf 1130537662458789992) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10134659219) (lf 116561319460904) (lf 10134659219) (lf 10134659219)) (node (lf 136902151184565) (lf 12080234548) (lf 136902151184565) (lf 136902151184565)) (node (lf 8120967253) (lf 1130485978969063432) (lf 8120967253) (lf 8120967253)) (node (lf 140204310323415) (lf 8781397851398063046664) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 15033958556) (lf 139651063988302) (lf 15033958556) (lf 15033958556)) (node (lf 581699) (lf 139653010145376) (lf 581699) (lf 581699)) (node (lf 843877) (lf 1130538755930636302) (lf 843877) (lf 843877)) (node (lf 3211529) (lf 8781316789903305113614) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3342697) (lf 9076626829067826954262) (lf 1335443)) (node (lf 61026049777679) (lf 1008911876090232848) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388872717) (lf 8855301941074556616748) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958123) (lf 891813891691561016) (lf 1958123) (lf 1958123))) (node (node (lf 11476787339) (lf 954870333855924252) (lf 114362497499206) (lf 11476787339)) (node (lf 9002857885867424759972) (lf 8855392004271011168284) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916691) (lf 8855392028460266979400) (lf 14295916691) (lf 14295916691)) (node (lf 16309182643) (lf 5239505895649074839560) (lf 16309182643) (lf 16309182643))) (node (node (lf 117108525670533) (lf 1080958479508570156) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564843) (lf 136351656640566) (lf 1564843) (lf 1564843)) (node (lf 2056413) (lf 1130534357481406472) (lf 2056413) (lf 2056413)) (node (lf 66528306077753) (lf 8560226073697495678984) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 125906229502117) (lf 819740897712504848) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907571875973) (lf 810743593928343592) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925283) (lf 1130517865612050452) (lf 1925283) (lf 1925283)) (node (lf 3522845) (lf 8781478919489890746382) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074084997) (lf 3473789) (lf 7305658340891777351716) (lf 11074084997)) (node (lf 7583686701) (lf 136347495546896) (lf 7583686701) (lf 7583686701)) (node (lf 44535523139655) (lf 9371846805035894243374) (lf 44535523139655) (lf 44535523139655)) (node (lf 16174915757) (lf 1130531062973005892) (lf 16174915757) (lf 16174915757))) (node (node (lf 95118293049477) (lf 13087801408) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015777091751) (lf 16643981352) (lf 105015777091751) (lf 105015777091751)) (node (lf 134705007206597) (lf 963886874261880910) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104933028069) (lf 6789041405042750504968) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 963870385950048390) (lf 1135014320561684532) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8389107765) (lf 123158724870216) (lf 8389107765) (lf 8389107765)) (node (lf 6510321693) (lf 828747552983023628) (lf 6510321693) (lf 6510321693)) (node (lf 1007731) (lf 5534689831825006821388) (lf 1007731) (lf 1007731))) (node (node (lf 1035927981531652258) (lf 638992) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1035945575462789314) (lf 954863182198259752) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1876165) (lf 1130504671606538262) (lf 1876165) (lf 1876165)) (node (lf 3391797) (lf 127552879132686) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764852231) (lf 94568939094032) (lf 8781478932684030279718) (lf 4764852231)) (node (lf 7583834129) (lf 100066027552796) (lf 7583834129) (lf 7583834129)) (node (lf 44535523123217) (lf 9150404814656219037748) (lf 44535523123217) (lf 44535523123217)) (node (lf 69826438094895) (lf 1130537660177088582) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 9597698182) (lf 16913031292) (lf 9597698182) (lf 9597698182)) (node (lf 1515577) (lf 139649520484396) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 9150666042126304673878) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 81372987424776) (lf 2023543) (lf 2023543))) (node (node (lf 1286299) (lf 963880284506996808) (lf 1286299) (lf 1286299)) (node (lf 8523358271) (lf 16912449614) (lf 8523358271) (lf 8523358271)) (node (lf 16980353181) (lf 16845471756) (lf 16980353181) (lf 16980353181)) (node (lf 115457101795695841518534718) (lf 8560027917512914272268) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 7046766629) (lf 131948911853584) (lf 7046766629) (lf 7046766629)) (node (lf 5436416069) (lf 1080973869248479272) (lf 5436416069) (lf 5436416069)) (node (lf 16577798375) (lf 747687708499165220) (lf 16577798375) (lf 16577798375)) (node (lf 3342661) (lf 6789149498030877360148) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1106053) (lf 3490139) (lf 6789140491931134230550) (lf 1106053)) (node (lf 11611234445) (lf 1144009971319816208) (lf 11611234445) (lf 11611234445)) (node (lf 1044949476249747652) (lf 1117015860944044072) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136904835915977) (lf 1044926383417786406) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 79791760605864921497911300) (lf 13087506460) (lf 130854232637496) (lf 79791760605864921497911300)) (node (lf 101716973740181) (lf 9371729701549977747484) (lf 101716973740181) (lf 101716973740181)) (node (lf 132505178579145) (lf 9372026953419035902006) (lf 132505178579145) (lf 132505178579145)) (node (lf 1657386792662138960) (lf 1099009161364930670) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 14161207443) (lf 136350381572136) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261814) (lf 131953475846196) (lf 136352328261814) (lf 136352328261814)) (node (lf 794697) (lf 1130494775062216712) (lf 794697) (lf 794697)) (node (lf 9372063017957968363702) (lf 7674674271766769500168) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 319523) (lf 1135023667417153620) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 138555109113976) (lf 1728707) (lf 1728707)) (node (lf 106994141370981130044981282) (lf 1130485979774369812) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195149) (lf 7674521152677973508110) (lf 3195149) (lf 3195149)))) (node (node (node (lf 872488965) (lf 3457393) (lf 107762206408726) (lf 872488965)) (node (lf 131404458746023) (lf 918844280247222288) (lf 131404458746023) (lf 131404458746023)) (node (lf 12249052438445024641036) (lf 9150503889449974857772) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 15772246187) (lf 1130531062167699512) (lf 15772246187) (lf 15772246187))) (node (node (lf 1155085) (lf 1135014318951071772) (lf 127557308317776) (lf 1155085)) (node (lf 9002857885867424645268) (lf 11543085096) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1744981) (lf 9371909869724328706120) (lf 1744981) (lf 1744981)) (node (lf 68727597867093) (lf 6124949611188743929864) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 954848892909928580) (lf 900815593925050414) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1466523) (lf 112163071557696) (lf 1466523) (lf 1466523)) (node (lf 2056415) (lf 1130538755527983112) (lf 2056415) (lf 2056415)) (node (lf 136905775554745) (lf 9076870015751124008968) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1026915284114751620) (lf 954848888546885648) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412634141899923931268) (lf 918829986595848232) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 1071941933398343700) (lf 1876069) (lf 1876069)) (node (lf 3309861) (lf 7305793436785970806798) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221601413) (lf 3383707) (lf 8560118002699601379364) (lf 13221601413)) (node (lf 4362461201) (lf 1080980466318344208) (lf 4362461201) (lf 4362461201)) (node (lf 61028197556295) (lf 9371864819434403758126) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980222125) (lf 1130537660042870852) (lf 16980222125) (lf 16980222125))) (node (node (lf 774704907278172292) (lf 13691805772) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 135802102669479) (lf 98967589650476) (lf 135802102669479) (lf 135802102669479)) (node (lf 990909030104334484) (lf 1080981565829988430) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905641205941) (lf 8559928836122088685576) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3825393685) (lf 1135014320695902262) (lf 3825393685) (lf 3825393685)) (node (lf 12953559221) (lf 139651399532616) (lf 12953559221) (lf 12953559221)) (node (lf 8389369933) (lf 891797947766325260) (lf 8389369933) (lf 8389369933)) (node (lf 2056435) (lf 81373255860236) (lf 2056435) (lf 2056435))) (node (node (lf 2751782949) (lf 16107044880) (lf 2751782949) (lf 2751782949)) (node (lf 1035945575395639430) (lf 1116992771199516712) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15369543845) (lf 1130512368188047382) (lf 15369543845) (lf 15369543845)) (node (lf 3424567) (lf 135249460641806) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9597689991) (lf 100066497314832) (lf 108862791794726) (lf 9597689991)) (node (lf 11216124835160998084624) (lf 116558702215196) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 53331750395977) (lf 963869282075787316) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735783) (lf 16845946950) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 95667109314694) (lf 107213926793256) (lf 95667109314694) (lf 95667109314694)) (node (lf 66524816023607) (lf 109962840309806) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804116066455) (lf 85221681618958) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975031351) (lf 7674521149379438624776) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10478020865789331144716) (lf 1144024269602144328) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953575607) (lf 131955623329876) (lf 12953575607) (lf 12953575607)) (node (lf 8523620447) (lf 747682759824424974) (lf 8523620447) (lf 8523620447)) (node (lf 1148555360443547838) (lf 101164465455116) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 3825541129) (lf 864785690750451728) (lf 3825541129) (lf 3825541129)) (node (lf 4899512329) (lf 112155421147176) (lf 4899512329) (lf 4899512329)) (node (lf 16040911047) (lf 891802896575283236) (lf 16040911047) (lf 16040911047)) (node (lf 3293511) (lf 8781478922788425629716) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 9076536757075279380502) (lf 1597573)) (node (lf 1433647) (lf 1135006070465789968) (lf 1433647) (lf 1433647)) (node (lf 1044949476249747592) (lf 1144050653250650152) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136905372803273) (lf 1098969578946330662) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 109960357789828) (lf 810737553593761820) (lf 9076689904751377694788) (lf 109960357789828)) (node (lf 103916265447589) (lf 7896026204447548293148) (lf 103916265447589) (lf 103916265447589)) (node (lf 131955422757064) (lf 9150548936441364922432) (lf 131955422757064) (lf 131955422757064)) (node (lf 16175145169) (lf 15972810779) (lf 16175145169) (lf 16175145169))) (node (node (lf 3557007381) (lf 783720904101576748) (lf 3557007381) (lf 3557007381)) (node (lf 417835) (lf 105565330604086) (lf 417835) (lf 417835)) (node (lf 778333) (lf 1130511267736879112) (lf 778333) (lf 778333)) (node (lf 9372058511608756486326) (lf 101164197019656) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1466531) (lf 1117024662070427760) (lf 1466531) (lf 1466531)) (node (lf 97926090784102505085681668) (lf 819749693805658152) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876163) (lf 1130494775867523092) (lf 1876163) (lf 1876163)) (node (lf 3244303) (lf 6125057700878335901710) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1409392645) (lf 3252619) (lf 9076734915458884042774) (lf 1409392645)) (node (lf 1071961176664260774) (lf 112155421147152) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 112713566560397) (lf 1080958476085739564) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980467917) (lf 1130537659237564472) (lf 16980467917) (lf 16980467917))) (node (node (lf 42334217707533) (lf 11544059948) (lf 134155988795496) (lf 42334217707533)) (node (lf 65424633159703) (lf 12885426216) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241820693) (lf 1080976068271784012) (lf 6241820693) (lf 6241820693)) (node (lf 112434676557187077582389300) (lf 7674476113383164837896) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 954862087519248516) (lf 954870335063883822) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 2056347) (lf 131954281152576) (lf 2056347) (lf 2056347)) (node (lf 1728667) (lf 1130481581190922252) (lf 1728667) (lf 1728667)) (node (lf 1121531563521933496) (lf 6051171644292049518604) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 30239724216359) (lf 327696) (lf 30239724216359) (lf 30239724216359)) (node (lf 47834058006599) (lf 1144009971319816232) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852564549) (lf 1130537656821645332) (lf 7852564549) (lf 7852564549)) (node (lf 3227943) (lf 8560181040999756775438) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7231862348606289805445) (lf 3506559) (lf 9076680879959936892964) (lf 7231862348606289805445)) (node (lf 3020234769) (lf 1117010363385823248) (lf 3020234769) (lf 3020234769)) (node (lf 100949364644900102929465358) (lf 1116988373153202222) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135039063197843628) (lf 16845930564) (lf 1135039063197843628) (lf 1135039063197843628))) (node (node (lf 7527046286980775231620) (lf 14362632278) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 135802505322647) (lf 112161729380396) (lf 135802505322647) (lf 135802505322647)) (node (lf 1098999269653250196) (lf 1144046255204073550) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139104664330421) (lf 6051198663690790535176) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 466967) (lf 105564055650368) (lf 466967) (lf 466967)) (node (lf 12685058221) (lf 131955086458956) (lf 12685058221) (lf 12685058221)) (node (lf 15101305037) (lf 1130531059214909452) (lf 15101305037) (lf 15101305037)) (node (lf 14020088513050675216444) (lf 7305586270103599759372) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 3825541159) (lf 94560953106448) (lf 3825541159) (lf 3825541159)) (node (lf 57729259987013) (lf 963875879145439272) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 1071941933532561430) (lf 7047274567) (lf 7047274567)) (node (lf 3375425) (lf 7305586274501646270484) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10134610055) (lf 112163272884240) (lf 130853024677926) (lf 10134610055)) (node (lf 16308936883) (lf 138548935098396) (lf 16308936883) (lf 16308936883)) (node (lf 53331750395921) (lf 7896071254737473241142) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203773452463) (lf 1130534362313244752) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1140973577) (lf 100066497314856) (lf 1140973577) (lf 1140973577)) (node (lf 3825639465) (lf 117659421818926) (lf 3825639465) (lf 3825639465)) (node (lf 1108003719927611542) (lf 2056219) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140204444672231) (lf 6125057697579801018376) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 10537312397) (lf 1008918479804039244) (lf 10537312397) (lf 10537312397)) (node (lf 17114325175) (lf 123159664394326) (lf 17114325175) (lf 17114325175)) (node (lf 15101321431) (lf 891797947900542990) (lf 15101321431) (lf 15101321431)) (node (lf 3195139) (lf 9076689873965052117004) (lf 3195139) (lf 3195139))) (node (node (lf 3154485291) (lf 954857684640038928) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874249) (lf 117653516173352) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 1098968479434702884) (lf 15503777959) (lf 15503777959)) (node (lf 3457357) (lf 107762072190996) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597575) (lf 3178857) (lf 7305739397988488773654) (lf 1597575)) (node (lf 7449468967) (lf 1135007169977434128) (lf 7449468967) (lf 7449468967)) (node (lf 13758980235) (lf 7895990184446622285868) (lf 13758980235) (lf 13758980235)) (node (lf 1117020816129425608) (lf 11141341222) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1006739467) (lf 918823944650850332) (lf 127556503011396) (lf 1006739467)) (node (lf 134702591025301) (lf 9150503880653881835548) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728595) (lf 1080973869248528456) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 16375832692) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516339626131) (lf 900827139401121836) (lf 99516339626131) (lf 99516339626131)) (node (lf 1548459) (lf 116560447045686) (lf 1548459) (lf 1548459)) (node (lf 104576584825608356753915930) (lf 1130517864806744072) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8121147497) (lf 107761266884616) (lf 8121147497) (lf 8121147497))) (node (node (lf 88255274378863047984037892) (lf 10469212176) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840344261) (lf 954857684640038952) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892547) (lf 1130511268542185492) (lf 1892547) (lf 1892547)) (node (lf 3391773) (lf 8781397854696597929998) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630683653) (lf 3375485) (lf 134150485868566) (lf 4630683653)) (node (lf 8781505959233624260750) (lf 1135019264605519888) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027432077) (lf 8855301942174068244526) (lf 14027432077) (lf 14027432077)) (node (lf 16175112397) (lf 891820488761327684) (lf 16175112397) (lf 16175112397))) (node (node (lf 81000834017453136398098436) (lf 12080930868) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 93696104730989123407757334) (lf 14227767336) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327135043605) (lf 9298113888429124780108) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641320629) (lf 76974940848136) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 118209782145159) (lf 1144009973803499566) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362575901) (lf 112163608428616) (lf 4362575901) (lf 4362575901)) (node (lf 1810525) (lf 738675560435449868) (lf 1810525) (lf 1810525)) (node (lf 136905574121656) (lf 7674485122781442850828) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 100617059360903) (lf 12214255632) (lf 100617059360903) (lf 100617059360903)) (node (lf 127008023060679) (lf 954862082686615592) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443580645) (lf 738675561106538518) (lf 16443580645) (lf 16443580645)) (node (lf 3211569) (lf 8781587005880947834894) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2617319431) (lf 1335312) (lf 127554355527716) (lf 2617319431)) (node (lf 7583670289) (lf 10469310492) (lf 7583670289) (lf 7583670289)) (node (lf 53331750412365) (lf 9150666020136072118318) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826572574799) (lf 1130531063107223622) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9961448974183116652550) (lf 16107462768) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9076653869361651925142) (lf 123156845821996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7986667543) (lf 9298239993616737894484) (lf 7986667543) (lf 7986667543)) (node (lf 9298276040563618382004) (lf 7674512142180183867400) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 466953) (lf 918844288233209928) (lf 466953) (lf 466953)) (node (lf 16980091053) (lf 14362001486) (lf 16980091053) (lf 16980091053)) (node (lf 16980353237) (lf 1130537656284774412) (lf 16980353237) (lf 16980353237)) (node (lf 14093884496544902529118) (lf 82472767504396) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 57728185999399) (lf 109955994943504) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535120453641) (lf 918844280247222312) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798663) (lf 10066550806) (lf 7986798663) (lf 7986798663)) (node (lf 3178821) (lf 82473304375316) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355901063) (lf 123158389325840) (lf 9076689898154307928120) (lf 13355901063)) (node (lf 1482805) (lf 810733698323644444) (lf 1482805) (lf 1482805)) (node (lf 62127843385361) (lf 9371810780636921724982) (lf 62127843385361) (lf 62127843385361)) (node (lf 1144046262788374702) (lf 16846028880) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 44531361882121) (lf 109964249595944) (lf 44531361882121) (lf 44531361882121)) (node (lf 8120639529) (lf 138550143057966) (lf 8120639529) (lf 8120639529)) (node (lf 712789) (lf 1130481580922486792) (lf 712789) (lf 712789)) (node (lf 136905775440055) (lf 90169080578056) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 15101075613) (lf 117660831105102) (lf 15101075613) (lf 15101075613)) (node (lf 12953575609) (lf 139652339056726) (lf 12953575609) (lf 12953575609)) (node (lf 1585320401457348688) (lf 1071941932995690510) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3482023) (lf 127552744914956) (lf 3482023) (lf 3482023))) (node (node (lf 11745452171) (lf 819750793317302288) (lf 11745452171) (lf 11745452171)) (node (lf 110514274869385) (lf 1008922871206674472) (lf 110514274869385) (lf 110514274869385)) (node (lf 108807751488355205487820872) (lf 828753601303609382) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3408207) (lf 8781587009179482718228) (lf 3408207) (lf 3408207)))))) (node (node (node (node (node (lf 90117) (lf 3211609) (lf 130851816718356) (lf 90117)) (node (lf 3020201997) (lf 1080959575597105168) (lf 3020201997) (lf 3020201997)) (node (lf 114912455598217) (lf 1080981565829988392) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807751488355205353373736) (lf 1130512369261789222) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 4899086345) (lf 138549404860432) (lf 114361557975096) (lf 4899086345)) (node (lf 93091568025198314593337364) (lf 9150359765465805717532) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 101553901350691461298454544) (lf 8855401025763917086774) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7584211049) (lf 1130538761970434152) (lf 7584211049) (lf 7584211049))) (node (node (lf 12013707411) (lf 117660831105064) (lf 12013707411) (lf 12013707411)) (node (lf 105565532897460) (lf 116560312827956) (lf 105565532897460) (lf 105565532897460)) (node (lf 794709) (lf 738675560167014408) (lf 794709) (lf 794709)) (node (lf 140204310192311) (lf 91268592222216) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1835200) (lf 1008922877850550356) (lf 1835200) (lf 1835200)) (node (lf 1614019) (lf 136355548954736) (lf 1614019) (lf 1614019)) (node (lf 876645) (lf 10403037198) (lf 876645) (lf 876645)) (node (lf 3227913) (lf 9002677718788222386190) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597587) (lf 3457387) (lf 101165136543766) (lf 1597587)) (node (lf 96218744414351) (lf 1080969471201902608) (lf 96218744414351) (lf 96218744414351)) (node (lf 12249052440094493458500) (lf 7527172396562072010796) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1925323) (lf 1130512370469748792) (lf 1925323) (lf 1925323))) (node (node (lf 13624270987) (lf 1080953531236483100) (lf 127556637229126) (lf 13624270987)) (node (lf 9002857885867424759956) (lf 8855401011470265925660) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309215443) (lf 9298113886230101524552) (lf 16309215443) (lf 16309215443)) (node (lf 9224480056519836713138) (lf 5460866824533992112136) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117110136348821) (lf 1135014320024813612) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564827) (lf 138550679928886) (lf 1564827) (lf 1564827)) (node (lf 1810587) (lf 1098963530357309448) (lf 1810587) (lf 1810587)) (node (lf 8121131065) (lf 114358336749576) (lf 8121131065) (lf 8121131065))) (node (node (lf 125906229436549) (lf 864776894657298448) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377247941) (lf 819750793317302312) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990851) (lf 1044920335634071572) (lf 1990851) (lf 1990851)) (node (lf 3178789) (lf 9002839848374808018958) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221568645) (lf 3506557) (lf 8560036937906308562980) (lf 13221568645)) (node (lf 4362461225) (lf 138546787237904) (lf 4362461225) (lf 4362461225)) (node (lf 61028331806791) (lf 918829986730311726) (lf 61028331806791) (lf 61028331806791)) (node (lf 16980418765) (lf 1071964473856475204) (lf 16980418765) (lf 16980418765))) (node (node (lf 112710479093893) (lf 13423108168) (lf 112710479093893) (lf 112710479093893)) (node (lf 105015777091735) (lf 16912449576) (lf 105015777091735) (lf 105015777091735)) (node (lf 121510330671253) (lf 1080980466318344270) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104933028053) (lf 7231763262812585050120) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117659959222406) (lf 918834390481076278) (lf 117659959222406) (lf 117659959222406)) (node (lf 4094009373) (lf 131954818023496) (lf 4094009373) (lf 4094009373)) (node (lf 6241820749) (lf 1130504670935449612) (lf 6241820749) (lf 6241820749)) (node (lf 1007723) (lf 6051198665889813790732) (lf 1007723) (lf 1007723))) (node (node (lf 1035923583015338118) (lf 14227767312) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 963880284776317062) (lf 963870381587218472) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1876133) (lf 882790749182656534) (lf 1876133) (lf 1876133)) (node (lf 3424565) (lf 9076870019049658892302) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617434119) (lf 95668450738192) (lf 9076626837863919976486) (lf 2617434119)) (node (lf 11215908652483279650832) (lf 109961632350236) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 62128917192783) (lf 9150449850652492824628) (lf 62128917192783) (lf 62128917192783)) (node (lf 110620845065368920025317422) (lf 1107994370387132486) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 95667109314694) (lf 17046986878) (lf 95667109314694) (lf 95667109314694)) (node (lf 3825655861) (lf 98967723868206) (lf 3825655861) (lf 3825655861)) (node (lf 135804116164759) (lf 9372026971011221946454) (lf 135804116164759) (lf 135804116164759)) (node (lf 69827109511255) (lf 6051207670890045292552) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1269907) (lf 1008916280780783688) (lf 1269907) (lf 1269907)) (node (lf 4228309039) (lf 17046683726) (lf 4228309039) (lf 4228309039)) (node (lf 1826911) (lf 698139315632504846) (lf 1826911) (lf 1826911)) (node (lf 140204310388927) (lf 9002749775282748817420) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 31338833158153) (lf 136347495235600) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874309) (lf 1117002666804314152) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 1130494776941264932) (lf 15638257863) (lf 15638257863)) (node (lf 3162439) (lf 8781397857995132813332) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 7231862349700968775702) (lf 1138821)) (node (lf 12684992677) (lf 819754091852234768) (lf 12684992677) (lf 12684992677)) (node (lf 936859236700815496) (lf 1117024657037197352) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 136905372803301) (lf 1130531060959739942) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9195012228) (lf 89620666974236) (lf 134152767569976) (lf 9195012228)) (node (lf 134702591025331) (lf 7379508363183486566428) (lf 134702591025331) (lf 134702591025331)) (node (lf 132506252353741) (lf 918839882334961728) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194345) (lf 1130537662861443182) (lf 16175194345) (lf 16175194345))) (node (node (lf 7748434236364146507923) (lf 136352529055784) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136352328261812) (lf 136351522422836) (lf 136352328261812) (lf 136352328261812)) (node (lf 991329) (lf 828747552714588168) (lf 991329) (lf 991329)) (node (lf 9372063017957968232630) (lf 8560117987306438590472) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1351843) (lf 1080981571400237142) (lf 1351843) (lf 1351843)) (node (lf 1613893) (lf 139654620758136) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 738675560972320788) (lf 1892581) (lf 1892581)) (node (lf 3244301) (lf 8781325797102559870990) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 7674737329858134196246) (lf 1409359877)) (node (lf 131403384938639) (lf 109956397858832) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082885) (lf 954857684640317484) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980517099) (lf 1071957876786708536) (lf 16980517099) (lf 16980517099))) (node (node (lf 24740957888523) (lf 1144021518205829148) (lf 130855843250256) (lf 24740957888523)) (node (lf 1499191) (lf 11677319208) (lf 1499191) (lf 1499191)) (node (lf 5704933445) (lf 9372026963314640552008) (lf 5704933445) (lf 5704933445)) (node (lf 68727597867061) (lf 6789032397843495747592) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 954862087519248530) (lf 900827139535339566) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 2056371) (lf 12885540928) (lf 2056371) (lf 2056371)) (node (lf 1826971) (lf 10402988040) (lf 1826971) (lf 1826971)) (node (lf 136905775456441) (lf 135249057988616) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1026919682161262724) (lf 1116978477548142608) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8412670170696942895236) (lf 95662746484776) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852597349) (lf 1071938083429924884) (lf 7852597349) (lf 7852597349)) (node (lf 3326245) (lf 7674728318260832927758) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074183301) (lf 3408255) (lf 8781478931584518651940) (lf 11074183301)) (node (lf 7583834159) (lf 1117009263874179088) (lf 7583834159) (lf 7583834159)) (node (lf 61029271330887) (lf 954858784151945262) (lf 61029271330887) (lf 61029271330887)) (node (lf 1135039063198040268) (lf 1107993270875504708) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 918820095354028164) (lf 1335374) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 135802102669463) (lf 100067101294636) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098999269653364884) (lf 1117010363385823310) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905641074869) (lf 8781289765007005958152) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 188437) (lf 1144014371850010678) (lf 188437) (lf 188437)) (node (lf 12953559213) (lf 13690847308) (lf 12953559213) (lf 12953559213)) (node (lf 6241755165) (lf 1130512367516958732) (lf 6241755165) (lf 6241755165)) (node (lf 2056427) (lf 6051207673089068548108) (lf 2056427) (lf 2056427))) (node (node (lf 31338833174565) (lf 16643981328) (lf 31338833174565) (lf 31338833174565)) (node (lf 1646665) (lf 1144014369366392872) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 1130517865746268182) (lf 1892455) (lf 1892455)) (node (lf 3359035) (lf 6051207677487115059220) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10134560903) (lf 105564055535632) (lf 8560226090190170095654) (lf 10134560903)) (node (lf 3691421747) (lf 117658213859356) (lf 3691421747) (lf 3691421747)) (node (lf 62127843418185) (lf 7896161325630509187124) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192058031) (lf 1044949473161969744) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9346855575561) (lf 95668450738216) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825655849) (lf 112161863598126) (lf 3825655849) (lf 3825655849)) (node (lf 1108007568553951430) (lf 90170356359204) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204444672243) (lf 8559964864919107715080) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 10478164980977407000588) (lf 112163272900684) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953575599) (lf 136353669906516) (lf 12953575599) (lf 12953575599)) (node (lf 6376054863) (lf 1130494775464869902) (lf 6376054863) (lf 6376054863)) (node (lf 1148555359906676926) (lf 8560172032700990390284) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 7046897705) (lf 900814488306286608) (lf 7046897705) (lf 7046897705)) (node (lf 57729259970569) (lf 954875276826345512) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 1130512369127571492) (lf 16040911015) (lf 16040911015)) (node (lf 3342663) (lf 9002839851673342902292) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 90170020102166) (lf 1138823)) (node (lf 3154468903) (lf 864791188308672528) (lf 3154468903) (lf 3154468903)) (node (lf 1044949476249731208) (lf 7084333445201925619756) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9150666052579048063176) (lf 1130537658029604902) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13422895238) (lf 864780749122306076) (lf 108864805060676) (lf 13422895238)) (node (lf 103916265447573) (lf 7527172387765978988572) (lf 103916265447573) (lf 103916265447573)) (node (lf 131956429430988) (lf 9372062987713613070400) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507124957392) (lf 15973179502) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 5704491029) (lf 810742501865848876) (lf 5704491029) (lf 5704491029)) (node (lf 94905178124558540946620442) (lf 109963377180726) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 761931) (lf 891797947497889800) (lf 761931) (lf 761931)) (node (lf 2039929) (lf 7305793433487435923464) (lf 2039929) (lf 2039929))) (node (node (lf 1351717) (lf 1135039058432458864) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 864785690750451752) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 828747553519894548) (lf 1876131) (lf 1876131)) (node (lf 3408153) (lf 8560027918612425900046) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483134469) (lf 3449251) (lf 114359276273686) (lf 2483134469)) (node (lf 1071952929991475342) (lf 954875276826345488) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 13758980237) (lf 1116987273641574444) (lf 13758980237) (lf 13758980237)) (node (lf 16980467885) (lf 1130538758749208632) (lf 16980467885) (lf 16980467885))) (node (node (lf 42334217805837) (lf 13087637548) (lf 135255500439656) (lf 42334217805837)) (node (lf 93696104730989123407855654) (lf 13422362664) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7852433477) (lf 1144026463994495052) (lf 7852433477) (lf 7852433477)) (node (lf 112434528969722038816768052) (lf 8559919828922833928200) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1237015) (lf 963865988708352046) (lf 1237015) (lf 1237015)) (node (lf 9224227824150015983770) (lf 136352327729216) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056395) (lf 698139315498287116) (lf 2056395) (lf 2056395)) (node (lf 136905708437688) (lf 6789041407241773760524) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 88859811084653856798556166) (lf 11543085072) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98530627489893313900199942) (lf 819754091852234792) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7852564517) (lf 1107970730417373204) (lf 7852564517) (lf 7852564517)) (node (lf 3309863) (lf 8781541969884674048014) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1105927) (lf 3539327) (lf 108862657576996) (lf 1105927)) (node (lf 7583670313) (lf 1135043453861691408) (lf 7583670313) (lf 7583670313)) (node (lf 100949364644900102929432590) (lf 8855392014166615818286) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135035764260307116) (lf 936857584546742342) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 918828892453707908) (lf 14362894422) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 135801968320663) (lf 11543363628) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761367) (lf 8855401042256591503444) (lf 1761367) (lf 1761367)) (node (lf 134705544077493) (lf 6124985639985762959368) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 3825377289) (lf 1080969474624847936) (lf 3825377289) (lf 3825377289)) (node (lf 12685058205) (lf 136353133035596) (lf 12685058205) (lf 12685058205)) (node (lf 16980386013) (lf 1071941932861472780) (lf 16980386013) (lf 16980386013)) (node (lf 1711436586065559612) (lf 7674521151578461880332) (lf 1711436586065559612) (lf 1711436586065559612))) (node (node (lf 2751782921) (lf 95660598951952) (lf 2751782921) (lf 2751782921)) (node (lf 40136939708425) (lf 1008911876090232872) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 1098963531296833558) (lf 7047274535) (lf 7047274535)) (node (lf 3408193) (lf 7674521155976508391444) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208351879) (lf 13086867472) (lf 7674728341350577111096) (lf 11208351879)) (node (lf 12282388627) (lf 139648446742556) (lf 12282388627) (lf 12282388627)) (node (lf 62127843418129) (lf 8265006136212335362102) (lf 62127843418129) (lf 62127843418129)) (node (lf 1144046262788374758) (lf 1130537660848177232) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 44531361898505) (lf 105564055535656) (lf 44531361898505) (lf 44531361898505)) (node (lf 8120639541) (lf 123156980039726) (lf 8120639541) (lf 8120639541)) (node (lf 1108007568553853078) (lf 698134917183275016) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140204444672215) (lf 6789140484234552836104) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 12684861589) (lf 1117004870861127756) (lf 12684861589) (lf 12684861589)) (node (lf 17114325167) (lf 131955757547606) (lf 17114325167) (lf 17114325167)) (node (lf 17114603743) (lf 1130512367651176462) (lf 17114603743) (lf 17114603743)) (node (lf 3219847) (lf 9002947933666353479692) (lf 3219847) (lf 3219847))) (node (node (lf 11745468587) (lf 1080958476085461008) (lf 11745468587) (lf 11745468587)) (node (lf 7047028745) (lf 131948912164904) (lf 7047028745) (lf 7047028745)) (node (lf 9076870068535266164902) (lf 1107975678689460260) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490125) (lf 7674737328758622568468) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204363) (lf 3211625) (lf 7674674279463350894614) (lf 1204363)) (node (lf 4228243471) (lf 1144014369366392848) (lf 4228243471) (lf 4228243471)) (node (lf 15772246155) (lf 8855220876281263800364) (lf 15772246155) (lf 15772246155)) (node (lf 1117024664621465800) (lf 16845684774) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 9597722763) (lf 918841536836894748) (lf 134153572876356) (lf 9597722763)) (node (lf 103915996881045) (lf 1080949679992717340) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839167571) (lf 1117002666804363336) (lf 5839167571) (lf 5839167571)) (node (lf 16443662515) (lf 16846323828) (lf 16443662515) (lf 16443662515))) (node (node (lf 117108525670547) (lf 918828892922937388) (lf 117108525670547) (lf 117108525670547)) (node (lf 1548443) (lf 117659958689846) (lf 1548443) (lf 1548443)) (node (lf 1827037) (lf 1044920334828765192) (lf 1827037) (lf 1827037)) (node (lf 66528440295481) (lf 7674737322161552801800) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 88255274414891845003001860) (lf 85764591550480) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 112713432342661) (lf 963864884028997672) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892515) (lf 891797948303196180) (lf 1892515) (lf 1892515)) (node (lf 3440925) (lf 91268994875406) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630814725) (lf 3391869) (lf 135249997512726) (lf 4630814725)) (node (lf 3154485289) (lf 116553870327824) (lf 3154485289) (lf 3154485289)) (node (lf 14832738501) (lf 7527172397661583638574) (lf 14832738501) (lf 14832738501)) (node (lf 16175112365) (lf 1130512371275055172) (lf 16175112365) (lf 16175112365))) (node (node (lf 95118293049483) (lf 12215148598) (lf 95118293049483) (lf 95118293049483)) (node (lf 101717107957927) (lf 14362001448) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470319301) (lf 9150548943038434689100) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664576213) (lf 5460875831733246869512) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 100065692762246) (lf 954862087988478004) (lf 100065692762246) (lf 100065692762246)) (node (lf 8389140541) (lf 13422411848) (lf 8389140541) (lf 8389140541)) (node (lf 6510321749) (lf 1130493675819008012) (lf 6510321749) (lf 6510321749)) (node (lf 2056315) (lf 8559928838321111941132) (lf 2056315) (lf 2056315))) (node (node (lf 127005875364007) (lf 12885426192) (lf 127005875364007) (lf 127005875364007)) (node (lf 118210990497927) (lf 1116991671687872552) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241477) (lf 747682760361295894) (lf 15638241477) (lf 15638241477)) (node (lf 3244337) (lf 9076734911060837531662) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4764803079) (lf 1597456) (lf 9076870031144286797860) (lf 4764803079)) (node (lf 4362412049) (lf 94568469331996) (lf 4362412049) (lf 4362412049)) (node (lf 62127843434573) (lf 9298276001523035996206) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826572574767) (lf 1071965573368102982) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 81605370723237347941498886) (lf 16107724912) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 9076626847213796245654) (lf 131952938975276) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65427317907527) (lf 9372062998708729348180) (lf 65427317907527) (lf 65427317907527)) (node (lf 9150688575524852891828) (lf 8559955857719852957704) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1261038683465875464) (lf 109964249645128) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 16980091037) (lf 15033172046) (lf 16980091037) (lf 16980091037)) (node (lf 14832803997) (lf 1107970729880502284) (lf 14832803997) (lf 14832803997)) (node (lf 14093884496544902529086) (lf 6125057699778824273932) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 57727112241161) (lf 112155286634512) (lf 57727112241161) (lf 57727112241161)) (node (lf 7047028807) (lf 109956397858856) (lf 7047028807) (lf 7047028807)) (node (lf 7986798631) (lf 10403102742) (lf 7986798631) (lf 7986798631)) (node (lf 3195205) (lf 8781388850795878055956) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13356032135) (lf 131952334995472) (lf 108863999754296) (lf 13356032135)) (node (lf 31339638464533) (lf 918820090991149084) (lf 31339638464533) (lf 31339638464533)) (node (lf 62128917192721) (lf 7896107283534492270646) (lf 62128917192721) (lf 62128917192721)) (node (lf 1144046262788341934) (lf 1071984265065775208) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 5435957261) (lf 112161125400616) (lf 5435957261) (lf 5435957261)) (node (lf 106115288719541) (lf 139649654702126) (lf 106115288719541) (lf 106115288719541)) (node (lf 794711) (lf 698139315229851656) (lf 794711) (lf 794711)) (node (lf 136905775308983) (lf 6789149491433807593480) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1573020) (lf 123158389325902) (lf 1573020) (lf 1573020)) (node (lf 12953559225) (lf 131956428636256) (lf 12953559225) (lf 12953559225)) (node (lf 15101321425) (lf 1130534357884059662) (lf 15101321425) (lf 15101321425)) (node (lf 3514795) (lf 135249326424076) (lf 3514795) (lf 3514795))) (node (node (lf 15772016811) (lf 864786790262095888) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035271) (lf 1080980466318344232) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751488355205487820840) (lf 1130504672680280102) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3457359) (lf 9002947938064399990804) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 90119) (lf 3359067) (lf 9076897043945958047764) (lf 90119)) (node (lf 95119232770189) (lf 1116988373152940048) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595131529) (lf 1117010363385823272) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803303) (lf 936839992360697894) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 40134926016521) (lf 138551552344080) (lf 8781695115361749106744) (lf 40134926016521)) (node (lf 93091568025198314593222676) (lf 783712102304301084) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 101553901350691461164236816) (lf 9150548930943806783542) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7584211025) (lf 15570526312) (lf 7584211025) (lf 7584211025))) (node (node (lf 14161191059) (lf 123156241842216) (lf 14161191059) (lf 14161191059)) (node (lf 1116998273120780468) (lf 117659824472116) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 696393) (lf 1130493675550572552) (lf 696393) (lf 696393)) (node (lf 135805189939383) (lf 7231952413996934955016) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 15033958556) (lf 1080980471888609364) (lf 15033958556) (lf 15033958556)) (node (lf 1630403) (lf 138554572243056) (lf 1630403) (lf 1630403)) (node (lf 827427) (lf 16845488142) (lf 827427) (lf 827427)) (node (lf 3293449) (lf 6789077437138304417806) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7158066364012550996100) (lf 3162479) (lf 7305793441184017317910) (lf 7158066364012550996100)) (node (lf 131403384971431) (lf 1116998268757737488) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344237589254090412032012) (lf 900814488709169196) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1925291) (lf 1130517868027969592) (lf 1925291) (lf 1925291))) (node (node (lf 13624500363) (lf 1116999920441557020) (lf 134153707094086) (lf 13624500363)) (node (lf 9002839869819446395028) (lf 8855446047466539712540) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134419) (lf 9150548940839411433544) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 5534653800828964536328) (lf 2007157) (lf 2007157))) (node (node (lf 117110136283269) (lf 810743601377476654) (lf 117110136283269) (lf 117110136283269)) (node (lf 2056383) (lf 139650191573046) (lf 2056383) (lf 2056383)) (node (lf 1827027) (lf 1130537656016338952) (lf 1827027) (lf 1827027)) (node (lf 8121032761) (lf 9076842994153359736840) (lf 8121032761) (lf 8121032761))) (node (node (lf 810742502000967812) (lf 900805692213133328) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8412670172896167502018) (lf 864786790262095912) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990819) (lf 1130531059751780372) (lf 1990819) (lf 1990819)) (node (lf 3195173) (lf 9076626824669780443150) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000375941) (lf 3539325) (lf 8781397866791225835556) (lf 10000375941)) (node (lf 3154452497) (lf 139646433083408) (lf 3154452497) (lf 3154452497)) (node (lf 44535523106831) (lf 7822338317239982850094) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980418733) (lf 1130534361507938372) (lf 16980418733) (lf 16980418733))) (node (node (lf 112711552835717) (lf 13423370312) (lf 112711552835717) (lf 112711552835717)) (node (lf 135802505339063) (lf 17046683688) (lf 135802505339063) (lf 135802505339063)) (node (lf 134704470204565) (lf 1117009263874179150) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104933028021) (lf 7305550239107557474312) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 963870385950048390) (lf 1008906383028650038) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8389107757) (lf 136352864600136) (lf 8389107757) (lf 8389107757)) (node (lf 8389369941) (lf 882790748511567884) (lf 8389369941) (lf 8389369941)) (node (lf 2072827) (lf 6789068428839538032652) (lf 2072827) (lf 2072827))) (node (node (lf 1035927981061849222) (lf 14362001424) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1035937878814244998) (lf 1008906378532012072) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443547845) (lf 1130511268676403222) (lf 16443547845) (lf 16443547845)) (node (lf 3359031) (lf 130851414065166) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764917767) (lf 107214061027344) (lf 101166210285606) (lf 4764917767)) (node (lf 11216124825265393434640) (lf 112160655638556) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 53331750412305) (lf 7527172400960118521908) (lf 53331750412305) (lf 53331750412305)) (node (lf 140203907735787) (lf 1130538759688732742) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11678113930) (lf 17047249022) (lf 11678113930) (lf 11678113930)) (node (lf 66524279136309) (lf 100067235512366) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804653068487) (lf 9372063014101892137072) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827109511223) (lf 6789077433839769534472) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1269899) (lf 1117002671837872200) (lf 1269899) (lf 1269899)) (node (lf 8523341879) (lf 117661971955796) (lf 8523341879) (lf 8523341879)) (node (lf 6510338135) (lf 698140415144149006) (lf 6510338135) (lf 6510338135)) (node (lf 1148555360443678942) (lf 7674674273965792755724) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 57728185999397) (lf 139646432772112) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535120437257) (lf 1135017065582231592) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 828752501791981604) (lf 15638257831) (lf 15638257831)) (node (lf 3211591) (lf 9002758786880050085908) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 7305649325995941199894) (lf 1204357)) (node (lf 11611185293) (lf 954862082686615568) (lf 11611185293) (lf 11611185293)) (node (lf 8560226109437932765320) (lf 1135039055815114792) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789388489) (lf 1071947981182058534) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 109960357789828) (lf 774708756574732316) (lf 7674737355146901635140) (lf 109960357789828)) (node (lf 99517816152213) (lf 7896017197248293535772) (lf 99517816152213) (lf 99517816152213)) (node (lf 132506252353737) (lf 7822338327135587500096) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194321) (lf 1108016360619688046) (lf 16175194321) (lf 16175194321))) (node (node (lf 1220629) (lf 138549404860456) (lf 1220629) (lf 1220629)) (node (lf 516157) (lf 138550545711156) (lf 516157) (lf 516157)) (node (lf 991305) (lf 1130504670667014152) (lf 991305) (lf 991305)) (node (lf 9150697582724241866934) (lf 8781478916191355863048) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1368227) (lf 1117010368419266646) (lf 1368227) (lf 1368227)) (node (lf 46734412161093) (lf 139654889193596) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925349) (lf 1130493676355878932) (lf 1925349) (lf 1925349)) (node (lf 3162383) (lf 9076473702282449567758) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483101701) (lf 3195253) (lf 108861718052886) (lf 2483101701)) (node (lf 131404458745999) (lf 954873077803057168) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027432139) (lf 963864884029276204) (lf 14027432139) (lf 14027432139)) (node (lf 16175161549) (lf 1130534360702631992) (lf 16175161549) (lf 16175161549))) (node (node (lf 24740957921293) (lf 1335336) (lf 134154378182736) (lf 24740957921293)) (node (lf 31339772698647) (lf 12080021544) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135158341) (lf 954875276826361932) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528305913909) (lf 7231754255613330292744) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 954862087049461892) (lf 918829992434565166) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1400987) (lf 116561118134336) (lf 1400987) (lf 1400987)) (node (lf 1728715) (lf 16845438984) (lf 1728715) (lf 1728715)) (node (lf 136905641238713) (lf 5460875833932270125068) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8412526040113556504708) (lf 1134992876326060048) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172895966150788) (lf 954858784151683112) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258181) (lf 1130534358286712852) (lf 7047258181) (lf 7047258181)) (node (lf 3162407) (lf 8560172033800502018062) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221666949) (lf 3441023) (lf 101166076067876) (lf 13221666949)) (node (lf 7583686673) (lf 1135023662652096528) (lf 7583686673) (lf 7583686673)) (node (lf 61028197523471) (lf 963865983540903982) (lf 61028197523471) (lf 61028197523471)) (node (lf 1135039063198040236) (lf 1130538759554515012) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 918828891447050372) (lf 1597518) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 100617327796375) (lf 105564659515436) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098995421161226388) (lf 1144031961552699470) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139104664461525) (lf 78074452492296) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3825393673) (lf 918839888039215168) (lf 3825393673) (lf 3825393673)) (node (lf 12953559197) (lf 116561923440716) (lf 12953559197) (lf 12953559197)) (node (lf 8389369885) (lf 936833944040112140) (lf 8389369885) (lf 8389369885)) (node (lf 2072701) (lf 6124994649384040972300) (lf 2072701) (lf 2072701))) (node (node (lf 22542605918217) (lf 16912449552) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120453701) (lf 918839882200645672) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449944167) (lf 1044920335768289302) (lf 7449944167) (lf 7449944167)) (node (lf 3391803) (lf 6124994653782087483412) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208302727) (lf 107215269134352) (lf 114360350015526) (lf 11208302727)) (node (lf 12282405043) (lf 131951865233436) (lf 12282405043) (lf 12282405043)) (node (lf 44535388905489) (lf 7527136373262611120182) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203907735727) (lf 1130531063778312272) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1140973581) (lf 107214061027368) (lf 1140973581) (lf 1140973581)) (node (lf 8120639543) (lf 11677581358) (lf 8120639543) (lf 8120639543)) (node (lf 999917328870719638) (lf 138004682096667) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905775538391) (lf 9076473698983914684424) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10478164998020038606868) (lf 954875284275494988) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 17114341567) (lf 138552693194836) (lf 17114341567) (lf 17114341567)) (node (lf 8523604055) (lf 828747553117241358) (lf 8523604055) (lf 8523604055)) (node (lf 9408965512754617893054) (lf 107761535320076) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 7046766601) (lf 918828887084204048) (lf 7046766601) (lf 7046766601)) (node (lf 7047094345) (lf 963882476215304232) (lf 7047094345) (lf 7047094345)) (node (lf 16577781959) (lf 1044925283906158628) (lf 16577781959) (lf 16577781959)) (node (lf 3375437) (lf 101165002326036) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1204359) (lf 3162467) (lf 6789149499130388987926) (lf 1204359)) (node (lf 4228243495) (lf 954863182198259728) (lf 4228243495) (lf 4228243495)) (node (lf 5302231115) (lf 7379481350381815316524) (lf 5302231115) (lf 5302231115)) (node (lf 1117024664621465828) (lf 1107976778201088038) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 13422895236) (lf 878307490923020316) (lf 8560226106682844512324) (lf 13422895236)) (node (lf 101716973625493) (lf 7822320292945868685340) (lf 101716973625493) (lf 101716973625493)) (node (lf 131956429430984) (lf 918844280381472840) (lf 131956429430984) (lf 131956429430984)) (node (lf 7986913395) (lf 16846274670) (lf 7986913395) (lf 7986913395))) (node (node (lf 5704687637) (lf 819749701120606252) (lf 5704687637) (lf 5704687637)) (node (lf 1564861) (lf 112162400469046) (lf 1564861) (lf 1564861)) (node (lf 778315) (lf 1130512367248523272) (lf 778315) (lf 778315)) (node (lf 66528440393833) (lf 7674728314962298044424) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 29140078370853) (lf 1135043458626453624) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115941660810297348) (lf 918828887084204072) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 1130504671472320532) (lf 1925351) (lf 1925351)) (node (lf 3424537) (lf 90169483231246) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630618117) (lf 3187075) (lf 127553416003606) (lf 4630618117)) (node (lf 1071961176664260750) (lf 1080976068271767568) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14027432133) (lf 9371900847131911159852) (lf 14027432133) (lf 14027432133)) (node (lf 15772262573) (lf 12349300792) (lf 15772262573) (lf 15772262573))) (node (node (lf 80999653353768227677749252) (lf 11678277678) (lf 134156391448686) (lf 80999653353768227677749252)) (node (lf 93696104730989123407855638) (lf 13690830888) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5704818709) (lf 7896161338824648720460) (lf 5704818709) (lf 5704818709)) (node (lf 139104933028083) (lf 8781280757807751200776) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5838921751) (lf 1008901984982138926) (lf 5838921751) (lf 5838921751)) (node (lf 1548349) (lf 138551351017536) (lf 1548349) (lf 1548349)) (node (lf 1663131) (lf 1130484879725854732) (lf 1663131) (lf 1663131)) (node (lf 1121531563521933496) (lf 7231763265011608305676) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 88859811120682653817520134) (lf 11677319184) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217785703672605851654) (lf 864790088797028392) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6778560549) (lf 1130538756333289492) (lf 6778560549) (lf 6778560549)) (node (lf 3326247) (lf 9076689875064563744782) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1006706695) (lf 89620666875920) (lf 114360215797796) (lf 1006706695)) (node (lf 4362444817) (lf 1144050653250650128) (lf 4362444817) (lf 4362444817)) (node (lf 1712209) (lf 8855401021365870575662) (lf 1712209) (lf 1712209)) (node (lf 1135039062795190444) (lf 1130517868967493702) (lf 1135039062795190444) (lf 1135039062795190444))) (node (node (lf 1171471) (lf 15033720928) (lf 1171471) (lf 1171471)) (node (lf 7010591510958326464662) (lf 116559775957036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7986667591) (lf 9371909876321398472788) (lf 7986667591) (lf 7986667591)) (node (lf 9298276040563618513108) (lf 6789068426640514777096) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 172041) (lf 1135012670153392192) (lf 172041) (lf 172041)) (node (lf 16980091061) (lf 139651667968076) (lf 16980091061) (lf 16980091061)) (node (lf 15101304989) (lf 1130534357749841932) (lf 15101304989) (lf 15101304989)) (node (lf 1139548161054572732) (lf 8559964867118130970636) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 7046766631) (lf 100059182333968) (lf 7046766631) (lf 7046766631)) (node (lf 5436416071) (lf 1080969471201902632) (lf 5436416071) (lf 5436416071)) (node (lf 7449927751) (lf 1130537656955863062) (lf 7449927751) (lf 7449927751)) (node (lf 3522881) (lf 8559964871516177481748) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355835527) (lf 116561319460880) (lf 8560172056890246201400) (lf 13355835527)) (node (lf 16308953267) (lf 774704900767809564) (lf 16308953267) (lf 16308953267)) (node (lf 62128917192777) (lf 8855301946572114755638) (lf 62128917192777) (lf 62128917192777)) (node (lf 9372026984762366017710) (lf 1130538760359821392) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5435957263) (lf 107215269134376) (lf 5435957263) (lf 5435957263)) (node (lf 4362543145) (lf 131953073193006) (lf 4362543145) (lf 4362543145)) (node (lf 9076798001593970114710) (lf 1130480481410842632) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204444672183) (lf 8560027915313891016712) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 14832345229) (lf 1135019269370642508) (lf 14832345229) (lf 14832345229)) (node (lf 1581121) (lf 136353804124246) (lf 1581121) (lf 1581121)) (node (lf 17114587351) (lf 936833944174329870) (lf 17114587351) (lf 17114587351)) (node (lf 3318163) (lf 114358605185036) (lf 3318163) (lf 3318163))) (node (node (lf 11611234443) (lf 1116987273641295888) (lf 11611234443) (lf 11611234443)) (node (lf 114912455614661) (lf 136347495546920) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 11007123492) (lf 1908841) (lf 1908841)) (node (lf 3539277) (lf 8781541973183208931348) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1335435) (lf 3228009) (lf 8560117995003019984918) (lf 1335435)) (node (lf 7449468943) (lf 105558351282192) (lf 7449468943) (lf 7449468943)) (node (lf 1053954476615417994) (lf 9371729710346070769708) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1117024664621449416) (lf 882806692436803640) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 11476770955) (lf 107212853329948) (lf 8560226107782356140102) (lf 11476770955)) (node (lf 134702322458773) (lf 1144000075715428380) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430150867) (lf 1144024264971239496) (lf 14430150867) (lf 14430150867)) (node (lf 16577880275) (lf 16510050422) (lf 16577880275) (lf 16577880275))) (node (node (lf 117110136283283) (lf 94568939372588) (lf 117110136283283) (lf 117110136283283)) (node (lf 2056381) (lf 123157516910646) (lf 2056381) (lf 2056381)) (node (lf 1810643) (lf 1130531058946473992) (lf 1810643) (lf 1810643)) (node (lf 8121147449) (lf 8560181037701221892104) (lf 8121147449) (lf 8121147449))) (node (node (lf 88255274414894044026257412) (lf 783712100156669968) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125908377215173) (lf 1008900880973791272) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990891) (lf 1130512368053829652) (lf 1990891) (lf 1990891)) (node (lf 3473693) (lf 7674674275065304383502) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9463472261) (lf 3416479) (lf 6789149506826970382372) (lf 9463472261)) (node (lf 4362461229) (lf 117653516173328) (lf 4362461229) (lf 4362461229)) (node (lf 13758931085) (lf 900815588220796974) (lf 13758931085) (lf 13758931085)) (node (lf 16980517069) (lf 936856485035114564) (lf 16980517069) (lf 16980517069))) (node (node (lf 112710479093899) (lf 13087719478) (lf 112710479093899) (lf 112710479093899)) (node (lf 101717107957911) (lf 15033172008) (lf 101717107957911) (lf 101717107957911)) (node (lf 117112149942421) (lf 9371909871923351961676) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664576181) (lf 6051171642093026263048) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 117657878806662) (lf 954870335466537012) (lf 117657878806662) (lf 117657878806662)) (node (lf 4094074925) (lf 116561655005256) (lf 4094074925) (lf 4094074925)) (node (lf 6510321741) (lf 747682759690207244) (lf 6510321741) (lf 6510321741)) (node (lf 1024123) (lf 8781289767206029213708) (lf 1024123) (lf 1024123))) (node (node (lf 127005338427527) (lf 13422362640) (lf 127005338427527) (lf 127005338427527)) (node (lf 127007083520135) (lf 864791188308672552) (lf 127007083520135) (lf 127007083520135)) (node (lf 15638241445) (lf 1130494776001740822) (lf 15638241445) (lf 15638241445)) (node (lf 3309873) (lf 114358739402766) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1543626759) (lf 10939072528) (lf 7674674288259443916838) (lf 1543626759)) (node (lf 7583834153) (lf 95667980976156) (lf 7583834153) (lf 7583834153)) (node (lf 44535523155985) (lf 9372080992216517935150) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129856700463) (lf 1130534361642156102) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 9961593105863934074886) (lf 16644333688) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 9076653869361651826838) (lf 136350985551916) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426780905495) (lf 9372081013107238862932) (lf 65426780905495) (lf 65426780905495)) (node (lf 9298262528114529304756) (lf 8781316786604770230280) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1269787) (lf 954873085252239432) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 16107044942) (lf 1564735) (lf 1564735)) (node (lf 16980353229) (lf 1130538755796418572) (lf 16980353229) (lf 16980353229)) (node (lf 14093884496544902398014) (lf 6789140486433576091660) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3825541157) (lf 5234819088) (lf 3825541157) (lf 3825541157)) (node (lf 4899528713) (lf 954873077803057192) (lf 4899528713) (lf 4899528713)) (node (lf 6912794663) (lf 10067337238) (lf 6912794663) (lf 6912794663)) (node (lf 3227973) (lf 9076536755975767752724) (lf 3227973) (lf 3227973)))) (node (node (node (lf 7305658333200028598407) (lf 131954482479120) (lf 8560226100085774745656) (lf 7305658333200028598407)) (node (lf 64325255864357) (lf 954848888546983964) (lf 64325255864357) (lf 64325255864357)) (node (lf 101553901350691461298487368) (lf 9371846809433940754486) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1144045712696983726) (lf 1130534363923857512) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5435957257) (lf 112163272884264) (lf 5435957257) (lf 5435957257)) (node (lf 136901614297269) (lf 100067638165556) (lf 136901614297269) (lf 136901614297269)) (node (lf 712777) (lf 1130484879457419272) (lf 712777) (lf 712777)) (node (lf 140204310421719) (lf 7674593206973476683784) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1835164) (lf 136352529055822) (lf 1835164) (lf 1835164)) (node (lf 106115624304824) (lf 136354475212896) (lf 106115624304824) (lf 106115624304824)) (node (lf 15101305041) (lf 1098963530759962638) (lf 15101305041) (lf 15101305041)) (node (lf 3547567) (lf 5534689832924518449166) (lf 3547567) (lf 3547567))) (node (node (lf 8633859947400709554314) (lf 900815587817930768) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455614601) (lf 1117009263874179112) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807456308923179341512744) (lf 882796796832153638) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3178833) (lf 114359142055956) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473755) (lf 134150351650836) (lf 77978150488493595035746308)) (node (lf 11611234469) (lf 1135002771930857488) (lf 11611234469) (lf 11611234469)) (node (lf 128107132035209) (lf 1144031961552699432) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789404873) (lf 1130517866820010022) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 4899282953) (lf 10940022812) (lf 127555697705016) (lf 4899282953)) (node (lf 101716973740197) (lf 8855220867485170778140) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709085556937) (lf 9150666024534118629430) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584161873) (lf 16846225512) (lf 7584161873) (lf 7584161873))) (node (node (lf 12013723795) (lf 131954482479144) (lf 12013723795) (lf 12013723795)) (node (lf 136351858475188) (lf 123157382692916) (lf 136351858475188) (lf 136351858475188)) (node (lf 991317) (lf 747682759421771784) (lf 991317) (lf 991317)) (node (lf 9372063017957968363734) (lf 7305739390291907379208) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 303139) (lf 1117009268907638868) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 139654083887216) (lf 1663171) (lf 1663171)) (node (lf 843811) (lf 698140415546802196) (lf 843811) (lf 843811)) (node (lf 3326217) (lf 7305586271203111387150) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1089541) (lf 3244399) (lf 9076680872263355498518) (lf 1089541)) (node (lf 131403384971407) (lf 1144019866924613648) (lf 131403384971407) (lf 131403384971407)) (node (lf 12249052440094493458444) (lf 7896125292435443646508) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16040943819) (lf 1044936279022436408) (lf 16040943819) (lf 16040943819))) (node (node (lf 7453250302387237781643) (lf 1134996726765027356) (lf 135253218738246) (lf 7453250302387237781643)) (node (lf 9002857884217955877012) (lf 9372026939125384740892) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8929188018558074372242) (lf 9298122893429356281928) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727597867123) (lf 6051162634893771505672) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 810733704834072708) (lf 864786796906020910) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1466539) (lf 109964048269376) (lf 1466539) (lf 1466539)) (node (lf 1827019) (lf 1107970729612066824) (lf 1827019) (lf 1827019)) (node (lf 136905775554793) (lf 127552476479496) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1026919682631049378) (lf 85767141687312) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 7822338331541218279556) (lf 900815587817930792) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8929278100447367282850) (lf 1071938082556829716) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227941) (lf 101164599672846) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074117765) (lf 3359103) (lf 91270471270436) (lf 11074117765)) (node (lf 7583686697) (lf 963886874261880848) (lf 7583686697) (lf 7583686697)) (node (lf 61028331806735) (lf 7896125293534955274286) (lf 61028331806735) (lf 61028331806735)) (node (lf 15369609389) (lf 1098986071620747332) (lf 15369609389) (lf 15369609389))) (node (node (lf 112711552966797) (lf 13691543628) (lf 112711552966797) (lf 112711552966797)) (node (lf 101717107859607) (lf 95669054717996) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269653364932) (lf 1008923970718318670) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905641205973) (lf 7674485120582419595272) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1543675913) (lf 1116992774085738550) (lf 1543675913) (lf 1543675913)) (node (lf 8389107741) (lf 138551887888456) (lf 8389107741) (lf 8389107741)) (node (lf 6241820701) (lf 1130511268005314572) (lf 6241820701) (lf 6241820701)) (node (lf 2089211) (lf 7674512144379207122956) (lf 2089211) (lf 2089211))) (node (node (lf 8486322024707295297670) (lf 15033171984) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466154191170060422) (lf 1080963973643681832) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547813) (lf 891797948437413910) (lf 16443547813) (lf 16443547813)) (node (lf 3408183) (lf 134149948997646) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4765048839) (lf 98966985670672) (lf 8560181054193896308774) (lf 4765048839)) (node (lf 11216124835161132302352) (lf 10469621788) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 62127843434513) (lf 7822320306140008218676) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192090799) (lf 13288824902) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11678113926) (lf 94568939094056) (lf 11678113926) (lf 11678113926)) (node (lf 4362543159) (lf 105564793733166) (lf 4362543159) (lf 4362543159)) (node (lf 122609976533143) (lf 137997836312584) (lf 122609976533143) (lf 122609976533143)) (node (lf 66528440148023) (lf 7231799291609604079624) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1286173) (lf 1135017070347386952) (lf 1286173) (lf 1286173)) (node (lf 8523341871) (lf 123159530176596) (lf 8523341871) (lf 8523341871)) (node (lf 6510338127) (lf 738675560569667598) (lf 6510338127) (lf 6510338127)) (node (lf 1148555360443678910) (lf 9076626823570268815372) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 57727112224777) (lf 783720896249823248) (lf 57727112224777) (lf 57727112224777)) (node (lf 7047028805) (lf 1144024264971190312) (lf 7047028805) (lf 7047028805)) (node (lf 16577847527) (lf 882795697320525860) (lf 16577847527) (lf 16577847527)) (node (lf 3227975) (lf 7674674278363839266836) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 8781388851895389683734) (lf 1335429)) (node (lf 846771849111306380) (lf 1116991671687872528) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1044945627757707400) (lf 1144046255204073512) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136904835899593) (lf 1130534359494672422) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 109960357789828) (lf 783715955829489692) (lf 8560181070686570725444) (lf 109960357789828)) (node (lf 134702322573461) (lf 8855247889082935050268) (lf 134702322573461) (lf 134702322573461)) (node (lf 123159329734856) (lf 8855392024062220468288) (lf 123159329734856) (lf 123159329734856)) (node (lf 132507192074449) (lf 1130538762373087342) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 46731190509587) (lf 139648916504616) (lf 46731190509587) (lf 46731190509587)) (node (lf 516147) (lf 139650057355316) (lf 516147) (lf 516147)) (node (lf 12691900407449786155080) (lf 882790748243132424) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 9372063017957162926262) (lf 9076626821371245559816) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1400995) (lf 1117015865977405536) (lf 1400995) (lf 1400995)) (node (lf 97926681115943860034904130) (lf 783720896249823272) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990885) (lf 747682760227078164) (lf 1990885) (lf 1990885)) (node (lf 3211535) (lf 82472901722126) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630585349) (lf 3309941) (lf 8781587010278994346006) (lf 4630585349)) (node (lf 855780147877691534) (lf 1080973869248479248) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 13758980293) (lf 1008900880974069804) (lf 13758980293) (lf 13758980293)) (node (lf 16175161517) (lf 1098979474550980664) (lf 16175161517) (lf 16175161517))) (node (node (lf 42333143965709) (lf 1597480) (lf 135253889826896) (lf 42333143965709)) (node (lf 65424767508519) (lf 12214255656) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327135158293) (lf 1008918473160114252) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329169461) (lf 7305541231908302716936) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7822230220957683957892) (lf 107214061289518) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2056363) (lf 117660629778496) (lf 2056363) (lf 2056363)) (node (lf 2056403) (lf 698136016963354636) (lf 2056403) (lf 2056403)) (node (lf 136905708437736) (lf 5534662810227242549260) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1368103) (lf 1144000075715018768) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 1080959575597105192) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 1098963531162615828) (lf 7047258149) (lf 7047258149)) (node (lf 3211559) (lf 7674737325460087685134) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221798021) (lf 3473791) (lf 8560172045895129923620) (lf 13221798021)) (node (lf 4362444841) (lf 1144030862041055248) (lf 4362444841) (lf 4362444841)) (node (lf 100949364581849158054887438) (lf 1080959575597367342) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1080992568731861164) (lf 13154607172) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 918828892453707914) (lf 14228414548) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 135801968418967) (lf 109962706092076) (lf 135801968418967) (lf 135801968418967)) (node (lf 9003002017000365523092) (lf 1080987063388209230) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664461493) (lf 5534689829625983565832) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 188425) (lf 918841539252813888) (lf 188425) (lf 188425)) (node (lf 16980123837) (lf 117661435084876) (lf 16980123837) (lf 16980123837)) (node (lf 15101305045) (lf 1044920335097200652) (lf 15101305045) (lf 15101305045)) (node (lf 1711436586065756252) (lf 6789077436038792790028) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 57727112241189) (lf 17046683664) (lf 57727112241189) (lf 57727112241189)) (node (lf 4899528773) (lf 954868679756480552) (lf 4899528773) (lf 4899528773)) (node (lf 7986815079) (lf 1130531059885998102) (lf 7986815079) (lf 7986815079)) (node (lf 3350935) (lf 6789077440436839301140) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 109964249595920) (lf 127554489745446) (lf 13355786375)) (node (lf 12148170899) (lf 136349911810076) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192781) (lf 7822284278442500816950) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773485231) (lf 1071971070926241872) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 44531361898509) (lf 98966985670696) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362543157) (lf 116559910174766) (lf 4362543157) (lf 4362543157)) (node (lf 1108007568553951382) (lf 130852286586990) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775538359) (lf 82472499068936) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10478164998020038606860) (lf 1008918477656555596) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12819292335) (lf 139652204838996) (lf 12819292335) (lf 12819292335)) (node (lf 8523604047) (lf 882790748645785614) (lf 8523604047) (lf 8523604047)) (node (lf 3187075) (lf 7674737324360576057356) (lf 3187075) (lf 3187075))) (node (node (lf 1400875) (lf 94563234840592) (lf 1400875) (lf 1400875)) (node (lf 5436416009) (lf 1117004865827602472) (lf 5436416009) (lf 5436416009)) (node (lf 16577781927) (lf 1071946881670430756) (lf 16577781927) (lf 16577781927)) (node (lf 3391821) (lf 7674728321559367811092) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1335431) (lf 3195235) (lf 91269531746326) (lf 1335431)) (node (lf 3154436111) (lf 1116992771199516688) (lf 3154436111) (lf 3154436111)) (node (lf 15772262603) (lf 783720898397323308) (lf 15772262603) (lf 15772262603)) (node (lf 1080992019110461640) (lf 1130538757541249062) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1138699) (lf 900827138327379996) (lf 114362363281476) (lf 1138699)) (node (lf 134702591025317) (lf 7896125283639350624284) (lf 134702591025317) (lf 134702591025317)) (node (lf 1080987069898653896) (lf 8855355999663247949896) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16577896691) (lf 1130538762775740532) (lf 16577896691) (lf 16577896691))) (node (node (lf 46732801187861) (lf 864785697394393132) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548467) (lf 12214452278) (lf 1548467) (lf 1548467)) (node (lf 778267) (lf 936833943771676680) (lf 778267) (lf 778267)) (node (lf 8121147509) (lf 8560172030501967134728) (lf 8121147509) (lf 8121147509))) (node (node (lf 88253503491431971867082756) (lf 1144052856904466556) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111747322053) (lf 94563234840616) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990887) (lf 882790749048438804) (lf 1990887) (lf 1990887)) (node (lf 3375389) (lf 8560036925811680657422) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483200005) (lf 3219847) (lf 130851950936086) (lf 2483200005)) (node (lf 1071961176664227982) (lf 1117004865827602448) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 114912724033677) (lf 8855401020266358947884) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980517093) (lf 16845832248) (lf 16980517093) (lf 16980517093))) (node (node (lf 81000834017446539126980612) (lf 13087653934) (lf 135256305746036) (lf 81000834017446539126980612)) (node (lf 93696104703966975552176150) (lf 639016) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 7852433429) (lf 9150539935839179931724) (lf 7852433429) (lf 7852433429)) (node (lf 136905641320661) (lf 9076428662987640897544) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 118209782145171) (lf 1135002774548742190) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362575925) (lf 139650862661696) (lf 4362575925) (lf 4362575925)) (node (lf 9224371956932425629850) (lf 698140415009931276) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905708339384) (lf 7305550241306580729868) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 88859811120685952352403462) (lf 12080021520) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821732469624815622) (lf 918833285130780712) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908965) (lf 16845537300) (lf 1908965) (lf 1908965)) (node (lf 3178801) (lf 108861181181966) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1543577607) (lf 107212852920336) (lf 8781695104366632828964) (lf 1543577607)) (node (lf 7583834157) (lf 1144052852273938448) (lf 7583834157) (lf 7583834157)) (node (lf 44535523156041) (lf 9371909855430677545006) (lf 44535523156041) (lf 44535523156041)) (node (lf 1957999) (lf 1044943975603830854) (lf 1957999) (lf 1957999))) (node (node (lf 43433863553039) (lf 15033983072) (lf 43433863553039) (lf 43433863553039)) (node (lf 9076653869361651925158) (lf 117659287601196) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5839052823) (lf 9150666041026793046100) (lf 5839052823) (lf 5839052823)) (node (lf 9298276040563618513076) (lf 7231790284410349322248) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 466965) (lf 918844280247222307) (lf 466965) (lf 466965)) (node (lf 12684992669) (lf 14227767374) (lf 12684992669) (lf 12684992669)) (node (lf 14832804045) (lf 1098963530625744908) (lf 14832804045) (lf 14832804045)) (node (lf 2089087) (lf 9076473701182937939980) (lf 2089087) (lf 2089087))) (node (node (lf 31338833174537) (lf 105557411561488) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729796874311) (lf 1116998268757737512) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927719) (lf 1130538756467507222) (lf 7449927719) (lf 7449927719)) (node (lf 3547567) (lf 9002686729286012026900) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208417415) (lf 117660831105040) (lf 107764488110136) (lf 11208417415)) (node (lf 8929043885775664726162) (lf 783712100156768284) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750363153) (lf 9150449851752004452406) (lf 53331750363153) (lf 53331750363153)) (node (lf 1080995317913796782) (lf 13959913552) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1140957193) (lf 109962102112296) (lf 1140957193) (lf 1140957193)) (node (lf 8120705081) (lf 136351119769646) (lf 8120705081) (lf 8120705081)) (node (lf 8120885333) (lf 698136016694919176) (lf 8120885333) (lf 8120885333)) (node (lf 136905775440087) (lf 8781388844198808289288) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 8117414155484147122316) (lf 116561319460942) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1441187619047702584) (lf 138552827412566) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843297) (lf 1044920335231418382) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 9003056020057410568204) (lf 3350935) (lf 3350935))) (node (node (lf 15772000427) (lf 1144008871808172048) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147973) (lf 963886874261880872) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642281) (lf 16845668388) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359055) (lf 8560226080294565445652) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597579) (lf 3309929) (lf 8781478923887937257494) (lf 1597579)) (node (lf 61026049810471) (lf 954868679756480528) (lf 61026049810471) (lf 61026049810471)) (node (lf 1679437) (lf 8265006130714777223212) (lf 1679437) (lf 1679437)) (node (lf 13355992209000575352874) (lf 1130511270958104632) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 13624254603) (lf 954852741669879836) (lf 9076734941847163109446) (lf 13624254603)) (node (lf 6936804533563976614036) (lf 7896161312436369653788) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309199059) (lf 7896161336625625464904) (lf 16309199059) (lf 16309199059)) (node (lf 16577880243) (lf 16846340214) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516339626117) (lf 963877534184423468) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564851) (lf 131953610063926) (lf 1564851) (lf 1564851)) (node (lf 1810635) (lf 1071941932593037320) (lf 1810635) (lf 1810635)) (node (lf 8121131113) (lf 108860778528776) (lf 8121131113) (lf 8121131113))) (node (node (lf 99517413499013) (lf 810733698323546128) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111478853765) (lf 1080958476085461032) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925315) (lf 936833944576983060) (lf 1925315) (lf 1925315)) (node (lf 3490077) (lf 8560117990604973473806) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000343173) (lf 3441021) (lf 7231871364596804927524) (lf 10000343173)) (node (lf 3154485265) (lf 131948912164880) (lf 3154485265) (lf 3154485265)) (node (lf 8117504253868195217548) (lf 8855337970971087274030) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980517037) (lf 1044942876092203076) (lf 16980517037) (lf 16980517037))) (node (node (lf 112711552835723) (lf 12886237248) (lf 112711552835723) (lf 112711552835723)) (node (lf 135802102669491) (lf 16107044904) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704470319253) (lf 8855446073854818779212) (lf 134704470319253) (lf 134704470319253)) (node (lf 134706483601589) (lf 6124958618387998687240) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 117659959222418) (lf 1008913530995081268) (lf 117659959222418) (lf 117659959222418)) (node (lf 4094074909) (lf 117661166649416) (lf 4094074909) (lf 4094074909)) (node (lf 8389402717) (lf 1130494775330652172) (lf 8389402717) (lf 8389402717)) (node (lf 1040507) (lf 78074720927756) (lf 1040507) (lf 1040507))) (node (node (lf 819750800901554310) (lf 13690830864) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 127008023044231) (lf 918834384642424872) (lf 127008023044231) (lf 127008023044231)) (node (lf 2007269) (lf 828747553654112278) (lf 2007269) (lf 2007269)) (node (lf 3375413) (lf 9003056021156922195982) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2617368583) (lf 13086556176) (lf 8560118003799113007142) (lf 2617368583)) (node (lf 7583637521) (lf 98966515908636) (lf 7583637521) (lf 7583637521)) (node (lf 53331750412361) (lf 7084369478396991160372) (lf 53331750412361) (lf 53331750412361)) (node (lf 61030076637231) (lf 1098987171132375110) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 95667109314694) (lf 16912769148) (lf 95667109314694) (lf 95667109314694)) (node (lf 9076653868811560468630) (lf 138550008840236) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164807) (lf 8855446079352376918102) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298276040562678857908) (lf 9002677715489687502856) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 237595) (lf 963880282359513160) (lf 237595) (lf 237595)) (node (lf 4362592311) (lf 16643981390) (lf 4362592311) (lf 4362592311)) (node (lf 14832738461) (lf 10403020812) (lf 14832738461) (lf 14832738461)) (node (lf 14093884496544365527102) (lf 7231862344203410636812) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 2751766537) (lf 116553870016528) (lf 2751766537) (lf 2751766537)) (node (lf 57729259986953) (lf 963880277192015912) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 16845553686) (lf 16040927463) (lf 16040927463)) (node (lf 3293509) (lf 90169885884436) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1122313) (lf 136350381572112) (lf 8781587028970692018232) (lf 1122313)) (node (lf 64324987297813) (lf 7379472334386467536924) (lf 64324987297813) (lf 64324987297813)) (node (lf 101553310987325458780586000) (lf 1080963973643878454) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1974385) (lf 1099005862830047336) (lf 1974385) (lf 1974385))) (node (node (lf 1543675923) (lf 116559171977256) (lf 1543675923) (lf 1543675923)) (node (lf 136902151184567) (lf 109963242962996) (lf 136902151184567) (lf 136902151184567)) (node (lf 991319) (lf 698140414741495816) (lf 991319) (lf 991319)) (node (lf 135805995245751) (lf 8560036922513145774088) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 15033958556) (lf 138551552344142) (lf 15033958556) (lf 15033958556)) (node (lf 565315) (lf 138553498501216) (lf 565315) (lf 565315)) (node (lf 123709958095056) (lf 1107970730014720014) (lf 123709958095056) (lf 123709958095056)) (node (lf 3178761) (lf 6789068429939049660430) (lf 3178761) (lf 3178761))) (node (node (lf 1417261) (lf 95662746484752) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 1135023662652096552) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807751456828358694338600) (lf 1130511269750145062) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3211601) (lf 127553281785876) (lf 3211601) (lf 3211601)))))))
set_option maxRecDepth 524288 in
private def p32487 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1884327522587ee184a911c2c9038948863108676a43f1a2c2ef8676a43b134c1558140a4371a2c89252198d1619da8d2c1fb06651f6e8d287daa42f00bc8c652158312176c15881b4a42706242ee81b4a4231794260520f842e06ca906c21101d1482e3f492010365482602280d2a40f0e042ec84d5076d481687f87e4a4071c2c38685e722d1480640587b2a3ff179c38891fd8b3a19f28fdd185103147e610c81b2a31b0dfc2d884b3072913ce1c283f9231913c6278852509e5448e03d9122a3ef127427751f58d2e17142d351f3896a0e523eac3830fa947c60228171238d47be15891dea3db176426e83b685bb202c3c242db85b60c7c16e51eb8b721cb430c427b830e09ea8efc18923bd47a610880e6a3cf062415781d9036a467430051e58f621e464188790a3c70034004813aa3c3002409e51df8ba6018c0da51dd8d2e1ca438643c1870a0f028edc07507890aa637986f5027d0a961548317054943f603d90fca3b310042dd8612828700f40458013019904fe0a18015027d1b7e17c82f518c51b6608081268cab1b7c2c786d88ca319542c68650a3af17442ff51d58b9206b225ec4bd0a6d474e34b85c50dad3e7e16282bf06651c8e3918f9e9f7f040409e4fa38b1a19d27cfcf9f0e3e3e8a391c7250e463efa8e8c46708f611cc65748218f9e20828e7c10102591c3e34b86da8e171c2c2cb870e838f06342f781c6a39b0dac88a51cb856a21343e4c8330f914726384870705a613b28e3c09b019547160b281610195470e24f86a2a3831f94416c837105946fe04d80e0a37b063c0fa8024a333016c8cc51bb855e06d28dcc2110ced46de00b85a6a36b17741dac381076946ce1c08067076d46c61368332a35f0c6c196820ea35b013409451ab831a17ac2d3506780b2016c83351a98cf21dfa8c4c3d92311469e2f5806d038528468d38a110d5228328d3c6ab0d5a29323d2c0890f4a469641b8780a34720743ddc8310f7546862fe919f8366467633c8818a32b20d43db5189a3124654044519ba30a1ff28ccc381076a465e04487e3232b20d43bf519383e608ba8c8c46308f627728c7c4651931463602183aaa317169c3a4869d0a6d46261c081890f5a1f8c0da86e7076d461e2ef861487270dfc1c95185906a1f8a8c1c5230a6a10fa0ccc18703314606035808ca2ff08bc33b51798e9245e28bec37f0b5a0f8c1c9517b83e60cca8bcc6990a6d09ee13d85af006e066a8bbc5ad07ce17fa368c6d10ea9034e0808128819f033c00580d2a2eb155c1cb843ea2e71d1c2ba87030ed145c63a386eb0ed145be36686bb0b4d45b61a28752a2d71d1c1b685730ed2179c1a785530c4204c28b4c57322cf1d1c1b6876aa2cb118c32c90aa82631d143aa86970b7e169a095c12b001a04c204ac18b0082171c14b81aa812702540048092a2c701ac0494773809a0e9a3b8c01b002a0382003c0070ee61dc28b0c62708390f2603c83c8a2bf15e43af915d985220323cac8330f290f261c284e90bda0f228adc5bb074945662de8616a2af1a0c2e68600a2ab16bc0cc44c1831a0b1c0e244bb8976130429b5153831a17940e140a18142088c06f51518b7218528a7c13d003603828a6c1830aaa05ea8a5c275066545263658734a28f09b416b4a99906a2062541c9f5153202c45415145820205023b6c7470ed9450e1c1818b009e00928a0c49d0a6d20be1fb87aa8877170421d83ac904b20d441247758eea20ba6bdcd7b1af214da89fd135103544f61fa912ca277172402783a8a273202c3ef51378036037a89ac8370f4944ce13c8304a2630fec3d5c5e322591dde3bb87aa814f0594053512f814603821e1c385078544b61c283c4a25717a4894c5f10461448e1c291228e9f1cf43a7512781c2213e00d813a8ff7213c3fd51258c4219ca891c5f1078944862f781c4a23f06340e3511d820e04ea88dc10102754466090811b0049445e0b3817ca22b07cc11a51138aae1322888c5ed221f0e141e4510da1f215e2885c3850be20f22884c18d0be2071a883c551090e10fa882c49d099d1e2e418878a8fef21243fb51038d2e1b52880c551087d43fe41b87daa1fb17c40e250fb8f32203a87cc83b101d43de3ef880b0f51200e3ed8837100543d63e188330f351d9e3a38766a1e71f6c41b881aa1e3059407050ef8d560d043a8483f8f8620cc41f48478bce19ca3dfc84710921efa876c1f3046118762c587088c37186c2c5861ca1d7165c2ce8672a1d3162c2c68672a1cf1dec42148298bce1c223bcc779105143261a190c8a1cb30a441c47598e7e15bc32c8758a1af0cfc86b50e385be43861938238a1bf063c0c88332a1bb1eb441a87d8902b1cf440a50db8016038286cc07101c1435e39e854d0d561d42860d0c106ed43563e98799907a1e623e0c83d0f81434e1c383890a6d43461358282a19f0a1c86250cd821a1a9426550cb870a17a403c83c4a19315343a950c784da43160f983510665430e0af854d02d9430641d87d2902b15343a847d58b8a0eaa33dc7a30cf320d43d640e78cf2165433d40e581ca004c073477d8efa1f523b7c76f102a1622427c82b109d42fe24e84ca907720f441d50bd80d20382614c849108d28de42388490fa11e7e2b38b5e8ef71dec3cf49f5946e30a405789f4946f02b40598a36a177118c85cc5670af1) (ReplayFast.packedGroup 6 0x22a977c54f099147ce02f91f2a5874a7c34386790c054116223910f0bd2411282bc447221e17a482b52a781b64a9c1c8500da01a402c7a5844500c2026421092c301b54bb608e810a8e4316ac39085fea41f00d490752eb8b620e52974cb3f25cf04d458952e5842e06ca971c04325c316ec1d451e5842e479230cc5e10e56186296fc04300de023296ec03923194b6e8fd8600811f01b404752d984e6042a8e4d1c92092075481e52d78b020e4a96ad205076d4b4e264852d087d4b4640087dc8c072064300c6030b021802967c4d71e954b3626287d4a59701bc1e1516d8e3645b2964c06f23114b1e20c80a69bd737a46f58536a1c70dbc87152c588420e4a961c78f0f2243fc3f392c1872616041da52bf80d6460495ec00d02794aee7ad8421207d4ae68799280a55f17441da529f80be085c2e981b2a50316b42fe52798ba21a1c1da8483a336120a900d2012425483e210917ca4171ce434b8736806300c425a84210721479e8f391b4a3eb17041d451f3a56e177410b91e6a3db43ac38351e581b647940d951e78fd61ed40d951c983d6074482151a18bd6070a1e3c5f1078d46262f183c68bb7176c8c4519f8bde47228b6c5d323cd45ae022929ea2ab174c8d051278ba6467a877c5d524154326038912690930e0c957483d80d2022a41bc3db250120ce02a927890630164907482b870647d2411c38123d9204e0c3915490231cf48b646d18e8a1b42405d16b22d105b60af816c833b061c0ce4197830e065a0cdc187033505be0af816e82d3057c0b4416b82be05aa1c7c37f071d0e461bf8390836f06240db43b787020eda0d9c18903651d6e39f875a8ec31cfc3b0475d8e7e1d72404c73d2191201e39e90ee8ea31cf43a843b387020eca3a9c73d0ea51d7e39f875e8faf0f9c8f947a18fae1e823e6c8130f991fce40988108f9f204c3f947878f9e1e1a3f4c80b0fd1187e415861e8fe320ac3f847c390661f0a189c83d06251fbe41e87ee900b212440247c590921f12400c83110011e2641b87888c3f208c30f4519900e1462402c8050a311f36404851886271f3418952b78bba019c22283b4a56b17a41e0525780c2495a959c06b247d484e0339212a4570f7491551db870a476a8eac18b23a9470e3a491c2a36b019c8da5161870e458213dc1e504f51dce1c1877288770e0c21d515b8706456a260c07709814ac62f29158814301cc050410b82c6042a351c7490d4507f60c781fc8ecb1d1c3b247698e8e1da23b5c7470ed5070e0c681c2838306340e0441d870e10720bbc16102ed06b60c581ac8357062c0d541a78316069a0d4c18b035106fe0c681be874f0e0c1d343ad87060eb23aac7450ea90f1e1c283c684ef064413b44a78712129a0d2c18b034920561a3881487530e0c1d443a587060e92890c077224149a62f69268a42301dc908517386e245ca884c07b221144ee1c1913aa55f10dc1d452ad864e0c8416b52ab804a16640e152a9893a13aa953c78d0fb14a461f39290a51f1a5c38841b58ba6062494781b4a54b17b489652a380de44b2950c09901b547ce01c91f2a53f05c4093801b019146860ea91a0a53b01bc94dc5e922594a66310864aa34f01b40454a998116010c20442d185a204ea3d6c5d10f5a2a648eb42938b820a4a863c06b011508a61b790c6838b01b40c691a70bd6089411481c4a4631a0c2fc521d80da488a3dac7cf0f691f8e0ec92308f5b06241c087ad0fc606d490e83b6838b071494bc2bb0665467e0ea818922ae08648cf529580d20232949c08b0016038a8d0c18904321a0c8d05291807245dc87991f2a51f46742ff5121831a0b4c890514f80d6453a86dd0db01154a368fd85fca517063416485ef0381488e0c69222a3e70dfc2d691f2a4fb0e0493e44c38bde0b248ee44bd898612f2944c189044206ca1cac37f07294a1e0c481b4a46306242e99230a417062492b822124154a160758088a50705c409352818b561c7c8eb527b831a49ea93fc54f0afd49f626b83b6a3f306248fc50fd831a0b2487e527b858e43f293cc5d3241d49de03a910ea4eb16b42e686830bf949ce07b8088a44717bc91152718c4614da937c209066549b603d910a90431e1c41085fca45f20843c344e589ca48ba3c2c78504ca202c3de526b8bc60f161c283c4a4d30e1403c84e9078d499e2ab84ca878b0f2c1e2515f8ad2457a932d2450c2d498e1ba817a906b16c425c86b28f1b20d43c648279062209a930d19504c9497e074821104c948f60c4923ca4bb010c04647cb90921f2c18952258bc64892907c18903a6483a92dc6970e0d49662db86210d16193a92bc5d5089a0ed292ac59d0ced49461c29250a4a70e142f1925187fe0f12927c18d21f9134637d82da899b133428e84d0a377019c8dd524d8df613c21d5c3830755492e01f808aa493036c923c7910fcd49162c68676a48714b429384eaa4830c9c117523f807a022a91ec1b304ce46568ca87aca47700f40465231855a06d2149c383009248c2144c29305120cca8ddd207240206248dd5239853204aa91bc17102f548d62cc859b0049480690087e8a4670e142db804907ee48c621e83a8a44b16ec912522f89be14da916c171008a032a915c05b240d48a63459220902f0fdc30b4589906e205c2c447df831a07123bac7750fbd46ee2ed91baa44f)) (q (ReplayFast.packedGroup 6 0x19b49f452ada55a08c29f5c57327d30dcc3b553e78cae06bc1b58230a7cb17bc0e053e38a7e201a9f0c4a502154f7e28e84eea7bb01cc0df53db8aea459a9ecc5c303514d6e2df935b0c9d4f5e2a48752a7ab0b1c03b911a82071a7c08153d38dea1da29e8c5c3034d4e462b493909023152440853bd8d5e4ef29e7c415084d4f363628754a79716fc91353c98c7618bc2d353c786c21d729dac56f276949564229254a78b0d043578750a787196c3af53c18b820eaa9dfc5530ea9108e20a8422a77b0d0441fc83f0ea14eee2e283a8a77317ac0e053b780e608d29dac6590ebd4ece10793b18b8606aa8eec5e723b94ebe24e84eca75b1b9463d53ab882a11429d4c07300494e9e03c911aa5ef179c97b53a58bce1c1a9d1c5ed07814e86330875e99c31b943748ce0a73f04440b6483f907e0a0a9cec75f0ff611429cdc49d098d4e662a286a90ea14e5e2b79392a4ab1aa440a4851a406179c92a47cf8f9e21423e6c7cd10a14e56374875ca7270d949c8c6e50eb910969c58424a71f177c30b47938f26056a9c6c42727171fc43ce53898f9e210a9c3c41d0a6d4e1640880b3270721043f884268f271e643c953818996131c9bfc04d23e94df62df86d70b3a192a9bdc5bd034d30c66188cb101662a6a9bcc07907854dde2da8032a6eb16f49b9c04103514b261ff92c8902f16ec40b53718bba06ca9b7c03301ee1e92081c10304ed44de0398624828b0aac1088071226e05129b6c07102794dae09a9212a6d300b407b87a526914d9e11580e8a6cb174c2d793638d0e17f29b0c5730ed14d7e03a929aa6bb0a5409552eb89724baa1d9c07307654d6e2ce86daa6b3026406c53578efe19e441953558b2e495299dc5c926754d4e3d983cb05ba0222997c04b265d4d4634d8276a01b1724027900ca69f070c11487dea69b012c2e3829d03554d2e02483a689cf139c88753498b5e00ca9a3c5c9009e0eb28b0c09f22c14d1610189d0a68717441ef802d104316bc4105341820a129a99fc59d0b1a1b6a99ec5af0b9a1a0c93c8032a50b00a402a9284a677013c1d548219042022299cc41f072521261fa8848a66f16b4999528d8b9a1a04221928ca66b16ec2008848a59b0134966484980922122999c3950726150c24d9331884e1fc428c51f98bae47e2997c5bd265b0a540d5532b8bae20c2991c27d26454ca603c87aaa64f107c992c5b507254c562f19314a64716cc0cd52c58b6a4b12990c5d5005203e42219198a63f178c30b531d84da0b6298dc3cb20a14c6603a87aaa62f46a40d9531587f6476a989c5f103854c4634383d70bf94c3e1e691f2a51b4a341da530d872643cc2fe40338066080c0cc530b80760f440cd913f23ad4c26136836f05b1468e13291a30c014bfe28d84eea59f0104048500f808201b480752b98b7a06a293ec1d525ca46748bb5279a26a206c2fe5253888a49e2924c4b50729491e02090c6a47b07841f39050a3cf017c10b85d32479468626b83d5076d41462da819921ee0e52807c5e50b7a40363ef81c3035608a40d4500b8b9206aa7eec06d247d3e562e481a89ec701bc9294f5f808206927aec06f0f5534ee020808a947b006c096482587fa02323f3c5d303b606ca3e3c7c705691e462ee80670432110c8f34625845617ac88f43b3845646820e2d2b9241d0376032927c81b71ad42d3405d9f2a415407a80dd104a024c20283ff079641548058f5f147a01b42f281c3042248fc222805d00c218949678f4b1a7234ec1d987e50fce43fc3c880db0296000c7a1918d1ec605447ae872d053207141bd830a8c4b01842228099006a036c806879109ae1f9c1d9405d80c2189402e9247076528f67af900b20aa0374412806d247e17940e1821101260f2c2228061201e1f9c3c880db013228f27afd00b20aa0374412806d247e17940e18211012610141e59211224211147af8fbf25fe01842228099006a036c9538791096a1f9c9038fdc9ebf01847af90510132492490352ff9eba055c7a1500ba5fe2092312c4d720150276104862501394a9e04c8421254d4c1e1b4837ca60b00d421092c189021ffc3fe90ff230a4b0295dc06124ae087492452a184da0a7a8f6c4090086469a8f2c5ef0385416e13a91c280bb402c7af805d2541415e0fd85a683fb07f42404a998b7e1ce2412c0dd00da024c4128a98a01f018492b83b309ae403a829c4c50759413e2ca864a904b0374036910a83fb17343fe8801104a207433185830bf1027604e81fca08b1f5c87985f881bb03747ca50418e5a4c0a81fc1d123753d6e2f391ec81bb0374823478f8d96131a06ec09307961e3c82a92b70fce1e44030844501ea085c06e478f81260f2c82a878f208203d41ff806f07f24114821923f207e1a1c95d8f5b09024b44907478fa0aa024c82983cb07fe01bc1fc923f01ea01bc02f878f0ba64b0c0ea868720b64a7c8f28679013220649408f5e8f1f085c02f9057209e3d8404c80350842036c3c7878d21fe1e243fe8393016e12042c0825323c94c0e2ef85b70d161852980c5b70c294b0e0ea92c2a5ff024c1ff9052a0b701bc82d52fd80de022a82dc44720ae443c38c85ed0bd2416a51ed2cf14794bee2dc85e10e4e185295ec06b25794be62bb817ca5ef43ac38852f58aee060a979c5e9221d1f8e03187e2a5e30a6426352bda57a) (ReplayFast.packedGroup 6 0x2e92a12c37d02fd4f4e18d8161064651da8ecc05510621ecc16e9131288a0222717c6910b6e148c298843508024dfc1d2864f0ca21654a3291d88303188434681810b6e38bca125067805a00a469c4e2f8bbe14ac19186150fbe4f4c33941a783be4dda0c0c1811c5e04bc6a78d1b1c7e00a407b9455034e37b49bb85b50f520b74833936f250a01646bb94571c11419e1e583d32536395a0d3cd1b28aa51e40d385cb0bd217ac8338e0901121dfc87886ce834f188434685c3034e1932a40c04b03591b3e33c88311aed069e0c5831b0a4650b40d380110d9e1d52a2ac62103a6077c0f48e091bda389c0c685eb0b8650b4a2a80110b4d060609781811d09465e02d9197245506060c0868d0c4214ac19187690bbe19ca0c0c5df0d1a0c6c196820f0b86060430a54258bbe0cb419194248303177c310868d06360cb410785c302ca058c8a1853502c20c8c291872b0e4e0df43aa864b0c2e441c0c0547d8dd619caa3cc16502c6450c1e5929b1a56511672783d31ccd04be09783f31a5550fe1f58e4ea2530cb4191816501d244a48ed4e2f8b8238ba9eac21128694da68788d66a6cf38e495d8de69abf11146af5349828e370a9a1c59d0ca54cf607e80f71a994aee02d9342a47303c407b8d2ea26f019c8aa4e99813203b43d3c44d257518960f09348825f04bc69586250f4e393a6afd0f11add1e9e0f6832d02c60c6c0b081652286083c3d38d390b5e00b46af881b226a066c13c814f02aa34dc6998d7d809a1b626afc16502c6450c69c85af0c02455c8eb86871aa635246a683f525351e9e2e081ed1afa357c3d34d7d81ee05940b191430b8207b46be82dd103e18048ab86871bde4154717c435244d35f60148163011205640a780591bca36e4a228de09abf16bc9a4913f28e11e9e07b802903da080c9a49369267a1e9c3d49135000a016c02c878b05ba206c05b8601083e19fc32793670c42396a312c1ed02c60594392871f0e32393c8a18e991abe355c7178df126d24cf402c80551d1238446be82c90c493a660f68d5b1be64da499e805900aa3a3470a94571afd357e0b2816322860e0c0f68d5f1bea4da499e805928f904be69581ed025e1c64392802f1d3248e43ec90ff0cf2461440d9275226e4a049ea93671cce13fc73153d580b206cc1268088a26f04bc3928e99247243fc40d92750e3217442e993671ccd3a6601787190b5a1e0416e90ff103e0e5493a84f7226e17442e98e67070a3a6289bc77f230a398c733838505ba207c93a877f0cf21e0487f8e99106601640d98211287d398e02d83b6825f04bc0f68e630f020b7487f881f28f245da731c12f03da51fc2d6923921fe206c93a917728e2475c2e98e3526ce352472d8e631c024a1416491371ae14d9e0b293d51c2a3a346ad9367250a35fa9eac3c9029e376a91cc1ed005e16b40b287d7072a463425492391a824a140708d6ca473520407b808927aa01640b08e112472363a9ead3d52903058469992391aad4f560b080f70112053c02d948127aa04ac14c8dd2a903366c93d8d869a47058c0b0804b025104bea3f85ad19e6342c01a812f03c207546818d0729021f5c8c68cfb269a348aa40d2231a4e173c29585310fb243fc8c2881b0bf21a0c68f85eb098233fc27780dd221e344a097c12f0b9e174c69392231a0d04be01a85ad02c605842ff9291103633ec87f9135072a46349bb84a91a46340c14c804b025d51fe0ac8d2aa8f3174c2e885cf0b9a51e46958e99a42e3a6474e947d8b7e1a5c7498e1928f718848d55479870a399aa3bc37d02f551d61c18385081d4bc60b181610a4614c409492f1024d51ce2e0946ca8e3173c38c85fea8df067c107546d886a0ea2a35c6c30ea948d60b18165246951a62ca8652a8cf12d45f554658d86132a53fc9eb14fe02bc61154638d1e1242a30c09901da02daa2fd0f11aed51766b893671c01516e1ee83ef1ca551663ed8088a8af05949b35455865214c4911941d0d45514e89a87b8a8a3514402780431a05514668780411bcd513e8788234a89b370c70e944b858e478aa24cd9b02a63882a23c16302a6051c6f28db9288b0b1c09d5443809a362aa20cd03285207b40e185e51bd950fe0b280e91b0550f669981471a6d50ee10e80ed04c950e60748d7aa86f50dc10e82171c1950de29a852b0a4614c46b482191af550d60b280e8a85b058c0b2942ca867072482a5431888a5082a17d1a9011150b60d4818b0b220092a15d427080a50a6a1481c903be341aa14cde103a6340aa13d42703c207546f054279bda072470454258cee508e878822ea4f349e44095421a1e234ba368c55906aa1b42a0fc5f100f64032a0ec297034d506e059816e8c7318b431c85a6a83317042df84c6a82f15849fb86b5281d189e3a586270a6d50560c7818d045d504e24e84c8835b0a740d6541183f208d2a07c6370c56169a367c6bd0d9e169aa06c5970b161b6aa05c4130816178c887539186ca4e42a04c4650ace501e2a0909d21f615e2a02c60707721022a01c0c302ed5006296852709dd42761a180ad02dd425684a8f2107a64272913c68d244d4ffe1f283e31e4d4ff684b8f1907e242629fdc55b0d864fda9fcc62308394fde1ad8754a7eb16fc32693f38b3a1b720d6c5c703594fc61b993ef8de608de2ba8768846708dc1908232a7db))) (q (q (ReplayFast.packedGroup 6 0x507474445858a6a14ac29185311bd6379402d91892422488c6dc88231be502ae611877f230a1e0410181ff0052060499e812f006205fc2db81e91a3e02ac99085851bde18843459259235319348c18d572313378495b93689aaf0e0c2ef81630636148c0b2818d235600941cd92390c25161699090ff03fe00a429a81630a56148c2988165228610fc92c8e43072616048cc8445021f43c46bd40aba1fe080c0ff853502c6058429181651bd2450c21f8e3906fe0e4c2c285b11cbe52046cd8a7b0156043a68fc03100b637a4a16804b1a3d308e10181ff030204bc018817f1846016c02c80571c0237a46e3942d2422012ca244d1f82a6366a611c2030052060499e812f006205fc04481d303d2308c7008de918cb3884908932f1b8e051c6cd4c2384a607a40e9820303024cf4097803102fe058c0b28c6509021ff48c283b50b9617546118383228637846f7882f1bc931960f481d30406058c0b28443088a308c8a18de11bde51041158d669847080c0ff812f030200c40bf85350a4610fc92c815512af37bc715932f1b5105fe29a816302c2148c0b28d4f1a3639ac72b8029267a0f641c0805b02fe308c1018ded0316450c21f840d1c7e2a4c4ab8959015600940258da3021e1e0404481d303d2051c7048a771c4d043e87f8007021e0e42611cd4f1a3639ac72b933d02fe0f6429a816302c2148c0b28d1f1bda062c8a1843f081a2a4c6118959004a012c0cf8da30222319268fc17f00b60f6401481df01121e043c4946128bd05fe02d83d90052058c0b284211c7e450c6f681df040602249b787830b021eec8cc844508b6497c6bb4031825e00c40bf8d1b1a3e05940b18385031a009402691d89a3f04bc0c0817f1cd6346c6a7816502c60e14018818d004a009c71f8d031bda012c6d18d0b02ca058c1c2818d004a009c6a78e6b1a0637b40258da324f6054c7134d0b828e3732681c3e5250a069a67dc6b50d4520be0c68d4c82ff00c40c0852b0a6220bc0bf927b244613bca059188982b0fa41f78e3c82ff060418d832306fa148c295857f02c205fa4fec1591a810f160ac8d9280630f149358d0b030200c468b8cf3070a14d40b185230a6205944fe818b2286009421f8d0f0096108467d84c928cd27f61e28c150d1618840c085b70a6a0cb418d8523041e27f421f864e982b342c0188d07030233cc1e2832d02c60c6c19181650462347c10c8d5722860fdc1078d03040630526abcd1719e614d4291843f1a1e10845d44d0b8062341c0c08d1719e60f142f183850a6a0cb40b183230a4614c40b281d12852342c0c59143265e10fc6878cfb0992108425a8d4d0462347c10c8c449a9b16dc19485310c424c0c2d3872d0e561a8a018c3c50062074c0f494291bf24cbc962403183024cf41e285e30b6e0e1429a832d0636148c0188d3d00b235348d4843f1c5e351404487810efe43fc33c91f91aa61884345864f0c96083c0c5918d0b4e355c35a9302a35335340188d3d00b2060499e816302ca450c99590671aa602248d491f89a9b00c40c083ef1a9900c61e2926b00614cae4fe83c4a253051c6e8403183024cf41e285e30b6e0e1429a832d0636148c894843f00621884345864f0c96083c0c585a7260648e635a8754806300a41c2816302ca48e40c5802500964cac02c80890f021dfc87f867923f239bc72180311b514cae91c816502c60e140c5802500964b160aa8d8ea47300a491c8e051bfa37849bb9285a1ee4b1291cc02900b202243c0877f226a19e48fc8def26ee390a894c82f078927f62f1868b102d0f160c0812f065a058c18d81651a9e346c7358e0901ee074c1e28e3f228624be10793451bd90f1602c81d301ee00a421083e501121e043bf90ff0cf20e4c2c0883103664f546bb4181825e06044978d4f1cf6346c01480f713fa48e49428e0903a601648fc87af0f6644d416e8089079644a46bb83c5246a01340258e3f034e37b2942c38502c605940c685f1004a01340258e3f1bda077c9bb87a905ba517c1e2c3c5250948e6097892f1a3647660aa8da293fb04bc4978181065a0c8c72b944f13f92e860f48e2694ef512c6e649fd825e24bc68d81811cf6353c0b283dd1d3203a46bb492f9a5652148789239065a0604191823502ca058c18d89fd041e450c71786910a6a14ac2918531125e172c2f285e30bc250dca44876d03a647645d88baf175619646bd492fa90a43c491c832d03020c8c11a816502c60c6c4fe820f228638bc0c586910b6e05842918531290e070ca1b892f004a067c02584c92912074c02c8a77174202245d6877f022e19e46d4932b1ac5522669e8e0d1c023a646b4492fa86e23b449781d31c1a38042268d68a90f0fec30b548582ca058c18d832d13fa083c8a186910b6e0f2c98f9444a8ab08c4a1a4e2f805200bc6a249fd82ca34ac4fe80e1247127f60c0832d0646513c0c08e2f1a565154a42943522a650dc4fe87ab288952167178535220e520aa3cd47913e627a41208a2293e708f412589f2a90705840be54558d220c6c291865128aa1d52a3cca0313ce095c4fd545582ca0384a2a547783be07a46f254658e5a1852a2ac6910b6e193c2ca8d2b03020cb4191823528aa074c0f481c30c2a1cb46fc5455865a060419182350d2216dc32785950636070c30a94370e5a2e3c5d7837d04ae) (ReplayFast.packedGroup 6 0x2d62055c031030202e405547a98f7a0f9c3d447bd9c720f6c71f47a9879e395a05cc5c10086100ca3640ab8f7a0c6c19680310ffe010410780ab104600fc0138161017234cc6cb82030c4a0f9c4e88a750f5202bc89c9324817314c4291803f099216bc020802702c223a405c87d7096a1f8453e87770222066a474c1611732044c53a4823807e010403f81610a4614c4a288d391b16132425a8b9914fa02b44ef47bd80621ffc01f804101561ef40f581e1284e37946c5944b029636e23ffc08b006102ae01880ab03261ffa055c7bd1a9e0cb418d818b001e06341078ded284e080c05547ff8f7a38fc3ff88231a9e00c40c090f11aee03b4346832d02c60c6c291853102ca492c2648da3096a292443a8253004a27c4020820e90471ef46a790f11aee03b447447ff8f7a353c01887ff21e2208a474c7bd1a9e00c419681630636059442f8025008224ba411c7bd1cf60cb419182351aee08743de8e7b1a9e00c4196831b286a4c4c0e18d771cae48d42268041041e37b41018c168fff39ec71f832d02c60c8c291853102ca38241188219286a35dc07689d3284e07442e180410356389c0128095052a39fc2678da3097224c23dec18100620cb418d852b064616dc34884070c2e177c2f285e1246a08c43b68041286a083ca1b87bd175e2ec45d58b8f0cb2354c1018dee8f7b0cb419182310f7a307460b8c1b0cb237bc0e48e0c8f7b094c1288a028f7312a40898d231b3d1e1671c84431c8502e605c8d448b0b10842c245d99aee085c704446b9bc2085c6b341978c42487a0c9c16302ca0e0c0218024830314ac0b0852302ff15fc0be412f9452269405989ea81d30cb419194548173080c6f340ab82c6059447388e9004900c60c08e771a561764055803108d602e4074842128623522074cd5f1c7102e60558d2b0bb211ac22d845703024cf420f812f006205fc29a832d02c60c6c29583230a4614c40b283832286083c92c81930f0a37ac72d81df040602e422387b90f7a35c43c4913505ba03a40cb8089046200140c680b5004a04440268d9a8f0b14d429585230a62059402d8443088a37bc6bd81df040603a404482110f09064e0c98d488bb3058c0b29067228638ba235cd2b006211ac6a483d903024cf4055841f025e05fc2db831b0a461ffc2e585d50bba17646a98d3d1ab61884345818d0c9621cc09847ffa332074c0ef81e91a7a34e46a0932f242250f2235c0ab0842393c695802903024cf4055841f025e00c40bf832d02c60c6c0b081652286083c92c87ff18621a142358def1cb6077c02d91990b024dba3ffc16502c6450c29a852b0a4614c43ff8deb03be080c5cb47ff82ca058c8a183d90ffe080c6fa47ff82ca058c1c1852b0a46247461280250c220e7c2bf8c33185614046174585879a00d424093050ffe00143c480b6815734ac0c0803128b602aa05cc1650d0a50ec132920d1ae102ae0c0933d025e00c40bf816302ca02ac6a4805b0172074c0ef8d3d1a72450c6118e2f1a8a19fc34592c10327110c6a940b980b6058c0b280b91a72450c7178d4501121e0487f83930b0250c48cc40b980b616dc196831b032600b410780890f021dfc3c190ff230a20049928d451a3e354c310868b24b219346ab8d3d256e5082055c12f030200c40bf8535065a0c6c29180290172064c0ef8d03041e02ac21f8e3924b24c8472140ab830202ac05c831b065a064c107933d13da0e0c18d832d0326083c0c0933d02c605942c288610049161618d832d0326083c0c0933d073627aa05cc0ab030204bc018817f0a6a0cb40b1831b0a56148c29881650172083c6f58585285251dc0c69211244636e427a8df309ba247c6139447004a510c8c1458580b600a499e85b7264202246f7877f0c421a2c92c9185235102e60558181025e00c40bf853502c6148c0b29143087e02e40b28163031605842c28b9514f623f4012804b033e366c0888bb68b0b074c0f48c651c0102e629a81810a4605940b19143087e02ac014933d025e00c40bf805b0b0a1f943f590ff0f121e1ca3080b90112074c0f48b4b0886208c1c884a90226348c6b648239c86208c6b74d6d92ae363c1d98d628b0b14d40c0852302ca058c8a1843f01564cf4097803102fe16140f485350302148c21f89da90470ecc6fe458580b605940b19143005216144118d6d1c3a46d41da92d71bf938762958323088611146df86210bbe4c0c39587690d1619ca6dfc535065a14ac19185230a62059411894389adb4cbc02d816502c6450c9088c230cfe1a2c6df9305088635b26dfd3491b2d208e997805b0fc21e1c04481d3258a016c0b281632286484491188230886308c3458d6da252255a611c40b2561208e1da85d91d39161602d816502c6450c0148e1d0b0a074c6fc88230ffe308c3ee878b28c235b41d98e2b1a3f1a142218480984705940b191431c3a0e4c1c885810952398c69184d31b2604f40a38dbe904743fc3c4839328c216046b683b50766110c715458582ca058c8a18e1d031605840448b9514f623f43c0802521fe012c0cf83911b26045c5db40ab8052060499e812f006205fc2db853502c6148c0b281ff0406308c3c0877f0f0643fc8c28801015616148a1843f24b205940b19143285a012c41186850902110c7108e391b3650749758e5e9047390c4ab8e2b25d6)) (q (ReplayFast.packedGroup 6 0x207c1db856b0e821d0c67581870edd11263bb8812800727b400185350a56148c29880f101fa160c2248d7b1cde198c4ce44498ba202440b08683089206b48e280cf004e012402381ff1bce16bc93c44498ba2016c054809102ba00bc93a85ad1036206487f918507260ed41db841f089611248e29337001246fc67445838122058472d8e530872267468780cf004e011c71c81ff1bd249d489f8812800727b4048816302c2160c0c6800319de396c2e68683104249d42d6881b103e43fc16e8395011212a402980571b8e04ec1638e2102a648246cd48218122058c0b28e3907060124012882700a62082677c0a9012205740b0816500b617448cc80890f021dfc16e90ff226a461440f83b71a7233bc6a0856b1c8634dc21e881303fe03422b5c56b0ba216b49888d3d07253506677856b0ba202a4048815d0092011c7218def0b5a4c949888d3d882a4cca69cc0910d06110c93a87a70092011c9b347a7a38a06b621c843d1c79000e0c6809102c605840b28001004e000c017802d005634dc34188270f4e34bc039802507064d9c6cb820d035a034472384390b564a3471e48278a6a058429585230a6205946f588271c7134de0b081651c86209c6f74d2f82c205946b78d67104f10f43c2c20d01a1198e00490f08b0734bc02c832d064608c44f680910b06198c004802701124d5c6df4663933a160c72d80910a6a14ac29185311cde47cc0728d7a8b07174c02c809102c2059410c868323f2455449787b10f66160c2d681ff104e0b743318089004e034421c843d0f0a38f2697c9ed012238047068683257605fc6f04d27826214ac19187689a47107c689c5ad0725342e6b392571bdd33161fa9472985f382470692751bf92ede1fa8a74974318842f4868d0ced2e56886875294eb10d489d49ed812227c24d2ce05042e35d2048c091176e27b42e1817f015600244d281ab052a29d403b81ed1a16368a4f6c1ed03be37b24d2c1ed174102469e989ed012216dc662817f015600240d5852b064614c44d2872b0c322e543b582fb0e160eec27649ed985e02460488cc502fe34ac055807700f201c44f689a5010e074ca444c2f812234ac68985e5185d344e662817f0156002495c85b7035600640488d2b03160ca42988d13134a0a5c35185a70c5e185417e8c2f065a0c8c03982350381344e2db8cc502fe02ac00481ab00320244695818b065a0c8c194853105b2344c4f68073038208d431085a70d721a8a4f6c1d313d9344e191852b0b6e0c6c0b085230c2a1a442bf942482ff011c0bf4cc5812234ac0ef8df4984b0cb4191928b276e488a5dbc0911a5520d666d8cc50cb2335a3bac775106905fe2e1820d0351024604881610a56148c049840702fd024661280911c4e2edc0e88e08984b02445db81eb03aa37e25dbc06d176d267621c91c481230cb419185230a6202445db800900d201b4037806b045e36ec6b28dc703aa072410b8dcd1b72269499780951ba226746c38dd3099e11346e184b918952ede91f80aa81230244411c03d001202aa3dcc31b0a46194432785bf0ea9064e0b181650b3e168401240918f72344c048808b00d201b403781330a5614c427692f11046072402e40918f72344c5db809103260634a154bb78b8204cc196852b064614c4034806d00de08bca159427134a186427a805d039250dc7028d691c02385461284dd18991ee6689832d0a560c8c2e18095035606a414a820d015601a4036822f0f7226745db86211a4619040738bab0ed1348e291853109964d1a5dbc0ab00d201b45db8d2300de0c8c196822f0f7a3094a1b89fe9a4738140ea8e6a9757179c33b499d8a4614c420284cb27811ee610680ab00d201bc191832d00da08bc3de8295012a05842918531099e2eac4d29437133a28044ff8c2b0f712eae055806900de0c8c196806d045e014c3de8161176e05f42bb8baa9a2702e4049808b080e01b4978882303aa052c6d1467b8cf60662687c049086e4712683c16302ca063403d80249a0716d401d87a58f4a066267fc1cd011133ce03a943498cb17e4879920e986739bc8fc8e04986315341a38752985f074c70c4c2b982e309622384451cb5308e03d931293eb27d44d54c178a6a14ac29185311aea35ec2218d7097572eac70081d51cad2ede6bb81d51ad12eae5db8e6b088a2eaa5dbc1d5172e38125d5c1610bb2368c542811318952e5e1eb9252972b05840bd4a7583a607b470449f18f7a26c2312c62528a609924f6c1e91bf127ae1ec9320934b005c00c85df1a9924be10c926123f1247e2db86168fff1bcc27547bd8f7a1ffc474c0ed01e233ca3ffc7bd01561ffc6798d2f00e2053c69b47ff8f7a02ac029831b02c20c8c07d80f71a2e33dc03a807300e2344c6838cff0bba05ec1be84d7123e1fac3da88e9048a1ffc0db82b11a4d247e68385dd065a0c8c1db83cb07b60f3c0728d1b1a1e08c42dd891d8d1e4e3a474c1b3042203923ffc7bd1a0e50a40ea8d1b0b7a1cac2f086910c291ef6055806b00de01a43ff87bd1a9203b46b847ff9a6e03b46b247bd82c205ec191831b09ae0df4055852b02c205f403680090a4615fc3ff87bd1047052c6c747bd815600240b0817d0a4614ac2bf87ff00d201ac298806f09da0c8c196806d045e1ef40a58d628fff02e497847bd842e2bc20c0caf101ae) (q (ReplayFast.packedGroup 6 0x16dc310844884cf0024055804900ae511400185b700fe0244133840b0d164e3a224c5df018b0314310800f00220c6c2918d270ce5099e0d78027001203a40c38d711aea1e446bc418780b206bc07880890efe19e48c291f918664adc72d4057801202ac001818700ae016402380450092009c0488c15089205546c58d9f01fa022468187810efe07fc87f8679264a47e420f92591b51031632580c50c99061e0aa8186838f0454089899e830f000c00480ab02ba01142f180110a5614c40ac8d93242220bc61284ef2215057600480ab008a4b1202bc5e30d220fec48f400393da000c1e58293287e000c4f683cb05260fa471f400393da0244001815d1c7e00bc02b8e09030e395c0e380090896177402c80890cc61b3c3bf41c78006015c704805913da099c0bf8dec830f000c02b8e0900b227b40ae8e3f005e02440b08165030e002403a81c704ce35dc0448ded0f021dfc10690ff0cf20344972827b883e4b5a0c3c385000627b40b18165030e37b40c580470049061e4f6805700063824048805902ba38fc017844b01121e0489a90ff0b6a099c1ca819b008a04546d14057800627b413d83851a0e01ec0228da30896054c0c38e2700ae29da225c0f128bd061e00189ed02ba38fc13d83851a0e011c6f685b5008a368c03d802f012202243c090ff226a061c1ca427b82c2059472b827b1bda083402380c884f7016c0ae8e3f04ce00240228da304f603c48df8d7684f716d402d802f012202243c090ff2491099e0ae8e3f0b6a00bc048816102ca071c0448d030f0207fc87f933901a1071e07e899d1cd50576024810f887a4712001c9ed02c2059400181c7021e009c017802d035a0574068870f041a4152087c1c7000627b4087826704f6160c1c28d0700920114224c1551b2d09ee4f68003021e0e1404884491a0e012402280471c861a0c13d444993da000c0e3810f04ce02440b181650896450c38790551cde38142d78448889737f487880591ade03c422580888e1f1704424444ba86e112a133c1ad00124712087c1c7000627b40488267021e00240298075133a1c3c702410f84ce071c001810f0b07160c70280590122160c878870f9aea03c4a1788328b070cb419194231741043e13385ad071602448789437021e015422580f10111112e3bf82dd0cf2207c3f38c2e821f35a4087844980b24552133c00313da099c224807b065a0c8c8788235184511261c28d07008a01eca2b837f82aa0dfa1e2c0f11ae90dfe0788d6284cf27b400183851a0e011c022807b0b5a071c04883c502aa362c6cf9275087236a431094570d1a358c02a8d0303fe1ee2087c5350a56148c298810e838f000c4f6809106fe11240048049008a011c22580fd0d0e160ca2b827b0b5a0f1493a92810c0237bc6d485cf0e26054c7468e2b0592071c10887d70fba1f843dd877704ce066c1ba9132878b002440d881f21fe44d416e83950112015c0c38d8728960f120c3c187288d09ee6f38d970b5e390c2e685fd103644d413d81472899160e343804901fa011c022838501221c3c6f38d971ade16bc02a80890f020b7489a881f033617f413f85cf0b9a391c72585831c851c3e34380fd008e0114048870f0fc243fc3c3881b01124a0402a80570b9e35946bf82d323c51c3e2d6868701220e54387881b0a0e1802387c5ad072a024489a870f103e0b7404480551ace061c6b1470fa26a16b41ca84a901224a0430085cf0e261d046c58db3033609e43568daf0b7e1c3a3a0c0912502173c93a91350b5a0e541c292eb030e37bc6f98df10b07188434b85bf2355112e07e89ed089201141bf80910896022402c92c4889727b42248047008a0124007837f0006024416e881f0896160c16e881f0f0243fc1c280911bfa30bc6c786870c4217a497592811c22173c2df8e150d2e169a2c1c09105ba207c9b2444b9bce37842d686870ba617f2224c37f00060e144f6809102c605946838449083e10f407e844b0b0602243c0877f21fe19e48be8de71bfa062c419802500ea34ba2c1c16302ca014c02c802503163782225c9ed06fe112407e8003070a341c0488583089602222c1c43d083e02443c082dd21fe207c8be93651bf9112e0b1816500a621740124449a38a27b21bfc003070a27b4048816102ca009c017802d0056341c07e868702ba170421e83ad01a207fc1068d8b1bc213146f8871f2586468c697821119e505760bf8de6800727b403f809102c20594001815d004e00bc01687a708aa03f4343837f087a160a1bfc16102ca034410688211bcd0576048816102ca0dfc0ae80cb133a032422581ff041a1f8422490548897107c68981ac82bb0dfc04880fd02ba1e0404480530895057634380fd0152024429a81610a56148c298816521fe44d4413874122fa107c06881ff041a204c0ae8dea904f115403f882188220a4a3a0c09102c205942c1d3670ad70834064437f812200240248045008e160c1bf841f0ad643fc6898e39035a379c07e86872575160e02380450092002405480910a6a14ac291853103fe15ac87f9135102637ac6f3815d01e24da22b5c44b02c61e043f2808901e215ac2e883b709a643c409e8d63028e35922b5d0f11ae1112e0b2805b00b20154a2e437f82c2033a0c3c115033505762d6837f0122057402d85d1011246643bf82dd230a) (ReplayFast.packedGroup 6 0x14f423785788f63152ca0d4293a2760a4c10747a9824205da3d3c54502260d1c0b647a38ada4e523c6c6ef0df218e23c2c57306e21da23b3c551091615fa2b5c54b0ad51d06091870f8d96132a367c0690465198e29081768bb345743ae4587846208d404d93a88b0715340b745818cba3f122b5c0af02dd14d61b9866d0ecd12062df947a861f174401785ad061e475c28384ff25aa0e52187c02f1036206487f9185072a0ae627c8e62856f0ae418782b688d701643f3444b809a414a1e2c4051eb9099e0359144835b04d459041998c42064e2f48672830f173c38a85fe82bb09fc0cd40ff801244b2074c3970825026621a864a80af16b41f391548007000c69588230122058c0b0816501320f2c02b80ab133a47140648187083e10f40ff80e9031a009487880ff10bd03a602b80ab237e015c0558823030e02641e591c5087a05940b080c903fe107c4ce8091065a058c191822f01fe03a4235886310ca0092074c09101320f2c4118057015626740c391c5083e10f40b28161019207fc07f80e902c60f140ae838507fe38fc71e80250d0e21ea07fc19902ba064a02bc0990796208c048852b0a6201bc036806900d613b44d887bd00ae47140c3843d078a017204cc09901561ef4191806d065a01a411789b501fe01bc2ec89bd0f5202e41f689a481ff0264055809104ce02ac034832300da0cb4117943701fd026641181610a5614c40b2899d0192061c14981ff035a48d4029806f00da01a403584ed00ba0f143d485df01310f160b28161019207fc8e2841f012205741e241ad90460a4c0d6808c82bb16d40ae41ad904647140b28161019218d40ff80e9133a014c037806d00d206b404c43c59c7238f46fe91f31add057601d815c8637019c877427b8bba019c33c91b9036503fe3de89d28133024407f816102ca0324106809881ff14d429585230a6238347218e6f1cb64c3c6bd4099a86e0cb419182310132064c0cc80ff0f4619e48fc8c3301ea35a20ccce3d01ea35ba0c9d05501ea359a07fc03b0b6a0662074c16102ca032406cc6410195026607289ff1856305c2268e5280af26743de40038122000c4f8400780ea46fa001c00307960a4c60a80571339000e02b800301220cb40b1832302ca064c0748007070a341c1fd9315045e2e84a1b8929004a014c4ce94370f7a02243bf86790f1a02648fc8e18813314d429585230a62354c9ac8d7a800f000c02b819301d2031434880070b6e024471c899d01561ef400c801700a602243c0877f21fe19e404c80731c0247e472d86210bbe19cc33b831b0422192c13d81b28133001c0018057032626746a480e90f7a0244055805301121dfc3c68d7101fe026472d821d01b1064e00381931ccd06b6196832322fd064e4f683c5237e0e1402b8d070326016402a8d6883270c8c1c280571a0e0cb4117816502c60f14012818b032627b400192330bc6024490c81ac878b27b40019233070a015c6838091065a0c8c0298075045e0f140bf81ac878b178c91441ad878a112c0d68e3d186600bca17444b82c205946f78e43005a340c04481ff0f02034487f9326835b05840b28685035a07fc068841f089647e43d887b310020b742408089088e00bc6b7444b9bc237f40169459264906b64978de11a0637f2087c421137d001e0018007005200ac08790671a664cbc4fe410f80ae001c016802f035a043c6f341ad80ae061e0b081650ad503a6016802f02c205940628e2f1bce10e43c2400780ae001c4ce81ad000e016c1d780570122061c0bf837f078a02243bf91851a1603a460b8c2b24ae39ba074c05b012202243c090ff02c205948cc80e90baa07fc068841f087a4c94721437f80e646fa0c3c32d064608c4072844b075e0f148cc8c171856061c70241ad800e000c2db80910c421a2c2ef837f0c96193420f8439087a07fc1068581087a10e42ef868b0c42016c0488677042206b411583c51a0638f46b7844513b90f1607e83c4835b10f421c841f00b602442c180fd1c0a06b49b890dd2649160e02d80891a061dfc6fe867926e1160602d90551bce03f404487810efe43fc33c83930b02466422286771ace084411593711bc10dfe003805702c20594065864901910ca600c91b68637188418d85231a4d001e0018057000e03fe05580170b6e177c00c86210b4e1a2c1948531260603fc35186b90d6a06ac8d7864c81ff005c2db85df003218842d3868b28f9001e02d80910f7a02243bf86790f0202ac1c080030a6a14ac29185310b060dfc03b86630b02161c2ea8d531af637449b78099000e03fc0a689568cc7016c044877f230a46641db866309ae3742331c44d09ae35922c1c05b0f7a02243bf91850cf202ac039807108960edc2c191f909ae36ea2c1c05b0f7a02243bf9185015601cc22583b700e219e4706936b1ba1112e2ea85dd1c1911262f2861686ff0ebca44943726e1099e00b80190b6e188434585df0b4e184c339852b064645c20aec39321ee0662062c40128e5015e0048003065a0c8c02b85e5018a198c11a81c281d31e043bf9135230a0ed42c085d5033237ba062c00300ae179400480ab0b6e188434580c480af057402b8009015601240018091035e0164a228267089203a4a1b837f0efe19e48fc81b30bba396a1bfc00901560114013837f0111112634880090156))))) (q (q (q (ReplayFast.packedGroup 6 0x4ef2922c35f06ed21361a3854d1b711f26135884b109a1f043e4828302960ad291ec03f024d48d66fc90e727ad48ce1b293b4a453041c13b500b809e402a140c79b0f860a0290fd0f505054866421877b13e1485e006801501151b1e36385a69c9715341a38e4b0b05483600e800f019548261c48383098d19c67b28f0901d63e72337c66f0ce147ce8df807500d210328f3c009025131ce00980090199180e33c83cb0c05255e1e5895697a7478c8c04bc5978a31cc1758bd2a3b30ee420851d7819a05da8eac3ff20f5474609a8b708343068455e825115b146e624e91b7872e444a0d1c25117a5047e08f81a3054946be03b82328ebf214c3af51a9831e063411851a5846207e4070437f846a0dfc11851a181c250528ccc29f221606a28cbc069237d46262e1864ca3071ba43b0517f84da1b2435c8ceaa2e31d2c8d2515f893a45762ab8397098d45562db86150b2a19328a2c36b06920df26abc7491aad450611a822f227f17ac3ef513986aa4f32899c55722811dbe91f803d00260322353c6a70edd36be2af83531b5d25c6925923f02ed25be4b78971004944a636591098ab64422886c8390ea5442e14f85c70545442609190bea1df0a842e18d7aa1bb0d149cc50d58c221cda867c0710275087e1b18c290f8a087c3e550c38c221ce271cc1131c7142762f68708a10f0db41be4e4b8f42392a778cefb1de2079477f50678a36132282bc52f0a421322829c0f91d81414686a83769d3b151c74e4df5a47e00f46fa4f95a18e48fc03682de9ebb15bc9ce4e9d822605b2746c06900da08ba744c7df045d39fe10681769c8f1d141a885610fce0a64145926f02ed0a1e1a882871c8d39ee1d693470092083a706c5990b3e19ca0cfc351033e383272bd24b007e00540944e438bca1852713c5e11c4e1c226fec0af02d506860d08e5706d6060a6fcc3470ad537b60f481ed03a6417a6bfc347218535d63028736954b128c37686b91afd06860d081828cc7101c04941a19cae07cc1a88dfd1c8605f40b381611bda06842f581bd239a46fc10786631a71068617d8301031a07cc1a887df1ace00640368df9092618846ba81a1041e4c0c5528abd20aa077c73bcf2703c23be26bacd75235537f67218dfd1cad396e1e88f1a9bfb07cc0be8161045e37f40348e5a9bfb05f40b081f31bfa396e55e80811cb634b48674e6f8102397e78181d51e4d37f61a88dfc9cb73c0c0e48ef89c3302a470c4e57957a09145794dbf868e15346df4e5382963b82725c8450ea1391e103833281b303641074e4386a20df271fcd0d03d6347271ec06b02753796193820e9b0737947814663852a198a679c55b19e523a64748d829c730d1c86187a124a938be8438e2b9c3a07640eb8f269c4f163c30a4793868e1e4c861428d851a0cca710c0e71f8938768328f0303c6411a70cc77b0b05385603492929c2301ac0a04e0d807a083a6fecdfd011538261b5837c9c0b08d411785eb1c0301b43ef4dfda47e51ba6fcc63b0cce19ac6198d758e9235d26fac013019537ce1e585fe9be312cc83b4def8ada29da6f6c3510622031c14a820e9bd7478c8634d338ab634ca6f4c0931e21379e9f29109037e01dc2784de59df2073c7934dc784da35c411487491b8d37861af82e706ed2f1617a82e71789374e13782a09ba30cec3a84dcd8d8a1f9a10fc21f0eb5371e136822906de1d2c6754ccf8bce1c42552d1d1154a11746674d0b8ade4e82429cd0b10a5370e0f983730cda14d46b385ef21d936fe3a990e70b0536ee3a581f7066535c61a881a10d920a82188c0c71ae1087e188821f056536e641d87529b5315341a38da902d936ce40893891a5d36be08f94029b53439c40a47758d2a1c543ba4da380ee070a6cfc119023e00926cdc51b02ed365e05787f11a4d34be2a48d2e9b27162c9224d8f873235026c5c32706320cb46b24d87882210d42074d7f84e21a8a3bac77525b935ee15082a3009606a26bccd411ad20eb26bbc6c90e6135d61a890c521be09c42d346cf80da1b3a6b8c55f02ed35be09194129adb19b43494d699a820024021910f08212e7612d82551739359e1188d5f0469359686f90570665358e03a840e9abf01cc3ef4d5b8c221a4a6abc2710665354e1c1838508111c362c7858b0e19353e7e0871f1f8d353686382de9a9301241d64d458d3a169a6a0c413081201bc8874d3d80da06fa69cc1f306a2000c867820e997f031c0c24aa5997e031c5524d37850e0cca699c12302ed19c633885a69a5f02c4693c45d279d343e24f84c69a171df41bb4d07902a043435284cc9a071e642b54cf386a2048c063817699df20242a690e7213933ae2d38ce903760b5a674c6ef0df2169a619c6670cd6169a617c5d324f930ae39f915e861f0f441874b9781ea2e5a612c3dd232d305e01d923c982b16d49854ba183aa479a0e2c3e3038929de1b393c28e83156c3a041878b56061a0aec5b302b927ce12489f293fb1794a3249f1867e4e7a4f6c0652341269601d9050933b00e4924474380be4b9230fc7430c3d1ec61a187b08f470d943d14583868e160a4abc03b264924a60339370906715149e248178bc6205a417c3e9242d139e2f484e6904f075494f444b8b8a112a411c3851a0d20860278f948fcf15849fb47bd880a4b8a1e3c07b078d1ee602791d48f67) (ReplayFast.packedGroup 6 0x448403681c30766408c1088fa700ca111482840b78bba46ca019c4d3259241ec26b9023224201ac83281c91a764132002c72b0e4e422c83b85b109d23da46f8948d2926420c210838f0fc21ddc3ee878b0fb219e407d80351c6a38dc2f08033209a4dd480781ff20ca02dc13d800523f24222274c72b2926420ca46872720ee37c4845817f209a00ec8c687e10eee16c44d284e9292a066a274d08b02fe413401d918d0fc21ddc3ec86790bc206547ee906504f642243c891f920f6018c96484e9264509ee310868b123e09ec8ea49a5934a52560e48fdd20c9524e2db85e1080e52463488616a91b1cac83b85e107965232a47d097079e4282991d0392046404c01d9322833b00ec0ce4df19be2422a047c03f011d214e42993c6a91b0f3c1f48f11254641eaa45c54f098d52260e58efc8a3f14b428f84c6a90f15c49d754858a9e131ca40c5250afd325e64b8a2f08d228d264bc47708e2325aa21c569288551f62ab84c6945311d423d8a28a3cf00548f3547782a23c7c9348eeea737153c9cd54738aaa05da953c54f217d49c6a0c864b0e9649c2942c26b250946a62f183c09cff18242044dfd82c20a1c2908e7e9a17152c6fe430f80b60c3a5cbc061172d05761b38d0a806f00dc0ae49fd8b7227f2273c07909cd1eb603387aca0a303bc9534587a352161a2edc0670bb52e5629f8b9486730ce4828546f8df613aaa36c5090a062f72a35c50b15b951a600d8128a8cf07ac0f481dd1de9519618a82d8a8c30cec6dc545f8bda1c42955c18d25554146828816ea8bb15a42b28b78a8b71e643d354598b8a0eb2a2bc569139d515603b85f2a8a7439c408545180ee3efa4fbc9f713c93ac607880ed01ea3ac2a27c0fd01f63a82a26c01300120322a25c5f10b4d352621e8d48a893275c17b89e293d314244f45447a24213aaa22c1e7039a41aa73fc351052a39faa21c5d90af127de127825b13ed510602c916ca87f006c00680cca87b041409454398392077c77e543786c230aa699c3531a6509be250826ea83721c4234886e9c7f38fc0f481ed1c514f964088af88d8f4f94363825b283550d629f853b13111b1e36389b0a863170c3294a338a7a14ec51953d5a7aa26caa17c5b90b7a0a82a16c5bb0755324637286e9192150ae75580fb1e11509e473825511e5509628189c29bdb37b4a1281d503d63beaa12cded1dfe074478553438b1e4d0aa11c6370c7a0eb2a10c9b313321ec44df52ed815e296a488c25504922442137c26f25d94dce2e19372a83b162ca344371a5160dc4184541b9366093c9f24a398a7e14f451c5415824a022a14ec82109920a74263476da832194a1b8c3710ed93bc62e083a49a9317046a44e2f80de4b3a69bc0b1015a2992148c2911a6d38ae7178e2b282a073c0f38ef0a82b3bcc0ed903c9973142c2848be28d8f0954554423d847a50543638cb9172550566098ba504a227eaa01c50b0a062daa9fbd40327ee092412d8aaaa80726d44dd824313614fde5738245156108f611e8ac7049226ca11ec23d04aa26d29f2cab1159a09444dd48e183aa24a2459c8c91166204447053d59022273265cc23b047e275a516c53f0a7a14ec65c49d585ea0b9c4ea49e98a0628b2363c245047627a235bc6b70d8d4f2e9e587e6a7a716fc32753c58ab245bc3aa4fa3a30e177c7d1521f8d5a487a99cc6a526714f0e19982bb045d47468e88b1ca77b171c36b51d7803600348eb4107859e041a9dbceb102aa3d1a08bc6af022e3b7a86dc06921b5038e00580e2a753002c00480e0a74315d43b54d45a1a6351429b539f8322008400b813d05bd4e763b88276820f041c9ccc69f04ed4d162b780d72689088e11182dea72b16fc36e431186ae0c429c4ce8d01151ea62ad835701821ea25bdcb7b04be2af29bbc177269a083a9b8c1cf1e414dbe925803f002a04b29b5c6fb02794da61a792c186d24b029b3c26b243d4d961a792baa6b3012c107535786761d4a10fcc29043e145c9c953498dda128c275518b8dda1bdc9e443138bda462a0f8c1f1067a0c4a9a2c66108a14cf62cb91fca6730434141533785c60a0a51ec00b14794cce0608176a65720ec9eb5327a2f21b7291cc3592471468600e801723414c961ac8332a643083c31092538b86192a90fc33f243e494a06fc01d002e037a989c6f323ed0ad617182b48863155c29b8431099d43d687a89f085030cfc088828113e148d61a39234a6230114093530f909a1f4a350c6a1094a09da985c27505ad472e1b790ec8ebf0d843af518386ca460c374813523954a3e39b928f0e714bc697880fb01fa3ae2982cfbd01e23c8a978cf7501ee3c8a975cf231ffa4b960a39032a5c7006c00680caa5af006c06551838ada460a10fc26b043d4b5692990e710654b1637d8736a587454c39b52c185fe0df295dc55928d5114620a845d08a1487e08b921ea50b04d4942421f8e7e1b9410f449f893e1c4295cc6970e114ac62a58d26a53f0d3c3aa40db8aba1d54318864301b54a4e2f185a681c70024071528da4b24952942c3650dd2472c3d1526b8b8649aa166c2cd045d365e6cb8840808f011c93ec5bd035549ee13a92798d6e470a937c7330b721cda935c041035549862dc86150b2e1b5a92fd1b70a5a45d292cc7a1108a435a92ac54d13e1494e19f8547022e05b2924c54d022e)) (q (ReplayFast.packedGroup 6 0x24760208295242e04b2481d247081d23d674d8e51294a36da476c04b265921de1c88e868cc73a1c38a8e9a87232474476866310ee14a41d7852f0dc213ac26a922b0fca43fc47a8391105e055470f932f1b310e4633188ed0a520ebc48e852f0dc213ac43b85bd1956135447a922b0fca43fc0a28e491c620e4499784b51b6123d638e81e918090e460178391083e4b3a43bc5bd0e961d240c586110c12169c29483af0a5e1b8427584d51316240c12f887691db247433185bd0e961d240c589310c2218242d38329002249f418e832511da1cac1be8e4d224223d470681d31bf539360ac93229c1b07a447ac85f120e098447a48ed91da1f7c17e81591c6523b619783251c2e074c42f89071c1a093411888ec9263198c0a28931075e1d2429487470a5e39342f0919f295637fa498c52f0a4216f465584c70cc60ebc0a2874b065e1d2429483250e8e062c74f85e1233e169c30a868f046224c470994ab83a6524a498c4b310ea2404122893099571d243a2934d20ae1b5264ece8b269a36b248ec663193a16f448e81450e960cbc3a48325031632ac47c85a70bca08c4a538e1a995732ac2f281d31c3532ae2de81450e961d240c585a7010221ba64ec5bd123a3a5264ccc990cba19846554c99993a196c64c54a784322e9a331c6631a592ede30485a6828b0f2c0a28bb7227652b2967c74b0e8a1a443254bb7828a2edc1e594a726764b3aa54c5330a4205fc21f54a7828a2edc96794a9294e4cbc9a68145176e0f2c93985e1295e10dca5587330c3552bea578d1507de3952a54d4a7079652a430d817f295552be1ee83d51a3152b65db92cea95714cc290864110421a4421f54a9828a2edca54900b259d52a6290852f0e1d529ea538145176e34741ee8e58a94f2edc0a283f307b634525dbc3cb294e38bc5db5495a896062c2e491431c1620840e99494a94f0fcca5354978e261c6c38a8e1f292e39225dbd4a91a22512c68e83ed176e34628abcd211a120cbc192823103aa455aa54c3e7294f3a1ca25c18b0b7a4a4a8abc2191745450e3a58749070a512a3c4c74b0e8a4624325820d083e33d401a8d12816b1d243a385ef0e0d025e07e83f124e617a470785290706062c2e485210e9614cc19883131c2e013c38c915710361e240a781551b7a36440808079052a049c8a187b902ce05c404b81ff1a7e00a405a509d8e921d1c84e54a587a24b72a4bc7490e8a525a04cc74b0e8a19fc34380991a31528e38f9176a9431d2c3a28d5d041a4622a4fd2730b920e0c3a58533066214a4290818b0bf616aca4f8e6107e21a1c18986010e323a5a9b1c71f1c9117ee2fd83f126c517ee3a58533066214a42908e551ce60c4c2f48e751ce21c5434185faa93f16ac7398bb71cc14ef62d687490e8a0a5c2e386dd277a12a4389839521e6403aa4ec5fd245e1ddaa4dc77f05ba461440f80b70c02134c389870aa933174c3a487450e8e1dfc16e9185103e02dc073867f0c0217f438986e70b563a5ca4bc29727795256a4a820d1aa1525693985e91cfa07fc02c80f7125e2edc3428e6ca9271d243a387070e12134c1559200a91f1dc49b6548d8dc63a7a900d201016d4a4e3a58749070a4a4a71dc74b0a660cc429485211c9a38ec1c28312a8ef00a40158d34a79b01c43d64c4182ae33f261fcc410cb230fa706c7471c194dd672883d31a594c8e0a78dc0a59f4b3c68883dd1c754b3e1e783e91a2930be02f8c2ea56f1c643928e328f6f09943db87bb0cf2207449485fb0b56384a940ce0700ce3952939c74b0e92062c1c185c90b4d494630091570d0e331473851d58e961d1c8ea8dfb1c3e174c93a92811c5a19fc0c951d5870a1d2c2998749066214a4290818b0b860c4c2d385cb0bd247547228e4d0e36455a8eac5ad24ea17fc38d8e8ea36716b42d58e48a18b01b4967508b8b8a4a9a3fac7f50f421ec2828c3011c1141362378b94a01f174c2ff42cd864e0b327eec65b18553b861a28b949c3b16dc2f086169be30d542a993cc9a3f0db43b4483186a243146dd867689d313a44188f1e934b1a1449740c5800a03144d2804d008633fe0ac81571dc1075e70e81d703963be24d2c0c5001217841e589a5225a0f161e290a107c2424a4d2c5b70bc20f2ca48483187d2424a062c3cb000a0514062815928ee00123f0c1511ddd031627483d507ba031479144e9879e0f7478c43c5875e0f54a4741458796024a002c72b000a05142748f11078a41ec1ea80b9210513a61e583dd20f649a427447dd855619e490941458e5600140a28f110f0f101404941458e5613a4002872b028a41ec1fb92688e871bec09d41458e56448483280050e561e1c3bf8679230a02dc26985dd0e56074c3a19213125205147d3478780b61e1c3f587dd21064cd47b4802903a649ca3eec0b709a64adc7d3807102aa3efc7f647878bba1ed43c388311f4d1e2e0168cfe8f0f01c43da81d302aa484c7f6827b8556446a002c72b000a3c4413d80f701e23da47d3809b029e4364811427b8e5641dc393908b000a3c4441787e10f0e00bca46827b0eef01640e9808889d3053c811427ba0ca053c890902280673c440aa8fec800b52343958727211641dc2d88df10bc2524c84184e91ed210841c787d90fba46144008005006609ec83d806f24a109ee07d80350842347c84480b720ca) (q (ReplayFast.packedGroup 6 0x40bf85c300a6351c8a18e3b03fe37fca4b81d501f608648d140018b9a009c34081450b5a0ae42fc881b21fe483c3eb800112064d342d84001828a173401386810b5a0ae42fc881b21fe483c0c5918d000205fc2e1914300ae34fa15cc385004e1154a54874903161c4c498871f0e323a5c2c282b900a51e261c2802708aa52a40a2874b065e1d2419285210a5e062c720817f0b8635448a185a70842382c2f48e7d0462086461d8ba9077207446238e2909f21e242638c4491eb01bc69d4877a18e3722412c71f0e4a38c23c4c7490e8a23d23bac0410cae05141978325218a4a547018d7304720884574466380de2092013c0271cf1197e1088219184634220dbc1591c6d00d601c8e68804f00e473481450e961d240c583852896009c720817f0b8635448a185a7006a382c2e585e91cfa08641c981b71a390e4e0e980f700b24c5c3bb4027870a1d2c3a4818b004e0e462f485c30b4d0e3e8c690f32945009e0c58027071e170c8a1438f83aa07b468481b787fa38ba013c38f036e05143a58745004e05fc8c4937300a63554690848901ee2762013c14524ea206c87f814527b2014c0138d22871f00e40a2832f064a062c72285c3228638ec6ff8231292e08648938ba700b20ff468841b7870a05143a58533066214a4290818b036e49d40bf85c31aaa450c18980351c1e475474793bd030e3a2a0dbc81b21fe05140db817f1aaa00d43eb918d193906de40d90ff0b5a051434181b717c20ff42e185850f12107c0178392857317b49e441b7903219e40db83850e92062c2f893c8836f0cbc1928231028a386c10c846b174e0ff469640538e961d14a18403991fa0ae4a548053007216f43a587450d16192a01cce5110ee0ae4a54858500a6394415c94a9028a06dc0bf8d51007234c41c883b3071e07b44808d08871f07541c840398b5a0ebc22286a7192a1f9420690ff1a260e3c01c84a91b6e35840b88e56836f394433f8145036e3a1c2e885ad18c906de15c94a90b86014c1c8865f1c36074c70d839103aa34743898391028a07540e88e29012a23b474086631b4a06dc741465f8e920ecca3d896b088a3612029ce95057252a402985858e961d149294053857252a472883af120e110c1c881450e961d2429087450a5e062c33f817f0b86194c0ff858500a64f244ad896b081a10840f58d4311da0254267865f1ab212e44bb40539ca2110c0bf82b929521d2c3a285c30ca607fc2c28391028a1664029842103d607b40ea8d4319ea34fc4768095008217bc32f8d590356357413c877480a73944221817f057252a43a587450b86194c0ff85850b5a0e441d78145192a1034485839321fe014a2c2cd5101f61612485c5c302fe00e401a8d3514f623b40f58d4280a7110c2ea81450fca0ed40298d3a920f16f4221874b0e8a192c2de81450e961d240c5867f10ee32c464a896b0c0e169a480c04110791a9e0308445255d0e461c88e508b8f171c4838bb71815171e30886071216169a1c8c2b91cf21a9c08682b9075e05143a587490316415c48e85c7126212d45ee890107212476353810d20ae0ae41d78145123a17d420484b517b92476353810d20ae0ae4a548145123a240c25c8bdd120229ee3a587490e8a062c0bf85c31aa2169c303864a923b043418e8521015210840bb8beb022629ea353c5210a5e36dc9a684c70d4d240e0bf8d588d4f1a9c47ec2b91cf11a9e3538877884205fc6b046a7857252a45f582b9295223f40a28bd9075e1d2c3a485290a5e062c20485bd0b4e18242f08bef09d613dc5f6465f884216c60bf8d34872339fc2d3430f8c22354a15cc1450b6221dc2e882b9269a24c43898391061e45dc948881919fa461402085d119550e4615c934d1b320e440a58dc487230ae49a68d99248e055468842b990ee17442d88391075e05148d9865f26c617fc40c918501ba3714353924705723442353c52f0a42131c0a2890317b9197e2978521098e21dc2e885b107220ebc0a2830f0d4e2fdc5ee840f0082247432f88370e3e20649489185195703748638d888cbf17446d887d70fb2461432f4bf7896612d4692891d1b611a9e43b85b1061e17440a286a7096638c46928725248e45dc6ea8819230a0372353c8770a5e148426385b107220ebc0a28bdd081e491c1d785290a5e13b45fb84d71b821c9439c8bfc8b630e4474385b1075e1d2429487470a5e1a9c389871f0e3224c46928e9703b6467c70949318b8e32aa353c5b10d4e07b468846a7872216c43a487451c7e1a9c47ac5c7269a0a5c82b86dc8d4f0e442d883af081e174471f85ad028a1d24290852f098e170c47681ed1a4a33f425981d525ba257468490ff28f6206c9188d208b630e4402085b1269a025435388f503d6365247ac5b1012a055c71b46a79c52431c0a88dce8b630e44290852f098e16c435388f5248e373a47ac1511c511a9e48e8da5248e052c6e7465f81ba431c6ea45b18b62197c35381450ba203743f290ff0a5e1484263891d11e91a9e0ea81511bf5197e2d8924703aa36f22eec4d51c2d16c60368d3a836f39042d8898b1c16019c2ee8189070214843a287470a5e043425c92dd099e1f6433c9185126202dc8da85e709a639f438582ab036e198432f8cdb0d4e33724c5c7490e8e17bc164870892631d243a387070e12134c16480b71c15) (ReplayFast.packedGroup 6 0x14bc93980390bde13ac4108035268e1d2c1c1874923561904343804f013207f4669821303d638b404a88ed1d1612dc6d6421380560264013c443004d07f60c384431cca136443b40998a5200042e4802b09e614bc93980390bde13ac4108035268e1d2c1c18749235619043438cc90132061e72e84d51d1d026601a80010b9200ac279934724e600e42f785290a5e13ac34388210c8233243a38cd11986107c0a28099042206ec63f86e9294203ec27b81fc8133313c1228a3e807300049a385c9005613cc01a85f524e62084197832500721a1c11885f30c82061c37087450e8e303c5f98baf0132198437b910318161c7c74541878002208401a93470072190434385c9005613cc0ea81891c06383c04a88ed0886384c3ba8d9081331cec3a2874717f6303c6068bf3175e300c2a2856f0cc20d9c24d8e5d19da1d8422087cc807314a400085c9005613cc29792730bce13ac9a380350bea208401c818701324d3447688250e6a1a1c0c48641181500e629480010b9200ac279852f24e6179c2759347006a00e441041878a5200042e4802b09e614bc2759347006a2084192832b096212dc0c3809505ae19043a287470d0e06246018bc7181e30343d190e50e9d06260ea81eb1bf502666ce8db5013236420c3ce611d2e384c04cc6410d0e13540ea8c028073190401c40978d2a481c8e086b280731a1c5fd8cd303aa177470140358056000493985c910420e0c29485210a5e23d401a84051cb205fc6a880fb007202544768e81099636949a384b70c82025c04c85e71d0613ac26a8a468133382c1978325046239f4342821918a5025e72c874b0e9214a429791ab0bde39f474184eb0886135466040398056000401a840511ea3964939900b0b9220841c181450e961d24294852f1c5200e470591ab0bde39f474184eb0d0a110c38e84d51992332c3209149268d00e60e891bb0f223a0c2f38e7c806b024c015c0010b9202640c388ed031200e4a4a800124e6172c0a28e591b3a05fc2ef85e50056352c72e80351c0500e60c480010b92061c476900b052e026422a92730b9620840ff8383028a1d2c3a4818b012e39846ce817f0b5600ac6a580fd03da1a1c01c85fb1c0620748d587bb1cba0994a1d8147042235cc6e482c727b9025e0c580010b92450c0c4818703da025c00092730d0e402c0c4818b0b92450c0f680fd0a520e0c290874b0a660cc41898187052e026422a85cb028a0164174808905ba207ca4f41898002402c0c38297013220840ff92730b9205140c58d151a4a05fca2591430bd233d468e8d090d0e348407d871f03aa197c8d141878132000493985c907061d2c29983310a520c94290832b0316061c68a8d0d2896450c18985e91a3a342416b8d29055e455a0c3c099000249cc0c385f11cd1061e07e8099000220840ff9273030e525472c8e231c06177c0f48059134a39720c3c099000249cc2e581450bea38fc0bf81871a96388c70180290d0e0e4c02c916d043239942f38e5c830f17d407e800124e6172c41081ff0b92013c1c181450e9614cc1988529064a1484195818b062617a416b8687072206240c38e2d006a37ea0c3c1871c2e1c6c928881d0f762754134418780b245b44978e8e81330ebc22a800124e6402c2e483830e961d24290852f013217948d58d2d08224cec0c38e3f052e015a0c3c001104244ec3208145030e1a1c5f041879cfa05fc4f58d508133000493985c9030e084c04c86851a3a177c6904213830e19fc0009273028a03f43438685042639f470782b90bc205fc1c08e8f00523092109c00124e6172c0a287470bbe382c0bf8d51005247a41c94187828a00049398187095e0ebc22a85cb10421d1c10985df0bce382c0bf81891aa20e4c10880e70c82104489d421389b6382c10981e91bf64cbc0aa8d9089b703f400092730b9220840a2874b0e92062c0e987911cfa05fc2f083811d1e00a42ed85c7227619045f044af865e0c946848d1d0bbe08c46908443043230f43038c4e830f05140c384af1a1234840ea8790895f17d41d7800124e617cc0a2874700b607b410984af01fa0224014817f070112be3bf87dd29350e063c88d548427383c0bf89eb1a7d061e2fa800124e6179c0c381ed0426385c0bf80fd03123092109c00103da49cc2f382e9028a03f4109877685d317d40bf81888427000493985e7104207fc0a2877f0f060b7433c91850f76207c9098929016e09a4300821105d21b9ca4c8e32831300042e48145005251dc4768390830f000493985e70cae0e042e5900b04f220840ff85c9028a1cec6738d091a5205fc0c481d500ce33d48b680fb1a1a0a5c4768d2519fa1a5438a81870b561edc40d8819042620b42c491850d621acc05b91b50a8a12bc26d84410c3e146247ec819230a481a3bac4b71985009e000877507f2013c22380268eeb38bc3ba47898d961ce22d8c529064a1d1c195852f218e0b542c2c4ed0e150e466a88d3f1aba51046a142b983a6383a0e2c4d51805015e47684ca80a7031c0be403983b6174c07e8687293900d610c8392800300e4000944b1cd100060008034804f20f46b940018f1200040298385004e1154a54874b0e92062c0bf85c30b0a450c2d3867f0b9617a46aa8e0f03aa0712029c3850e961d240c583911c8900060138455295200e40a2818b0d02)))) (q (q (ReplayFast.packedGroup 6 0x12c42d185dd06260d1c2a6898312da15942bc880f0f3215ac43a41858d6612c42d185dd06260ba42a68389030a2054421877b0fe635fc08691b713061a562b28578830b1a5417484890d66168c2ee83130a9a1a9436a898312ee261485d880f0f3235fc2a681670706055c4f8818520ee0c0449e46d58aae4822359c4b10b461774189854d25aa16c42b2857928b6203a258c5630bba153428d86b30bba0c4c1c183890b624b544c184b124111a562ee86948acb0e141c485650ace15a44bc87ff1301168e2ee85a30d29197e2b389768b471774189865f0a9a0e0c7278e510b46434c2b186b38af21ac6426880e8b471774189865f05d215343a685910b460e0c35886b30aae122436a8987132225f484d84b7217643ec6bf46b39102059c0088383003e032c4b980af1ed91ac62ee83130a16197a189c6950afa0c4a34ac383212d197e4c7854d0e9a16442d1838310f216c40d092d5100e1b5c4c18843099a1dec0868d7e8727121c1c945dd8bba0ba230fc8710c0311944b545fb8ace25f22eec4550bb70e0c1c2840b0b8f0064008808a872715441c945b190f2068449f45898a1613ec4c645198f3220ec6838d7e895f216c23288cc888311944ad42e9895e258c2a6838507120ba422085790ac615942b4896112d213ac379850b12c911061a38383101e1e6441d8d7f102a043435284cd08810ba6257896308aa256c22c895905d2140c4ae44f78962131a279d0e71861126e1c183890a9e126c258c4db099112be1c18389095e25642a884b112ba131c88984db8d4a04346d444b18aa20e4c1c08312895f21bc1a3816700220e0c00f841f015e15ac06587a1108a2054352849b12ba0e047b6449b87060e24a4544419d3a25721c9c387070610fc1c8c0a91b7d0e0625984b51b510c4e1c18e4f1ca215ec86942e9870e0e0c1c48557098e10fc35280a91c950b062448d5285731cb436b42af8b9e0f9c2d68719208909a6160929684cf162c2ca864e84cb04540888a7c83fb2ee40898a7883d7016c01687a4838b16bc2fe4189893a419c9d74145868a14fc3a9409789924eec265405780760e5201ac553253d009e02780011046507a000c52f0a521d243a5814500020e0c41085c924e6009c01a80570312389404b84a9268e07f473681eb04ca17c48d585ef1caa39c43208e7509d61a0c0e2426584ca13cc0ac8d1884cb381c0f58e55250246ec8938e750bce39c20fec035004e00040c48e2524e60514a2585e10bca395473a903f1c0d025e01a80270312389400092730a520c94195852f012e39b4a2585e10bca13ac16b815102ae372c0ac8da104ce346204bc035004e06247128097269a055c6d04097806a009c0c48e25000249cc2e581451ce6025c0f58720812f009c01a8145000249cc805827900ae39cc2d580971ce2206c41686b30d2a39d42f685ef1caa44dc703418980ae009c01a8001201609e493985c910420514290852f052e23b473984cb1b424d1c25b8311031239b42d580971ce21a0c32082e10e8a07f418082fd19b22a846478c81068e4c3c92240978bd217ac2f38e552502025c73a41fd99ae2ff434181d51ce217ac7034189804e00d4000900b052e39cc2e488ed1b4212dc290852f09964cec02b92730e8e177c3038609106a39c202bc027006a0004939900b0312389414b8e730e3e1c5c02b41898e3a1c9402bce750bc239b201ac18900ae00d49a681591881076626b8dde80af00048058035052e4d346ca8057031302e4000405782aa343201ac001006a172447685210a5e132c02b4035800200d402bc435268d00d60009273201609e40a284a90072100c20083f5006a34347148e311c461c7c2d5805b012e38cc2f385ef1c5a449c6fd4035800200e41fa840108060c74805832b05460474939814500ae179c2f78035104a05646928d151a4234242d5815103b20c6c68093cd19f1015e000803907ea1004201900b0a5214bc8a484eb006a4adc71f8c0502b234a426a8d14807338dc04981591a5900d60ac8d1c8057024c6964027806a00049398057007217bc0c48057006a17d4013800120161d1c0fe803900561e243854213979a0b9c5df402b80ae000493980390bde1be42f6802b009e16c20fec00124e600e42f785e70bda015c01a814503fa1c946fd8e230f2238b20fec00124e600e437b8213004d00e602b8027006a17d4000927320160514294852f229200e40fe92b7180a2f8c1dc84ea83fb00e40138001201600d42fa8057229249cc0a285290a5e4adc0c485f109d632946658397197611745284187868e4304618403980ae00d4000927304ca09a401c826500ae00d400085c90316061a01cc4d303fa00e20c3c18722860622134c5eb0311099601a8057256e009c000900b0bea4524109c455028a14a42908be3072e2fbc2bf8bf508b2302202bc027005600042e485210a5e025402b41fd8056000404cc3f9259500e632b84d3004e00d42fa802b000249cc80581450be600e40bf80991cca1c6426c8dc9229e195c1978325046a35cc69e821d058e4524628409989a6135c26a8dd71aba3a648a78d808073134c0158443088e39946b984d9229e3722013c0350056000441092730b920e0c3a587490a5214bc2799347007246ac2f786870c8213ac04c8bf31806009c0c340998a5200042e4802b09e6) (ReplayFast.packedGroup 6 0x1ffc249434581a20c4c1a28495070e4d941a285990b220e1400c80110706022c30a840e870f14641a2c0d109121c82187cd83039a079c83741dda39207740f081c920bd03461a280d10626235c1c383830b3e10fc8ba84410abe157418787348b3f1dd41a2c59f0b220d14274864d0626235c285850312ca4d944ae4441870e0e0c344843e86870d0c74e434589d20c4c46b881d01a218f448c896912ce15a429f834510de1d4c42187f30a7e11042bc40d18626235c2ed887d0bb6167c2c8864f0ca61ffc2748011003e03443bb8f7485830b042cf87450b22194a160c16d0626235c16084e9064a14841c18387087e1dd43a389690e8a256c4b3853f12320d143a9883918520574495832f10f11dd61c28019070648fc20545198b3e164432642c18e8a167c2c8864d0a320b02226c3670cc2035c7ae42c1870a05b427482c112b636142268e6885831dd43a2859f0b220b04329477589d20cbc192816d00460064008801f0eea101c28c8235255600040b683851b0a34b46fb8e691d2a386c0e6831a8eeb115427487450e8e24644b389690626235c2b48ee0889b113474a460187ae0fc47894589916e035c42d43d1a87241521c9c1df0392078477f416d82da0e2618988d682df40f40e98ef282db195c0b688570c0205bc41a94370cae05b442b860107120e4c0b78835129e22542b48c2b0af20c3447a416f82da05bc432887682df0e2432b88570c0205ba1c9c8710eea21b21c4c39307120dac1e886011cf215dca4188570ad205b432b8019003e162407087ff069a21dc7048579121645ec44448658ffe0e22300c16d0c022194438460182da11c4300487da83611c423b895890af0e2440e88e48f770d243dd47758a7a50da257c36518550f46346838887270e2440e859f0b3219f20b6c4af083e0e2433f8385070e0e0c0b6868b0abe0e4c21f9097214242a448385d1113605fc82a439387121a2c244839310b623140c2c38507060f420b7cc2b06c223020b6c3890c7a12bc1c4881d0cae0e1c1c188ab0ad2061442b8541185615e4186880f0f3205bc0b680a9087e155c3ba4857871220744558569095e195c454853f185615e418685c79b72203a0c2c389103a12bc32b859f0b320e141c1868f091219f4440818510ae225c1c983d181063c641e88f1e830b22ac2b485770a8206146158579110a259c1868365101e50244a487991246171ca41822910fa05b244dc5ad00760784986430f8a020c3c44d43d187a23c9a344c59f0b221a24327490b869a05842cc8019064e4f0c7444907870a0e0c84b90a107a242a2481d3ff27f9240618693d691eb340c40745fb8af214042fd48ab932e061445543898b3e16641c48672919315a44724889901e20ec45946898aba19322c4c8350ad230ac2bc830d101e216c4448d0311910e2618988d70d120e141c485890aea13ac18988d70d120e140118019071216242768703027523a619b82ef248922f61a48872915f0444135828103923f32344c577030615dc0be802300320db49f7813d10b600441a692c1117a1a2404588af01023bba469c26d2331229664b846f145122861ef8f14913b11642bc489b914a06144ca4881913a06144bf487d8222250240ec019003e216c07092f5115e207412288b6903b0db43368535103a08cc9118319210d21e628c823490ef14fc29e897490eb1ffc0be487386020df230fc61f08e2219622c8872906b150429e889a905b1ffc457882d10ca091c43e482d84be236a3ffc35b0ac21ffc0bb80190e42492c1c2838308161a44a3a482588b610549c1482385de0dda410c45b279d2076336823484fb3d147a1827d0ea11ffe008801f0fbb18f431f80cc8f9b0d6c0bb47bb85f64c1a3d2c3490f491ede2ae91388f4b09b417d82a28f230cec6f0477b84da0bec3bcc36905a91dde44b8959016624623bac1850226262239ac989030a22822e3c3cb070a39a41c18019002202349ba44f788e215e2189c72109ee171c189809110bd0c4e3ba83130e69171e3ba85c70eee101c39a87750eee121c00c8779062643c447443138e8a0c4a3bcc7450022471418947778b8e16642c886168eeb13a42ed88c48ec3154c3a7c5730afd1cd627488c509d2176c2cf85910c96121c46245c787060e1439085c7081d1c8627488c48e3b15c4275471b8dba1ce236ac57109d91ace1b5919284c7465413146b18aa61a562b8857e8a33006400f80e089d314642744689826a234a2eec3dd07e60fa484745b18aea14da2d1c3cf07b63c5a274c383070a13a21e2c3e71e390c4e1c383890b4506160c2911706260e142d883c5079e399a2d8c313070a0f3c73443c5870a0e1c1c18389078a168e2be857b0a6d0c4e1c28383062611541e2456587d6396a279c4f31afd14661e583928937514c3d8439380320044046438186924142174c7790d11061628c81850936260c96a85b0830b06141c082e90726126c4b6923510e913de1c2801900220e0c246808b0815126e24d84f70a3216c413c887902ce008c00c80110706007c2ab896f1bf21e8442288150d4a049c26644f787060e2427b45198d6217742a685790ace12c4285897c8963158c2b244258a2a15e20c2c5a30bba0c4c1a3854d004600640088383003e12c40c286b30a32203c34a897b12de21e420a856b015e1092359c1850d66)) (q (ReplayFast.packedGroup 6 0x162600893c88b0b00446754581802230ca274c01119d1133e0089416896f0044a0744b1802218e2241c0112231110600891bc878f00448d54389802245ba19cc011101504c6008813085b300442d340258022009213dd12d0b2a10720ecc5750de61d920e2c3d709061a9a0dfc2fd228d06d602183a68367479416c81be835f040494140dd8a521d1c297909d0b0903163a485210e8a14bc36b86550b8a132205ccb4714c62bfc96a8b3c816f179470040b580b21e2a047c54d0671015e45688b5047622c201cc1c903be342201bc0370072315432c8c568073198432e8ce2806f3334626865b199100ae64c8c3f1879007e0008df7007202e4734802b1d0e00dc0478db7016a39442da83cf133a1f648c2801f1c36019c05b920709a6031402b8e9e803f00e405c8e6900563a1c01b808f1b6e00046fb80b51ca216d41e7899d0fb246140d78d2d096a14bc29084c92422037490e8ddf003e327a0d7c2e1000237dc0e6922b1c363a7c002898a816b004405c8e6900563a1c01b80390b76186474f808f1b6e00046fb874b0e9214a429784eb09aa02d44af85a70bca386c0e68d2d008646040a58dde806f00dc05ac0b91cd20f741c48d2c80af1d243a385e10e0d00de0158e87017239a401c874700ae134c06280371c3602d45f3948d17c5031639584d51d3d00de008802b1d0e031474a85df00ae134c05c8e69007200046fb874b0e921d143a388f717ca2f9c8f585a71d3616a42dd8e51006e1ebc90982ab0dd21c4474f40c58cae06bc19783250462529a02bc02b1d0e02e4734803917be015c74a85d5018a1fac3da80dd1c36019c0d9874717ce19845ed40dd8a5214bc90884ec818b02dc1db8e1b00ca48446ef4057802200ac743874b0e92177c47b85b70b4d00de01d90ff226a015c357819a805702e473485290a5e0f6c01b8e9f09d613540158bde806f00e40008df7006e073c0f38e1b243a34b201bc0c51d2a02e473483db00721d1c01b898b1c36524c2c580dd0e160aac16581d92401037605c8e6907b600046fb85d10a5214bc26984ed016e458c0e2802d1a5900de1ed85d1000237dc2d787130e5217fc74d881b103244d48c2803701ba495c6db8ddf1b0a040416580710f5a050470d84d3243a398c69640c5817239a41ed85d1007200046fb87490a521d1c29780c51c3617ac0da919f0592487439487111a5a3a6c26981e71cc647ec41b41b580221d243a580b91cd2031470d91ab0bd606341ed85f50a5214bc74f84eb09aa1c64652872f0d6e171464f8e51096a36dc0478bde818b0f6c0008df70b5e073c03380c51d3e23f4a3840c580ce00046fb81cf07b617442d785e729261c4c80781b510320aac8c280c4838b00046fb874b0e8a1f943f49135103e204c0e281ff0cfe1932015c0011bee079c01540b9800237dc05c827b1d0e073c258427b8172023c6db8039000237dc18e8521065614bc2f191eb1d360a9c13f827b1ca2133c25c893b0b6e4a4a13dc0111b6e00046fb8e9b04fe0cac18e82a70e961d24290852f0b76169c26584b71275080e0768202817313a474f8529064a0cac29780b91ca209ec6ef84ef09b20f1c70d82df056231ec1f383e91d0e4b24696427b817213a474f827b26523a1a13dc0011bee39442da803b00721d243a285cf0e320f9c1c7929122ee3a6c6db881b053243fc02b84a9272902e627480b90be2178c743844104f60fcc69685198086460213dc4e9017217c42f1844100f2386c13d85811a59110674f8e870e32386c2948325065614bc6ef84ef05be13641588c850296110439740b989d23a7c0008df70a5214bc28c8e870b5e02e4a3888190cf216246ef84ef23de0f1c70d458989d2146405c803900f21604696827b0982386a13dc0011bee3a7c74385af28e2206433c85cf00b20554943827b1b6d160603c925c8173146474383f307da34b405c8e788a331d2c3a485bb065244b227bc14f1a5913a62f684e9254634b2274d269029e377a258d1231c3511069668db6836f06dc696438987aa0f3c73c80b91ca103162f387490e8e20a438884d3076e0f6c0628e86870f162c383408f800237dc0ef81c91a5a023c70d438588ca42e2114c00304510cde1938319053d080e0f082030c49099613282f305de2f5a132cbb505ee2eea0fec26503f905b600691e080230e242bb80110305034619b8822803f137474f40198ae61d92008c0d1002205b400c801f01c247341c288db116e160446643858b122332011c36900450e0e17d9146868b11ec189c3671fb90b061b590ec81a30344160831311ae2074008864111920d144068c29002205b400c801f01c2473447288cd02ba22da1a2c61f0af10b06008831311ae190443b41858ad213da068c31310e90046189801102f9008e17d931c8023061418987ff068a034421c818500220b04011834d0ac205dc09687e7105a0a647044185830a22cc42187f307060c4c46b82c1286a034422a84b10af1061628c838305820d34068859900460064008855f0912023421c869102ee4b0409690510602447c6f688f9030a217a1c1c31311ae1464160943501a211542748383101e20ec1c2848911650e1648c896712ca43744ae43838af217ec32f434589260342160c34507060584160855b21a60c4c46b80d110ee158c22a88890af10e0e1a280d10626) (q (ReplayFast.packedGroup 6 0x1694430414982de07240ef8efa822f20cc02b40218e8a1f341ac80211116437a010c1170f9a16842cd818d002e008400e820106f20dac1b4863f10f6192406f8675245a04ec3a18219111a40dc0a490028e870dac45a4117822e08041b687428f9b015c100474390ee05f22d2d42704b6094448b42018306045e10088770f9a220431f811706de244208bc8810c7a18fc3ee87cd022e16942c989108b4b166c2d2870911c61d0c46e88b1118e1b940588f7a8e871d0c1ba8943122a02c41848f68911b063483290891f4e088445a4881912e1f361008179117d080644087cd0401222e04888ac8f9b220443d9263112618f44a6863f122e1ec43ce87f10a961f3469389508f9b1f34446488786de0b7a442c68d0465045e6f881168403063c0c5887b04020d64107487b831e062c1a7820f00ad21d60c8818b06a20a7a3a1c2f70e8521ce9ef857e8f9b02b4057891a838b11140e2474385ce251a39dc5730ecd164e2b993ec866b0d4ca39427d8ac21f32100c2010e86218412b887a840321ac4a98259122d015e100836b00ad086610e82191f35080639d8201066a09f445c86ab11b909f619a85930b4a09f43a282010dae3a6a39dc27d0e8a237a100c27d040221d4473420184fa0cd408b887305fe21d439d87450e8e062c477890d121e241447883410a7e09ac1b28cf11bee08043e5910c90e709f418e837c866b09f418e887304fa0c741be827d066a09f443ac18d0316386c0e48df6866b0bec48488f10b4a1d1c2cd8709121e1b9474f427d831e064413e834f066921c620184cc866b21c4199427d8006437c13e833490db0f8c9864335869a0d2419a48678a9a48643a8433590aa220c433854d243230c213ec00321be0d341a48335001e00840c5801d01922214093887510da222c477890d0b06153408887a1108a0dec13e48758042003c093818d0316094443a80811da207247694885801e005c0454871801e005c00e8161019202aa419c18f03220d2c3bcc00306650ac617f82b081b30d2c007818f0316007406c474384aa098449042b1831a005c010819106d221c444d41178e86008400782b102f2049c0c680170316045c49d886711221de4477808b01023b5476881cb1da51de6007801706f20dec477808b1065045e3a18021001e0ac40bc8127110a005c08b82e106f20dec17f808b0ef20444419890d11fe22644784833831a063c0c8818b28520ccc01c8d8c8ef3003c00b808b0b26169436e8021024e227c42a88a7111622443578832822f164c2d288850dba00840078127002e022c08b889f111622443bc4117801e005c04581110ef2243447f8111001e005c04586af022e05647f54779831a062c178816f03923f823a1c021001e0ac40bc8127110a063400b81910e8604f445c888711be23442a688af11760bfc3bc48af831a0b8c09a88af115922ae2468d5a913706340c887788e87153c2b8849d0e8615fc45584c885630ac4467889b0ae2453444287430afe16842cd8593002e22cc89684870c9522ce2cd8017091a44b23a1c571002e00849d787430cbd22ae2cd80172279226e45c889b117d22a637482b485071a94141489b82f6226c42c826111a215cc2aa88d90afe123427e88c29137216444d88e301a21f4461488a905de008400b813d031a003c0c588ad0102022c7778f111b060c0c395939f1e560dbc26c893291530574465489b86c2238a44cc26b24910ac644c800f004212a409685930b4a221436e801711720ac44aa886b0d5e022c479883381023b7a158c8df0d5e0ac4471836110650ac60c68fe5002e008437a813b11763f5c09a82b111a21bcc80248338efa20ca44cc1151171224608981151121221644293fb06b6154c0078021025a05e40bb87dd117e216444bc26111b11f76007801d0fb922164428886911b22340588898910b2164010800f024e221445c4895890e15fa444c48d0afd22164428889015e231a444c00f002e022c44081111d46020445648858c9218f4458825911b12206007801d01921924906487d8fce00d40bd477d908a1df406848798aea4c4a43bc1610e8a0d6c86f487592260444446486f82c221ba438d36b05ad21be1b4834d21bd21b647380ad11150ad613582b490cb116c9d5485f8bc649da23ac475145e118c515447588ee11d422f8a3e90b73ac4a278ec701ee3ce242bc53f1855054e42b8ee92036054c7e9485790ae3b640a68fe690af05240a38f088b2308d42c8822e906b032c8a0482d88f611945ae4823938211644df481d8b463c4a065c0130012032a409c7350ed11c0638086fd05b1202e199869b0ea91ffe2b98d1e8fcb132c6be84c68ecb15d43b247af8ac21f9c3ba93d28f331e6441d8d7f219a1d423d6c3550ea91e363b893508cf715cc2a987690e6a1daa105c02d039a016433d9286840f081c10583328f17074c8fc477787b61c6496d92068b0b165417e826d0b2e162c2c24775a472191431982d88e6b179c31081308deb1bd43c2472180ea0f0a35bc6210bd20b62344c6110e5d19be1cd80c3087d197e2b892a88c9b16dca48409f8c46027c20e401180224f1231cc0111b3d189600886b68c3f00448c540db8022036a2ffc01122fd17ee008866e8bb700446b245a78022362a2cfc0111b8d161e00885868b3300443c64591802251ea240c0110901) (ReplayFast.packedGroup 6 0x237e3a4914a8357012c0d54185830a271412d8aba913712343a74185830a237c44d88d1938a190446848df938a2dcc12f8aba91bb000c2db834b0b4e07cc8e682c10c5e17946af82d90e9209a246dc34b2581226e4e28a6b246a2d3a432c111022631aa3fcc86511361fe4186932a91b31544243874e830b06140bc8b2e8fdb152469387ed0fe230a442089012769235e07d8f3e911f10242f68d40884f0e5c44744258162210442187f10fe6109421342b586c60ad2466d3450ff71fec0ae488188ca22023a9c34120991bc65f8819518d119b6232844c830b060c5b881850cda2ddc4668b73138a11ec1b588bd160a2d641a08567172919b60c289c50a6b2bc41268b72830b05f41a681850ea62de446b88cd27da146c29285350cda0dac37886eb1ace063ca0c850316c91d4e4e28af1048a2aea0c2cb71138a06143a98b770ad22dcc46c847b101a30a45ca830d06821d74582914506020bec467475396ee14fc3a948d98a7e15a442a8579110311ec664475395e20d145b9418591aa05f41a689c5110219045bb853f0ad22d3c0c2880d101e30a441d88d716364e4c5ba8381160a0d043a948d7a5822332440cb770a7e2714578888116b123564e288d195ae094455d48cf96ea1b9458d48cd8a162dd2465c02328a20e0a464c6f10031231e18582da918b118c77048c3823646da460c7350d6e13aa45fc5c5074922ee36587a48e631894398860b24f60b62214c4290f3922e637b86ed05b122de13582e5243d1ebe26c90908efb07dc0fa93868e031df49ab40db83b217a41ad81d901b6133c31087ae8cef1c040c6876506e617a433b40bd817a030c01248b58d4a1a22459c66903b122c66a4827d009a22be2e083ac915b15c48fb48a78d6a16021e1c3c10786162c00483a891470ea49cd489f8ee64d2ca3948918a9e15fc29286c3290a4dfc265467b8bda476a28fc3730cf50e461cb88910d4a147c1c8917488531fc4214489b8cb2119c7ae489980de48fa44bc6a5112122562a8889491272bd406b8b5c8a2705c49ac812c840b08140c8444d9102144c22641858a920612448c5571b52205408688431c324b4a447c6110912104a446c2e305ce318a445c04525ae04a2444c4351de1220e2b48b6e91030d9c23286611855157629e8184822f0db41a7855d022d21fe1809365025521ee26c84d5203121de025927c90eb0c7c87042e985d22102437d01909aa40823e6c7cd0222045454a47cd9516044c63346238b7e188c16c400f801e1f320a0c00f0281045e00781168317003c0c5418d801e063235bc00f0d6d1c0600787008e6b003c39a4775801e1dd23d7c00f0f5d19ee007867a8b0b003c2c2486b801e3512008c00f002118e600786388c4b003c312461f801e187a06dc00f01b50a1e00782868bf7003c2fd4217801e085a2ccc00f0b31162600785888b03003c2c044e9801e13a2267c00f099d12de00784b68963003c2584483801e120a415c00f10550e2600783888673003c19c4131801e04c216cc00f05b10096007802480c7018c90a424f83be3c0a02bc1d31df1003e127805703fe003a127c8ad001e093c128886a90d315c48874863a0963c340e6906083af4ff448190a907d63c8a0a4c1d702910c3e1878d83208e076c82c48618ae21d9a42ec569102521662a7888890ab14fc1c2481388f63b823eed24f288d1f361a780da8f931884349478b87ee4b32353c27327c10aee2e488ec8283156436186370c561d5439783170c0a470c16c400d801a00240a0410b858e0aec085428785fa0a1a103c001040d19be2af866e8b470f742d142b98b720ae22b2c3e30ac90b3618f82cc8d2b0b8c94246758a9e1a522ffc0590f1516d601f90c68b4f0d2c704438386d20e0a0d7c045035d10ce1eb86a6833b16d40ce418f8642063a04fc433013d16961fe929c8b4300046f1459f800234122cdc2e50f910ac601e8f9485230d5c9bb428786de17fa10dc1611c8d08660008286842f0bf42cf4215a4e640320c8c0010521063e19785a6831b15d43808768831715d41a7836d022d05be13a86a2822f204c8b340df88ca11ec5f940218a7e2b0a00ec36d27dd003e0b785a10b36063400787cd0696000c0c8801d004218fc33a886301be036610c8fc5042e41c200ec34b000606440c7818b041e0364063801d022e24dc492893910c624b41a085490ea6210c3f98179030a24d208bc5a510de000c0c8818d02f2037c1588215022e235210ac215043635aa08bc7dd048a045c47d47dd8a1621fa08bc18d048a045c48745a5800606440c6817901be22d42d288691296250c4a28367022d16960c68363118e216447188d5022f14f42d2401d81b222d40c7818b0696083c063818d003a48b406f887506f2045c70d82171b0906460c781910e8e0db419940d98fba24dc06c8883049a264a3eec18f03160d2c10780a91b7e223c42a80d9049a228a3e6c00f0fba1f32419c74526491f763ee886304b623aa3eec249048621723e6c00f124e21ac12288f28b4b11c400bc2191855003e0b7818d031e005c0c5800f06961acc8df820e801f169443588f3031a003c00b808101161f340e48f028f9b062c77c45a582de46842d2926306ae063c0c5820f018e0dbc46f88c711761e443a1c54928c21f4a2d2c02110b108061b98332830f0d840c3416f80ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22c037898492cb379c0728611145a259433e8455061a258c00bc367002d19f634987c90cf9249697a80bf11b615dc04989130f52190449280e506d6432448d89858c3e13c2492c55b093a123c42d817109924eec85f471ba4161c6a491cab9022a2ab247dc8fb1d9a03dc79f49138a06142459e48fb81e203b475c475383a23bf220dc34b12250f1e1b5834b239a1acc3a990eb21d245c41e340a783ee009420d80a68ea70dac0f99141239a005447d46479dfa07547904291877e24cca2a84f082332b145558313157d02fe97a829106022a941c085771246031c2af83111b5e04640728635017e1d4c4c284950c8e24924c5c8b90e6d26160758477077624cc208475380d6191c45c8752924b22e4499873692474bd41489129070200742bb89350926039c85580e51f7a224c4c5830d8a062bba148d2f506960c3406383110522244e0f985a70f17083c4c788ec85234bd41a592c1061a18d407283110abe031c0b085770f161ea408d8923017e244c1be873306420a42489c01d01ce18d4491864706960de46f393b1130a083c42d8327092a49e41dd8329126617ca3c5d2f5003a244a3a9c92528021ccc39b84f107f61e2c21f430d82c24bd400e834b0aee1d4c0f9836b258224d4249830d1cf21ea419993891e464bc4078837f1f7a43ac9ce49919d1a48fa4c7c5c3041d1d4e97a801d0aee24d424980e701ca42ac3a98fbc931b41b40e98f22923b05240238dec9227258c281891289a306e409c84d0861b24d497a801d123a195c516830d12c524761b581f3069647341bf90c90ee224742898d9a8d4314bc3508332861b15a461584af061a2c7c58a904d16451d4e44987531317035c4c540a7804a2404053475395f62be45718af50ea62baa4c5c65b16c526265ae866d170d261e6dd82d8930b0054035806f09e222e49cc8dba81c70304071885a93072dbc1898b689303035c5af497f84d6044499b47658c4a1d924bec20922351e3e24e878e92f711bc18949799656035c57349778812010c20849758aea4fb24b9c6930c0a16224b7c139026e02fa4b6c6c90c161ce24b5d1e301a525a62f685e108212486369892090f31274275807923ed1d96379872f0c221d921afc36106be2c92228c65708a1136e8af84db237111365808b0f089a2b8a280cb5f1716113457b4385870a14042bc4765893a15d437988790eca432c27549238dee248a4b3c3590a3a128c487875492cb165c2c586f70dba1cba4a2ca111289258e2818b6e928b25145254961949e29241898a008883140c5b440bf888202fc01241c7838e26a40888a0c92bf257c23184591469257e51f846f14612556208840b0b760eb2100c74703e608024a9cf0903a64172446c071223511de23d8477231d1e7e4aa888d12a631da280c79f0a022d5a440c88116d52576130824915e9256e5d5876a92ab22344aa4959827204dc012495585ee0bbc630495385e6317a176cbd705da2ef24a8c50b1395253e2b086f70ee9246648c90c6929b14244de494b8a06293a4a4c35702c20ccc6dd81f30cf9251e28e92fe928b294c3578a0e9287140c2858a4a8ea715a43a9488d85da22324a0c26d05bd2496a008733259a249421f493f8c8e18d416c493d9056103a220c4410049120e29f853b1499106620c8482927749f449cd00b081d24de07a80ed1ee924d623d846508e232c218dcfbd2156428418d906c80a3024c028402b81ce00ac85548f58e5e0a6439b428d80020a322ecc5690bb223d2450d0950aca228484649338c12183c16c4931a046053c788492f894613ba496c47b08ca3342495d033029e3c8a493c27b0a6d2496320849481d73c8c7de80eb1ee9248e24e8625117224861d1947c88831104963491d83e60d5c0b08513041e05dc103851d09de1bec9cc48f5870a23d248dd12326be43b248cc0c1122f00fc13e4915825a009405d827c8037006c252938692272bbc488c66d16ad240605d8900921f191436d490d84e620ca47ac55d0a0632b22cec41d0b3a165438448d583e6083a461c1bb0b11220635786a916151e3603a8024849f093c82345358aee05f406ac18501aa18fc46a421b84d2237c2c0823084130054004812c81ab23f40bc89c51102061447e85610fce16fc4e2817916f623d413e8161069e1d1447b8535018e08242d3836b10160ccc10d859101aa2434a2e878d060e230c134880d16e608c43fb825f0cae2fb42288bf08f1b061447e93690f1924361b585fb06fd24267fe81572105051e0a38fec91eb23d40b881850ac227143f388f7120707cc14848f5920627140c2864911e9240e07289c5030223f40bc888109263ef2461c9030af214f465e48819102230c66f48878376221a47ecb2f030a242431f89c504b623f2485c487072e102a484cb73165e09844e24907a1c606ec2ed490586b24aea481c55d0a1632ea480c0c10049230e2338cc68dd71bac2fd44a18942230a47fc6450c660b6247ecb9b04aa2f4247dd0eb04ed23e66718ce1190523de47b8b9b04b2300a47bc25f04a230da47ac8f518aa096460c48f5849a08fc61b48f3978630143728c0691e31ccc70e873891df032c8df48eb868e15346cb93d68de31bc461648e78a7e15e487c881091cb11dca0348cf919e2de2471c8e3016202bc54048e3984e02b454b4185830a2dda2a2c54526ad) (ReplayFast.packedGroup 6 0x7fc8e686b30bd608dc0c88d5722824c0c10790550c420ca424080130b8242b491690971ffa42a425c8c16846f06240cfc34b06d60c1c1be418986960dac1be81f3003a0c041e38771275222942c390e921d6188413b88330c95029e1b583010d42130492784ec8043062400b857700422544894817c8043005c4a8857702fa4bd40c4830f0042067c00e80170f5203944d889930c222654053878a833f005c4a64189802e5092015c041007e0cdc0cf402181ca4bd401081891bce005c611830f22e600ac2bb823722be18d40be87a9234e25bc49e42c798464a2c16384f0805715dc30d809308ea12540158313a1423c8c1ef90a8861f308c6f3924d0df60bfc03b92c28313005c4a192f506964b046f38021802e4bd401086490312247211bc017123906261b682368043005c97a834b070a0c4c0c4801725ea0de411b80e7004224e41878e1501b2142c502430f893a120c8db915f05324d34930830e846f15d411b876a870b0df41b680e701ca03644da43138312005c4a14189802e4bd400e838525ea0074073834b2582005c0c48e1501b2280c4fc89ff1412281c1b284630cb2215a0c4d2f5003a039c00b802112720c4c24189250311120e2bb849312be26320c4c0e70906252c4b08455031125862818a4922ca28ea49cc577012611d424a898c8f1724e418743858c921e2a010c0210c920e1249aca2b145e022a1c2c9e113a6276c4f2853d12f50c4e1dc8609070900864f089d313ca00848c88312923b257c48e478b8f16257c309491d8c2614f44df478b94664d9451c46ff920205c49f04613939226d418989ce8a031bfc98543858dee17ca0c4c50312c1014e2db8612802f4bd4029800306960dac2d3818903e6005c2bb838502fa140418388c3002e4bd402985a703120d2c1b5800303e60e1416087698cd61622322c1ed03a641ba280c5a706d607cc1a5863b1bfa11962c0837f11a911360f681df20b10e1646f8d57060d062697a80530b4e07cc1a5857703120c6e0be82058622031c3c54189a5ea014c2bb8493126a0d2c1b580df03124bc479191f1237e3ff403892e481bf07cc74680de831315dc249893681bf07cc4c8864480fb19940c6405381ca15dc03e818901be122402940dfa5ea005c03e8649046e1da49ed80de80a7014c46b41898126039403e857700a623ea0a3c147204501f697a807d0f7615dc0be801701ca11940c480931a7a291c10284032806156c6b7420591ae41b410694328313005c97a807d0f7603942bb817d000623ec0b88175148e08146f38188840b23ec49b93352826500a0c4cded040a0c3a03ec44d079615dc0be800325ea140400b834b01ca0c6c03e8189080e0ff4523863b24d60e141b4837d130213c486387a928050e161838d3d03b9062631f93db11ae1a4c95981710f7a0ffc0c48465070901f62bb92f5089a039400b834b11f624741b48a0d14220df41dd807d251613c248eca47060e379c48e431b81ca15dc2498935126e235c7de923f112601bc036825f063511360498577091e039449b4385945a11341c249818dfe1c144c347098e1213c23b4c25f048a142c62c46d7a3e24baa2d2c98115ed14060cb85a522e6039c34685a522e6039c97a863f267a1eec00b867d0c76179c36b85008b4b005c97a82370ed229ec54085a50e2b37ac278450188ca140485490af0e2a42b2540c017277239bc5234769a5ea08dc2ba836d0ed219a437e8588846f039c1b68621046d06361b6818c8b4b16942f4867c94f720a42f391fc889b203c41d844d061908161bc8204933b0da446f4937a60a03f407a8ecc91af24dc46b899c846f039c5d582368d5b1ab45b64a7981ae2ada4c3c2bf130d24f627885ef25f624f22d8c7470b6129461dc85e109e1291e2858ac0946b104420585bb230d18762c7861c94633e740788f088e13128c384408d893a28bc515808c945f010c01f84c8945701ac03793ae889b140422693e316c228a63368b8c942304e45064a0f8a1614024bec97d04f928360be86a7920205c409b86a688cb11c42328b4a934b478c06589a492a72d8c06b8afa8ea7246427741e992a607a43a949eb93121ce24ecc3330d424e6427749a5a5ae04ea4cec9371f792626204894f0821078e82a81e31e12073482e41e383c6522200bc01725f1259637b891e929f010ca2c4925a2be18d4312403399fe00ca48cd32909d5240e1a08a8e914b07cc1a593b28c8b34ec10740e393122bd206fc0df01c5125e2c5904e86bb4c7c27841198a063282071c021023102fe065923a802f4bd400b93650c921f9c2b088b1129e1ad43ba8633017e24cc1dc840f123213c205fd2f5002e0d2c96087e70d6a19143248dcd26ca18fc0b080bf03e60dac2c8939d106502fe04988a50aee125c6f380e327620f44a364017a5ea02fc46d89250c22005c1ae90c90c3e1cbc278894712060eec8df45d991b618441a5835d219207cc320863b0c3e39ec397894723e6240a1aec36b03e645048e68e8d07761a342084017a5ea02fc4928641003a005c8948301117a28b486a835d0dc217644b14017a5ea02fc07289250c82184446d801d1bce25943d48993132a029c49d8455132e008400b49978102360a053c7a90ab612741dd83b907ea131c26486250236029a00bcaab002e2b124cac61108220ee433e4993a18e)) (q (ReplayFast.packedGroup 6 0x4d546c986dc923b16fc9f986529227244c0ab891782b23b72489cfe902aa3c32486c5e705b1003600686d89207002409348e785f609b4a1786151c8617841c1475d8b6e461a2cdc59b0eb916c624e85b091ab12743f2484783f6211a464d24105bd2296a0691508847116c21147698d6e13c210dc00303e60dac1a5821b133a1da41bf489d8a9e132a3ccc3470f311c868a6874e8d7b1af425b43c18e420f02410c669119116468e6837f113902ce2a580b30f624e2c410428b806a16fc1a785530e8a0dac0f985a7000620cc405817905161644477889da7522292390c721113923163b88914915307cc1b7890c903b177440e489d8bd221b6891823290cb104c2f1840a90af41dc7b484212105204637980188fdf04d458a43558c7e0d523e0c1f900491e2e9b281848ed70d2c84346398c7205da362c13516210b5e16b827302790d561aa86c505fa09b4877406380c651e215ac1350569157617d92a08ab704d4819453d826a26e2238c865151a045454f445983f21e2a198d2f903120ca627d80d485431eec4db428d99221b8c63b42878dce2c920a0c1410c6e18ac2744137842e0cc4114411f8df60dbc0b0835305fa0ca41368aa50ed613448b882d9026e0a1c885811f004a0a840fc828c8313062400b8ad1137e094455a445181664e32148d1e3128d08de2518cfa831315dc0c1845108e206242bb801d0522116405882370849116600b8189003a51aa228c1890aee11440c14291831605f2129c01d030506260c4845904a6062400b829115c2273c12c8b8688ef4d944b14291802e0a442ae8259002e0a442ae801704be2aa2148c53d0ad215e4407883b139226cc9ea829108df095c4dd4291a6ca5092129c18908de094c40787ef1151094e0c48017139226cc12989b0831314f40c4847710ad06260c492f9002e0a442bb880f0f8220ec462818307020d349608e0905c2156c9fd87e70d4a20441288aaf155a248c19e90d09023140c56a455b88e214f44088569113a21b4128836515be2b24a21850306821b8456a8751093a156c352872f217e131c308860b02420ea2462c80f10764f549fd9424831314f40c4880f0fde2544454c0170a7a51ac0588d270dad227656188e715511e2e1b791b08dbf06ec18345d9933202cc4d941898312515c238878a831314f40c485790a1611c452045618cd61762237c53d0dbe1e2c2b4846f170d116622c856090db2b2c4738b228f670b9c590478b8af215a43b2476b85fa4c2236fc7b30f15099613282f10dbd159e0ca8fde8ac311bc5ae421b83e62354001898f0002086a2aecabf04a22b6a0c5c56103150a461488aeb0522005c4df823f15a1117e330845f18550a46148847108b2270211bc53d046d114600e8950884b142c5c44291802e0a4429e92f508a2159c436801d0aba1dac2128c1c8abb0a4400b84510ace1574407883b27ca2b1a436c291002e11442b38ac70a16316c6d98c508acf281c4f388e70ace27fa228c8a90522114497a801d113a005c4368b8d1b662b82454c29108a24bd400e889d0cda005c436489d939e005c29e856906ce30ac33089ef11ce290a406c0b125d9114697a86d70ace06244068c290fee057444e89510aea459c06b8450913b283c4e74811971a2044570486d847e2b4a42bc5791047159c2b48b628f17142c5c1476b98ba204460e47658a162e2a36bc50b16bd1a862848ae88c5314245a446138a062d5a2f5c3471205161e28585091689051e0a38f108b0b01dc09d44698b0a1072148c29125ea11a49b2891288d30a442c3846908b2142c64d41198a1204622ecc6070d250a46148847788e2208a148c47725ea0d3c2bb858726ca005c2ec861102fa15843f388b1099e18ac31b86b507721bdca029227081e0a444b845d981ca14f42bb80e70926184c7de850308ea224c4c191651895161e23b80170b0e17644da8ac704a22aaa2ecc53d0ad215e44068a0f185205744e045878b0e282460e82511761161e4e7823f15c11616314833289732a6c5438661154d120e576865915f511de97a818b0ac24be223ac953139d08161ab820488cb12744b341898a7a2272031c06303110b1e1638de687bf259430d43c788ee11d214dc33f12fd0a3614d828c871f159c462430f86ca0c3a1c2c0170a690cde1fc92de86530dbc2c2431b8b5a21b2187c135115109de1f3838e84c7076445986650ec907d60fa81f7083908de47388110a2a4e0a0cfca3f13fe196c5224189831230e412c8c128313093411f8c20814f2a9436482d880c709844f982551835008601e8916802f15dc97a8021002e0d2c1b5837d03e60c6a00bd2f5002e018c46d895080c7008403192f50aee520c1a5836b06fa07cc053863b0322355c23240a7814e00840cf92f4814f008403192f50702029c86493a9114a46fc03a8984814f008403192f50702005c1a5857729060dac1be81f3239a1acc8a0866b0026005400480a7114a146c294922d01960ccc9a890bf0d1a17644f44063a5ea00842bb948306960dac1be81f30422005c1ba81ff0312037c249895f1cf20ccc1348f9f057a41b44c690af2066098c0314189a5ea00842bb948306960dac1be81f3002e124c4af8189219208dc0c880df0dae083a11bd2f5004215dca41823683134bd401085772906062400b895f09260d2c1b5837d03e6) (ReplayFast.packedGroup 6 0xcf41e38b82867b046419892f509f603541c2850902ba0d34212936515be2c8c5b08b47067a0b8c13583672465109628583310b0e2c8456e82e304d6155c19e83678f7e0d9a1a6c11906624bd427d80d5070a0e3c1a6855f023e038c212936505fe13449e8897115be2b0c4c082f101023bca212c4fb070a142c20cc25915b90f1e9b28b8482330e3c97a8331023e13ec285850301aa0f1c4c1811919ae003c31886f70c120ee417f84f11b0e4acc4be43c789f60e14281825915a90e3e0ae856909f60e141c789b308c63b821c7d2f5284a25449b289cc86cf46e499c915e8447088c46f415d802e0cc4281815d0c820d9c1c783c7017a18a21e3c017186a0944600415d878e14fc3a6801706ce13ec1c2815d104615e4407883b12ca005c57043c7a5ea005c5c6801708ee0e3e00b876486cf005c4e7434586ae07cc18880c7041e263c0d5430d83e60dbc46f8581048307cc1b788df118643b20aec017125905160ae8b5681c7005c1208afb136a15a40a28af90662140c57780e314ba13ec1c28af1158e136c4728ae881c709042858af70a062bbc19880e3017a1a82120d2f901c60904186866d0662184c2858b5f017a142459d430d8482005c1e38b0f028a2e3429f834116c6171c42a424181c6005c4e783c7136e0cc428189c313820574425883b12fe273429f880706ce272c05e89bc828b0cc431e80e3802e0514071814509f60e141208569061a0d14563881315f10d1600b83450a7e2612186c30d071e4bd49b28966871f0c3412081450cda4bd49b286d6848313ec1c2801704810c360a28419071e0c3220cc01712c50e3e1a2866d0a762d5a0a2c01728ae27244da89cf14ee212c41d84fb070a26cc0a284af0a0627344dd89c326ca2542194c999084a2972102c4191399062e12a826115b5045e36288fc802f4bd41c7801703e615dc198817d040a169a00bd2f90316005c08f842712f62b2200bc117002d062e0c583288b2307cc2c841178aee045c198438f86620e3c2bb811782fa045c2ba8328884b035c533438f8fe6005c1e384a0802f0e3c00b8424871f0e3c3f9c01d084b13ec0c2438f884e10943f9850b15ba0e3c5af47f393922e0c9f188430fe621545ae4427a5f2109c00e8328884f25bc213495f823e26da213d2f9084e25d419444a18a162c2a213c9510a162bdc11f8adc88332be406b8b60817b18442448427072e1284204806f017a45d420c925e8e63257c52a462d8c5a16646ba873093cf093412c825f171d27867dd84d51f5d2676035813c8ed34fbc18f8237062a1bcc0ec8769128e1b043aa499585c64d9a4c9c31728c9120e1ce8d40851b0a3464986e718f111d623a848315e9264603a840a931b0dbc95648e78692239a146c4d30519224631e889091bb1a2c46e4987869e3822454c163115108de3768236878f09e41e345138a2604aa00dc1630035202e3a4880a890711d42414631801e190c31886091315217631e8ef088b32d1c5a4885d168501ce039845893032c340ca8ac292f72c24580838f161909061208afa92cb05145c6445f846a06ec0c7436786ce117a13fcf4704fe3dca488ca8313e923a62f69276910740c426b909e903b067c330865914051ede2c589648bbb1e8c51b88e8850f1b8c1434557a72248cc5af44af84aa095c4e4447b901a34dc5684459a49e1f7c2f28410886301c48d7429d82ca116208fc5770306047c13c83c7066215dc8a2871102f90626639827c823f0cc497a811f04f20f1c1c092f909f603542c384890311047e2bb818325f20a7408f843109f62dca218d1290881047e97c8557053a10c4194853f04f20f1c00e9129023e177457089b3159611ec257865915a517762ee8503110517764099424886310c427d8b768863273423d8279078e007408f8431171a2c8c257865916c1155e19887b7053b0a74198444da49e38042f784f0853b15dca01817d02460ca42ab849d23720a74049861b089a32e22d1c6e317950f1640e85dd0b460f123e0d03309ae4282388c1f30409137685990a309ba40d2384c255173d11362268e768c8b191472f46bf8912158425845418f82450229ac70909d912562c7858b0e210f1e27d83c70a6909065c3824115c111d623a86610cba2e1a23ac98716c50f1e97a897b078e15dc0be801d2252140c4884431930244a42a043c7a5ea25ec21883c683130624a0186bf0b0d10c64bd84310a16272c5c5866d16bd10c60c4857706da4e8403e94030aae1b4c1d19105024605f21e3d2f9086215dc0c480e701ca500c09191b9078e12547de90ab08ea19844c3c65b16b910c62ba874702c20624a01849d1a66048c8998431082e1b4c0c648b385fa4b12305caa50de622cc0ec8665014e0b64305872e8a8314fc2a08a70930b2d8451489cc9223270c4888b6e9307140c66c49818a7e14ec5b64463905a272423189c092ff18f4198497b95c6259c19887b715f225ec52e850315de13ec57884db0d4125ee4bd9129061925ee27d8af092df13ec1c241b383661dea4b3c50b15ed1afe1cb915f280a1afc258414799fe051a0eec1dd1ebe37b24b2c60d1b1d25861e4873692bf1b9c50d494b8dc61ba450b426f84de047408492668f8f1bbc93d4363a03e4ee480a41f184d60d8c0f887c69287076c7c8493d809a0ea249ccd6928b1249603c813c9247))) (q (q (ReplayFast.packedGroup 6 0x54e3a6867f01c205bc358863f1be21d8409f863d04d2204c448809305e205e49e8812b02a50bc6406817b099e181434942698e9a19fc070816f1be218fc3dc86b10aa615fc09f852504d2054c225804d21864e04a1142698f7a0cdc04987390d8627aa0a9c7ad02a60d1438286f108ba062629e89c482830bc41758c5e81c3214431b862b09d218fc31e8355101a1d14421816102f20d6c3f384cf0d6a18140c480e104fa50fc39b91bf028221543a78875027a18a20a0c1bb013a09a2070c85102820d5431b862b1086133c51e863f03121f9c35a835b02f20584274880d0e8a038442a81bb0e9e21d47df862890ab18fc421885102f208f2429cf3709ae3cba406c74d0cfe20340b74851a6d2060a41fc9391a812036345868d0d6218fc40692b510a621f441f831310a1214e049880d8c7a21f436186b5101a12da428c9bd15d208fc56748479fa63f547e885771ef9210e9b4817a825f04bc53f483f8d82229a3a7c36f0d6205ec0c484cf0d1a06ec8d28232894f124435841d98de60764305868f08730c0c39b41058aaa1d3c0b086f50ae61d1c6f887e727f61ad4248842d087214dc13e81050412129c09d87688d4315b435047cb8752422c1d3475b8eb64eb4654475b8dc61b9c63e42c18116024c037840885671f542e2882b0976105c1d441efa60616dc16041b384da0da40d940e38dca0d9439f82e504d630a43e280e30f961d6c159856903de4f9a2aec3490ab91bbe03a92f2895f153437744a18ad2035c257433d8c7616044b940a5814a0cca0d1c33d034506261ad92bb0c7a08240c4416f82de1282416d0f5053505be0b7863f09f6140c12884da82df05bc4e442c19c860b02412cce519c2321a378c6f10b1f04d458b43878b1e0e1a2edc22f108e08ca2d0c2a90bb5167e28582f109b5093e2d081d30b3d0726322937b00af093c0e480568fe70dbc464412f83fe1fcc09780ad1525208e210920f25a21212409c48d0c22102439b920b28bd203e407815502963a92407cf41029e3a8a406c611091a17a42f389890d11202e40388a28baf175c9444807a736013495347f3901a04ba3f7c14f07e605547ea47bf8caa04ac0e387b3928a401a3d6c7ad2012053c77947ad82a2056477147558eaa202c48741078cbe041c9d7478186ae4cca028d3d100a10ba61748c308efb1854432861a8eeb04fc97483448ecb406c0a78f088e971d2c7648f97039a3e4a3a5c74b1d7e073c75e474b83ce250a375d055288a4dc477e431386260fbc1f683d51e3919de3758b508c4f06c49c744338c4e19da17bd18508650bb617b82ec8daf2504463460190f641e22b2c6d71142159430045a38dce168a398c2f505f20bac63b47058fde2d3a109c21305ea0bac63642f785ee1eca377c82518611bae3758c490cba32ca375c65b0cb2310a36bc8a10dae0f941e68f1c8daf3c5c1ec908e865b0cb43be46ad9c7a103a354c573064207cc0fb895b26c11a8617b86e30cdb0d844294631893a1294096462986de241a309c675006a1aec24e85710aa61d1429b842d0c461c1432f83b90921171e2a987ac8b3b1b2c95344e389c6167429b45b3a2d221443ff440582de140a1d5c1190a050d161a2815902ae3b3a1a2cee502aa3f3a0d0c34503410cae09a8b1e862f51fc71a429f8656000414f41f185c609ac357883e83d7410c0e98ef483370c5c6f240b587ba00b40e680b50b6630940f587810efe44d433c819b125207c490941c5880a010c1d54017802e07122c3c01723a115e600b8bc48aef005c5cb4569802e2bca23fc01708fd157e00b8cae890b005c242450f802e143a2abc01716cd14fe00b8b408a77005c58e450b802e2c1a284c01716f9140e00b89c689f7005c56c44db802e2af2268c01717f111f600b847c895f005c5ad44a1802e2dfa23bc0171701118e1a38341133d11666a083bb081111060348d62884f19d4095408f86c2023a212c63b00060c321e3c1f326410d9e27692a509dd0d8e0c7823485531d243a582d8838327541758a1283630d8c0e0860f0c220d9c1e389b10dea27244dc81b104960aa44dd43c786ce26d2121c2470486288a154c6f522d21ffc00e86570e560aa40c243638c12183c1b3838f067208f20e0c60f06ce18440e08aab04be2bd20e0c3c70dea18243078367038218441268367157e06c407288931f350aa6154813505d60d8a1e3c60f0c220f1c1b386f5049a2b921e3c6f5163d0d9e1b38384871f154c3ba438586e64d821b3c6eb27d50d362de8614823f047c59a4345868a2c0c3548b0c868b1aac356433d802e2e72198d1db10d9068e00b8c1f0346288210fca3101ea03f476041a191022e220b7c01716f50576377816e823f2ca45958db31599046600b81a081c70b9410f40bd92961cc200bd2f9002e047c071833d0662142c2848b0b017a2bfa071c34d002e047c19880e3023205742b48b0910260d14564434d867a005c08f8b0d002e047c97a936509410cf608f80170a062c0a08cc95f002f0cc400b8641067a046405e894d0a122b3c1288ab282330cc400b850b0c82046219ec503002e0cc432089c315aa094455c411995ba272c1288ac0802f05742b4801706620e3c08c874d0a7e140c1a084fb0a1203541c2833d105a15e4407883b0ea21a948af8459159d0cf6220881315a9046697a81190a16) (ReplayFast.packedGroup 6 0x34c09f81a90aba4fd229fc2ff06d218242d386351b464c2c499452d93ba19644f24083810602b2280d01d029e3c2a267c5f100f621a2214c41305370a6ca154413882603f407b93b68827055c76c80fb1d4505d60ba80ce84e319c413890531e65103676c80f51d750e3612d838c878b41540ef8f08833f20740cf865d14110efe2d289ca87633dfc0a58f84871b097c1228c388707010c8fa43818cb62a721aad0011fea36ac7f18fdb1dba369c05a4347a10a1a1483e43458d76343a1a1c77d03ad0bc60ac82f083af075c20980ac862713fc65a430f8d0e1a0c83f42f38a9610a40b542f182a23ba2176c3b101590b9605e89c4856b158488742af9ece03ec840429b81fa03dc7b242858e620bb2138c0f301de3aaa134c0f501f63cca043c0870159088e2088313015908662068565015907761e280ac832b1a6c1114169871a02b20adc0a30f1904e61a98638825f02b427e8c7081730d942cd40ad8bb214fc05c854714c604bc5a3925515fe35fc08687a7167a056c5a281391692160c1a389bd0ad602b459c8acf0ffe45a42f3893f0ffe45a42f3836d0e8e09c432080031061056e2a786cb060222ec85f80930ee904e63ab80b90a8e298c0978b470f4e2cf492a8aff068e14fc09c8b43137a15ac59c848b0cea1eec1aa4139825e2d1c05c854714c6495457f83490b0602a409c8ae906d626f46778acf228a07cc0018219041d04e612689bc825f02e42a38a63025e2bfc3688b3d02260d0c56786491672342c4de412f8172151c531833f13e204442a58169167219240ca8ace817302e457f853f025e154c89c86d1050904be29f812f0ffe45a42f3813901722bfc0ad86750dfa26f40ee859315d2091455941dd893a124449085fb244104be3d088450a8e298c5a388150a7e04e42a7812f01722bfc0ad8571011a26f45a28ab305f2020438b871f1e223cac79382fb0c3a18620adc12f053504e60978b450a8e298c5a38e39167904be05c8aff025e04e418087330e72056c70e4195815a26f20adc301069225b44de8093156602040ad826d11b635ea0adc4d325ce09a209cc6cb03b904be0c2815b060204bc58986fb0e6e0e0c01181390702454a0adc0b915fd04be00e853f0f2e1fdc5a4819510c20e0459c8ae9137a4d1459d40b9856a0abc09780b90f4221143cb87c51852151c5318b4716862cfc0ad8b49061e37bc4048b1315d22b3c17f85a682b70abc29f879b025e2cfc2a38a6302221e5437a8b1325ce26f4171815b01022aca15ac2af025e4d940ee8b3e855f04bc14dc4cf168904be2a38a630f361f0c0978b13055e2d1414d853f0d4a1aac01a8b46855f00740978b13017206563cb8c2916862d249198b3a825f14fc2b880b904f2065417f86fb0e661cdc2dc82af0aa204bc2968531093a4da499342af85fe1bec39b87330b720da413c84490df61cdc39985b90a020abc2488674855f151c1df82f10db906560ca8285968a141c59e4195968a14fc24e86750a9e45cc2b880b90f4221142a38a6309222d0c5a48b3b21ae19645a38035069e190c30986bb11823a4a097c2ff0df61d4c39b40b9825e065405c879d0fe20a145a288db05fe26f45678b3b1a5e18b459c42858a8e298c92c8194825f04bc0ca874d030a077627c8b3c825f09e42a3812b0a7e0abc05c81dd11b60bfc430812f019e3d1404981591d4507762a38a63032a1e8442290d71689065629f854714c60cfc3cd87c3168e00d431f80510d4a2d141798111050a2acc0ca8ace817302e40ee8051168d077605c8b1304d6151c531833f04f21e6c3e1853f168a0b9445b82b5055e077465142b5968a02e4589853f04f21e6c3e1854714c6153c15a829b09fe1a9401a8ca70ae24e6c24e92a7100e202c2dd87e509da049c2c68345213a006a15ac63d168d02e605c874d162614fc3cb8b390f8a218439d8185061e2d2205cc54714c61d34589853f04f21e6c3e187970f8a107c14d86a50d562d1405c801f04f2151c2a782b50d2a15c495388071016049c2c6801a8d2b2d2434a8184856b1ffc2c9801d0dc2061415a8ae88c5302bc95845f3a5c64c422ecc3bf164d151e1df8b2702f214fa2a0c49d24e1147633a88fc89d313fc47e44cf89fe2cfa25bc5490e010efe559825b13790d56389875b027e1c2c974903a868b0d148588719216d0d1638f871721650bc659e8a6305e22c9c2a380350d4a20b49b48b1285e337c457f42af82f21f32141c6cb11e109a6589813f05d63b920eec283006906f628e948082a715c443940e188f617644df40a19d6e136475240518e9a19fc0b7880d11561d3433f80e102de154c0a98269006a1ad425b81dd0c7e18f406787290e5a18ac43f9365069e37c4406874510ba024c02882f10ae2006c1bc9351037a02843bc41bd8be60abc1df813a81430b1c05081bd0a810bc6049813f055f04ac17882af0fde3b6c1f38ed6855f071c041814b1dd63b9c1578eec85e3033c095812f101d09a60bd81dd82a61d3433f80e102de37c40bc830282a71d3433f816f0c7e37c40a9848b091a0bc413484cf11621a4439b85ef0bda077404983c5156509a60bd815305e21d3433f80e102de1234245863f1be200d442e86370c561a4435a809305b21cdc37b93a3078a09a2178c6c30d221ce20e0c1c113ad09a609580cf027e4ba43e6812f1e81)) (q (ReplayFast.packedGroup 6 0xab61f888fc8427096c124825504c20a14129857905ce2e445d18bc703e60d44109848b0afa0a4c1f8846911fa1e3c2e342138106024c791846d0c82084a129c14104b6094a0a0c141177a0b8c5da40a780a2164c455861121861584333928f2416029c312939483a307441568bbd04c22f1a360c0cf03e620d235ec48d0bad1ab67d784d71f111a5678c83cf1e3d1a0e79383e71e3119c65588261157d19463288fa907ce3ec2328c3cf07b63eb2321cf2707b63c7a2ebc5d704c2096c55f45d78bae2cc231cc35504b625e231acf3507ce3cea316c6bd0645189e2ec85930479184e01e80410335182e0fc81f30191180634f870682b7153c24e93af02b614da2fec95d048517e64f385f9183609445d745f9847e09145cf4559904a15643718c888bb3176412d825f04a230822ecc5d904b209845c945d98e122f522d1c5a317921ba460845d784be2ac2268c05104aa092412d84d117322eb45ff8a7d1b86300404780a9015e4bc42458bea8b8f2f0412d8c6e8b7316e4130825b17f516e6647825f179d16962b891328b37010c1d4858b2545160e0de86d48aeb05c42f94565a33611fa2aec17123cd156637388248aaf21bc26b86008a9b436c7024547891a1ac2160c2c103ad14fe09f816d1f7e234a28bc7390e6e143434942a38756236c18088bd063e35c4190834b02f205140498641054614fc365934d0a2e083a29fc093054619049bf87390d22521404980510c82145c10782a3269a1ccc30f851587e20612151c2a3028e1ae428a813e8a2f269444581468a2b187c6ba8588828b22ac86186210a1a4352042c9c31572021412d8b2c810b270c55c808504a22b52042c085028a2da2042c9c31572155c0428593048a2bba042c55702f229a431f8b6d010a2dac5b7928d16061eec58c884d16ae0bb64259396828b270c12f8ab8810b2ae44e1808516da014412f8b68810b155c0428b190dea0bfc0bc8b6f14d230c441c8c2905da2b542d3814515dd0bb667789c2810b155c55c89c30a2a2dbc0bc9169003a29a45b28c3110821fc45ab8629169a236404292b505da024c78f45159572155c28b8b6916ae14544e18557186220e44208c290fe21e8c3148b6510c22d3228bc25f138514560bc8a688a1f4bbc27e889c8a1b1a5c48644fd8bce20aa1e5c2331c0a1d8c97b438d9ede135c7a9424d89b23d4204bc54f012d036e2b880db275d090e1e5824d13ae090c4fd424d871a09345d243cb97aa0e344e4408987960222264c3cb0bf112261e585fc88ff0f2c23f4485879612121cac3cb072911f61e5850e876f0f2c1db43b587960ed21f4c3cb08f902b61f480ac87d70fac05643e787ce02b2042c085015911b623680ac88c31184056445788ae02b223cc50d01590fce23c80ac87cb0f9405643e387c602b21f7c3ef01590fc627e80ac87bb0f7405643db87b602b21ecc3d901590f5e1eb80ac87ab0f5405643d387a602b21e7c3cf01590f361e680ac87db0fcc056434787e202b2197c3ed01590c3e187834683670bec0d9432d865e0cb2229c4890f6d041e2b8810688670f8c4114243848a090a1a2c5590689017e02f85d6869b17941a6429f863a0a7a0e2c5bb03890c8e2e383aa862b37c41d542ef8a9a1e62159c2a910d5098e17a825385de0b9c5d94237a59646a40eb41d98b7624f20cbc015120504163c588fc81b7153c2b888ad093a4a9c2f684c9225a0024159406391fa0ce40c2401d8de6007403182530dea20449f8832301b61cec46c826326aa364c08286dd06061cca06dc253064615549f78315063e4fc440886f50aea076421992bb0fce1da408280db046e1b0446088b1032e129435641d984a615d419185550afe1bd400e81d88867094c9f8881100c61bcc21980ad03621cbc13189228867094c2ba83230aaa15fc1e58490864700740bd426384a64fbc19193f1102215d437982630a9e197c24e8d9308650f861f080ac889f114c28a844e80c7018c1d542f185e21d92282d1f7093a2462153d42f1aed018e379806311ea06c440885df0c164fc49324063854e00749f8860b02f60c4403142a7a7de0c5418f860b102237c428282a70d924a62282d3ef062a0c7c30588110de6141488586270e6d141614b872f0362177c8ac44698a0a02b2071c6ed125d02e605c85110a2e1d440718838884f07cc1a5836b0665067e0cf89c8826711a429b40d38b6a25841698738801b00342da80d302660b4e2078223090e112a099c101079201e439b82ff0275034e39c82ff060204ca006c0d30e4e05e400686fb039705b408087bb024d00360bc800d027e25ac2a7867508021e3a069c0d305fe0c04396813382f20036095800d0a9e2352069c0d30396169c308817902660b4c0958df10ca10b4e33a83fb0cbd04ce0b6813281a722542b880d2839718246d18733269a16d40d88611020205e40e583fb00f2446c09e8369037e109a0e5c3cb01ca072c0a480e706aa11d4169435594f22aaa169cfc31f323ecc8dd8fa08397039c4e4819f1362218c0ac8f0103963bda099c101027e05e4465812681a704fc17f817902da121ca4781bd01a61ccc29f86cb0db246da069d0c7090e05e41b48133036218441e482d30e4e102c1cb80d30f4a49f42ed80e7087a216c4e481c7033e245c1aa453f8c12003c09f82ff0c1e1844399853f02da) (q (ReplayFast.packedGroup 6 0x73624f81cd26ca0b8c0868111117626da0e6c1cd1371127e0e689b9093e059c0e3936905c5127e18a850f01090a060e682810f7626e2140c281093e01440e686110a6a0bfc46d891d0e7114d650a8a0b25aa286224fc50300a207342a7828110b204bc30885250f921db446d89b8850301440e689bf139a27044dc841508ae236c12989b2839b140c1409365039a0aac29a83010d961ce439985e1093e0434171449f8a9e167424f870e8a6b26dc08882e28503021414083150a1f044c171c4f313990ade180896d02890a061408503137e152c01a86a5105a26da140c9b7137e152c41686af139907364df854b0a1e140c19c89cd003a271428187ff0dc226dc4f8826b02220b8c09a879705021e4c3e289b1039a0ada287c5030a1e00744e2851789f20212287c30122d215cc365927f0e7206c4a31441da05a1364853416993b605a44ef437f8f92145a10dc21b0b4d06362a787ff22d215cc3a3849d031a006c2d8850f083a0dfc00586d3024d14760f9891b045d128609785030c220bfc6b68587027e03942508f8e897f13e427f8a4a84c712fc9a04133814a04ca0e0c9d5038105061318140897b10ac02684bd28591436121825d139113ee2ef891e89a3209c0ea8602891f074c02c93530bfd120e23c83be88271a541ee80ad21250fae1f58f1507ba42321f5c0ad08250a368ad828d07d64bac78a932908270f3c78d43eb87aa0f847898ed72652052c773405580aa02221d8c93d097a0eae2c583a3852a004c89643a19c3a14121bfc49d0ae2202c9cd858b052a004c89684ed09d61c0c88d435186fe0d441f283e31e150dfe8398f0907d641f21a8cf05068e41d2186c58b0c1e120a157c571249e1f7436a40a5814a14da152c55911f10a6e2d188f2852b16341d1841c822b044c08a8a5e851b055405683ed07de3fbc8ad8ff685070a0c84b83ef1e310a0e1f080ad1e4506fe37d81be84d304bc6ad42538a964e1205cc6e50d560d0405c424f8c860f7412940398072093a0c8c36b03e60d2c8e6837f00064ea410781912761096e21584bc84a73c7c1f690a284a304bc24742418102136a11ec357048104be097848d0d1a0eac28181a304260dac2c8421389b6094427d41a38ad2091426d412f891a060a091c36f03e63a32039c57128dd00ae31d830c800f001c09786bd0305001e0c187210056001c039923f0246492c045817b229a1e0419a8303047901ce00392170056384447e8721025e0024034806f00e60c0c184811d092a1cac0de888f02f61d041d681a30d5a03ec6a48852834718e438886c6823b01d407a80a19106136426a902a80eb047426c84d51f0d01ce0038069025e01cc11e82530bad01ce01588fd0e420a1403a402b8ae245342bf4007825e24dc0158007061201cc2ec85fd0ae249fc86481f306060d44184857102a61cac44a857f03ae39ec2aa83a1238e263a039c5710c22432433a81530f9215fc0eb88b9074210ea015c937025e23f400383090346432403981d101f603f405084f9005616e20e8c9690e5649dc1114073825e24dc0038309034601cc181867121920f4414a92ea8347184445586ef0445001e49b800721920bc203ac70b00ea3e9407a908082470a1418488fd0e1601d4157411d9f6a135c7c640758b46096c146402b88aa24dc04d812f000e1b0c18183090056048c092811d238e009421e89908057153c0de870e800f115449b8075005604bc003809b237e01c40d14007872e001c20541a3a45a051a061c171028d00ae015807588aa0a6c2bc893701f603f40978285047a094c0398ea903a23a944468412805700ac0d18455005601d41428213047901d60158455018624dc04d80750ee2009203ac0fd08aa24dc097807100ea3b941118f0702f6135c06388fd0c4e08f42b88a510a69068e65f81a28187030c0bd42538c2222ac86187370c761f24286402b81ea03ec22a82690af2094c1428283047a00ac045883d00d60a94065815102ae05c47be42a582a23cba11ec12f047a029c2ec428384d203ec07e8455126e0a0c2098151111a3a92134c45504d224dc14d8283a3e2171a134c0f501f60a0c134883d007e3d140a58deb1e9d0a0e8cb923f00d615741d8412f812604bc1418083054a24dc28e84d105363c249a58f0507c60f3478593191e0d1346268846d0abd134628e82830d9211a426846c988d232322afc093054a020c79144d18abe0c2428e812f012613442dc455f8606157c28e8093054a0a0c0418353113e1b2412d86f11e2a1b9c55a46f18d92096c141846d08c22fa2364c09305060a942af83030a3a0d4c44f80830de21b2478a46f18506147459486e782d20212364c46d08c2322a28ec51d0abf157c361c3ab0605157e1528283010604bc0498f0908da11842af45c7a192051a28ec2a507e21472152c2830b8e0c24152868f06060ab4365854f093a4e02347c4690109171e041812f1bd10bae98a868f04650a9624782838bae09be32086c68427031c0bd412f8b8e084c2bc826f025e11a45e7412f84be0bac63a8861025d09be14282530d96171c2bc82e104de51f42928767050509be12985c7050a1b2c137857905c2024c36181470b3a0a949b68a75126d1b0e091817a8b8f0a14129857905c2171c36586c322760a940ec87388d874e6c15645c7842611a42e382eb179d) (ReplayFast.packedGroup 6 0x5040be41c183560084091c93102b21f8205dc047091a221486493a9028e02ec091414182061bdc376893e820706ac010807102f20d5c0b081c10c820c44081813f11fa081c0a0853d0d8a098419541c180e204fc0bc88fd035600841ab8161028e040c0e08141040f081c00389cf137617744db42079372020455741c180e205e447e801b0e0a04d43628afd16460d7c25b4103808e0e1408182008283050477241ab80e205e4181418382de394c777416f82aa053c7ec4163888246fa05dc0470af622141e090c90cf618c42774021808e05e401088fd00e237ac1ab81f30aaa0c0c04989710a9a01a40378373046602ec00381c10aae4bdc2f38611251d04ee03792f2825b04740508687139102ee3cf809e8043011c0388deb0aaa15c4010803f0c6213b4331857e80a70a347f64021808e0d5ca398555232e0c442b880711bd6006c0bc81f302c208cc1179161063e0c941b986ff0a6e01bc51584a309e220a41818093008e160c203848d21d21c6a00dc0710176006c0298047004237ac045806f08ca1b52029c047004205e4182879f06ae147c045806f013d006e023801b00e205e405d83050f3e19241ab851f00a6027a091c0470ae20bbc0a393af0259027e47e813f0e16155a029c0470c7e15c40298e2708ca13aa029c0470ae21d142aa816103ba22c432f948709c6004c427401b808e01c40bc80bb060a1e7c32483570a3e18fc3a281ff0aaa0584029801b116248941ce83f5201638ac09185710776127429b912f0276446c04f947282770bc40618271137e272422d89dc82470c143cf88fd027e1c2c14d81230a02174c831401b808e014c038817901760c143cf83570a3e07fc00d85cb0b16178c2f683b911fa04fc091c1470356140471587ad0b4616bc8108f0f20c604d410540bd817a14f4810401b808e014c038817901760c1432487450aaa048c2b883bb0c66006c09d8162824704fc887814704120d1447f405380e205e405d83050f3e192431f812302de014c0c1416f82460c143cf863f0bc6060a091c8b10f5247d205dc0710176011c1c785ed0bc605e421c40bb808e0e3c2ca864927f622c42aa92390c7e01c40bc80bb03ba17844998123094e04fa091c4f1055902ee023838f0b2a18fc038817903e602ec18180930c1205bc1e58736817700849fd8069118901c602381f306de02ec324807127f60e3c458812300424ea411c85df0bd20772091c04700e202ec1c7864927f622c4454836f03e62454118912b0246177c0ee4071808e02ec454836f02c207cc4198357040e084ca39890100e20b32109c04706de05840f980bb1066081c16788a90c7e0d5c2aa821326021d742f1823926da197c3aa4213840e02ec32488a902c207cc1b7835711be084c3d485b50c7e23fc023824109224efc16983b9124909060eb822323ea47644924213808e0d5c2aa81610ea9081e02380bb06de0d5c0f9855502c2081c3c081210ea9081e1ab81a30482011c05d817906160b6c0f9836f06ae1554103883d0e6a08e2103c04706ae030ca3940bb808e0d5c060947302c205e42aa87810176084c1858265040e080413989010522048c0a34291808e0b3c3c2420783e60dbc46f8fed0522081c86381551e21081e1b782db028e1c1c41e820685233fb44ac828d8296408a109c04706ae030418886f5042509ae2338b4a83bb103c0ee425184621bbc117421386de07cc2128497224a08c2060c1f306ae084c0609358848305e491b423d80764c6a109c17906ae48dc0d142078bce08e20d1c1f32765066e485804682b7011c2b8815a830712441a8417d808e15540b085710c6249c20bcc179008f011c28141778d9645720b7ca991315046619d836106ee1d7c3e9851128c102e600492e0808f084c2028183008e05f4a4181a306d20d2c11e81f30cd6237c2c440478306046402383070ed602e2023c17d080a060c135801d0c5e18ec30f8047025e184439b86930e5e0de40b782d90d6e1c548ec416f8b2e1d2434d8948808f09ac202861f03060464023872f080a060c08c826b008e024c320863b0cfe05bc3a68177272a1ea412883a903ad05de0bb818306f2101408c826b008e024ca4187490d36109c10382c7132e136a0bbc4050306046413580470c3e1cda023c0930c3e1904120834b0c0a193446e8589008e0df41908177041e21dc214417782e203942068157043d011e25180930e5a011c351832703360a4c0b884cd0519011e997804724fa0a440bb426b8306035420281190c76127c09786110d26195c29d850b0b3e09ac8c1847709420dfa24fc3f101a902e629d81190a16142423b84050cfe05bc05c81828927184c213446f81fa03dc7a9424182f20902128c25109250d660bc874d080a19fc0b740a38aca0ed204dc0a30136441a177c4a50da9058e1ac93bf11fe1a5c497402582ca058c01242ed8bb226cc23789c885c71a0c1f680ad21310ace1f783d507c23c4a129c2531cd60fb468b425387de0cbc68d418d85420b8c0c681f58a0e02120c6c5030a9e07340b389bf139e1d1c2b9916906da1ffc334866510b2270422b841504a626cc1a58003031a1c3490182b30d3e07d419942a18542140c0e682e3093e26e428380850a9e127417782ed1381127e4dc89c50eae1c2c1728135027e40ea171c1cd13950a8627981110541))))) (q (q (q (ReplayFast.packedGroup 6 0x9a400187c90ac2194c2c082a900361a7c213817a823b1844097868908da122c6b4811d28b21f24312411d80a20614097843d04d2047437780a101f6123426a824c891b3d5c26b8f70823b216c1fc811c89171844097866b0d2511b63088051025e075c2048d4100de165c19e923f283a0a44293824088bb04fc308812f08ba0f244bb90c704451176097861108ba37ac0eb445d825e1a2408183c123c6516220dc611025e106c22e846d0446116e308812f08b511b609781bd00a20fe40388185027e039408e445d8c2204bc204845b88b617a4349445b8c2204bc33e441b8c2204bc20d86f70cf9106e8ff8268879f2d7c22e8b52871f3b0c1e78ec486cf0d9c246909286cf0f3c24542d59696035c575425587de12dc19784d91dd5092611c8366826f1c2c2f387070d3e0b52068c4eb070609ac09b80d1138209245a58b5f08da38e45b0842509f22d62124c0d108aa2d7c042810309fe2d62068c255026e03443ab826b08aa014422d81bd04922d2c5b0846d015e184415b82690f922c0472592d50d4a021434490c30426040c3b6838f05fe47fc2f9841a88b7073450e425586ea0926068817a826f299c068c0d102fa115426d40d182f22cac13580d101aa270409b8b610c7e0954569413786761a845af40d181aa15b4135805113822d2c5b0846d0a92095456980d10fa21f4c614883b278e374437088b481a30cec1b080d1049237845808aed026e2c5a135c26b08b62d74135845b08e62702135cb5104d626fa22dc45b08ba272208ac11501090cae1958b7287c740cc1f1903489d70e0c659846d1489138e2ef921a87a704ac8d683491ba50e9e1d3902c87433fbc76c83d31fe50d0e11c83a0855b07344cc42a183022712129c6590cba2a22107c2a114a900061a581f3041e00041b58d392289067647382790242186c10384db0c92107c0ff8385030a04fc293820b0b6e4c041208e270686178c1068253232e01744ab90f7033907be30d82070c9249840f783970559136e11c81c083df07bc7d1864924c2068423a90b4899f024c304893e897b044c4ef42f98c7a18fc06742f5a8920be417a8a24854326ac1508a528977039c7ad87f28763273c4e682a11331076625e81d8874b08e407184170b6e0b6213dc3c304720ec41af800b001244b413d858b074a12ec1a843b187621dca25bc32f07de3c921d4c3a91521129e1b785da89471274a1e44a1812e4b8411140b5a02640b480b8eef1bba376405a903887ab0f541f783dd21410f5678f83d51e45127e8f392ea88c305b40c14131828204c222bd15b049d0f36891851c875705b40a343a9826a29aa1d3d029079a40ca129c25309aa135c81342538f5e4092125c24b13a502361c1808c836b08e405cd14d0381025e04b80b90f55025e07f83c3003e127411c821304a614dc1d583a9127a002404b40ffa2b60e940da83a70b1603fc111438388c2115c4df408d87060fac11c849f044606d4109808c893f040c8ad438387d647d49bf838302da4baa24bc121087e149c0e043eb81260ace15983ea87bf224c4e4435d87be16dc1ae448d87ce428a245c3db2131095e4e4825713a1025e109809704a6002c493409b8472026a243ca6f16a623ac5af44778b7e440a232c49d08191106375874b01de03cc7598ea7039e3aa204dc2130a81011e04d804685df0bbc02342b7856e011a157c2af008d10e6a4380468853160c02344258a8e011a0a2c145008d103e36a8046812f025c023440da5de011a202c5a5008d01ce0398046814f029c02343cb899e011a006c00d008d036e06d80468783218402340d381a6011a1ced101008d0e3e44e8046870b2254023406380c6011a0dec1bd008d0dce403804686bf1f2c0234107820e011a1abc6b1008d0d46405804682a7054c0234345a4fe011a19cc6a9008d0cd62d98046836306c402343319042011a145c28b008d0c9644d8046803300640234321915a011a18fc859008d0c1619a80468607164c02342db8e76011a169c6f5008d0b3e3ff8046859b197c02342c9a736011a163d2a7008d0ab6a428046806b00d4023429ba8e6011a148c767008d0a36901804684e70ce40234271a2d2011a120d107008d08e62b880468427153c023420b8ae6011a104c48b008d081e2438046838315fc02341ab8afa011a0d1c57b008d05f62aa80468283154c02341218aa2011a085d27724da08ca081c675008d04062f183308187110c2ea80a28183177c89240778d0a3ca2038c71d008d006e023855502c207cc1ab8179003601c403b8971018251cc48080c306de237c0dd82730b420ccc29792d90216448471b926f04c9030e181813f018502ee132855680ef04040bc801b03720c0c0368077002a008405d4101803601b403b817903720c0c0a34071808e006c0bc83570aaa01c4a398781234e04040dc807706060082080c04712021a9c25282ae80e3011c00d8071001201ec03b86310da901c6038890101770d5c0f981a30242144a038c01b002a485c252810100e21f7c05d82c9024502ee023857109dd01c602385710bde17c427a4021a46e051a00dc04700e205e405d83050f3e008400d803302463c4488d93a723c604fc104907b0ae219d41ee8895091a05f205dc021035600cc02380710382478c8e781030ae2446c43c81ab0042006c2aa857f0176) (ReplayFast.packedGroup 6 0x4c0bc86910236020c001809306d603840f9834b079a0a4c0ee40e1819e0384083411b817e004c0bc83030412061c1d841079d6633d41ed83e71d5e09ec75640db91de47340674013802606b405f812f01b60b8c097912305d5036e097841281af445411a94110632033414d40138026013406b4013841204bc00983c3035a4b8412740d7802606b42304013841204bc009835f00920824097801306be05ec0b081ad05360c1413e831d04f6115c24e82c701b60b348f1807323a5004e0d1817b02fa05840978209017e05cc9668773127a442424e811b002614dc097801e8027162c29982950746490c00981f9275e041c1688332817f02fc0bc93f680c70fc403140bf82f6082406b80bf025e0ab42414187841226fc4cc854b1382105422a863f01c24e34a1040d7825e082404180bf01ca05ec19482d5015e06b40c380cf0d1a3ad4138821d12a6035c57641878356068c0bd80bf041204bc1a583f108d2120c15080850546236c24e832d052611940cb911b049102fe097820903e2020c0d280e5017e061c750859b1ec618d20c3c1f1017e06941d780e50412061c57580af14b9061e1048455030e07440578b4b0cc21fec22741d194ca233453341a583a206940bd820901c218fc1d8868d04e106960978093034907460e881f1841204bc0bd8999050211e44e541d183a20394104812f017e3cdc0d287bd07b63cea0e8c0e5025e1a4432841ad825e024a0d2c12f0106039476280e5025e020c0d286911d91069609783da817f04bc104808301ca032c05f81a51d8a06b499a83db1d9106b60978209017e020c07280cb071e069667b8cf9041204bc13d91311d860f9c76441878d1a04bc1048083030e0694138817a834b2d540578a72830f04bc0498ea081af061c06b8aeb158e1fd431440d78cc2035c79e418794b608fc52e409783ae025c111416b847206120afc2e3028b46a4209411da652104a08cc12b0065044ea0e93430e0d029e0d68b7480fb04bc10581c1229a082c18f8303011e04bc1388273059e05e4334868b08ee039416d81c1014e01f42e0863b08b2075c067924b0232353c08989111e5904660fa83be8227033c6a78911010a12d479a407d825e136c8a6807d04e1023e0978611011e082c00e8331064a0d14053cd6908763502047c08f014e0bfc86185bf0289029e053812f011e040c3e3830d04d216049fb40e386aa26c2053c08f00a2029c34486fb0a2e0612053c0e30b16029c308812f229a136c41f40e3814e023c3088051025e45340e080e30b2e1be4344873705fa1b72071c2391af1029e047861100a204bc1e0829108a6149c0bd866f014e166434486dd0b2e09d433e836f01c6088c8d38d4c81c70f2c887807905bd029e17e837e811f029c08c83c1025e040c26d853902fa04744df80e300a206940af808f0226287c5268a4f05ce061a0afcdbf1431023e097811909b614e40718051014e0f040be89bf020604740d2816b0f2e057c0478a57149a290c39f856f082a201425582f2811f04bc08c84db0a72038c02880a7078205f44df8103023a06940b5879702be1cf472586a521861a240478a27143e28742b78415100a12b4179408f85c2046407180a7011e187c4fb41a5934626bc4d689a106c20cec173874306ed047602882b7039a071c4cf89ad134226a41a081f08233029c028812f030a04640d2811d05220d1415684f9143d047609780a7023206940288185023a125407186110cfe14a429589bb027e14f434981450bce333c8ff837906f635a434f838d0666182c1128f551e9a2e8479741a582f226ea08cc11d092a04bc30881a500a2029c4e682690cae04644e741a585c20dfa08ec6890d4a038c0538051034a07440c2856d139a0cec08e41d1937601440bc89991c9627320d2c0a7139d038e05389cf01c605e4053812f02fa07044dd805109b606144e6833b0ac604764dc86e90239038e07180a700a205ec32083b081c7038c070411d85ce19b2071c0e30152029c3088051025e0f0414884530a4e09048ba813f0132010c0c2817b0a7a05141bc88bd038e4dbc41e884681c7038c08e83c1027d038e308812f0446075c05380510cfe038c0c2811d072e0e6c1cc817b0a7a05141bc8693117a116c97986ef038e06940cb82111efa3f2c1018fd4823b1844097822303ae014413485c126861ada053c45d023a029c071c183025e136c0be810302560adc0bd40a783a21174097811d08520fe41e0841b0472038c19e84db02fa033c0a984d30c221c4c13480a70b021ca42d485c308f63dac7b08f77007612cc113c47d10060e520e8c45d025e04741e0841b0472038c19e84db02fa033c2918521020609a405385810b8609fc82a80f501f63cc40e88227045a093213fc12f0836117408e83c109b605f411c80e3067a029c23d812f02a61ca421483f9078208e4071833d09b605f406783bb020618440da8379117a0b0492593a903c22ab40fe827f01ea3cb20dac12f03690936144812a83a33d0c0a58f4a823b117420d811d092a0744126438d91d220f411141d18c2204bc08e888f00a20614134837f087a0e34113822d0a9a07421c6c85b07f2109c1c680f510a5109e07680fb0d590936308812f0836117408e888f092a06f412682b70ac235a41d6874102f5093620d845d023a1254308812f00a2)) (q (ReplayFast.packedGroup 6 0x9dc81c86970c461394131853680af012c87e903a809f01ac02b901724da3bbc1f6820707ea012c81d84df009e06ac0b884c7111501ae2fa81d71dde40cc1a381ed00d6405c21e8eef068e47c422581231f1e40e4079871f0b56069401682bb202501ae0b883cb03820e14109888a80af3bbc1f68eef03b6174c10383f5205200bc13b9039009f048c14c857480970fec81a83f5205216b41fe8eef005e081c2e787190306012c7ac81ed1be6206c87f83950952013a025c3fd07f640d477781ed07f640d40d183fd07ea40a40c185cf0dc23bbc01782772072015c80b926d128e13bc091804b053218c202bceef005e16b438c80f70349012e02b83fb206a0fd481485ad07fa3bbc103816f1bb6377c0058009008a012c7ac901303ce4fe4035903b0b9e1c646f9881b226a069a035c4e52221015e02b833720520f9c7b1903480af376c6ef8eef015a0fb4814903503b2060a027c1711115010e06a8185032e1b448f340398d2e0a32013c8fd006a0612007c0270086003c02b8039040e084411185bb009e009c00780390086081c1118609127e1b1a027ca351c86013c184823523960bb201cc043004e027c01c8057001e010c70e84fb00d60d0c06385e5012101ae02b84fb0086003c013806b018e179411a8233275250b420940c78c2e16ec0af406b80ae010c70e800f004e13c448f84130b1613eca1693a923c601ac11a409f8086009c1118057042216ec30b85e509f63874007809183f207ac11a40578086009c02b801307a901de1428309013d015e02180270026074c111400f8122031c0e9819d018e010c013820704220e6c04885bb033605e402b8609001e01dc09f81490256060a0a4c301024501de1b488bd05fe05e449d812b0dba051c39991210291015e063802700860244103819b04220e6c0ce83850416015c09f88e7114a07bc01a915480af08442dd861512d2390c51a805711ce01dc04081bb897e271202bc93b00ad01de0e88eef025e3c8c03b846705c90676063818f840e0782063c0c70472024414883430d1d031e06383f111a1031e04880430c36387427d82cf018e0fc4234818501aa041418a80350256330466a872d0cb2244a063c3f108d2041466940918086009c0484075a6764b341e9404f80ea081c0218027046a013c06381bb0372000c9808219042a0872063c36f1bda05244c682310b7a17840c74075850a081c02180071392013c187807503d20d341e240758d0a4222027c207004e28d4021c225018e234490b899d00863854049807d011e009c02793a500ea13fc1df404f818e024c0e9804e818f089404980430182009c0638409072e067412f8247138a13e4500419d844a024c01380c1018e10241cb8043139217e43248245030a13e462940c781261e1c0608497070a082c1168787018e133c0bd819d03dd08b6021876f02f208d20e9c08f0c0e18340e94225847208920d4c22d073904b628b88fc816f1294157406b84660dbc22f4043835208fc0218027016e030404991a7011620f41cc823300d616042fd812d03c3048426d412d846623f409684a7199d04b609684dc835308fc0218027016e03041b58093234e022c41e83990d7e1acc119806b035217ec2ed84f100ba078426e88f71389037e1b5834b01bd08fe04980270182102405bc0c10f0e02da060c207012502de2db80c1047e08cc05b85e506de0d8a11fd197073a149c112c385012503062c085fb018107e600389c904ba26ea023c047217907ae119836f04620c9c0fc90d9110d02461118039840e093a013c039047e02441128241004e092419b8207070a08e41e59277088207ac4e44249847e0cdc01385f100ad09062f183f70482105c4999300844b024401c8207044a0fdc24b4225844a00e211fc03901220904116c5270709024644c80910072081c21e81d6844b081c03e86930bd21afc33e41d389621852048c039004e02441e5838481233d8c02b4027812200e40e98337004e1912048c03903a6081c04883bd1a76075a048c039040e02442e182d883a7081c2f183f70b7a0b64048c41702fe0e72027c0130d2500e6049803905c646a42f18239012216f402740918522185a027cf632246015a01cc039235208e41164039866e448c01c8435085e1704048823f009e06a499d8649127e10142f6822526f2061412a81d2847f448c19b8393044a021c77a42358bfa1432116c291102d074e83581d30c8d089619781ed0c8d07ae37583930d0e07aa10ed467043a3bcc0f69048843b077c0f08f0a83a30cac0e8421188160aca104d2eb01f6203a094c771275204a20dfc34906020da413686fb116606fc153844884070f1c91041f18c96241432741d18e160a9477641ad8c62103a0d2c5d300b237cc9178088830f1be439b416b87ea01c20b3c4b904a60e04542412f8b1e2d6208dc4ff030902fe05f850709fe046c10980848237004c26d8b58820f004c09082910c82136c2938241289a48fca0540bf96be023c05f816701a2014428a40ff811e004c08d40d1811e004c081801d078203fc0688107025e024c04b412f80261eac7b19329093d041e047801307d502fe5af8051002602fc0be81c1020e05aa08dc23707d5041e5af80e1811e0fc205fc17b02f2299a041c5d103aa122440c86791252484c10882ab14f5004e104812f017e) (q (ReplayFast.packedGroup 6 0x103a025c2970645011e016804312ee20f40218429005a10240258047002e01347db8f9b00ca174434381d513da1ddc3f587e91f921ed440f87e311c2477c41b8fa701b20aac8ee8fc6809b010c214802d0812012c02386870aee41a42e981d5104e134433c871f0e4a2064852907b091202542d7805c8097010c00b8fc12146135c22280bf138a09ac077843d1ef1011e02191ed0059010e01683fd00de0fe41ff80170296492c91f80431ffa3fc40638f488083010400b404382963ffa020c15100a500b6049802d007b0f54141805f007a42a41f78f26807b0fb41978f22807734ac1f68e84805b00b41718017030601340a78cc50c8500b601683af0826060c966804d285a10e4017c3f1004d00b600b802f005a0024898402d802600b430d81450472048c234872b23ee0212016c0130c36005c016802f829e3c7a016d2e1285a10ac00f91a9047214142028005029a34aa00bcddf1bb6005c81980130052081c0169035005e40b42f191310c363d8c8d480091dde08e41d29133015a50b4814402f802e40cc0148207005e0f74777402f802e40cc0608028805b005c8198029040e0f9c1ed83ed205240b419b8eee8053005c8198029206a00bc0168eef08060ff4814902d0b5a174401e90130076010481c871f096609dc11381e5039e13548119017243a40ea020c017206600bc0168eef080640a401e9013007600a481a83fd205a17442d680411fb212d43eb815721fe408c40d804322ee089c0e784d309aa405c261903a808700b47778029206a005c819802f080640a40ab90230fae1f648c283fd205a174427f8719076e40ec033921d202d010601e9013005e005c819802d1dde0ff48168403205200a481a803f0116469c80b81cf008213fc392804320460a640d64041807617442d69177182a206c13c90ff035a0e5425484f901aa04aa01ec02d1dde00f481c80952046055c9a68fd8807b00a481a871f002e40cc0168eef0082469c80b802f080640a441e8c2f1f1d00b603f8183005240d400b903300fe012c816805b03ba00bc2259039008e404c01681e7106e207c16e803d0111011e0149035002e40cc03f804b03ba17240ac88ed204500be014903507ce0f6c1f69029205a166c7774029802e40cc0098029080e1242014c0172066004c2488029206e3bbc2009029005e060c091932f2026068c01e81df1392123c296901704e24fa40d8837080533bbc0c18029007b03c407b805680533bbc00b90330246060c997901303be00a40ac83fb208202d2014c01720661004814802f002627f41d990391f1e20bc07887db00a9005e01e826b002e40a4023802907ee40b401e87bd1dde115405f8443088a060c0918159206e3e3c22591f1265e0ecc23780b4805311540238029205a088c4bb8059017e111441e8f8e805340d402c8047002e40a41fc8eef007a11540c1804d0896013c0f690391eb216ac38f80f90052069480b83cb03820c7c21d4059807a09aa023c047007a005c8148ddb1bbe1ef413d8eef07b240b201ec017205200f402c8061205a0f643c38eee80c3016401e80172052115402fc7ab23520024081942c80b300f4023c017205240d41a383d71dde4b7c816403d883e005c814818f072e0e141058047206a017c02c8eef013240b42e8803d1f1e271407284d52076270422190370456405c34385e70c4213f48929039011e16ac041403d80c200f202cc41f031e005c8148397070a011c02f90350416115403f822324da07b480b805900d23d6401480890efe1e0c33c880108d611fc242865d0cfe066481b406980fe013c0aa8fd880bf115402f903700d23bbc035822280d3005c81480691f1e03bc6a48f5880d3465c07d8f5880bf40d402f8f8f01fa03ec77791971eb1017e3408017205203cc2238eef07d202643fe82f72059011e00b9029072e107c0e283f71dde40b402d8047206e03f40614047870a082c2714017808e005c1c5845507ca0e9c7b18eee808f011c777805f031e005c1c58455070a0844432820b0796217c27190171f1e40dc11080f3088e042c4ff404780be048420f8017071611541ff8385205a149c105843f09c6011c0bf90371f1e404c22185d500c2255c90283b480bf09ac04f80170122017c0348455037a0ffc207838b011e492c91f8fd9081a3d6425a8421062632da048c093013d017e7c783ff205a111405f826a802f005c0874045808a51a406440178122017c00b409188aa0f8c1c581a880bf1a1c81a403d888a028a00bc03d00be40d48cb8f8f002e2264816405f88aa0f8c81a8eef013e00bc20f917d25a2121201ec45507c640d41c5803d083e063c02f8eef043200bc0798f8f0dde40dc2e6831b24da024202fc45507c600f40c790350b5a0e2c1c28409111e35041e5813b2076172c2cb8163202e40dc38c800f1f1e017c8ce84c8807b027c01e845507c60e2c97e8408821f40d41f0809f08aa031c7ac838b11321022063c68701f610ca04fceef07ca0e2c22a81d70422219404f84db0382082c1359277017e138c7c78447206d027e04f8f5907ca05f4109817503fe083480981df047a12d44458fd8813f03e4087409183b6405a035c0f30dde3e3a02bcf5923e23e3a025ceef02aa3f6477783ed009640ec2f683f52052013c7ac80291bb6377c09181a3035607b402b90170ba6) (ReplayFast.packedGroup 6 0xfdc887808f07f6131c03c872d00420bc48ba826a808f010c11c92bc805708e40964005834600ac11c88fd008e00ac11c88fd000a00d600b84d708390016015801702a20012015c17b04724af40248035011e08e4a47813f02da012c01589550446182402886c7062224fc35c91ce80a314940ae800f127e24dc02c402b840e00aca2c872f05961ce2025c049006a068c2054035847205b495f80350346084201ad42d0faa00d2024c1a3009208e495e8239027e1f1c9fd85250e82146c02584cb0346104415c80328097023c0cd826b0a4a1d0411c948f027e05b4a28804b034606bc069927d03c603ac4d8404b811e066c13587c70a4a1d0411c88fd0a5614a416182cb057a068c0b9841113c20ccc49981fb03ee072407140478446011c3e04049847200f695f803c808b05940524035805e1ce2015c40122b50056385813f002a05e401589c5075200b458d8b7906ca00d40098207065604bc38293b50f9e18a201ad0af01ea03f407d8fc91e56465c7bd402b802a13fc0534015827e005a008c13f00aa2712003c0150c8200541e080350092005431e8011030a12fc003804502f2004c3b7802a808b001c01a8051002205e40098053025601141a48e0926ba012c094885a80a700d409f81828097012402883030e1604fc00a863d030a26c4172853d1dda077c80840498022001c0bc808f005e034407f809300ea04fc0a34035800e00440bc87bb025600d4047802f01a203fc04983ab278100d600387bb002205e408a80070f7600d400880150c7a19540bc812b0342004c7fd80f501fa3e0c86d8ede806b004400380150c7a05e43df401580a6012400381790022005402587bb0256071c01a86550f6500d6029804900220144003817900961eec00a836b0e8a050401a834f0c6e1b6c001869b0d3204cc11c81ba8097014c0248051000e05e418183b1130e001c01a8053009201440bc8011002a02fc00983070c5a012c14c866b0ac21a4c08080931de20e0c2f283d1074212f44cd405380a2001c1b58179019e032c0f985a70436064489f91bf045d012600992f1002600ae86d88d6802b023c068805f01fd0046003805102f2004c081802b002a06140298057009213fc00883cf1e46436c06f814311ad0126028800702f2014c02b802b002a0c0c1d8402b8026040c04783f102090056003801300a2261c01a86d10d7618dc3158389060e16042b086df0d2618640f5401180a2001c0bc8013020606141f88057060613fc10780811581002672b8122800f05ec1378007012605f400880090026128410884db046d0046003809304de02fc00980970f560232005d12f0a6d001e005817d00a2004400a800b011e01441818079077a01ec1dd810b000e0dbc09b86d6802b002c047805106120dbc00a807b077609440f986c6802b002c028817d0023004c26d82b48017023c137817d02c201440da80150022018c030830b06a625c4005802b0091002e1a980130ac205f409c8d3300160a74457806505510126047806106160d4c02881b5002a018c0be801112e2004c1378067019a012410840678026158414e82a90b820196306821880c301440098561011e06d40318015002209bc035806900de006c132806706b6264ca47816d00ca04f40458667287e087c32985c100c1019e028801500c601a4037801b11fa09bc0be8067017501be0b08353263a3efc29f829f269d01ae02880130ac2023c0da806306060e1c92d8601055201ac1a982291af501ae0478051060606d4009856124b61f9c137801b022501a616b86d680cf04f47df91d6802b01441b78006802300540da808f00a2004c2b0801100ce2674345822280cf004c05c852900a2001c0dc83030dae18044a486c6800f23f4028830306120a1409f870b000e02f2008c0510d9e004c2b08009036a023c137817d037a018c4aa81b9239608c418c81fb00221db2032d48f02da10c47df80d680c70144181807680c3004c4df82f510ad017e017915b117e1ce202ec213093a24d2028d3f700a2082c148805100fa018c03080bf00a201f41c1809304e605e40728013020645cc778805d040a06344cc405180be0144072801300ca063c049893680cb017c030c1790026039449b8df511ad017e028805f02f20f041d8405f82f2004c07280bf0c7e18f421282f901260e0c42d89b3137e10544cc854b08a21ec202ecec71f56021c0b4405182f20394009805d05f2235c02e89c509fe18fc02889b313c608ec502405d82f2061402e84ff07e2023c25f8057041d01760c280e1030a13fc57b82451581015e1cb810680ab14f400b403b805e023c13580570076015419b87c1020a253c0134055805e010c204403b805e023c135805703ae088c97583cb08960aec01386eb00760bf42ad8aae8077075c047826b25d6088c02a803b02f501560bc805480af00bc0478057031e09aa02bc429008624aa02ac12b032e1314888872e80771b1c00d8054805f00bc01d805700b70d9c28c802c80af00ec017824e80ab17f402a403b80764de40164055939208d412582428077024c017805500ae08e409081c1003e00b417184e1085600ec29b405984ae275a02bc491012d014e0498054805f1cb4029802e80ab004c01e4053812600f4009805306862222029c093023a00b2027c13f219e0424038404d8946)))) (q (q (ReplayFast.packedGroup 6 0x27241358a43134e0ba42fb89dc802300445208001800a001c02d80010692459c16785e702f209cc02889bf139227344cc849b095e26cc05482028003001c000805b04e60144008937d02f209cc02c810d139a13cc4cc4059800e01444df89c9139a152423193d710821fc4211838b0999000602d817904e600443df8005000e016c8b38001059e179c8a292208003016c0bc836d00a20bec02f8059000223bc3604059800e016c0bc8051002226fc4e489b300b202cc28389a880bf0014003805b22ce0b3c2f3922080b701544dd401180aa002451382d3002101660038051137e27244d580b31365004600e801080ab001c02a4057800a0d1200cc05700420f2403c929b0031015e02d824e804300140104051800e014402ac9c904ba26c2029c005070901464dd80091396014427f89c480a3063c23c402d831e00b200fc4d3003d00ae1b7802a802b002400a404f800e175a01cc009007101360a0873480970024146404981aa29aa023c6490515010600392fa805f084c263402b8d2e0652014c0090669004e07687ec801b0b1c164839f07ea1b640264009800a0034004802f070a0bfc0bc813f00264d94082801f80521c1409a853d14c248d45914013800a003400482ff027e00bc1c28029031200140bc800905fe0c040178385001a04ac09f80290e0a060c6fa8013011e097c195401383fa3d2452c80af1361003600f817900120c04006812b05fe004c05b85850305004e002800906f6007c009836b001a00740178385011e0c0417f802b2692011c2788071009e478c9148531046645c487489330081011e004801f00260dac0bc8301001a04ac00e802f011e0bfc2ed90c9030500ae002800906f6007c009836b02f20c04006812b003a00bc1c2808f05fe0eec1dc81832192269488e8233015645c4339401f80260dac00e8009005e023c17f8deb21b6153422681fb0bb608cc0c984f080270014004802f070a023c0bc8013055a0f7c12f8354802700140728009005e023c00e80e702f20c04006812b070a0bfc0098deb134a007c01581670cee02bc75081551e5900ae76581551f01007e073812b033e071c7c04013800a0024017808f003a039c0bc8301001a04ac1c2803702ce19dc0cf80af003e37d40158005001200bc1c2817906020034095808f003a039c01b81670cee067c057801f05fe004c27682ef0a5e14c41bd8379013a276201bcf8b02963e0200fcf2f02963cb2009c009005e05e4180800d02560ff40c1400d800a00240178345001a47dc21c872907ea0b22006c005093a0d141098009060200bc0bc800d0fca1194394816a801300140bc8047001200dc09f91e300260e145e98005070a0d14109801f062e00cc12d878f0db1004e0028009068a004c0238037027e12440068465080600ca020c3ad03b900260048047008237ac019404180820026024800d02f20022024c1790092479c023911b00590126023802d17a600ca023c0470df61cdc2db8179000e01240df80930c2e178c16681188093011c37d87370092003402581bd00e63d8c019404b808e1bec39b8049001a101c0194049800e13c40a983fb06b9011e0238037808205e409180371cad011e95e803302f2072a01bc005068a024c90b84070f1248f2010c3850059001611c80050416014401089c501aa001c0238053009200dc08282ff08e204ac0d1804b00aa44942718186809708e4010803b800e2dca01bc1a3009208e401080d5004e0614293803b009600dc324812b098a45ac1ce403b8346011c00382390042009c10590eb09024c0c0cc8223257a436c25d4037806e00ea025c1a3009200140238369000e08e401080d5138a09ac025859101b6238c7ba403b83460124003823900420354292803b200642ac23891b704d500de0248053000a011c1b480070472008406a8051041600dc32c859115462c2461b8c0327a204442b3404b800e08e401089c50416039407380370302012a024c049008d014e010823916b1011e11c802116b2014c023405588ce19647fc40478472008406a8185008e0c54082812b08e204fc00389c507522a8c23381a31fa5014e11c8021030a011c18a8105004e1a945b28b05132a2c6a023c2390042001410588cf0029008600380050a4a00840d18179008e26641f881cd09f202149b2915d072e225c4e64047804213fc4e540218346011c02983f1004208e4002813f001a0bfc4844053808e00140bc805307e2119c135851714da0014292936502ee45745c28b090bd61a94433405384d6011c002817916ba0fcc533851726ca0e445b04047808e13fc5af4047808e13fc5c14047800a05e402884670cb208e41058047215e08e437186e9164229bc0248b0b02221364029816d0db23fe426a84e71fe5014e11c902f01423f4c0cb92f280a3001c028820b170d014610589cf0416097c562404b83463ee2024c7bb0009011e7ad90aa800b001411c84e8800b00144e58b33000e09845c1403d85320c8a01dc239007a00b2015c26b25d5008649580430f81001611c8525000a00ac024802f011e008403c8fbf221e46dc2c5859503e10086002802b0042012402381a3005e03a401d40498042001411c8049259602641fe888f0e6d0126010802b000a258439c8147098a068c0eb40218056001411c85270a3614942f18f632352) (ReplayFast.packedGroup 5 0x1b3492d80530b2a0064023806301ca4af490b923d006e13fc150402b809e006c3dd80388047013c00d803906d201c4009940d00d5006e02192bd002600d402782cf008600541b48023267e1954a0681410e8a0d3c2df82d904ea0b7c8d3806d03860ac400184930056006c016842d00c100d602782cf0086005495e80230126015c10383fd006a003e0248b59160a003c5a740438126010c16683fd0205010e0378deb008613c2037c013009e0da4037865500e30d2417d837c80df004c049804f06ae16fc1fe80710d321eec36d406b8026195499f834f026100a60148015802a00240098287119d019e24e821300ca0c8416182bd00cd019616282bf00cd01160fa8008803b11e400440138e260022007c33f003a4e2c03240098012004c0074005800a011202ec00500b90006104800080d3001412d4007800e026a027c04f0001019e002813280cb18a40004029800e00a2031c00708e9018646b800080bf24dc000405b800a21e202cc8fb0001015612f800080a3001c1ef402d800e4d6a010c85b000100762b58000803700148bc4019800e193a009c2610001004600281c080170014878800a801f00240078001000e062c1ba817b000e00441ef80e5002611d47104013800e007416980188023001c008801b00262e1c00e8019827e0cac00b4013800e2c7c18a8b850f221f4c41d87d118520dd43d188fd22521514042400f800e2e0a004c007001e004c0048b828027004c0bd401182c20042009c007001e05e4598400f803205e45998021001e0144009802c80a300040038005165211cc0108b370e7e05840be8acd016201443a293fb0fce4f2c04286b504ce188c2a1853709322cac20a86590ade3a449984051823e0002009c1790042006c18a8012801f00640bc8b3300a2015400d8cf31562021400784f9154a23f202ac001003205e412c8acc80a305e4010802d800e000459b8ae70cb603944bc8e2080430b4c00e813f022e005a00cc17b0002002420c800100122d7c00c82730c92011c5c58b53119a2bda00cc00100122d7c2338b89090e00b401080e5077e00647de402d800200245c58b89090e2d7c537884d109648cc3ac8b210dc21eec58592d5022202146d486a520b6003c5604019800e081c30d80188043001416791670bce169c01686b309820082016c0070b4e0ce41a582cf0e8e1dc400182011f3e1a7c867802d0095004e0038b2b166a2cdc5988b29000219642b7841500261fe2008c2170035000602a89bb00a205e40008757076226640038051137e27244e080b31366011c4da8247136100064e78005000e0044000805b22ce195c0bc827300a2)) (q (ReplayFast.packedGroup 4 0x5e400680cb237e002a006c1210021002e00a805e80130024009800d009e0114109800500160dec008801d040e000c27f800f058e0314033400d8f76013a005c005002a00ca002c005000f002427f803b00aa2aea002c00908f2002c00280070256065c00a818f0aea003436c93a900b1003600a80310642063c027849d04260054091801706f613dc032400b80260014003812b093a040c1098197002a013c88d8439064217b484e800d04e24a6c005818f0aea0162006c013032e04ac95c861d06e60b240068351004a01a2003c179009d00160278179009e001400e800705f60a6401e802700a604fc00f4007809e001400c91e71f7e001a00cc0090da2046a003d145036600a2002c01d031e01143688125000a10e41dd8025000d0016027818f002a001417d888d134a0162002c009009e01140818005080213148a2801901ca1c8a00cc04f228a038c02a8050800b1274092804f04260d2400a82c9051e001488d93a700b601040ee4005802a013c1b48959036e001200ac04f0032024c90b804500ba4af400a801b007e05e4093401b8126011400c801a802b005400d877b00da505200ac213002a0b3c008804b08061a74017401b90e2015a00cc009003201740fa40198012046c00980090056024c011801b009e0d64139834f009a) (q (ReplayFast.packedGroup 1 0x21244d284388007004c0038045001243243b893a90642000c06e815a8017005402c40018002002c004801521920082000c00b000a0054000400b809e) (ReplayFast.packedGroup 0 0x9e00140bc8009000201140038465058e1714001800b086e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32487 : (runProg 6 (evenMask 217) (s32487,get4 s32487 0) p32487).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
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
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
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
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 54] [12] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 54] [60] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h15 h24 h44 h64 h72 h76 h79 h80 h84 h103 h108 h118 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s32487 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3691,Z7287,(R u1 Z3 1)⟩,⟨(R u24 Z1096 24),(R Z4819 u72 72),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1856,(R Z5402 u84 84),Z1856,Z1856⟩,⟨Z2653,Z6414,Z2653,Z2653⟩⟩,⟨⟨(R u12 Z158 12),(R Z4040 u72 72),Z7710,(R u12 Z158 12)⟩,⟨Z1328,Z5096,Z1328,Z1328⟩,⟨Z2053,Z5689,Z2053,Z2053⟩,⟨Z2846,Z6664,Z2846,Z2846⟩⟩,⟨⟨(R u65 Z434 65),(R Z4288 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1452,(R (R (R Z5239 u15 15) u79 79) u103 103),Z1452,Z1452⟩,⟨(R u44 Z2254 44),Z5968,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3042,Z6814,Z3042,Z3042⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u79 79) 80),(R Z4648 u103 103),(R u80 (R (R Z827 u72 72) u79 79) 80),(R u80 (R (R Z827 u72 72) u79 79) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5306 u15 15) u79 79),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2490 49),Z6164,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3352,Z7049,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3800,Z7351,(R u65 Z31 65)⟩,⟨Z1167,(R Z4854 u72 72),Z1167,Z1167⟩,⟨Z1937,Z5460,Z1937,Z1937⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6498,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨(R u65 Z232 65),Z4164,(R (R Z7775 u64 64) u128 128),(R u65 Z232 65)⟩,⟨Z1355,Z5174,Z1355,Z1355⟩,⟨(R u109 Z2116 109),Z5770,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2939 113),Z6713,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z503,Z4354,Z503,Z503⟩,⟨(R u93 Z1490 93),(R (R Z5255 u15 15) u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2316 109),Z6016,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3067,Z6857,Z3067,Z3067⟩⟩,⟨⟨Z927,(R Z4756 u72 72),Z927,Z927⟩,⟨Z1754,(R Z5327 u84 84),Z1754,Z1754⟩,⟨(R u113 Z2517 113),Z6204,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3458,Z7124,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3877,Z7492,(R u65 Z64 65)⟩,⟨(R u24 Z1205 24),(R (R Z4880 u72 72) u103 103),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1978,Z5550,Z1978,Z1978⟩,⟨(R u118 Z2776 118),Z6548,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z290,(R (R Z4212 u15 15) u79 79),Z290,Z290⟩,⟨Z1391,(R (R (R Z5205 u15 15) u79 79) u84 84),Z1391,Z1391⟩,⟨Z2179,(R Z5817 u103 103),Z2179,Z2179⟩,⟨Z2983,Z6737,Z2983,Z2983⟩⟩,⟨⟨(R Z562 u76 76),Z4464,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1507 29),(R (R Z5272 u15 15) u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2333 45),Z6058,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6901,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R Z984 u84 84),(R (R (R (R Z4776 u15 15) u72 72) u79 79) u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1812 u103 103),(R Z5356 u84 84),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6252,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,⟨Z3564,(R (R Z7162 u64 64) u128 128),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3990 u72 72),Z7584,(R u1 Z101 1)⟩,⟨(R u24 Z1221 24),(R (R Z5061 u15 15) u79 79),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2037,Z5595,Z2037,Z2037⟩,⟨Z2807,Z6592,Z2807,Z2807⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R Z4248 u15 15) u79 79),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1413,(R (R Z5221 u15 15) u79 79),Z1413,Z1413⟩,⟨Z2230,Z5857,Z2230,Z2230⟩,⟨Z2999,(R (R Z6763 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4568,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1557 29),(R (R (R Z5290 u15 15) u79 79) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2365 109),(R (R Z6100 u64 64) u128 128),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3237,Z6953,Z3237,Z3237⟩⟩,⟨⟨(R u24 Z1002 24),(R (R Z4795 u72 72) u84 84),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u44 Z1829 44),(R Z5378 u84 84),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2603 113),Z6350,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3641,Z7216,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3739,Z7309,(R u65 Z19 65)⟩,⟨(R u118 Z1131 118),(R Z4825 u72 72),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R Z1865 u108 108),(R Z5409 u84 84),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2662,Z6426,Z2662,Z2662⟩⟩,⟨⟨Z164,(R (R Z4124 u15 15) u79 79),(R (R Z7729 u64 64) u128 128),Z164⟩,⟨Z1336,Z5114,Z1336,Z1336⟩,⟨Z2068,Z5704,Z2068,Z2068⟩,⟨(R (R Z2861 u54 54) u64 64),Z6690,(R (R Z2861 u54 54) u64 64),(R (R Z2861 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4302 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1464 u76 76) u84 84),(R (R Z5243 u15 15) u79 79),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u44 (R u12 Z2260 12) 44),Z5980,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z3047,Z6831,Z3047,Z3047⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4668,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5310 u15 15) u79 79),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2505 49),Z6172,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3373,Z7060,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3829,(R (R Z7361 u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z1192,(R Z4859 u72 72),Z1192,Z1192⟩,⟨(R Z1949 u54 54),Z5478,(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R u113 Z2726 113),Z6512,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z247,Z4184,(R (R Z7807 u64 64) u128 128),Z247⟩,⟨Z1359,(R (R (R Z5193 u15 15) u79 79) u84 84),Z1359,Z1359⟩,⟨Z2136,Z5778,Z2136,Z2136⟩,⟨Z2958,Z6718,Z2958,Z2958⟩⟩,⟨⟨(R Z507 u76 76),Z4382,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1494 93),(R (R Z5259 u15 15) u79 79),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2320 109),Z6024,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3082,Z6879,Z3082,Z3082⟩⟩,⟨⟨(R Z932 u84 84),(R Z4761 u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1761,(R Z5331 u84 84),Z1761,Z1761⟩,⟨Z2522,Z6218,Z2522,Z2522⟩,⟨Z3495,Z7128,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,Z7516,(R u65 Z68 65)⟩,⟨(R u24 Z1209 24),(R Z4885 u72 72),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z1989,Z5558,Z1989,Z1989⟩,⟨(R u118 Z2780 118),Z6560,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4220 u15 15) u79 79),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1395,(R (R Z5209 u15 15) u79 79),Z1395,Z1395⟩,⟨(R Z2184 u108 108),(R Z5824 u103 103),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2987,Z6742,Z2987,Z2987⟩⟩,⟨⟨(R u12 Z568 12),Z4508,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1527 93),(R (R Z5276 u15 15) u79 79),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2337 45),Z6066,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6916 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u24 Z990 24),(R (R (R Z4780 u15 15) u72 72) u79 79),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1817 u103 103),(R Z5360 u84 84),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2558 113),Z6260,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3575,(R (R Z7172 u64 64) u128 128),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4002 u72 72),(R (R Z7604 u64 64) u128 128),(R u65 Z115 65)⟩,⟨(R u24 Z1227 24),(R (R Z5066 u15 15) u79 79),(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨Z2041,(R Z5626 u103 103),Z2041,Z2041⟩,⟨Z2818,(R (R Z6600 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4256 u84 84),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1420,(R (R Z5225 u15 15) u79 79),Z1420,Z1420⟩,⟨Z2235,Z5883,Z2235,Z2235⟩,⟨Z3018,Z6771,Z3018,Z3018⟩⟩,⟨⟨(R Z692 u16 16),Z4588,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1580 93),(R (R Z5294 u15 15) u79 79),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2385 45),Z6118,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3260 u128 128),(R (R Z6991 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u24 Z1006 24),(R Z4802 u72 72),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u44 Z1833 44),(R (R Z5382 u84 84) u103 103),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2613 113),Z6366,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3649,Z7244,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,Z7318,(R u65 Z23 65)⟩,⟨Z1148,(R Z4836 u72 72),Z1148,Z1148⟩,⟨(R Z1869 u108 108),(R Z5416 u84 84),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2671,Z6438,Z2671,Z2671⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4138,Z7739,(R (R Z191 u76 76) u84 84)⟩,⟨Z1344,Z5132,Z1344,Z1344⟩,⟨(R (R Z2079 u72 72) u103 103),Z5740,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u118 Z2878 118),(R (R Z6697 u64 64) u128 128),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R u12 Z471 12),Z4314,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1477 29),(R (R Z5247 u15 15) u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2297 45),Z5992,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3051,(R (R Z6838 u64 64) u128 128),Z3051,Z3051⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4712,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1734,(R Z5315 u84 84),Z1734,Z1734⟩,⟨(R u113 Z2509 113),Z6184,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3385,Z7082,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,Z7375,(R u1 Z40 1)⟩,⟨(R Z1196 u88 88),(R (R Z4868 u72 72) u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1957,(R Z5484 u103 103),Z1957,Z1957⟩,⟨(R u118 Z2768 118),Z6524,(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨Z263,(R (R Z4194 u15 15) u79 79),(R (R Z7841 u64 64) u128 128),Z263⟩,⟨Z1380,(R (R (R Z5197 u15 15) u79 79) u84 84),Z1380,Z1380⟩,⟨(R u44 Z2149 44),(R Z5792 u103 103),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2968,Z6723,Z2968,Z2968⟩⟩,⟨⟨(R Z511 u76 76),Z4396,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1498 93),(R (R Z5264 u15 15) u79 79),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2324 109),Z6032,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3100 u128 128),Z6887,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z941,(R (R (R (R Z4768 u15 15) u72 72) u79 79) u84 84),Z941,Z941⟩,⟨Z1770,(R Z5339 u84 84),Z1770,Z1770⟩,⟨(R u49 Z2530 49),Z6224,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3501,Z7139,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z87,Z3885,Z7529,Z87⟩,⟨(R u24 Z1213 24),(R Z4891 u72 72),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2001,(R Z5563 u103 103),Z2001,Z2001⟩,⟨(R u118 Z2784 118),(R (R Z6568 u64 64) u128 128),(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨Z298,(R (R Z4230 u15 15) u79 79),Z298,Z298⟩,⟨Z1405,(R (R Z5213 u15 15) u79 79),Z1405,Z1405⟩,⟨(R Z2188 u108 108),(R Z5834 u103 103),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2991,Z6750,Z2991,Z2991⟩⟩,⟨⟨(R u44 (R u12 Z575 12) 44),(R Z4522 u103 103),(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,⟨(R u93 Z1531 93),(R (R Z5281 u15 15) u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2357 109),Z6080,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3181 u64 64),Z6923,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u24 Z994 24),(R (R Z4784 u72 72) u84 84),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1821,(R Z5367 u84 84),Z1821,Z1821⟩,⟨(R u49 Z2578 49),Z6278,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3614,Z7179,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4016 u72 72),(R (R Z7629 u64 64) u128 128),(R u65 Z125 65)⟩,⟨(R u93 Z1287 93),(R (R Z5071 u15 15) u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2045,Z5657,Z2045,Z2045⟩,⟨Z2831,Z6616,Z2831,Z2831⟩⟩,⟨⟨(R u24 Z359 24),(R Z4266 u84 84),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u12 Z1427 12),(R (R Z5229 u15 15) u79 79),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R Z2239 u108 108),(R (R Z5950 u64 64) u128 128),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3030,Z6793,Z3030,Z3030⟩⟩,⟨⟨(R u80 Z708 80),Z4604,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1592 93),(R (R Z5298 u15 15) u79 79),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2409 109),Z6134,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3319,Z7007,Z3319,Z3319⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4806 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1837,(R (R Z5391 u84 84) u103 103),Z1837,Z1837⟩,⟨(R u113 Z2617 113),Z6390,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3675,(R (R Z7256 u64 64) u128 128),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3793,Z7344,(R u65 Z27 65)⟩,⟨(R u24 Z1155 24),(R Z4847 u72 72),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z1906 109),Z5425,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2678 u84 84),(R (R Z6446 u64 64) u128 128),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u1 Z195 1),Z4154,(R (R Z7758 u64 64) u128 128),(R u1 Z195 1)⟩,⟨Z1349,Z5162,Z1349,Z1349⟩,⟨Z2083,(R Z5764 u103 103),Z2083,Z2083⟩,⟨(R u113 Z2927 113),(R (R Z6706 u64 64) u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z491,Z4332,Z491,Z491⟩,⟨(R u93 Z1486 93),(R (R Z5251 u15 15) u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2312 45),Z6000,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u44 Z3060 44),(R (R Z6847 u64 64) u128 128),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨Z906,(R (R (R Z4751 u15 15) u72 72) u79 79),Z906,Z906⟩,⟨Z1750,(R Z5320 u84 84),Z1750,Z1750⟩,⟨(R u113 Z2513 113),Z6196,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3452,Z7103,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3873,(R (R Z7396 u64 64) u128 128),(R u1 Z44 1)⟩,⟨Z1200,(R Z4874 u72 72),Z1200,Z1200⟩,⟨(R u118 Z1966 118),Z5538,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 Z2772 118),Z6534,(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨Z273,(R (R Z4202 u15 15) u79 79),Z273,Z273⟩,⟨Z1385,(R (R (R Z5201 u15 15) u79 79) u84 84),Z1385,Z1385⟩,⟨Z2156,Z5800,Z2156,Z2156⟩,⟨Z2976,(R (R Z6730 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨Z558,Z4418,Z558,Z558⟩,⟨(R u29 Z1503 29),(R (R Z5268 u15 15) u79 79),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2329,Z6046,Z2329,Z2329⟩,⟨(R (R Z3104 u108 108) u128 128),Z6893,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨Z979,(R (R (R Z4772 u15 15) u72 72) u79 79),Z979,Z979⟩,⟨Z1799,(R Z5345 u84 84),Z1799,Z1799⟩,⟨(R u113 Z2550 113),Z6238,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3546,Z7148,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z3982 u15 15) u72 72) u79 79),(R (R Z7556 u64 64) u128 128),(R u1 Z91 1)⟩,⟨(R u24 Z1217 24),(R (R (R Z5057 u15 15) u79 79) u84 84),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2032,Z5581,Z2032,Z2032⟩,⟨Z2795,Z6580,Z2795,Z2795⟩⟩,⟨⟨(R Z321 u15 15),(R (R Z4238 u15 15) u79 79),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1409,(R (R Z5217 u15 15) u79 79),Z1409,Z1409⟩,⟨(R u44 Z2199 44),Z5848,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2995,Z6756,Z2995,Z2995⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),Z4556,(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨(R u93 Z1535 93),(R (R (R Z5286 u15 15) u79 79) u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2361 109),Z6092,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3232 u64 64),(R (R Z6931 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z998,(R (R Z4789 u72 72) u84 84),Z998,Z998⟩,⟨Z1825,(R Z5373 u84 84),Z1825,Z1825⟩,⟨(R u49 Z2589 49),(R (R Z6289 u64 64) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3632,(R (R Z7187 u64 64) u128 128),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4032 u72 72),Z7703,(R u65 Z129 65)⟩,⟨Z1307,(R Z5075 u84 84),Z1307,Z1307⟩,⟨Z2049,Z5662,Z2049,Z2049⟩,⟨(R Z2837 u103 103),(R (R Z6628 u64 64) u128 128),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z366,(R Z4276 u84 84),Z366,Z366⟩,⟨(R u12 Z1433 12),(R (R Z5233 u15 15) u79 79),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u44 (R u12 Z2246 12) 44),Z5960,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z3034,(R (R Z6805 u64 64) u128 128),Z3034,Z3034⟩⟩,⟨⟨(R u80 Z819 80),(R Z4628 u103 103),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u80 Z1638 80),(R (R Z5302 u15 15) u79 79),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6154,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3335,(R (R Z7026 u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4814 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1848,(R Z5398 u84 84),Z1848,Z1848⟩,⟨Z2649,Z6406,Z2649,Z2649⟩,⟨Z3682,Z7268,Z3682,Z3682⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3726,(R (R Z7289 u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R u24 Z1107 24),(R Z4822 u72 72),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1857,(R Z5404 u84 84),Z1857,Z1857⟩,⟨Z2654,Z6416,Z2654,Z2654⟩⟩,⟨⟨(R u12 Z159 12),(R Z4042 u72 72),(R (R Z7711 u64 64) u128 128),(R u12 Z159 12)⟩,⟨Z1330,Z5099,Z1330,Z1330⟩,⟨Z2055,Z5694,Z2055,Z2055⟩,⟨(R u24 Z2847 24),Z6668,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4292 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z5240 u15 15) u79 79),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u44 (R u12 Z2255 12) 44),Z5974,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z3044,(R (R Z6817 u64 64) u128 128),Z3044,Z3044⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),Z4656,(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5307 u15 15) u79 79),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2491 49),(R (R Z6166 u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3353,Z7050,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3806,(R (R Z7352 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z1186,(R Z4855 u72 72),Z1186,Z1186⟩,⟨(R Z1945 u54 54),Z5464,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6500,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R u65 Z233 65),Z4174,(R (R Z7786 u64 64) u128 128),(R u65 Z233 65)⟩,⟨Z1356,Z5179,Z1356,Z1356⟩,⟨(R u109 Z2121 109),Z5772,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2942,Z6714,Z2942,Z2942⟩⟩,⟨⟨Z504,Z4364,Z504,Z504⟩,⟨(R u93 Z1491 93),(R (R Z5256 u15 15) u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2317 109),Z6018,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u44 Z3068 44),(R (R Z6862 u64 64) u128 128),(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨Z929,(R Z4757 u72 72),Z929,Z929⟩,⟨Z1755,(R Z5328 u84 84),Z1755,Z1755⟩,⟨(R u113 Z2518 113),Z6210,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3488,Z7125,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3878,Z7495,(R u65 Z65 65)⟩,⟨(R u24 Z1206 24),(R (R Z4881 u72 72) u103 103),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1983,(R Z5551 u103 103),Z1983,Z1983⟩,⟨(R u118 Z2777 118),Z6554,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨Z291,(R (R Z4214 u15 15) u79 79),Z291,Z291⟩,⟨Z1392,(R (R (R Z5206 u15 15) u79 79) u84 84),Z1392,Z1392⟩,⟨Z2180,(R Z5819 u103 103),Z2180,Z2180⟩,⟨Z2984,Z6738,Z2984,Z2984⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4478,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1508 29),(R (R Z5273 u15 15) u79 79),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2334 45),Z6060,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6903,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z985 u84 84),(R (R (R Z4777 u15 15) u72 72) u79 79),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1813 u103 103),(R Z5357 u84 84),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6254,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3566,Z7168,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3994 u72 72),Z7586,(R u1 Z102 1)⟩,⟨(R u24 Z1222 24),(R (R Z5063 u15 15) u79 79),(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2038,Z5605,Z2038,Z2038⟩,⟨Z2810,Z6594,Z2810,Z2810⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4250 u15 15) u79 79),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u12 Z1416 12),(R (R Z5222 u15 15) u79 79),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2231,Z5859,Z2231,Z2231⟩,⟨Z3005,Z6765,Z3005,Z3005⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4572,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1564 29),(R (R (R Z5291 u15 15) u79 79) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2382,Z6102,Z2382,Z2382⟩,⟨Z3255,Z6956,Z3255,Z3255⟩⟩,⟨⟨Z1003,(R (R Z4796 u72 72) u84 84),Z1003,Z1003⟩,⟨Z1830,(R Z5379 u84 84),Z1830,Z1830⟩,⟨(R u113 Z2604 113),Z6352,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3642,Z7223,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,Z7310,(R u65 Z20 65)⟩,⟨(R u118 Z1139 118),(R Z4826 u72 72),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R Z1866 u108 108),(R Z5412 u84 84),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2665,Z6428,Z2665,Z2665⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4126 u84 84),(R (R Z7731 u64 64) u128 128),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1337,Z5117,Z1337,Z1337⟩,⟨Z2070,(R Z5717 u103 103),Z2070,Z2070⟩,⟨(R u118 Z2867 118),Z6692,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z455,(R Z4304 u84 84),Z455,Z455⟩,⟨(R (R Z1465 u76 76) u84 84),(R (R Z5244 u15 15) u79 79),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u44 (R u12 Z2261 12) 44),Z5986,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z3048,Z6833,Z3048,Z3048⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4680,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1712,(R (R Z5311 u15 15) u79 79),Z1712,Z1712⟩,⟨(R u113 Z2506 113),Z6178,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3375,Z7064,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,Z7362,(R u1 Z37 1)⟩,⟨Z1193,(R (R Z4860 u72 72) u103 103),Z1193,Z1193⟩,⟨Z1951,(R Z5481 u103 103),Z1951,Z1951⟩,⟨(R u118 Z2762 118),Z6518,(R u118 Z2762 118),(R u118 Z2762 118)⟩⟩,⟨⟨Z255,Z4188,(R (R Z7814 u64 64) u128 128),Z255⟩,⟨Z1360,(R (R (R Z5194 u15 15) u79 79) u84 84),Z1360,Z1360⟩,⟨(R u44 Z2138 44),Z5785,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2959,Z6720,Z2959,Z2959⟩⟩,⟨⟨(R Z508 u76 76),Z4384,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1495 93),(R (R (R Z5260 u15 15) u79 79) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2321 109),(R (R Z6026 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3087,(R (R Z6883 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R Z933 u84 84),(R Z4765 u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1762,(R (R Z5332 u84 84) u103 103),Z1762,Z1762⟩,⟨(R u49 Z2524 49),Z6219,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3496,Z7129,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3882,Z7518,(R u65 Z69 65)⟩,⟨(R u24 Z1210 24),(R Z4886 u72 72),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z1994,(R Z5559 u103 103),Z1994,Z1994⟩,⟨(R u118 Z2781 118),Z6562,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R Z295 u72 72),(R (R (R Z4222 u15 15) u79 79) u103 103),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1396,(R (R Z5210 u15 15) u79 79),Z1396,Z1396⟩,⟨(R Z2185 u108 108),(R Z5825 u103 103),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2988,Z6744,Z2988,Z2988⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4510,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u93 Z1528 93),(R (R (R Z5277 u15 15) u79 79) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2338 45),Z6068,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6918,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z991,(R (R (R Z4781 u15 15) u72 72) u79 79),Z991,Z991⟩,⟨Z1818,(R Z5362 u84 84),Z1818,Z1818⟩,⟨Z2575,Z6264,Z2575,Z2575⟩,⟨Z3589,Z7174,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4006 u72 72),Z7606,(R u65 Z116 65)⟩,⟨(R u29 Z1255 29),(R (R Z5067 u15 15) u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2042,Z5632,Z2042,Z2042⟩,⟨Z2820,Z6606,Z2820,Z2820⟩⟩,⟨⟨Z354,(R Z4258 u84 84),Z354,Z354⟩,⟨(R u12 Z1421 12),(R (R Z5226 u15 15) u79 79),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R Z2236 u108 108),Z5899,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3026,Z6773,Z3026,Z3026⟩⟩,⟨⟨(R Z693 u16 16),(R Z4592 u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1581 93),(R (R Z5295 u15 15) u79 79),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2393 45),Z6120,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R Z3261 u128 128),Z6995,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u24 Z1007 24),(R Z4803 u72 72),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1834,(R Z5383 u84 84),Z1834,Z1834⟩,⟨(R u113 Z2614 113),Z6368,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3651,Z7245,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,(R (R Z7319 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u24 Z1149 24),(R Z4838 u72 72),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R Z1870 u108 108),Z5420,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2675,Z6440,Z2675,Z2675⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z4146,(R (R Z7740 u64 64) u128 128),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1345,Z5148,Z1345,Z1345⟩,⟨(R (R Z2080 u72 72) u103 103),Z5751,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R (R Z2891 u88 88) u128 128),(R (R Z6698 u64 64) u128 128),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u12 Z472 12),Z4318,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u29 Z1483 29),(R (R Z5248 u15 15) u79 79),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2299 45),Z5994,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3052,Z6839,Z3052,Z3052⟩⟩,⟨⟨Z883,Z4714,Z883,Z883⟩,⟨Z1735,(R Z5316 u84 84),Z1735,Z1735⟩,⟨(R u113 Z2510 113),Z6190,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3433,Z7089,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R (R Z7376 u64 64) u128 128),(R u1 Z41 1)⟩,⟨(R Z1197 u88 88),(R Z4869 u72 72),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u118 Z1960 118),(R Z5485 u103 103),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 Z2769 118),Z6528,(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨Z267,(R (R Z4196 u15 15) u79 79),(R (R Z7842 u64 64) u128 128),Z267⟩,⟨Z1382,(R (R (R Z5198 u15 15) u79 79) u84 84),Z1382,Z1382⟩,⟨(R u44 Z2150 44),(R Z5795 u103 103),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2970,Z6725,Z2970,Z2970⟩⟩,⟨⟨Z512,Z4398,Z512,Z512⟩,⟨(R u93 Z1499 93),(R (R Z5265 u15 15) u79 79),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2325 109),Z6034,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3101 u108 108) u128 128),Z6890,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z959,(R (R (R Z4769 u15 15) u72 72) u79 79),Z959,Z959⟩,⟨Z1787,(R Z5340 u84 84),Z1787,Z1787⟩,⟨(R u49 Z2531 49),Z6226,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3505,Z7141,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z88,Z3886,(R (R Z7538 u64 64) u128 128),Z88⟩,⟨(R u24 Z1214 24),(R Z4901 u72 72),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2002,Z5568,Z2002,Z2002⟩,⟨(R u118 Z2785 118),Z6570,(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4232 u15 15) u79 79),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1406,(R (R (R Z5214 u15 15) u79 79) u103 103),Z1406,Z1406⟩,⟨Z2189,Z5839,Z2189,Z2189⟩,⟨Z2992,Z6751,Z2992,Z2992⟩⟩,⟨⟨(R u12 Z579 12),Z4538,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1532 93),(R (R Z5282 u15 15) u79 79),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2358 109),Z6086,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R Z3182 u54 54) u64 64),Z6924,(R (R Z3182 u54 54) u64 64),(R (R Z3182 u54 54) u64 64)⟩⟩,⟨⟨(R u24 Z995 24),(R (R Z4785 u72 72) u84 84),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1822,(R Z5368 u84 84),Z1822,Z1822⟩,⟨(R u49 Z2579 49),Z6282,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3615,Z7180,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4020 u72 72) u103 103),Z7689,(R u65 Z126 65)⟩,⟨(R u93 Z1292 93),(R (R Z5072 u15 15) u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2046,Z5658,Z2046,Z2046⟩,⟨(R Z2834 u103 103),Z6620,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z360,(R Z4270 u84 84),Z360,Z360⟩,⟨(R u12 Z1429 12),(R (R Z5230 u15 15) u79 79),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R Z2240 u108 108),Z5954,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3031,Z6795,Z3031,Z3031⟩⟩,⟨⟨(R u80 Z709 80),Z4612,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1594 93),(R (R Z5299 u15 15) u79 79),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2411 109),Z6136,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3320,Z7013,Z3320,Z3320⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4809 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1838 44),(R (R Z5393 u84 84) u103 103),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2626,Z6394,Z2626,Z2626⟩,⟨Z3677,Z7257,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3794,Z7345,(R u65 Z28 65)⟩,⟨(R u24 Z1156 24),(R Z4848 u72 72),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u109 Z1917 109),Z5427,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2679 u84 84),(R (R Z6448 u64 64) u128 128),(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R u65 Z221 65),Z4156,(R (R Z7767 u64 64) u128 128),(R u65 Z221 65)⟩,⟨Z1350,(R Z5168 u103 103),Z1350,Z1350⟩,⟨(R u45 Z2084 45),(R Z5765 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2928 113),(R (R Z6708 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z492,Z4334,Z492,Z492⟩,⟨(R u93 Z1487 93),(R (R Z5252 u15 15) u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2313 109),Z6006,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3061,Z6848,Z3061,Z3061⟩⟩,⟨⟨Z907,(R (R Z4752 u72 72) u84 84),Z907,Z907⟩,⟨Z1751,(R Z5321 u84 84),Z1751,Z1751⟩,⟨(R u113 Z2514 113),Z6198,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3454,(R (R Z7106 u64 64) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3874,(R (R Z7397 u64 64) u128 128),(R u1 Z45 1)⟩,⟨(R u24 Z1202 24),(R (R Z4876 u72 72) u103 103),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u118 Z1967 118),Z5542,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 Z2773 118),Z6536,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z281,(R (R Z4206 u15 15) u79 79),Z281,Z281⟩,⟨Z1388,(R (R (R Z5202 u15 15) u79 79) u84 84),Z1388,Z1388⟩,⟨Z2170,Z5804,Z2170,Z2170⟩,⟨Z2978,Z6731,Z2978,Z2978⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4442,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 Z1504 29),(R (R (R Z5269 u15 15) u79 79) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2330 45),Z6048,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3105,Z6895,Z3105,Z3105⟩⟩,⟨⟨Z980,(R (R (R Z4773 u15 15) u72 72) u79 79),Z980,Z980⟩,⟨Z1800,(R Z5349 u84 84),Z1800,Z1800⟩,⟨(R u113 Z2551 113),Z6242,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3547,Z7150,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z3984 u15 15) u72 72) u79 79),Z7562,(R u1 Z92 1)⟩,⟨(R u24 Z1218 24),(R (R Z5058 u15 15) u79 79),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2033,Z5584,Z2033,Z2033⟩,⟨Z2796,Z6586,Z2796,Z2796⟩⟩,⟨⟨Z323,(R (R Z4240 u15 15) u79 79),Z323,Z323⟩,⟨Z1410,(R (R Z5218 u15 15) u79 79),Z1410,Z1410⟩,⟨Z2206,Z5851,Z2206,Z2206⟩,⟨Z2996,Z6758,Z2996,Z2996⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4560 u103 103),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1536 93),(R (R (R Z5287 u15 15) u79 79) u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2362 109),Z6094,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3233 u64 64),Z6946,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z999,(R (R Z4790 u72 72) u84 84),Z999,Z999⟩,⟨(R u44 Z1826 44),(R (R Z5374 u84 84) u103 103),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2590 49),(R (R Z6290 u64 64) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3633,Z7211,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4034 u72 72),(R (R Z7704 u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z1321,(R Z5079 u84 84),Z1321,Z1321⟩,⟨Z2050,Z5666,Z2050,Z2050⟩,⟨(R Z2838 u103 103),Z6658,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4278 u84 84),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1440,(R (R Z5234 u15 15) u79 79),Z1440,Z1440⟩,⟨(R u44 (R u12 Z2249 12) 44),Z5962,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z3035,Z6807,Z3035,Z3035⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R Z4632 u103 103),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u80 Z1644 80),(R (R Z5303 u15 15) u79 79),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u80 Z2470 80),Z6156,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3337,(R (R Z7036 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4815 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1850,(R Z5399 u84 84),Z1850,Z1850⟩,⟨Z2650,Z6408,Z2650,Z2650⟩,⟨Z3684,Z7269,Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3733,Z7290,(R u1 Z8 1)⟩,⟨Z1127,(R Z4823 u72 72),Z1127,Z1127⟩,⟨Z1860,(R Z5405 u84 84),Z1860,Z1860⟩,⟨Z2659,Z6418,Z2659,Z2659⟩⟩,⟨⟨Z160,(R Z4044 u72 72),Z7719,Z160⟩,⟨Z1333,(R Z5107 u103 103),Z1333,Z1333⟩,⟨Z2056,Z5695,Z2056,Z2056⟩,⟨(R u24 Z2850 24),(R (R Z6670 u64 64) u128 128),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4294 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1462 u76 76),(R (R Z5241 u15 15) u79 79),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u44 (R u12 Z2257 12) 44),Z5976,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z3045,Z6829,Z3045,Z3045⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4660,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5308 u15 15) u79 79),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2494 49),(R (R Z6168 u64 64) u128 128),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3357,Z7057,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3818,Z7353,(R u65 Z34 65)⟩,⟨Z1187,(R Z4856 u72 72),Z1187,Z1187⟩,⟨Z1946,(R Z5465 u103 103),Z1946,Z1946⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6504,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨(R u65 Z239 65),Z4180,(R (R Z7795 u64 64) u128 128),(R u65 Z239 65)⟩,⟨Z1357,Z5183,Z1357,Z1357⟩,⟨(R u109 Z2122 109),Z5776,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2946,Z6715,Z2946,Z2946⟩⟩,⟨⟨Z505,Z4370,Z505,Z505⟩,⟨(R u93 Z1492 93),(R (R Z5257 u15 15) u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2318 109),Z6020,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u44 Z3072 44),Z6872,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R Z930 u84 84),(R Z4758 u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1759,(R Z5329 u84 84),Z1759,Z1759⟩,⟨(R u113 Z2519 113),Z6212,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3489,Z7126,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3879,Z7497,(R u65 Z66 65)⟩,⟨(R u24 Z1207 24),(R (R Z4882 u72 72) u103 103),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z1984,Z5552,Z1984,Z1984⟩,⟨(R u118 Z2778 118),Z6556,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z292,(R (R Z4216 u15 15) u79 79),Z292,Z292⟩,⟨Z1393,(R (R (R Z5207 u15 15) u79 79) u84 84),Z1393,Z1393⟩,⟨Z2182,(R Z5820 u103 103),Z2182,Z2182⟩,⟨Z2985,Z6739,Z2985,Z2985⟩⟩,⟨⟨(R Z564 u79 79),Z4494,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1509 29),(R (R Z5274 u15 15) u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2335 45),Z6062,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6906,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z986 u84 84),(R (R (R Z4778 u15 15) u72 72) u79 79),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1814 u103 103),(R Z5358 u84 84),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2556 113),Z6256,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3572,(R (R Z7169 u64 64) u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3996 u72 72),(R (R Z7587 u64 64) u128 128),(R u1 Z103 1)⟩,⟨(R u24 Z1224 24),(R (R Z5064 u15 15) u79 79),(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2039,Z5608,Z2039,Z2039⟩,⟨Z2815,Z6596,Z2815,Z2815⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R Z4252 u15 15) u79 79),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1417,(R (R Z5223 u15 15) u79 79),Z1417,Z1417⟩,⟨Z2232,Z5870,Z2232,Z2232⟩,⟨Z3006,Z6768,Z3006,Z3006⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4580,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1566 29),(R (R Z5292 u15 15) u79 79),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2383 45),Z6106,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3258 u128 128),Z6984,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z1004,(R (R Z4798 u72 72) u84 84),Z1004,Z1004⟩,⟨Z1831,(R Z5380 u84 84),Z1831,Z1831⟩,⟨(R u113 Z2605 113),Z6358,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3644,Z7224,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,Z7311,(R u65 Z21 65)⟩,⟨(R u118 Z1140 118),(R Z4831 u72 72),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1867,(R Z5413 u84 84),Z1867,Z1867⟩,⟨Z2666,Z6434,Z2666,Z2666⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z4130,Z7733,(R (R Z189 u72 72) u76 76)⟩,⟨Z1341,Z5121,Z1341,Z1341⟩,⟨Z2073,Z5718,Z2073,Z2073⟩,⟨(R u118 Z2869 118),Z6694,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z459,(R Z4306 u84 84),Z459,Z459⟩,⟨(R u29 Z1468 29),(R (R Z5245 u15 15) u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u44 (R u12 Z2262 12) 44),Z5988,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨Z3049,Z6835,Z3049,Z3049⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4684,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1723,(R (R Z5312 u15 15) u79 79),Z1723,Z1723⟩,⟨(R u113 Z2507 113),Z6180,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3382,Z7066,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3843,(R (R Z7369 u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z1194,(R Z4861 u72 72),Z1194,Z1194⟩,⟨(R u118 Z1953 118),(R Z5482 u103 103),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 Z2763 118),Z6520,(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨Z261,(R (R (R Z4190 u15 15) u79 79) u84 84),(R (R Z7816 u64 64) u128 128),Z261⟩,⟨Z1368,(R (R (R Z5195 u15 15) u79 79) u84 84),Z1368,Z1368⟩,⟨Z2144,(R Z5789 u103 103),Z2144,Z2144⟩,⟨Z2962,Z6721,Z2962,Z2962⟩⟩,⟨⟨(R Z509 u76 76),Z4386,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1496 93),(R (R Z5261 u15 15) u79 79),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2322 109),(R (R Z6028 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3093,Z6884,Z3093,Z3093⟩⟩,⟨⟨Z934,(R Z4766 u72 72),Z934,Z934⟩,⟨Z1763,(R Z5333 u84 84),Z1763,Z1763⟩,⟨(R u49 Z2525 49),Z6220,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3498,Z7131,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3883,(R (R Z7521 u64 64) u128 128),(R u65 Z70 65)⟩,⟨(R u24 Z1211 24),(R Z4887 u72 72),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z1996,(R Z5560 u103 103),Z1996,Z1996⟩,⟨(R u118 Z2782 118),Z6564,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨(R Z296 u72 72),(R (R (R Z4224 u15 15) u79 79) u103 103),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1400,(R (R Z5211 u15 15) u79 79),Z1400,Z1400⟩,⟨(R Z2186 u108 108),(R Z5827 u103 103),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2989,(R (R Z6747 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨(R u12 Z573 12),Z4518,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1529 93),(R (R Z5278 u15 15) u79 79),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2339 45),Z6070,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3158,Z6919,Z3158,Z3158⟩⟩,⟨⟨Z992,(R (R (R Z4782 u15 15) u72 72) u79 79),Z992,Z992⟩,⟨Z1819,(R Z5364 u84 84),Z1819,Z1819⟩,⟨(R u49 Z2576 49),Z6270,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3591,Z7175,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4008 u72 72),(R (R Z7611 u64 64) u128 128),(R u65 Z117 65)⟩,⟨(R u93 Z1281 93),(R (R Z5069 u15 15) u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2043,Z5654,Z2043,Z2043⟩,⟨Z2822,Z6608,Z2822,Z2822⟩⟩,⟨⟨(R u24 Z356 24),(R Z4260 u84 84),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u12 Z1423 12),(R (R (R Z5227 u15 15) u79 79) u103 103),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R Z2237 u108 108),Z5938,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3028,Z6777,Z3028,Z3028⟩⟩,⟨⟨(R Z694 u16 16),Z4596,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1583 93),(R (R Z5296 u15 15) u79 79),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2394 45),Z6126,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3263,(R (R Z7000 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R u24 Z1008 24),(R Z4804 u72 72),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u44 Z1835 44),(R Z5384 u84 84),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2615 113),Z6378,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3671,(R (R Z7247 u64 64) u128 128),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3765,Z7321,(R u65 Z25 65)⟩,⟨(R u24 Z1153 24),(R Z4842 u72 72),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨(R u45 Z1873 45),Z5421,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2676 u84 84),Z6442,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z4148,Z7742,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1347,Z5150,Z1347,Z1347⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5753 u103 103),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u49 Z2895 49),(R (R Z6700 u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z475 12),Z4322,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1484 93),(R (R Z5249 u15 15) u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2303 45),Z5996,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3054,Z6840,Z3054,Z3054⟩⟩,⟨⟨Z894,Z4724,Z894,Z894⟩,⟨Z1736,(R Z5318 u84 84),Z1736,Z1736⟩,⟨(R u113 Z2511 113),Z6192,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3434,(R (R Z7094 u64 64) u128 128),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R (R Z7387 u64 64) u128 128),(R u1 Z42 1)⟩,⟨(R Z1198 u88 88),(R Z4872 u72 72),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u118 Z1962 118),Z5493,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 Z2770 118),(R (R Z6530 u64 64) u128 128),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z268,(R (R Z4198 u15 15) u79 79),(R (R Z7850 u64 64) u128 128),Z268⟩,⟨Z1383,(R (R (R Z5199 u15 15) u79 79) u84 84),Z1383,Z1383⟩,⟨(R u44 Z2151 44),Z5796,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2973,Z6727,Z2973,Z2973⟩⟩,⟨⟨(R u12 Z522 12),Z4402,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1500,(R (R Z5266 u15 15) u79 79),Z1500,Z1500⟩,⟨(R u109 Z2326 109),Z6036,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3102 u108 108),Z6891,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z960,(R (R (R Z4770 u15 15) u72 72) u79 79),Z960,Z960⟩,⟨Z1788,(R Z5341 u84 84),Z1788,Z1788⟩,⟨(R u49 Z2532 49),Z6228,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3506,Z7143,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3978 u72 72),(R (R Z7545 u64 64) u128 128),(R u1 Z89 1)⟩,⟨(R u24 Z1215 24),(R Z4902 u72 72),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2030,Z5573,Z2030,Z2030⟩,⟨(R u118 Z2786 118),Z6572,(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨Z300,(R (R Z4234 u15 15) u79 79),Z300,Z300⟩,⟨Z1407,(R (R Z5215 u15 15) u79 79),Z1407,Z1407⟩,⟨(R u44 Z2197 44),Z5842,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2993,Z6753,Z2993,Z2993⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4546,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u93 Z1533 93),(R (R Z5284 u15 15) u79 79),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2359 109),Z6088,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3207 u128 128),Z6926,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u24 Z996 24),(R (R Z4787 u72 72) u84 84),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u44 Z1823 44),(R Z5369 u84 84),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2587 49),Z6284,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3619,Z7182,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4024 u72 72),Z7691,(R u65 Z127 65)⟩,⟨(R u93 Z1293 93),(R Z5073 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2047,Z5659,Z2047,Z2047⟩,⟨Z2835,Z6624,Z2835,Z2835⟩⟩,⟨⟨(R u24 Z363 24),(R Z4272 u84 84),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u12 Z1430 12),(R (R Z5231 u15 15) u79 79),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2241,Z5956,Z2241,Z2241⟩,⟨Z3032,Z6800,Z3032,Z3032⟩⟩,⟨⟨(R u80 Z712 80),Z4616,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1606,(R (R Z5300 u15 15) u79 79),Z1606,Z1606⟩,⟨(R u109 Z2420 109),Z6138,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3326,(R (R Z7015 u64 64) u128 128),Z3326,Z3326⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4810 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1845,(R (R Z5394 u84 84) u103 103),Z1845,Z1845⟩,⟨Z2628,(R (R Z6398 u64 64) u128 128),Z2628,Z2628⟩,⟨Z3679,Z7261,Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3795,Z7347,(R u65 Z29 65)⟩,⟨(R u24 Z1158 24),(R (R Z4851 u72 72) u103 103),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z1920 u103 103),Z5430,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2680 u84 84),Z6494,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4160 u103 103),Z7770,(R u65 Z226 65)⟩,⟨Z1353,(R Z5171 u103 103),Z1353,Z1353⟩,⟨(R u109 Z2110 109),(R Z5767 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2933 113),(R (R Z6710 u64 64) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z495,(R Z4338 u103 103),Z495,Z495⟩,⟨(R u93 Z1488 93),(R (R Z5253 u15 15) u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2314 109),Z6008,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u44 Z3062 44),Z6850,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨Z908,(R Z4754 u72 72),Z908,Z908⟩,⟨Z1752,(R Z5322 u84 84),Z1752,Z1752⟩,⟨(R u113 Z2515 113),Z6200,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3455,Z7120,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,Z7490,(R u65 Z62 65)⟩,⟨(R u24 Z1203 24),(R (R Z4877 u72 72) u103 103),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u118 Z1969 118),(R Z5543 u103 103),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 Z2774 118),Z6538,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z282,(R (R Z4208 u15 15) u79 79),Z282,Z282⟩,⟨Z1389,(R (R (R Z5203 u15 15) u79 79) u84 84),Z1389,Z1389⟩,⟨Z2171,Z5806,Z2171,Z2171⟩,⟨Z2979,Z6734,Z2979,Z2979⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4444,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1505 29),(R (R Z5270 u15 15) u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2331 45),Z6050,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6897,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z981,(R (R (R Z4774 u15 15) u72 72) u79 79),Z981,Z981⟩,⟨Z1801,(R Z5352 u84 84),Z1801,Z1801⟩,⟨(R u113 Z2552 113),Z6244,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3550,(R (R Z7151 u64 64) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z3986 u72 72) u84 84),Z7580,(R u1 Z99 1)⟩,⟨(R u24 Z1219 24),(R (R Z5059 u15 15) u79 79),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2034,Z5586,Z2034,Z2034⟩,⟨Z2797,Z6588,Z2797,Z2797⟩⟩,⟨⟨(R Z325 u15 15),(R (R Z4242 u15 15) u79 79),(R Z325 u15 15),(R Z325 u15 15)⟩,⟨Z1411,(R (R Z5219 u15 15) u79 79),Z1411,Z1411⟩,⟨Z2209,Z5852,Z2209,Z2209⟩,⟨Z2997,Z6760,Z2997,Z2997⟩⟩,⟨⟨Z618,Z4564,Z618,Z618⟩,⟨Z1553,(R (R (R Z5288 u15 15) u79 79) u103 103),Z1553,Z1553⟩,⟨(R u109 Z2363 109),Z6096,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3234 u64 64),Z6948,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u24 Z1000 24),(R (R (R Z4791 u72 72) u84 84) u103 103),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u44 Z1827 44),(R Z5375 u84 84),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u49 Z2591 49),(R (R Z6291 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3635,Z7213,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z139,(R Z4036 u72 72),Z7706,Z139⟩,⟨Z1322,(R Z5081 u84 84),Z1322,Z1322⟩,⟨Z2051,Z5671,Z2051,Z2051⟩,⟨(R Z2839 u103 103),Z6660,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4280 u84 84),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1443,(R (R Z5235 u15 15) u79 79),Z1443,Z1443⟩,⟨(R u44 (R u12 Z2251 12) 44),Z5964,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z3037,Z6810,Z3037,Z3037⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R Z4640 u103 103),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z5304 u15 15) u79 79),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u80 Z2476 80),Z6158,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3339,Z7037,Z3339,Z3339⟩⟩,⟨⟨Z1091,(R Z4816 u72 72),Z1091,Z1091⟩,⟨Z1851,(R Z5400 u84 84),Z1851,Z1851⟩,⟨Z2651,Z6410,Z2651,Z2651⟩,⟨Z3689,(R (R Z7271 u64 64) u128 128),Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3738,(R (R Z7291 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u118 Z1128 118),(R Z4824 u72 72),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1863,(R Z5407 u84 84),Z1863,Z1863⟩,⟨Z2660,Z6420,Z2660,Z2660⟩⟩,⟨⟨(R u12 Z161 12),(R (R Z4122 u15 15) u79 79),(R (R Z7722 u64 64) u128 128),(R u12 Z161 12)⟩,⟨Z1335,Z5111,Z1335,Z1335⟩,⟨Z2067,Z5702,Z2067,Z2067⟩,⟨(R u24 Z2859 24),(R (R Z6672 u64 64) u128 128),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4300 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1463 u76 76) u84 84),(R (R Z5242 u15 15) u79 79),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u44 (R u12 Z2258 12) 44),Z5978,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z3046,Z6830,Z3046,Z3046⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4664,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5309 u15 15) u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2498 49),Z6170,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3359,Z7059,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z35,Z3821,Z7360,Z35⟩,⟨Z1190,(R Z4858 u72 72),Z1190,Z1190⟩,⟨(R Z1948 u54 54),Z5475,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u113 Z2719 113),Z6510,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z244,Z4182,(R (R Z7796 u64 64) u128 128),Z244⟩,⟨Z1358,Z5189,Z1358,Z1358⟩,⟨Z2133,Z5777,Z2133,Z2133⟩,⟨Z2947,Z6717,Z2947,Z2947⟩⟩,⟨⟨(R Z506 u76 76),Z4378,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1493 93),(R (R Z5258 u15 15) u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2319 109),Z6022,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3080,(R (R Z6873 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4760 u72 72) u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1760,(R Z5330 u84 84),Z1760,Z1760⟩,⟨(R u113 Z2521 113),Z6217,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3491,(R (R Z7127 u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,(R (R Z7500 u64 64) u128 128),(R u65 Z67 65)⟩,⟨(R u24 Z1208 24),(R Z4883 u72 72),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z1987,Z5553,Z1987,Z1987⟩,⟨(R u118 Z2779 118),Z6558,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z293,(R (R Z4218 u15 15) u79 79),Z293,Z293⟩,⟨Z1394,(R (R Z5208 u15 15) u79 79),Z1394,Z1394⟩,⟨(R Z2183 u108 108),(R Z5823 u103 103),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2986,Z6740,Z2986,Z2986⟩⟩,⟨⟨(R u12 Z567 12),Z4502,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1510 29),(R (R Z5275 u15 15) u79 79),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2336 45),Z6064,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6909,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z988,(R (R (R Z4779 u15 15) u72 72) u79 79),Z988,Z988⟩,⟨Z1815,(R Z5359 u84 84),Z1815,Z1815⟩,⟨(R u113 Z2557 113),Z6258,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3574,(R (R Z7171 u64 64) u128 128),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3998 u72 72),Z7599,(R u1 Z104 1)⟩,⟨(R u24 Z1226 24),(R (R (R Z5065 u15 15) u79 79) u103 103),(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨Z2040,Z5610,Z2040,Z2040⟩,⟨Z2817,(R (R Z6598 u64 64) u128 128),Z2817,Z2817⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R Z4254 u84 84),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u12 Z1419 12),(R (R Z5224 u15 15) u79 79),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2233,Z5874,Z2233,Z2233⟩,⟨Z3009,Z6769,Z3009,Z3009⟩⟩,⟨⟨Z671,Z4584,Z671,Z671⟩,⟨(R u29 Z1568 29),(R (R Z5293 u15 15) u79 79),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2384 45),Z6114,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R Z3259 u128 128),Z6990,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z1005,(R Z4799 u72 72),Z1005,Z1005⟩,⟨(R u44 Z1832 44),(R Z5381 u84 84),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2612 113),Z6362,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3645,Z7240,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,Z7316,(R u65 Z22 65)⟩,⟨(R Z1142 u88 88),(R Z4835 u72 72),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1868 u108 108),(R Z5414 u84 84),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2668,Z6436,Z2668,Z2668⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z4134,Z7735,(R (R Z190 u72 72) u84 84)⟩,⟨Z1343,Z5123,Z1343,Z1343⟩,⟨(R (R Z2078 u72 72) u103 103),Z5734,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2872,Z6696,Z2872,Z2872⟩⟩,⟨⟨Z466,(R Z4310 u84 84),Z466,Z466⟩,⟨(R u29 Z1473 29),(R (R Z5246 u15 15) u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u44 Z2263 44),Z5990,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3050,Z6837,Z3050,Z3050⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4700,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1733,(R Z5313 u84 84),Z1733,Z1733⟩,⟨(R u113 Z2508 113),Z6182,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3384,(R (R Z7067 u64 64) u128 128),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3848,Z7373,(R u1 Z39 1)⟩,⟨(R Z1195 u88 88),(R Z4864 u72 72),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u118 Z1956 118),(R Z5483 u103 103),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u118 Z2764 118),Z6522,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z262,(R (R (R Z4192 u15 15) u79 79) u84 84),(R (R Z7817 u64 64) u128 128),Z262⟩,⟨Z1369,(R (R (R Z5196 u15 15) u79 79) u84 84),Z1369,Z1369⟩,⟨Z2146,(R Z5791 u103 103),Z2146,Z2146⟩,⟨Z2965,Z6722,Z2965,Z2965⟩⟩,⟨⟨Z510,(R Z4392 u103 103),Z510,Z510⟩,⟨(R u93 Z1497 93),(R (R Z5262 u15 15) u79 79),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2323 109),Z6030,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6885,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨Z936,(R Z4767 u72 72),Z936,Z936⟩,⟨Z1765,(R Z5336 u84 84),Z1765,Z1765⟩,⟨(R u49 Z2526 49),Z6222,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3500,Z7137,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3884,Z7525,(R u65 Z71 65)⟩,⟨(R u24 Z1212 24),(R Z4888 u72 72),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2000,(R Z5562 u103 103),Z2000,Z2000⟩,⟨(R u118 Z2783 118),(R (R Z6566 u64 64) u128 128),(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4226 u15 15) u79 79),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1402,(R (R Z5212 u15 15) u79 79),Z1402,Z1402⟩,⟨Z2187,(R Z5828 u103 103),Z2187,Z2187⟩,⟨Z2990,Z6748,Z2990,Z2990⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4520,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u93 Z1530 93),(R (R Z5279 u15 15) u79 79),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2356 109),Z6078,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R Z3179 u54 54) u64 64),Z6921,(R (R Z3179 u54 54) u64 64),(R (R Z3179 u54 54) u64 64)⟩⟩,⟨⟨Z993,(R (R (R Z4783 u15 15) u72 72) u79 79),Z993,Z993⟩,⟨(R u44 Z1820 44),(R Z5366 u84 84),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2577 49),Z6272,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3613,Z7177,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4012 u72 72),(R (R Z7622 u64 64) u128 128),(R u65 Z118 65)⟩,⟨(R u93 Z1286 93),(R (R Z5070 u15 15) u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2044,Z5656,Z2044,Z2044⟩,⟨Z2828,Z6614,Z2828,Z2828⟩⟩,⟨⟨Z357,(R Z4262 u84 84),Z357,Z357⟩,⟨(R u12 Z1425 12),(R (R Z5228 u15 15) u79 79),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R Z2238 u108 108),Z5939,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3029,(R (R Z6778 u64 64) u128 128),Z3029,Z3029⟩⟩,⟨⟨(R Z695 u16 16),Z4602,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z5297 u15 15) u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2396 45),Z6130,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3318,Z7001,Z3318,Z3318⟩⟩,⟨⟨Z1042,(R (R Z4805 u72 72) u103 103),Z1042,Z1042⟩,⟨(R u44 Z1836 44),(R Z5387 u84 84),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2616 113),Z6386,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3672,Z7249,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3767,(R (R Z7331 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u24 Z1154 24),(R Z4846 u72 72),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z1905 109),(R Z5423 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2677 u84 84),Z6444,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z194,Z4152,(R (R Z7747 u64 64) u128 128),Z194⟩,⟨Z1348,Z5159,Z1348,Z1348⟩,⟨(R Z2082 u72 72),Z5757,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u113 Z2921 113),Z6704,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z478,Z4326,Z478,Z478⟩,⟨(R u93 Z1485 93),(R (R (R Z5250 u15 15) u79 79) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2305 45),Z5998,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u44 Z3055 44),Z6842,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨Z904,Z4732,Z904,Z904⟩,⟨Z1749,(R (R Z5319 u84 84) u103 103),Z1749,Z1749⟩,⟨(R u113 Z2512 113),Z6194,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3451,Z7101,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R (R Z7394 u64 64) u128 128),(R u1 Z43 1)⟩,⟨(R Z1199 u88 88),(R Z4873 u72 72),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1963,Z5495,Z1963,Z1963⟩,⟨(R u118 Z2771 118),(R (R Z6532 u64 64) u128 128),(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨Z270,(R (R Z4200 u15 15) u79 79),(R (R Z7852 u64 64) u128 128),Z270⟩,⟨Z1384,(R (R (R (R Z5200 u15 15) u79 79) u84 84) u103 103),Z1384,Z1384⟩,⟨(R u44 Z2152 44),Z5799,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2975,Z6729,Z2975,Z2975⟩⟩,⟨⟨Z554,Z4414,Z554,Z554⟩,⟨(R u29 Z1501 29),(R (R Z5267 u15 15) u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2328 109),Z6038,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3103 u108 108) u128 128),Z6892,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨Z962,(R (R (R Z4771 u15 15) u72 72) u79 79),Z962,Z962⟩,⟨Z1789,(R Z5343 u84 84),Z1789,Z1789⟩,⟨(R u118 (R u113 Z2549 113) 118),(R (R Z6232 u64 64) u128 128),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3545,(R (R Z7144 u64 64) u128 128),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3980 u72 72),Z7553,(R u1 Z90 1)⟩,⟨(R u24 Z1216 24),(R Z4903 u72 72),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2031,Z5576,Z2031,Z2031⟩,⟨Z2787,Z6578,Z2787,Z2787⟩⟩,⟨⟨Z310,(R (R Z4236 u15 15) u79 79),Z310,Z310⟩,⟨Z1408,(R (R Z5216 u15 15) u79 79),Z1408,Z1408⟩,⟨(R u44 Z2198 44),Z5847,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2994,Z6754,Z2994,Z2994⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z4553,(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨(R u93 Z1534 93),(R (R (R Z5285 u15 15) u79 79) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2360 109),Z6090,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3211,Z6930,Z3211,Z3211⟩⟩,⟨⟨Z997,(R (R Z4788 u72 72) u84 84),Z997,Z997⟩,⟨Z1824,(R Z5370 u84 84),Z1824,Z1824⟩,⟨(R u49 Z2588 49),Z6288,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3620,Z7185,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4028 u72 72),(R (R Z7696 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1304,(R Z5074 u84 84),Z1304,Z1304⟩,⟨Z2048,Z5660,Z2048,Z2048⟩,⟨(R Z2836 u103 103),(R (R Z6626 u64 64) u128 128),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4274 u84 84),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u12 Z1432 12),(R (R Z5232 u15 15) u79 79),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u44 Z2245 44),Z5958,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3033,Z6802,Z3033,Z3033⟩⟩,⟨⟨Z722,(R Z4624 u103 103),Z722,Z722⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5301 u15 15) u79 79),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2435,Z6146,Z2435,Z2435⟩,⟨Z3328,Z7024,Z3328,Z3328⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4812 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1847,(R Z5397 u84 84),Z1847,Z1847⟩,⟨Z2646,(R (R Z6400 u64 64) u128 128),Z2646,Z2646⟩,⟨Z3680,Z7266,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3799,Z7349,(R u65 Z30 65)⟩,⟨Z1161,(R Z4852 u72 72),Z1161,Z1161⟩,⟨Z1924,Z5459,Z1924,Z1924⟩,⟨(R Z2705 u54 54),Z6496,(R Z2705 u54 54),(R Z2705 u54 54)⟩⟩,⟨⟨(R u65 Z227 65),Z4162,Z7774,(R u65 Z227 65)⟩,⟨Z1354,Z5172,Z1354,Z1354⟩,⟨(R u109 Z2115 109),Z5768,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2934 113),(R (R Z6712 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z502,Z4348,Z502,Z502⟩,⟨(R u93 Z1489 93),(R (R Z5254 u15 15) u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2315 109),Z6014,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u44 Z3066 44),(R (R Z6855 u64 64) u128 128),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z926,(R Z4755 u72 72),Z926,Z926⟩,⟨Z1753,(R Z5323 u84 84),Z1753,Z1753⟩,⟨(R u113 Z2516 113),Z6202,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3456,Z7122,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3876,Z7491,(R u65 Z63 65)⟩,⟨(R u24 Z1204 24),(R (R Z4879 u72 72) u103 103),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1972,Z5547,Z1972,Z1972⟩,⟨(R u118 Z2775 118),Z6546,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z283,(R (R Z4210 u15 15) u79 79),Z283,Z283⟩,⟨Z1390,(R (R (R Z5204 u15 15) u79 79) u84 84),Z1390,Z1390⟩,⟨Z2172,Z5807,Z2172,Z2172⟩,⟨Z2982,Z6735,Z2982,Z2982⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4452,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1506 29),(R (R Z5271 u15 15) u79 79),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2332 45),Z6052,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6900 u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z983 u84 84),(R (R (R Z4775 u15 15) u72 72) u79 79),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1811,(R Z5354 u84 84),Z1811,Z1811⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6250,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3563,Z7160,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z3988 u72 72) u84 84),Z7582,(R u1 Z100 1)⟩,⟨(R u24 Z1220 24),(R (R Z5060 u15 15) u79 79),(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2035,Z5587,Z2035,Z2035⟩,⟨Z2803,Z6590,Z2803,Z2803⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z4246 u15 15) u79 79),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1412,(R (R Z5220 u15 15) u79 79),Z1412,Z1412⟩,⟨Z2229,Z5853,Z2229,Z2229⟩,⟨Z2998,Z6761,Z2998,Z2998⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4566,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1554 29),(R (R (R Z5289 u15 15) u79 79) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2364 109),(R (R Z6098 u64 64) u128 128),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3235 u64 64),Z6949,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u24 Z1001 24),(R (R Z4792 u72 72) u84 84),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1828,(R Z5376 u84 84),Z1828,Z1828⟩,⟨(R u113 Z2602 113),(R (R Z6292 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3639,(R (R Z7214 u64 64) u128 128),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z141,(R Z4038 u72 72),Z7708,Z141⟩,⟨Z1327,Z5092,Z1327,Z1327⟩,⟨Z2052,(R Z5683 u103 103),Z2052,Z2052⟩,⟨Z2840,Z6662,Z2840,Z2840⟩⟩,⟨⟨(R u1 Z408 1),(R Z4286 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1446,(R (R Z5237 u15 15) u79 79),Z1446,Z1446⟩,⟨(R u44 (R u12 Z2252 12) 44),Z5966,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z3041,Z6812,Z3041,Z3041⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),(R Z4644 u103 103),(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5305 u15 15) u79 79),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6162,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3351,Z7042,Z3351,Z3351⟩⟩,⟨⟨Z1095,(R (R Z4818 u72 72) u103 103),Z1095,Z1095⟩,⟨Z1854,(R Z5401 u84 84),Z1854,Z1854⟩,⟨Z2652,Z6412,Z2652,Z2652⟩,⟨Z3690,(R (R Z7282 u64 64) u128 128),Z3690,Z3690⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32487 ok32487)
