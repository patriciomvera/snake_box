import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s19232 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1117024657037197328) (lf 57349) (lf 57349)) (node (lf 93696104730988573316399126) (lf 1130531059751780372) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 827427) (lf 3285391)) (node (node (lf 1006739467) (lf 131953610063926) (lf 1006739467) (lf 1006739467)) (node (lf 1646665) (lf 1130538760896692312) (lf 1646665) (lf 1646665)) (lf 136904835899593) (lf 3211591)) (node (node (lf 117659959222418) (lf 1117004865827602462) (lf 117659959222418) (lf 117659959222418)) (node (lf 8707854107422429315212) (lf 972891878251495438) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 132507192107241) (lf 13086474256)) (node (node (lf 11068316684945203691532) (lf 9150539933640156676168) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 66526963769431) (lf 135253218738246) (lf 66526963769431) (lf 66526963769431)) (lf 140204310421687) (lf 112163273048140))) (node (node (node (lf 7158066364012550996100) (lf 16912449566) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 499755) (lf 137999849816102) (lf 499755) (lf 499755)) (lf 7047258181) (lf 3408145)) (node (node (lf 13758734477) (lf 138552156323916) (lf 13758734477) (lf 13758734477)) (node (lf 114912455614601) (lf 16846340214) (lf 114912455614601) (lf 114912455614601)) (lf 1941613) (lf 3440987)) (node (node (lf 1466531) (lf 900819985864507432) (lf 1466531) (lf 1466531)) (node (lf 16309215443) (lf 118757322850326) (lf 16309215443) (lf 16309215443)) (lf 68727329415253) (lf 13087637548)) (node (node (lf 11142112669538808283150) (lf 9150666042126304673878) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 761931) (lf 134156257230956) (lf 761931) (lf 761931)) (lf 66528440295481) (lf 1144052856904466556))) (node (node (node (lf 13221798021) (lf 100067101294636) (lf 13221798021) (lf 13221798021)) (node (lf 8523341879) (lf 138004547862584) (lf 8523341879) (lf 8523341879)) (lf 1892455) (lf 3195173)) (node (node (lf 149534722342924) (lf 17046683744) (lf 149534722342924) (lf 149534722342924)) (node (lf 8560226109437932765320) (lf 7969876220142187741192) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 132507057627309) (lf 3228009)) (node (node (lf 88859811084653856798556166) (lf 117654187327528) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8117540287063797563540) (lf 11140530214) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 136905641205973) (lf 1597536)) (node (node (lf 1466419) (lf 1130511267736879112) (lf 1466419) (lf 1466419)) (lf 6510321749) (lf 136905708339416) (lf 95660598870032))) (node (node (node (lf 13355835527) (lf 131953073193006) (lf 13355835527) (lf 13355835527)) (node (lf 97926681115941660810297348) (lf 1130531063107223622) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15503777959) (lf 3424567)) (node (node (lf 117110136283283) (lf 139646432772126) (lf 117110136283283) (lf 117110136283283)) (node (lf 12249124504285601153036) (lf 118756651761676) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 8523735087) (lf 3187075)) (node (node (lf 57727112241161) (lf 7896026214343152943150) (lf 57727112241161) (lf 57727112241161)) (node (lf 119311441649815) (lf 16375513144) (lf 119311441649815) (lf 119311441649815)) (lf 66528440148023) (lf 131954482479134)) (node (node (lf 99517816152213) (lf 16845471756) (lf 99517816152213) (lf 99517816152213)) (lf 6510338079) (lf 139105000063196) (lf 1116988373152940048)))) (node (node (node (node (lf 1106053) (lf 1144052852273938448) (lf 1106053) (lf 1106053)) (node (lf 135801968320663) (lf 1130494776001740822) (lf 135801968320663) (lf 135801968320663)) (lf 1990885) (lf 3449251)) (node (node (lf 11476787339) (lf 112163608428616) (lf 11476787339) (lf 11476787339)) (node (lf 57730333745223) (lf 1130534363923857512) (lf 57730333745223) (lf 57730333745223)) (lf 1080992019110461640) (lf 3457357)) (node (node (lf 221203) (lf 136347495694366) (lf 221203) (lf 221203)) (node (lf 1504262754990112838) (lf 1107999867072856078) (lf 1504262754990112838) (lf 1504262754990112838)) (lf 132507057856721) (lf 112155286855696)) (node (node (lf 11068532865973856010252) (lf 9298113888429124780108) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 66526963769417) (lf 1108013065641574504) (lf 66526963769417) (lf 66526963769417)) (lf 140204310192311) (lf 1117009263874179139))) (node (node (node (lf 4630585349) (lf 12214255656) (lf 4630585349) (lf 4630585349)) (node (lf 1007679) (lf 1130522264866586662) (lf 1007679) (lf 1007679)) (lf 7852564517) (lf 3391763)) (node (node (lf 17043571204103) (lf 131955623329876) (lf 17043571204103) (lf 17043571204103)) (node (lf 119311039013061) (lf 8559928836122088685576) (lf 119311039013061) (lf 119311039013061)) (lf 62129722466349) (lf 3408225)) (node (node (lf 88255274414894044026257412) (lf 1116992771199516712) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 64327403610181) (lf 1062939679261130788) (lf 64327403610181) (lf 64327403610181)) (lf 68727329300565) (lf 12214362166)) (node (node (lf 16040452267) (lf 1135043453861691488) (lf 16040452267) (lf 16040452267)) (lf 1827037) (lf 66528305946681) (lf 11677319184))) (node (node (node (lf 2617319431) (lf 11543511084) (lf 2617319431) (lf 2617319431)) (node (lf 565315) (lf 2056248) (lf 565315) (lf 565315)) (lf 7986798663) (lf 3326247)) (node (node (lf 82814444134824463330082835) (lf 138555109113976) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 630859) (lf 108860778528776) (lf 630859) (lf 630859)) (lf 139104127393965) (lf 3244397)) (node (node (lf 127005875364007) (lf 131948912312360) (lf 127005875364007) (lf 127005875364007)) (node (lf 9003002018649834291348) (lf 118758396592166) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 139104664461493) (lf 16643981379)) (node (node (lf 16308936883) (lf 1130531058946473992) (lf 16308936883) (lf 16308936883)) (lf 8389369941) (lf 1040507) (lf 139646432690192))) (node (node (node (lf 7305658333200028598407) (lf 100067638165556) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 125908377247941) (lf 16845946950) (lf 125908377247941) (lf 125908377247941)) (lf 66527500738633) (lf 3277113)) (node (node (lf 117110136283269) (lf 819750793317302302) (lf 117110136283269) (lf 117110136283269)) (node (lf 130305886871749) (lf 738668407972724750) (lf 130305886871749) (lf 130305886871749)) (lf 140203907735727) (lf 3416479)) (node (node (lf 57728185999369) (lf 9371846805035894243374) (lf 57728185999369) (lf 57728185999369)) (node (lf 135804653068439) (lf 108864805060676) (lf 135804653068439) (lf 135804653068439)) (lf 65427854778423) (lf 107214597963816)) (node (node (lf 99517749035156) (lf 1130531059349127182) (lf 99517749035156) (lf 99517749035156)) (lf 1040479) (lf 14093884496544902398014) (lf 918834384642424848)))) (node (node (node (node (lf 1597573) (lf 12080021534) (lf 1597573) (lf 1597573)) (node (lf 135252212498582) (lf 1130522263792844822) (lf 135252212498582) (lf 135252212498582)) (lf 1892547) (lf 3178761)) (node (node (lf 42334217707533) (lf 131954818023496) (lf 42334217707533) (lf 42334217707533)) (node (lf 48933166948361) (lf 1130534364192292972) (lf 48933166948361) (lf 48933166948361)) (lf 7449976939) (lf 3359063)) (node (node (lf 10551960965571011592206) (lf 819749693805658152) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 132505178579145) (lf 129751902421006) (lf 132505178579145) (lf 132505178579145)) (lf 7986913395) (lf 138546787147792)) (node (node (lf 11611185293) (lf 1080976068271931468) (lf 11611185293) (lf 11611185293)) (node (lf 136903762043081) (lf 16376266868) (lf 136903762043081) (lf 136903762043081)) (lf 9150697582724241866934) (lf 1117010363385823267))) (node (node (node (lf 4630814725) (lf 14362001448) (lf 4630814725) (lf 4630814725)) (node (lf 2056371) (lf 1130537658029604902) (lf 2056371) (lf 2056371)) (lf 15638241445) (lf 3293461)) (node (node (lf 3154370575) (lf 14362083414) (lf 3154370575) (lf 3154370575)) (node (lf 119310502109321) (lf 90169080578056) (lf 119310502109321) (lf 119310502109321)) (lf 132507057873101) (lf 3514795)) (node (node (lf 810742502000967812) (lf 1080973869248479272) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 102762089264516544363790356) (lf 13959987236) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 136905641320661) (lf 13690830915)) (node (node (lf 131403384971431) (lf 138003205521435) (lf 131403384971431) (lf 131403384971431)) (lf 1827027) (lf 136905775554793) (lf 13690830864))) (node (node (node (lf 4764917767) (lf 139649520484396) (lf 4764917767) (lf 4764917767)) (node (lf 1614019) (lf 1130533261996294212) (lf 1614019) (lf 1614019)) (lf 16577798375) (lf 3506477)) (node (node (lf 12013723795) (lf 95660598951966) (lf 12013723795) (lf 12013723795)) (node (lf 13758980235) (lf 8560262102494514708488) (lf 13758980235) (lf 13758980235)) (lf 9298240007368015970476) (lf 3457393)) (node (node (lf 1035923583015338118) (lf 1144046255204073512) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 65426915254295) (lf 127557308317752) (lf 65426915254295) (lf 65426915254295)) (lf 9298276040563618382004) (lf 16913031292)) (node (node (lf 1482805) (lf 1130538755527983112) (lf 1482805) (lf 1482805)) (lf 1810645) (lf 2056427) (lf 131948911853584))) (node (node (node (lf 40134926016521) (lf 131953475846196) (lf 40134926016521) (lf 40134926016521)) (node (lf 1630279) (lf 138004682899566) (lf 1630279) (lf 1630279)) (lf 108807751488355205487820872) (lf 3506491)) (node (node (lf 47830836371475) (lf 1080959575597105182) (lf 47830836371475) (lf 47830836371475)) (node (lf 114912724033677) (lf 936839991487938574) (lf 114912724033677) (lf 114912724033677)) (lf 1080995317913796782) (lf 3359103)) (node (node (lf 11745468587) (lf 1116988373153349678) (lf 11745468587) (lf 11745468587)) (node (lf 9076798002144061571222) (lf 118760409858116) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 136905775538359) (lf 117660831105064)) (node (node (lf 1499191) (lf 9530466318) (lf 1499191) (lf 1499191)) (lf 17047478486) (lf 140204511772910) (lf 1117002666804314128)))) (node (node (node (node (lf 1597575) (lf 14362001438) (lf 1597575) (lf 1597575)) (node (lf 66524279136297) (lf 1130537656955863062) (lf 66524279136297) (lf 66524279136297)) (lf 8929278100447367282850) (lf 3326217)) (node (node (lf 13758472331) (lf 117661435084876) (lf 13758472331) (lf 13758472331)) (node (lf 119310502125765) (lf 1130538762373087342) (lf 119310502125765) (lf 119310502125765)) (lf 15906726059) (lf 3211609)) (node (node (lf 319523) (lf 95663954444328) (lf 319523) (lf 319523)) (node (lf 131955422757064) (lf 13959856148) (lf 131955422757064) (lf 131955422757064)) (lf 16577880243) (lf 1597470)) (node (node (lf 1062944631225090188) (lf 9150666041026793046100) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 136354006221000) (lf 135254426697816) (lf 136354006221000) (lf 136354006221000)) (lf 66528440393833) (lf 1117024657037197347))) (node (node (node (lf 11074117765) (lf 16912449576) (lf 11074117765) (lf 11074117765)) (node (lf 8389107765) (lf 138001997414456) (lf 8389107765) (lf 8389107765)) (lf 16443547845) (lf 3440927)) (node (node (lf 11678113930) (lf 139652339056726) (lf 11678113930) (lf 11678113930)) (node (lf 128107132035209) (lf 91268592222216) (lf 128107132035209) (lf 128107132035209)) (lf 139104396091621) (lf 3309923)) (node (node (lf 8412526040113556504708) (lf 112156629106728) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119311307415701) (lf 130852890460196) (lf 119311307415701) (lf 119311307415701)) (lf 134706483601589) (lf 14362894422)) (node (node (lf 16174669997) (lf 1130484879457419272) (lf 16174669997) (lf 16174669997)) (lf 2056403) (lf 1121531563521933528) (lf 16107044880))) (node (node (node (lf 11208302727) (lf 112161863598126) (lf 11208302727) (lf 11208302727)) (node (lf 46734143692805) (lf 13153894427) (lf 46734143692805) (lf 46734143692805)) (lf 16040911047) (lf 3375413)) (node (node (lf 10182981059645083369476) (lf 117653515862046) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 59928551710789) (lf 134149546344456) (lf 59928551710789) (lf 59928551710789)) (lf 8523751535) (lf 3252619)) (node (node (lf 22542605918217) (lf 9150548925446248644652) (lf 22542605918217) (lf 22542605918217)) (node (lf 103367511432038939215151174) (lf 14496235576) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2023543) (lf 107214061027358)) (node (node (lf 93089501971846011145191444) (lf 1130512367516958732) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1826911) (lf 14020088513050138345532) (lf 1080958476085461008))) (node (node (node (lf 109960357789828) (lf 112162400469046) (lf 109960357789828) (lf 109960357789828)) (node (lf 127008023044231) (lf 1130531064315183192) (lf 127008023044231) (lf 127008023044231)) (lf 136905372803303) (lf 3195205)) (node (node (lf 118209782145171) (lf 98962489376798) (lf 118209782145171) (lf 118209782145171)) (node (lf 8707854109071898132676) (lf 1062927584633225230) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 62129856946281) (lf 3506559)) (node (node (lf 15772016811) (lf 7896107283534492270646) (lf 15772016811) (lf 15772016811)) (node (lf 1777753) (lf 8560262136579375169606) (lf 1777753) (lf 1777753)) (lf 136905775440087) (lf 900827139535339566)) (node (node (lf 65424633159703) (lf 137998641856532) (lf 65424633159703) (lf 65424633159703)) (lf 193520556818524) (lf 3162371) (lf 1144026463994478608))))) (node (node (node (node (node (lf 155653) (lf 1135039055815114768) (lf 155653) (lf 155653)) (node (lf 100617327796375) (lf 1130533258775068692) (lf 100617327796375) (lf 100617327796375)) (lf 106994141370981130044981282) (lf 3293443)) (node (node (lf 9597722763) (lf 136351656640566) (lf 9597722763) (lf 9597722763)) (node (lf 48933166964805) (lf 14496235547) (lf 48933166964805) (lf 48933166964805)) (lf 136905372803273) (lf 3260743)) (node (node (lf 963870385950048390) (lf 1117010363385823262) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8707854109071898083468) (lf 1044949472289554446) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16175194349) (lf 13086556176)) (node (node (lf 11068532865973856059428) (lf 8855401035659521736776) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 53332287332425) (lf 1044953874765250648) (lf 53332287332425) (lf 53332287332425)) (lf 135805995245751) (lf 1080976073842098252))) (node (node (node (lf 1089541) (lf 17046683678) (lf 1089541) (lf 1089541)) (node (lf 499739) (lf 1130511269750145062) (lf 499739) (lf 499739)) (lf 7852630117) (lf 3457297)) (node (node (lf 918828891447050372) (lf 139651667968076) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 128107668906183) (lf 6051171642093026263048) (lf 128107668906183) (lf 128107668906183)) (lf 68726792478797) (lf 3539291)) (node (node (lf 1351717) (lf 954863182198259752) (lf 1351717) (lf 1351717)) (node (lf 14430134419) (lf 747687701855387684) (lf 14430134419) (lf 14430134419)) (lf 68727597867093) (lf 11677319203)) (node (node (lf 11142328850567594852366) (lf 9372026971011221946454) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 778315) (lf 135255768875116) (lf 778315) (lf 778315)) (lf 66528440164409) (lf 245776))) (node (node (node (lf 1105927) (lf 112161729380396) (lf 1105927) (lf 1105927)) (node (lf 4228243487) (lf 138004682096696) (lf 4228243487) (lf 4228243487)) (lf 7449944167) (lf 3309861)) (node (node (lf 149534722342920) (lf 136355548954736) (lf 149534722342920) (lf 149534722342920)) (node (lf 8560262138234951729288) (lf 107761266884616) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 139104127590605) (lf 3260777)) (node (node (lf 88859811120682653817520134) (lf 1080981565829988392) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 9003002018649834406036) (lf 972891879862108198) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 136905641205941) (lf 16107044899)) (node (node (lf 3691421747) (lf 1130512367248523272) (lf 3691421747) (lf 3691421747)) (lf 6510321741) (lf 136905574121688) (lf 112155286552592))) (node (node (node (lf 11208417415) (lf 136351119769646) (lf 11208417415) (lf 11208417415)) (node (lf 97926681115943859833552900) (lf 1130537660177088582) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 9076870068535266164902) (lf 3522871)) (node (node (lf 12147925125) (lf 783720896249823262) (lf 12147925125) (lf 12147925125)) (node (lf 12249124504285601103884) (lf 675618013189423118) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 110621361578709332567834670) (lf 3219847)) (node (node (lf 31338833158153) (lf 819750796135940142) (lf 31338833158153) (lf 31338833158153)) (node (lf 135804250415255) (lf 16509747256) (lf 135804250415255) (lf 135804250415255)) (lf 69826975260759) (lf 138546787147806)) (node (node (lf 134702322573477) (lf 675618017685717006) (lf 134702322573477) (lf 134702322573477)) (lf 778327) (lf 1139548161054703836) (lf 1144009971319816208)))) (node (node (node (node (lf 1138821) (lf 327710) (lf 1138821) (lf 1138821)) (node (lf 100617260679318) (lf 137998776074262) (lf 100617260679318) (lf 100617260679318)) (lf 1876163) (lf 3482023)) (node (node (lf 909820592747806859) (lf 116561655005256) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 48933166964745) (lf 1130537662458789992) (lf 48933166964745) (lf 48933166964745)) (lf 1117024664621465800) (lf 3359055)) (node (node (lf 221195) (lf 138546787385374) (lf 221195) (lf 221195)) (node (lf 1504253957554880526) (lf 13959806990) (lf 1504253957554880526) (lf 1504253957554880526)) (lf 16175177961) (lf 117660831105040)) (node (node (lf 11611234469) (lf 9371900864724097204300) (lf 11611234469) (lf 11611234469)) (node (lf 12691900403601495457864) (lf 15570960488) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 9372063017957968363734) (lf 1144030866671910996))) (node (node (node (lf 4630618117) (lf 13422362664) (lf 4630618117) (lf 4630618117)) (node (lf 417835) (lf 1130531060959739942) (lf 417835) (lf 417835)) (lf 15906709733) (lf 3424531)) (node (node (lf 25840603766799) (lf 136353669906516) (lf 25840603766799) (lf 25840603766799)) (node (lf 128107132035269) (lf 78074452492296) (lf 128107132035269) (lf 128107132035269)) (lf 68726792233005) (lf 3440993)) (node (node (lf 99517413499013) (lf 1135007169977434152) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933972254741) (lf 1098968476816965668) (lf 48933972254741) (lf 48933972254741)) (lf 68727329169461) (lf 13087719478)) (node (node (lf 11745419407) (lf 9298276037806919712880) (lf 11745419407) (lf 11745419407)) (lf 1810643) (lf 66527500640313) (lf 12080021520))) (node (node (node (lf 4764803079) (lf 131952938975276) (lf 4764803079) (lf 4764803079)) (node (lf 581699) (lf 1130512371275055172) (lf 581699) (lf 581699)) (lf 7986798631) (lf 3375405)) (node (node (lf 10134659219) (lf 139654620758136) (lf 10134659219) (lf 10134659219)) (node (lf 5167996939) (lf 972891877848842248) (lf 5167996939) (lf 5167996939)) (lf 9298240007368016167116) (lf 3260781)) (node (node (lf 127005338427527) (lf 136347495694376) (lf 127005338427527) (lf 127005338427527)) (node (lf 1761367) (lf 127554489745446) (lf 1761367) (lf 1761367)) (lf 139104664330421) (lf 16644595832)) (node (node (lf 12282388627) (lf 1130533257969762312) (lf 12282388627) (lf 12282388627)) (lf 8389369933) (lf 2072827) (lf 95660598951952))) (node (node (node (lf 1122313) (lf 112162266251316) (lf 1122313) (lf 1122313)) (node (lf 8412634141899923931268) (lf 138003206504536) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 57731139051561) (lf 3359035)) (node (node (lf 954862087049461892) (lf 918829986595848222) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 112713566560397) (lf 8560027918612425900046) (lf 112713566560397) (lf 112713566560397)) (lf 140203773485231) (lf 3441021)) (node (node (lf 1400875) (lf 9298113871936450363438) (lf 1400875) (lf 1400875)) (node (lf 135804116066455) (lf 1044949475913433156) (lf 135804116066455) (lf 135804116066455)) (lf 113038991888536552793096246) (lf 109955994943523)) (node (node (lf 134152566751396) (lf 1130533258372415502) (lf 134152566751396) (lf 134152566751396)) (lf 778271) (lf 14093884496544365527102) (lf 1080963973643681808)))) (node (node (node (node (lf 1138823) (lf 12214255646) (lf 1138823) (lf 1138823)) (node (lf 1107986125593821334) (lf 1130531059885998102) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1990891) (lf 3211529)) (node (node (lf 9887797105876965343236) (lf 136352864600136) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 57729259970569) (lf 1130537662727225452) (lf 57729259970569) (lf 57729259970569)) (lf 7449960523) (lf 3424599)) (node (node (lf 10551960982613777399830) (lf 900814488306286632) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 131955422757064) (lf 130851414065166) (lf 131955422757064) (lf 131955422757064)) (lf 16577896691) (lf 138551552344080)) (node (node (lf 15906218149) (lf 1135019264605683788) (lf 15906218149) (lf 15906218149)) (node (lf 136903762026697) (lf 16510484598) (lf 136903762026697) (lf 136903762026697)) (lf 9372063017957162926262) (lf 1117010363385823299))) (node (node (node (lf 9463472261) (lf 786472) (lf 9463472261) (lf 9463472261)) (node (lf 2056363) (lf 1130538757541249062) (lf 2056363) (lf 2056363)) (lf 16443613413) (lf 3277079)) (node (node (lf 95667109314694) (lf 131955757547606) (lf 95667109314694) (lf 95667109314694)) (node (lf 128106595131529) (lf 747672308692598792) (lf 128106595131529) (lf 128106595131529)) (lf 139104127639757) (lf 3539297)) (node (node (lf 1026919682631049378) (lf 1117002666804314152) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 102762974726248130400632852) (lf 118758262374436) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 136905641320629) (lf 13691805772)) (node (node (lf 131403384971407) (lf 138005084799003) (lf 131403384971407) (lf 131403384971407)) (lf 1827019) (lf 136905775554777) (lf 14227767312))) (node (node (node (lf 4765048839) (lf 98967723868206) (lf 4765048839) (lf 4765048839)) (node (lf 1630403) (lf 1130534361507938372) (lf 1630403) (lf 1630403)) (lf 15638257863) (lf 3359023)) (node (node (lf 1220629) (lf 100059182333982) (lf 1220629) (lf 1220629)) (node (lf 15772246155) (lf 118756383326216) (lf 15772246155) (lf 15772246155)) (lf 9298240007367613317292) (lf 3482023)) (node (node (lf 1035927981061849222) (lf 1144050653250650152) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 47834326425623) (lf 129756331606072) (lf 47834326425623) (lf 47834326425623)) (lf 9150688575524852891828) (lf 17046683715)) (node (node (lf 31339638464533) (lf 16845438984) (lf 31339638464533) (lf 31339638464533)) (lf 16980353229) (lf 14020088513050675347548) (lf 139646432772112))) (node (node (node (lf 79791760605864921497911300) (lf 136351522422836) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 98531217821732469624815622) (lf 138005085552756) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 108807751488355205487820840) (lf 3350935)) (node (node (lf 30238650327047) (lf 1116988373152940062) (lf 30238650327047) (lf 30238650327047)) (node (lf 130306155323533) (lf 91268994875406) (lf 130306155323533) (lf 130306155323533)) (lf 1144046262788374702) (lf 3383707)) (node (node (lf 11611234443) (lf 9372062977818008420398) (lf 11611234443) (lf 11611234443)) (node (lf 9076770979996205891734) (lf 129755526299716) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 140204444672231) (lf 900827139401121836)) (node (node (lf 31339772698647) (lf 16845488142) (lf 31339772698647) (lf 31339772698647)) (lf 1585320401457348696) (lf 140204511772894) (lf 954875276826345488)))) (node (node (node (node (lf 1204363) (lf 786462) (lf 1204363) (lf 1204363)) (node (lf 66524279119913) (lf 1130538756467507222) (lf 66524279119913) (lf 66524279119913)) (lf 1876069) (lf 3178765)) (node (node (lf 112711552835723) (lf 13690994764) (lf 112711552835723) (lf 112711552835723)) (node (lf 128106595147973) (lf 16846274670) (lf 128106595147973) (lf 128106595147973)) (lf 16040943819) (lf 3277145)) (node (node (lf 1351843) (lf 1080959575597105192) (lf 1351843) (lf 1351843)) (node (lf 5839167571) (lf 91269531746326) (lf 5839167571) (lf 5839167571)) (lf 9224480056519836713138) (lf 327715)) (node (node (lf 1433647) (lf 9298239993616737894484) (lf 1433647) (lf 1433647)) (node (lf 136354006204616) (lf 134155988795496) (lf 136354006204616) (lf 136354006204616)) (lf 66528440393817) (lf 1117024662070427760))) (node (node (node (lf 13221601413) (lf 17046683688) (lf 13221601413) (lf 13221601413)) (node (lf 8389107757) (lf 16846028856) (lf 8389107757) (lf 8389107757)) (lf 16443547813) (lf 3473695)) (node (node (lf 11678113926) (lf 16107044960) (lf 11678113926) (lf 11678113926)) (node (lf 128107668906121) (lf 114358336552968) (lf 128107668906121) (lf 128107668906121)) (lf 132507057823949) (lf 3342691)) (node (node (lf 1368103) (lf 963886874261880872) (lf 1368103) (lf 1368103)) (node (lf 134704738771093) (lf 134151425392676) (lf 134704738771093) (lf 134704738771093)) (lf 139104933028069) (lf 786467)) (node (node (lf 1974447) (lf 1130485978969063432) (lf 1974447) (lf 1974447)) (lf 2056395) (lf 136905708437736) (lf 16643981328))) (node (node (node (lf 13355786375) (lf 116559910174766) (lf 13355786375) (lf 13355786375)) (node (lf 55531042086981) (lf 16845930564) (lf 55531042086981) (lf 55531042086981)) (lf 16040911015) (lf 3391797)) (node (node (lf 1243039680132456452) (lf 6442778654) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 42336231399437) (lf 9395699724) (lf 42336231399437) (lf 42336231399437)) (lf 69826572574767) (lf 3277175)) (node (node (lf 57727112241189) (lf 1080958476085887020) (lf 57727112241189) (lf 57727112241189)) (node (lf 103367511432038939215151126) (lf 1062977062656868408) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 69827109511283) (lf 109964249595934)) (node (node (lf 93091568025198314593337380) (lf 1130522263121756172) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 6510338135) (lf 114852565098911132447113276) (lf 1135001672419213328))) (node (node (node (lf 109960357789828) (lf 116560447045686) (lf 109960357789828) (lf 109960357789828)) (node (lf 963880284776317062) (lf 1130533263338471512) (lf 963880284776317062) (lf 963880284776317062)) (lf 132506789404873) (lf 3293509)) (node (node (lf 118209782145159) (lf 100062001020958) (lf 118209782145159) (lf 118209782145159)) (node (lf 8117504253868195217548) (lf 9529917454) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 202317723713644) (lf 131954482479139)) (node (node (lf 8633859947400709554314) (lf 1080963973644025910) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53332287348821) (lf 118760544075846) (lf 53332287348821) (lf 53332287348821)) (lf 136905775440055) (lf 1135014320159031342)) (node (node (lf 93694038668630720082395158) (lf 1130511268542185492) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 193520556818520) (lf 3187075) (lf 1117009263874179088))))) (node (node (node (node (node (lf 155655) (lf 1144046255204073488) (lf 155655) (lf 155655)) (node (lf 135801968418983) (lf 1130534358286712852) (lf 135801968418983) (lf 135801968418983)) (lf 1892581) (lf 3318163)) (node (node (lf 11476770955) (lf 138550679928886) (lf 11476770955) (lf 11476770955)) (node (lf 57729259987013) (lf 16846094424) (lf 57729259987013) (lf 57729259987013)) (lf 9150666052579048063176) (lf 3293511)) (node (node (lf 117659959222406) (lf 1144031961552699422) (lf 117659959222406) (lf 117659959222406)) (node (lf 7449698375) (lf 1062963870799069198) (lf 7449698375) (lf 7449698375)) (lf 16175194345) (lf 107214061027344)) (node (node (lf 11068532857727317475340) (lf 9150666034429723279432) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 66526963769429) (lf 1108004269548552280) (lf 66526963769429) (lf 66526963769429)) (lf 140204310323415) (lf 1144026468625399884))) (node (node (node (lf 872488965) (lf 11543085096) (lf 872488965) (lf 872488965)) (node (lf 516139) (lf 1130512369261789222) (lf 516139) (lf 516139)) (lf 7315693637) (lf 3490065)) (node (node (lf 1171471) (lf 117661971955796) (lf 1171471) (lf 1171471)) (node (lf 119310502125705) (lf 639585917635510280) (lf 119310502125705) (lf 119310502125705)) (lf 68727060930637) (lf 3318163)) (node (node (lf 29140078370853) (lf 963870381587218472) (lf 29140078370853) (lf 29140078370853)) (node (lf 8929188018558074372242) (lf 91270471270436) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 68727597867061) (lf 13087653934)) (node (node (lf 11745452199) (lf 9298276023513268551766) (lf 11745452199) (lf 11745452199)) (node (lf 680011) (lf 135256305746036) (lf 680011) (lf 680011)) (lf 66528306077785) (lf 327696))) (node (node (node (lf 1006706695) (lf 116559775957036) (lf 1006706695) (lf 1006706695)) (node (lf 8523341871) (lf 138005084799032) (lf 8523341871) (lf 8523341871)) (lf 7047274567) (lf 3162407)) (node (node (lf 149534722326536) (lf 138554572243056) (lf 149534722326536) (lf 149534722326536)) (node (lf 8560262142083443769480) (lf 936857583271591944) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 139104127590573) (lf 3309929)) (node (node (lf 88859811120685952352403462) (lf 1117010363385823272) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 9002984002601856041108) (lf 1044949473900167206) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 136905641074869) (lf 16107044931)) (node (node (lf 12282405043) (lf 138002669043720) (lf 12282405043) (lf 12282405043)) (lf 8389402717) (lf 2056315) (lf 131948911771664))) (node (node (node (lf 13355901063) (lf 138550143057966) (lf 13355901063) (lf 13355901063)) (node (lf 117111747322053) (lf 1130538759688732742) (lf 117111747322053) (lf 117111747322053)) (lf 1908841) (lf 3178809)) (node (node (lf 14295408773) (lf 94564442800158) (lf 14295408773) (lf 14295408773)) (node (lf 114912724082885) (lf 936831195394785294) (lf 114912724082885) (lf 114912724082885)) (lf 140203907735787) (lf 3375485)) (node (node (lf 57728185999397) (lf 9371765740242601426990) (lf 57728185999397) (lf 57728185999397)) (node (lf 135804116164759) (lf 936857587298123844) (lf 135804116164759) (lf 135804116164759)) (lf 69826975162455) (lf 138551552344094)) (node (node (lf 134702322573461) (lf 137998239203342) (lf 134702322573461) (lf 134702322573461)) (lf 8523604055) (lf 2089087) (lf 954862082686615568)))) (node (node (node (node (lf 1204357) (lf 11543085086) (lf 1204357) (lf 1204357)) (node (lf 135252212596902) (lf 1130511268676403222) (lf 135252212596902) (lf 135252212596902)) (lf 1925351) (lf 3514795)) (node (node (lf 1155085) (lf 117661166649416) (lf 1155085) (lf 1155085)) (node (lf 57729259986953) (lf 1130538761970434152) (lf 57729259986953) (lf 57729259986953)) (lf 1117024664621449416) (lf 3457359)) (node (node (lf 1220749) (lf 139646433230878) (lf 1220749) (lf 1220749)) (node (lf 1504262754990112782) (lf 118756785979406) (lf 1504262754990112782) (lf 1504262754990112782)) (lf 16175177937) (lf 131948912074768)) (node (node (lf 15906218155) (lf 9150548943038434689100) (lf 15906218155) (lf 15906218155)) (node (lf 119311441764553) (lf 15839395948) (lf 119311441764553) (lf 119311441764553)) (lf 9372063017957968363702) (lf 1080981565829988387))) (node (node (node (lf 2483200005) (lf 13690830888) (lf 2483200005) (lf 2483200005)) (node (lf 94905178124558540946620442) (lf 1130533259983028262) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 16443580645) (lf 3178773)) (node (node (lf 2080514063) (lf 138552693194836) (lf 2080514063) (lf 2080514063)) (node (lf 114912455598217) (lf 6125057697579801018376) (lf 114912455598217) (lf 114912455598217)) (lf 110016382146554406048989228) (lf 3473761)) (node (node (lf 125906229502117) (lf 954873077803057192) (lf 125906229502117) (lf 125906229502117)) (node (lf 64327135043605) (lf 11006312484) (lf 64327135043605) (lf 64327135043605)) (lf 112434528969722038816768052) (lf 13422362691)) (node (node (lf 16040452263) (lf 137998775836694) (lf 16040452263) (lf 16040452263)) (lf 1810635) (lf 13872496543863466164312) (lf 12214255632))) (node (node (node (lf 1543626759) (lf 136350985551916) (lf 1543626759) (lf 1543626759)) (node (lf 614467) (lf 1130522266879852612) (lf 614467) (lf 614467)) (lf 6912794663) (lf 3391789)) (node (node (lf 12013707411) (lf 139654889193596) (lf 12013707411) (lf 12013707411)) (node (lf 876619) (lf 1044949471886901256) (lf 876619) (lf 876619)) (lf 9298240007368016167084) (lf 3162479)) (node (node (lf 819750800901554310) (lf 139646433230888) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 65426915254343) (lf 13153894456) (lf 65426915254343) (lf 65426915254343)) (lf 134705544077493) (lf 16912449571)) (node (node (lf 16308953267) (lf 1130534357481406472) (lf 16308953267) (lf 16308953267)) (lf 14832804045) (lf 2089211) (lf 112155286634512))) (node (node (node (lf 22541129293831) (lf 117659824472116) (lf 22541129293831) (lf 22541129293831)) (node (lf 8412670170696942895236) (lf 138004280246376) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 66528037642313) (lf 3391803)) (node (node (lf 1237015) (lf 963865983540641822) (lf 1237015) (lf 1237015)) (node (lf 130305886871693) (lf 90169483231246) (lf 130305886871693) (lf 130305886871693)) (lf 140203773452463) (lf 3473789)) (node (node (lf 3154485291) (lf 9150548926545760272430) (lf 3154485291) (lf 3154485291)) (node (lf 9076798002144061571270) (lf 13960249412) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 140204444672243) (lf 109955995164712)) (node (node (lf 134152566751380) (lf 1130537656418992142) (lf 134152566751380) (lf 134152566751380)) (lf 8523603999) (lf 115457101795695841518534718) (lf 1135007169977434128)))) (node (node (node (node (lf 1204359) (lf 13690830878) (lf 1204359) (lf 1204359)) (node (lf 31339772813353) (lf 1130533258909286422) (lf 31339772813353) (lf 31339772813353)) (lf 1925315) (lf 3227913)) (node (node (lf 9887797121270128132100) (lf 138551887888456) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 57730333745161) (lf 16846258284) (lf 57730333745161) (lf 57730333745161)) (lf 16040960235) (lf 3490135)) (node (node (lf 10551960982613777399822) (lf 954857684640038952) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16107839692) (lf 134149948997646) (lf 16107839692) (lf 16107839692)) (lf 16443662515) (lf 139646432993296)) (node (node (lf 15906218125) (lf 9150548947436481200212) (lf 15906218125) (lf 15906218125)) (node (lf 119311374647496) (lf 127557845188696) (lf 119311374647496) (lf 119311374647496)) (lf 9372058511608756486326) (lf 1135024766928781398))) (node (node (node (lf 10000343173) (lf 16107044904) (lf 10000343173) (lf 10000343173)) (node (lf 16778674346) (lf 16845684774) (lf 16778674346) (lf 16778674346)) (lf 15906676933) (lf 3359007)) (node (node (lf 9597698182) (lf 136353804124246) (lf 9597698182) (lf 9597698182)) (node (lf 128107668971721) (lf 936839991085285384) (lf 128107668971721) (lf 128107668971721)) (lf 139104127639725) (lf 3162467)) (node (node (lf 1026915284114751620) (lf 1135017065582231592) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 134704470319253) (lf 127554355527716) (lf 134704470319253) (lf 134704470319253)) (lf 139104664576213) (lf 14227767363)) (node (node (lf 1071952929991475342) (lf 1130480481410842632) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 2056415) (lf 136905775456473) (lf 14362001424))) (node (node (node (lf 9597689991) (lf 100067235512366) (lf 9597689991) (lf 9597689991)) (node (lf 1663171) (lf 1130537660042870852) (lf 1663171) (lf 1663171)) (lf 15638257831) (lf 3457327)) (node (node (lf 1243022085866012676) (lf 109955994943518) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1053954476615417994) (lf 127552476479496) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 1957999) (lf 3178869)) (node (node (lf 8486322024707295297670) (lf 918828888426643500) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 65426781003799) (lf 135253889826872) (lf 65426781003799) (lf 65426781003799)) (lf 9298262528114529304756) (lf 17047249022)) (node (node (lf 64325255864357) (lf 1130484879725854732) (lf 64325255864357) (lf 64325255864357)) (lf 1810637) (lf 14020088513050675347516) (lf 783720896249823248))) (node (node (node (lf 9740205152082650513412) (lf 138550545711156) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 127008023060679) (lf 138005219770486) (lf 127008023060679) (lf 127008023060679)) (lf 108807456308923179341512744) (lf 3547567)) (node (node (lf 47832447049751) (lf 1135002771930857502) (lf 47832447049751) (lf 47832447049751)) (node (lf 130306960629957) (lf 114358739206158) (lf 130306960629957) (lf 130306960629957)) (lf 1144046262788341934) (lf 3408255)) (node (node (lf 15772000427) (lf 954862083492184116) (lf 15772000427) (lf 15772000427)) (node (lf 9076798002144061472918) (lf 1044949476047650886) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 140204444672215) (lf 918841537910636588)) (node (node (lf 65424767508519) (lf 1130485979774369812) (lf 65424767508519) (lf 65424767508519)) (lf 1585320401457348696) (lf 140204511707358) (lf 1080976068271767568)))) (node (node (node (node (lf 1597579) (lf 16107044894) (lf 1597579) (lf 1597579)) (node (lf 11511308765289750364200) (lf 16845553686) (lf 11511308765289750364200) (lf 11511308765289750364200)) (lf 7315726437) (lf 3244301)) (node (node (lf 11610988677) (lf 131955086458956) (lf 11610988677) (lf 11610988677)) (node (lf 119311039013063) (lf 1130538762775740532) (lf 119311039013063) (lf 119311039013063)) (lf 16040943787) (lf 3359067)) (node (node (lf 1368227) (lf 1144009971319816232) (lf 1368227) (lf 1368227)) (node (lf 14430150867) (lf 10066788374) (lf 14430150867) (lf 14430150867)) (lf 2007157) (lf 1335336)) (node (node (lf 61026049810447) (lf 9372026969911710318676) (lf 61026049810447) (lf 61026049810447)) (node (lf 778333) (lf 135255500439656) (lf 778333) (lf 778333)) (lf 66528440393785) (lf 1144046259834699888))) (node (node (node (lf 11074183301) (lf 95669054717996) (lf 11074183301) (lf 11074183301)) (node (lf 4228309039) (lf 138003205521464) (lf 4228309039) (lf 4228309039)) (lf 15369543845) (lf 3490079)) (node (node (lf 9346855575561) (lf 16643981408) (lf 9346855575561) (lf 9346855575561)) (node (lf 8560262142083443769540) (lf 9127264264) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 139104396091597) (lf 3178857)) (node (node (lf 30239724216359) (lf 1080980466318344232) (lf 30239724216359) (lf 30239724216359)) (node (lf 134704470204565) (lf 114360349818918) (lf 134704470204565) (lf 134704470204565)) (lf 139104933028053) (lf 1335392)) (node (node (lf 1974445) (lf 1130494775062216712) (lf 1974445) (lf 1974445)) (lf 1126021967398977738) (lf 136905708437720) (lf 16912449552))) (node (node (node (lf 10134610055) (lf 117659421818926) (lf 10134610055) (lf 10134610055)) (node (lf 46734412128261) (lf 138002669551686) (lf 46734412128261) (lf 46734412128261)) (lf 16577781959) (lf 3424565)) (node (node (lf 12147925139) (lf 131948911853598) (lf 12147925139) (lf 12147925139)) (node (lf 59928551661581) (lf 972891878117277708) (lf 59928551661581) (lf 59928551661581)) (lf 7584210991) (lf 3424633)) (node (node (lf 31338833174537) (lf 1116987273641721900) (lf 31338833174537) (lf 31338833174537)) (node (lf 135804250415315) (lf 15570108472) (lf 135804250415315) (lf 135804250415315)) (lf 69827109511255) (lf 117660831105054)) (node (node (lf 93091568025198314593337364) (lf 1130531059214909452) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 794719) (lf 139105000128748) (lf 918829986595848208))) (node (node (node (lf 13422895238) (lf 117659958689846) (lf 13422895238) (lf 13422895238)) (node (lf 1035937878814244998) (lf 1130534362850115672) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 136904835915977) (lf 3342661)) (node (node (lf 100065692762246) (lf 1116992771199516702) (lf 100065692762246) (lf 100065692762246)) (node (lf 8707800064226900869260) (lf 936856484162600974) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 202317723713640) (lf 548880)) (node (node (lf 1417261) (lf 1144014369366736950) (lf 1417261) (lf 1417261)) (node (lf 66526426882133) (lf 127556637229126) (lf 66526426882133) (lf 66526426882133)) (lf 136905775308983) (lf 918844288233209928)) (node (node (lf 93696104730989123407855654) (lf 138002669142036) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 193520556802136) (lf 3195139) (lf 1135023662652096528))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144050653250650128) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 135801968418967) (lf 16845537300) (lf 135801968418967) (lf 135801968418967)) (lf 1925349) (lf 3416479)) (node (node (lf 13624254603) (lf 139650191573046) (lf 13624254603) (lf 13624254603)) (node (lf 40136939708425) (lf 1130533264412213352) (lf 40136939708425) (lf 40136939708425)) (lf 1117024664621465828) (lf 3391821)) (node (node (lf 253979) (lf 131948912312350) (lf 253979) (lf 253979)) (node (lf 7449665551) (lf 1071971070053826574) (lf 7449665551) (lf 7449665551)) (lf 16175194321) (lf 109964249595920)) (node (node (lf 11068532865973856059404) (lf 9372026963314640552008) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 66526426865737) (lf 14497218648) (lf 66526426865737) (lf 66526426865737)) (lf 140204310323383) (lf 963886874261880899))) (node (node (node (lf 1409359877) (lf 11677319208) (lf 1409359877) (lf 1409359877)) (node (lf 516123) (lf 138002669289510) (lf 516123) (lf 516123)) (lf 7852564549) (lf 3522833)) (node (node (lf 17043571204107) (lf 14227865684) (lf 17043571204107) (lf 17043571204107)) (node (lf 128106595147913) (lf 936826796945555464) (lf 128106595147913) (lf 128106595147913)) (lf 68727060930605) (lf 3375457)) (node (node (lf 88255274414891845003001860) (lf 100062001020968) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1744981) (lf 1044925280483213348) (lf 1744981) (lf 1744981)) (lf 66528305913909) (lf 12080144436)) (node (node (lf 11745452175) (lf 1135039055815114848) (lf 11745452175) (lf 11745452175)) (lf 104576584825608356753915930) (lf 66528306077753) (lf 11543085072))) (node (node (node (lf 1543577607) (lf 117659287601196) (lf 1543577607) (lf 1543577607)) (node (lf 8523341855) (lf 138005219033144) (lf 8523341855) (lf 8523341855)) (lf 7047274535) (lf 3309863)) (node (node (lf 1543675923) (lf 139654083887216) (lf 1543675923) (lf 1543675923)) (node (lf 8560262142083443753096) (lf 7969885227341442498568) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 130307497500845) (lf 3195245)) (node (node (lf 100617059360903) (lf 1144031961552699432) (lf 100617059360903) (lf 100617059360903)) (node (lf 9003002017000365523092) (lf 13960003622) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 139104664461525) (lf 16107724912)) (node (node (lf 12148170899) (lf 1130522262853320712) (lf 12148170899) (lf 12148170899)) (lf 6241820749) (lf 1024123) (lf 138546786844688))) (node (node (node (lf 13356032135) (lf 139649654702126) (lf 13356032135) (lf 13356032135)) (node (lf 125907840344261) (lf 13288128539) (lf 125907840344261) (lf 125907840344261)) (lf 62129454227529) (lf 3211577)) (node (node (lf 14295670933) (lf 810743593928343582) (lf 14295670933) (lf 14295670933)) (node (lf 130306155323595) (lf 82472901722126) (lf 130306155323595) (lf 130306155323595)) (lf 140203907735783) (lf 3391869)) (node (node (lf 57727112224777) (lf 8855337970971087274030) (lf 57727112224777) (lf 57727112224777)) (node (lf 122609976533143) (lf 7969885260326791331908) (lf 122609976533143) (lf 122609976533143)) (lf 69826975031351) (lf 139646432993310)) (node (node (lf 134702322458773) (lf 1130522263255973902) (lf 134702322458773) (lf 134702322458773)) (lf 6376054815) (lf 14093884496544902529118) (lf 1135006070465789968)))) (node (node (node (node (lf 1335429) (lf 11677319198) (lf 1335429) (lf 1335429)) (node (lf 135252212596886) (lf 138002669158422) (lf 135252212596886) (lf 135252212596886)) (lf 1990887) (lf 3383707)) (node (node (lf 24740152582155) (lf 13422559304) (lf 24740152582155) (lf 24740152582155)) (node (lf 57730333745221) (lf 16846225512) (lf 57730333745221) (lf 57730333745221)) (lf 1925227) (lf 3391829)) (node (node (lf 14765162636) (lf 1144050653250650142) (lf 14765162636) (lf 14765162636)) (node (lf 1504262754990080014) (lf 127552879132686) (lf 1504262754990080014) (lf 1504262754990080014)) (lf 16175145169) (lf 131954482479120)) (node (node (lf 95119232770189) (lf 9371909871923351961676) (lf 95119232770189) (lf 95119232770189)) (node (lf 136903762043093) (lf 15973613678) (lf 136903762043093) (lf 136903762043093)) (lf 9372063017957968232630) (lf 1080981571400237142))) (node (node (node (lf 4630683653) (lf 14227767336) (lf 4630683653) (lf 4630683653)) (node (lf 1466539) (lf 1130534359494672422) (lf 1466539) (lf 1466539)) (lf 15638241477) (lf 3195157)) (node (node (lf 3154255887) (lf 139652204838996) (lf 3154255887) (lf 3154255887)) (node (lf 128107668906181) (lf 738665109437841416) (lf 128107668906181) (lf 128107668906181)) (lf 139104396091627) (lf 3490145)) (node (node (lf 125905692565637) (lf 109957605818408) (lf 125905692565637) (lf 125905692565637)) (node (lf 102762974726248130400632900) (lf 107763145932836) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 139104933028083) (lf 13423370312)) (node (node (lf 16040452239) (lf 137999849668635) (lf 16040452239) (lf 16040452239)) (lf 2056413) (lf 13872496542763149099064) (lf 13422362640))) (node (node (node (lf 2617434119) (lf 138550008840236) (lf 2617434119) (lf 2617434119)) (node (lf 680003) (lf 1130531062973005892) (lf 680003) (lf 680003)) (lf 16040927463) (lf 3457325)) (node (node (lf 14161191059) (lf 94560953106462) (lf 14161191059) (lf 14161191059)) (node (lf 15772262603) (lf 13959757832) (lf 15772262603) (lf 15772262603)) (lf 8855504637150434525356) (lf 3285391)) (node (node (lf 1035927981531652258) (lf 1117024657037197352) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 48934106488855) (lf 118761215164472) (lf 48934106488855) (lf 48934106488855)) (lf 9298276040563618513108) (lf 16912449603)) (node (node (lf 8929043885775664726162) (lf 1130537656016338952) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 16980353237) (lf 2056435) (lf 6442778640))) (node (node (node (lf 22541129293829) (lf 12080382004) (lf 22541129293829) (lf 22541129293829)) (node (lf 8412670172895966150788) (lf 138004548681836) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 66528037642281) (lf 3473723)) (node (node (lf 30238650327059) (lf 95663954444318) (lf 30238650327059) (lf 30238650327059)) (node (lf 130306155323589) (lf 747675607227482126) (lf 130306155323589) (lf 130306155323589)) (lf 1144046262788374758) (lf 3506557)) (node (node (lf 3154468875) (lf 1080959575597514798) (lf 3154468875) (lf 3154468875)) (node (lf 8191327264458147414166) (lf 8560262135479863541828) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 136905775538391) (lf 109964249595944)) (node (node (lf 134152566636692) (lf 9529679886) (lf 134152566636692) (lf 134152566636692)) (lf 17114587351) (lf 140204310388959) (lf 954873077803057168)))) (node (node (node (node (lf 1335431) (lf 14227767326) (lf 1335431) (lf 1335431)) (node (lf 66524279136309) (lf 1130534358420930582) (lf 66524279136309) (lf 66524279136309)) (lf 1990819) (lf 3293449)) (node (node (lf 11610988683) (lf 116561923440716) (lf 11610988683) (lf 11610988683)) (node (lf 114912455614661) (lf 1130537662861443182) (lf 114912455614661) (lf 114912455614661)) (lf 15906726091) (lf 3539287)) (node (node (lf 303139) (lf 963864884028997672) (lf 303139) (lf 303139)) (node (lf 16107839688) (lf 90169885884436) (lf 16107839688) (lf 16107839688)) (lf 16577880275) (lf 548894)) (node (node (lf 130303739076749) (lf 1135023662652194900) (lf 130303739076749) (lf 130303739076749)) (node (lf 136354006221012) (lf 134154915053656) (lf 136354006221012) (lf 136354006221012)) (lf 2039929) (lf 139651063988320))) (node (node (node (lf 11074084997) (lf 16643981352) (lf 11074084997) (lf 11074084997)) (node (lf 4094074925) (lf 138001863180344) (lf 4094074925) (lf 4094074925)) (lf 15906676901) (lf 3408159)) (node (node (lf 95667109314694) (lf 138552827412566) (lf 95667109314694) (lf 95667109314694)) (node (lf 119311039013001) (lf 8560036922513145774088) (lf 119311039013001) (lf 119311039013001)) (lf 130307900154029) (lf 3195235)) (node (node (lf 1026919682161262724) (lf 1144024264971190312) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 134704738771141) (lf 129753378816036) (lf 134704738771141) (lf 134704738771141)) (lf 139104664576181) (lf 14362001475)) (node (node (lf 1433773) (lf 1130481580922486792) (lf 1433773) (lf 1433773)) (lf 1728715) (lf 136905641238745) (lf 786448))) (node (node (node (lf 10134560903) (lf 109962840309806) (lf 10134560903) (lf 10134560903)) (node (lf 1728707) (lf 1130538759554515012) (lf 1728707) (lf 1728707)) (lf 16577847527) (lf 3506479)) (node (node (lf 1243039680132456466) (lf 112155286634526) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 1679437) (lf 129751499767816) (lf 1679437) (lf 1679437)) (lf 69826572574827) (lf 3195253)) (node (node (lf 31338833174565) (lf 9298113870836938735660) (lf 31338833174565) (lf 31338833174565)) (node (lf 65426780905495) (lf 1703992) (lf 65426780905495) (lf 65426780905495)) (lf 9298276040562678857908) (lf 13086556190)) (node (node (lf 64325255864341) (lf 137998104985612) (lf 64325255864341) (lf 64325255864341)) (lf 2072797) (lf 14020088513050675216444) (lf 918828887084204048))) (node (node (node (lf 9195012228) (lf 139650057355316) (lf 9195012228) (lf 9195012228)) (node (lf 118210990497927) (lf 2056400) (lf 118210990497927) (lf 118210990497927)) (lf 108807751456828358694338600) (lf 3178821)) (node (node (lf 10256777044238822162438) (lf 1144009971319816222) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 130305886822541) (lf 1044913185855307790) (lf 130305886822541) (lf 130305886822541)) (lf 1974385) (lf 3473791)) (node (node (lf 11745452171) (lf 1135006070466150452) (lf 11745452171) (lf 11745452171)) (node (lf 9076798001593970114710) (lf 13960265798) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 140204444672183) (lf 1080971124496269356)) (node (node (lf 65424767508503) (lf 1130494775867523092) (lf 65424767508503) (lf 65424767508503)) (lf 1585320401457348696) (lf 1148555360443678942) (lf 1135019264605519888)))) (node (node (node (node (lf 1597587) (lf 16643981342) (lf 1597587) (lf 1597587)) (node (lf 1405189058262892584) (lf 16845668388) (lf 1405189058262892584) (lf 1405189058262892584)) (lf 7852597349) (lf 3375377)) (node (node (lf 13758472325) (lf 136353133035596) (lf 13758472325) (lf 13758472325)) (node (lf 128107132035271) (lf 16846323828) (lf 128107132035271) (lf 128107132035271)) (lf 9224444023324234301610) (lf 3391835)) (node (node (lf 1400995) (lf 900818886352863272) (lf 1400995) (lf 1400995)) (node (lf 16309199059) (lf 13959872534) (lf 16309199059) (lf 16309199059)) (lf 68727597867123) (lf 1597480)) (node (node (lf 61026049777679) (lf 9372081013107238862932) (lf 61026049777679) (lf 61026049777679)) (node (lf 761939) (lf 130857722298476) (lf 761939) (lf 761939)) (lf 66528440295513) (lf 1135043458626453624))) (node (node (node (lf 13221666949) (lf 98967589650476) (lf 13221666949) (lf 13221666949)) (node (lf 4228309023) (lf 138004279394360) (lf 4228309023) (lf 4228309023)) (lf 9003074085041038983332) (lf 3522847)) (node (node (lf 1224988445433233416) (lf 16912449632) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 7969930299079227113608) (lf 936856483759947784) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 139104396091565) (lf 3211625)) (node (node (lf 56628540153895) (lf 1117009263874179112) (lf 56628540153895) (lf 56628540153895)) (node (lf 9003002018649834406084) (lf 1062940778772758566) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 139104933028021) (lf 786499)) (node (node (lf 16107552940) (lf 137997836550152) (lf 16107552940) (lf 16107552940)) (lf 1810525) (lf 1121531563521933528) (lf 17046683664))) (node (node (node (lf 11208351879) (lf 11677728814) (lf 11208351879) (lf 11208351879)) (node (lf 97926681079912863791333380) (lf 1130522267014070342) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16577781927) (lf 3408183)) (node (node (lf 14295408787) (lf 138546786926622) (lf 14295408787) (lf 14295408787)) (node (lf 12249124496039062568972) (lf 13959790604) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 8523735147) (lf 3449251)) (node (node (lf 57728185999399) (lf 1135001672419639340) (lf 57728185999399) (lf 57728185999399)) (node (lf 135804250415303) (lf 15838576696) (lf 135804250415303) (lf 135804250415303)) (lf 69827109511223) (lf 13087014942)) (node (node (lf 93091568025198314593222676) (lf 1130537656284774412) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 8523620447) (lf 139105000128732) (lf 1080959575597105168))) (node (node (node (lf 13422895236) (lf 12214599734) (lf 13422895236) (lf 13422895236)) (node (lf 1035945575395639430) (lf 1130537661385048152) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 136905372803301) (lf 3162439)) (node (node (lf 117657878806662) (lf 112156629106718) (lf 117657878806662) (lf 117657878806662)) (node (lf 8707854109071898132620) (lf 936857583674245134) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 202317723697256) (lf 1597456)) (node (node (lf 59926403915789) (lf 7822338331533634011208) (lf 59926403915789) (lf 59926403915789)) (node (lf 53332287348809) (lf 129755660517446) (lf 53332287348809) (lf 53332287348809)) (lf 140204310421719) (lf 1080973874818842696)) (node (node (lf 93696104730989123407855638) (lf 1130522263658627092) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 843877) (lf 3219847) (lf 131948912312336))))))
set_option maxRecDepth 524288 in
private def p19232 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11143228601185d31ce21a8c7298b7015c03b46498ce6192233fc15f18f1191608c824b0c8a19fc0a18c5b04e5327e02a8077001602da64ec457092a106264dc02f18022f14624469380b201ea1adc3a70d260d6a225c15f0b42112c605cc0b08ed054e08e820902a50d862d9836099330cbc64bc6a90d1f1ba43474c49849210846244c95805201d2646c24b191909861248260992704640a14c798232111c63c4c6f893231ba039c0bd00e5324620f85a5185d323e0138074991b0d3c13946a186b20e9c349c6930dbe1a82645c06117ad322632484030ce61aea5f9c3df17e51b8e1c188aa83af075c2ce86648d8f1b8c363466582ba07d4332844a98a710bc19c8c52990f06a411a4c7f869e31fa642c41309e131fe125815d089a31fc641c1f318a90d2619d839a868b0d141d58348990315f41b9426d84a209b263fc64704e531f601a8076806700cc03b4c7b806601e2200c40107fe31e60f9814298e7094401d8c72889704642254c77892212b207bc0c701ed31d60d58bee98cb10ac22a8c648c8f191c3424c7385ee09aa638c19b016d31be0d3818d011205ea636c56d083131ae0258c5098d3145411a4c67840a08d235bc6e30d6e100a601cc03099d31962858486982b0464024844b88963052631c495099d3186124802904c1317e24a84f098bb140422784f098b70d2c081c1f10205314e1288c5298b305e411a4c5780520dd2629c03f18a5315608c844d0285314e157826c98a3092c224834d04e5191e3528646989f0ecc17c43758492109c194826086e70dcc1d8837497bb019c5ee4c4d863a0dc2625c51308721062624c32b04c11ad612886b4987b07e461e4c4788920d5c1394c45985e012c36280750c2f1a9430b4c438a9e07242694c3d823230f2620c00d001203f261fc00901fd1f9e08c815d02821f9c03a4417882e103c0d5805f02a130f6223804f028518ce367863298770aec03e427d80c209f261cc1070b920f7c12385e91752044a61bc3af075217ca082c03300ee004c0514101820a00540804c358aee17c22abc11b007204c22a8c0ad015e2342269c55708121542268c4d3080e1342619c5c70796024417184ab030e30c6376864f8da6193a617c44508ed30b60b681a2985710f409c4c2984a210f409c80dd01ce008404c826e984f032c07f4c25819603aa611c0e703d9020e04180a28b272eec11a8519039d163e2c7840f0b2519ae116866b0dc9198636f8660984315842ae8886983f16342c5820906dd307618f851a98371a0436bc6e30dad306604180b4982f047c0b98020982b07d40a14c13802e1062608c24b00a609ca607c1c50469303608e845b08311f9e27a86108fcb30343f385230fc9303629285270ff9302e27a86bc971319fc37086108dcf00545c445178832173c28b83bc8dbb113c243466b8de619aa094c1170cf604a2303c6e70c0e1aa41fb46098c121b7212fc24904bd3026370867e924307d449045d58b8e1752603c05700f130163da87ad01ea1e8a0b8c4f102e208d2601c18d04693006210828f08ed199610e86450dc219925ffc171011202ca5fec54b0bbd2fee2e683ef0b1217ca5fcc107048602c408a4bf78a8e14d420c42e3847612ac2ec42df85be0e8417145f58b9a17d22ffc35b179218e22f0c3d30bc101fe2e585df0bc2144c219841880fb01fc004807c8bfb184c00385ff0bf909fe032827e97eb17342b685f30762146a5f9c3f90bd60dae37886a684ff094c1b5845d04fd18c619d83968c0b18143184bf18a0e13ca5f7c11d08aa05425c4c01b01692e160e68234970715142df4b55838a083234dc03f01d5199e3338b4f16a2167c5aa46678cce2e0c2d18b888ccf16ac2d08b848c83190433346018dc21af21c5c6010d360e2a5f6c11d02a12fae06581028bef17342fb46698d9e19a213dc25304f503661778be8800b0c741de4001800a000406c462f8dc618ba366c6e10d991a6621e804104d5053608e814c81b3036434c838a8c831b8c32043618a26164213dc361053a09ea5f4c50d06292f9e0d2823497c3094c13e4bdd84a62f8231acbdd0c692f961858bb38c1618ea2e9c5c70ba51a365d9868c97c72f443724be188c209f20a9c45f02a52f7e06580fc8d171a2c5eec6f30d4d2f6e07280df00412f661e6834097af094c13f4bd597960fe20aac11d08c205525e9c4d509f51b6618e83468c3b1b6430e4bd18de61a2a364c6d90d911a6634c862e979f172c2f046798dc619e2348c6f30d21182e305868c8c9b1ba43264bcd8d4e0fe25e5cbaf0d511a56358869497931824349467b8cf61a943214bc7871619e434cc6e30d3117c62e685f0978b19e437186be891b149411c85d68917122c202848c9787101420384ee8da3182c3684bc18b920fa426c85e6977f084c5dec22f03692eee08f81210469189623784fc8c1b1834312465b8dd2196a5dcc25504ae0ef25dbc31b06b52ed60e181fe8d6b10e413644f58dc21912279c4f3081a13d205dc0ad175502e605c8013017517ee2fd86b508052ece36986f68cab1b4c32a46538de6194a5d8c31d06852ebe37486e6975717245d54bad8de618d25d5c3eb020e136412385eb022a2ea637c863d8d6218f2378c6f30de1183e37886f70c1e182c372868d0bb20e841864ba787ba0fe21fec2cf05f10fee1fe839d07f5) (ReplayFast.packedGroup 6 0x187430a4d65835e02e26b1c3ed0229358620e816108e9331e0338cc68d770a2c35d48ed9ac202bc4764d618156217209cc03d0271357e02582729abb05a4369426b886a0aa4177826a9ab7057403a44858bbe10b42db848484430f8411045db879e176a1c5c34d071631423f8c383070a1fc225dc4b10976106224dc3d70bbe2f3c2978d5688f7174424d83bc81d303a42a2834487fb0c4425e83d3063a0e34132847b067e0ff45fb413983ce04e26acc3c31a59355e25c84af0831355629b8549083133e61ef8cf906d60fda67cc24119f1354e05681150c6a0fea359c3fb0182189e31386b288f711ec13a82bc84db10e435a826d1aa3027c0874371876e0ecc1b84221822a062631a83f6830b0624110818496d70c5c17e4acd96d62b341438b748a7b0f4429e85de9a9f1bc469146eb87ae2f3a09cc43b027115d62ba865d87de17ca171c3c30c0e0b8a2eac4e90be9076e292823b094e175437586ed0cba193c0ed4d4d88be053a6a5c3c509191ae60b686b88c1f0fb412380ad0c1d352602f814c9a8f136c2f5c24707da17aa6a2c21b03b5350e36884fe9a830fbc2fa4d3f846e049410d81de8c1f13643078d109a7b10dc09a44138866104c2674d3b8a32337a69cc657034504ce21b81329a6f15dc2f946578c7a195a0edc125030608ac0ed4d3587820e141f94d3381a60cca67cc3df19f134c625583cb024d34be1e582e28663034c1984d2d85920b82695c53f0bbd318e2198c629a53051c1054d278c0619c2687c3e51a1d34461f48d109a4b08e429585d69a470fac1238d109a43136c2f54d1f838a07b268ec3b305fd346e2ac80ed0421346633086389a2f116c0a74d158d6e1a02689c6f10bd5344626c85ea9a1f15742f44d0d88de13fa685c31d06dd3426164830c9a0f2ecc1864d0587020fea681c2470bd22ea408a4d0189c217aa346c5eb0d1a0c3267fc31d067d33f61e485230bad33ee2b385e899f3157c2f44cf788aa053a34ac6950df133d621d81328d131bb434482e099e700f40984cf181da15641074cef812202ac676c11519d70304674c6230c752e26024828b089a01d45c48272978f0cac0178bc704c1339e3d480b10f45339601b8134819f033c0104ce3889a0502670cc0f0aa5337e06681ce99bb333c11a4cdb80ba03fa213c431090d0cb619684268827104c2a94c85881e321266cc0390269333621e8ccc99af14540e74cd5807a10ec0f3813686cf0d9c5eb4cd3887a01041374cd1823e08d2667c49d023d01ce012804500e53336020826c978b2f1412f46b5807e1ad2358c03b0d6110a60ea8429022d332e167849e999307141074cc788c22fb2662c18b0469324e02781f31925330e21d813697c310145f04cc1806e01ea65fc431026932f619582608c8300dc62d421f8c82087a65dc43d026d32e615b807c996f10f409a4cb5832204d2638cc8d069e0e2e1c5868298ab00dc03b4303867603aa17ec2fd075a0c0a081c4f518e2315400d810298e3113402984f518e20502646c05119190d8622f8360996714bc20c436184120d82658c6a707ed32be1fb866d0d5132b622f8bec995705e420c4ca9867a09ba042c49d010a047a653cbc508e1329646183811165328e2a2833e8a03113c2158501090d328628286dc962f0cac58b4c91885a11442d884869907065428181be98ff015c613467f809e19fa625c37b106131261c087b4988f07dc1a8887c988b10842d581429867107c2d38476884f109c1304c2980b21ba260fc6bd08e11ad619e86b498070b440454bfd8b6e0d1a446c38111191f9e21084748de707c42ca46e9835a116c5f646e18866300a307c5c70c1d1b7e22f8c1e8db701243f346d3851a3112367c11b1851112e223844a8ccb012433246bb80a631fa35cc23b18651ac61288ca08d5f015403b4289851232420ebc04903ad100602784008d4b094462546a38496311a34fc05319050b8e2e382e28bb7172c5fe4115820e0452093c5c70bb5045e08b812684c709241314113820e044a088c1070221051608c814484e7092c1394141823205022f6c5c90bd917a62e485e88bcf17242f3448d8b8e12322ebc5c70bad17662e385d88bd717242f54675851e3122331c6750cc518fe33a863e8c4f19d431346738d621aba30cc6730c31180e35286028d0b1a9434246898da61a22311c6d30c45032636f80c88cbb1b7c32e466d8dd219b2314c6e90c5117e637485f88d0f1ba4343466f8de619ba34ec6cf0db5001e370800688071aec20146718d72100a1d3c6a3074d19be34e83a68cdb1a7c1d3422d8ce208b2315c66f045918a6336822c819318ac06445f98c520322003c5f9000d180e301800698d7015c0194c5580a63152615c28b18d509f6129827c983b046c6154bf98b9e30722f0c5cb0bc1146e1f58bf884f7019413d417b8b9e146a08fc11f02f517ce2e685f2829f04740a742d584aa0b5209cc11b027104de08d81368267046c0994135823604d2137c25104dd127e2e8849e8bbf172c2ef45dd8b9617720e7c121039d0c9612b83248263046c09845e38b96178a135c25104d5054e031815298df047c6374c7580be31d20aac06702a91a66128869899430bc41354c9b845e0832605c28f1935050e22381191816050a0a8c059023a06ac0a84c7989f211c2624c02f1891191602c80768c03)) (q (ReplayFast.packedGroup 6 0x366627385f09ac30ee41d78340978b0b745e2468d821e065437545ff87ce17fa1f4c3e90d191b2611f8ce88d831b24360458d8b1a2d725d5c411082a13ba10cc21910fd071e0de81c71613172c63683d71b0a1bac25a81950dc207940874aff88aa121a562c3ed048e071410689070ab203b46f04aa9864215bc2998dce838f06dc0e34aa59182206c05d88ba92f723ec4bd8dbd1755287e1428ac4920f07141054551862a2bfc5848ae506ae22c2263c6dd090e11442fb423d87a236620e3c1bd047a047448381c50aa2071c107845f17da006402f8059098d25365518aa502ca2aa2263c1c5098e25342438971825a10b40f5494d838a37144a644c7838a37144a689190e7a08d42638971031611bc56a8b5d02c62cd24a6c1c51c05071e11e89070aa207140318bef17da10447028e01123208d40c581c7182d249e5248a8f02ca287a48cca49151e1b6e0b489d28aa3071409d81bd123225242a888db0486384c4a685cd17f61b6c31d8655034205ac11a4907847a06f40a78d171a9a36bc6a48455120e23bc39e49078be2249a39ecaab161e05a457d423d90be08f40e288330e7a06f41058df1041a156448385cd0b0208d46b0818b1ba636ac2a7842d1c1e37e46dbcde915b5241e4608db7098e340c4834db7848a37d440d473d838a083410585710afa15ec0e28db71b8a304c07f873d003e362a11ec23d106621fc42f8219027a2d024b1c4870dba11442f8458d88a2163211ec833047a15d4080887f12c62c6e09e885e92c7375458d423d837a258c42f823d1c2d258e70a89629c2f22ec40d8df51181377e1f3824719f603d46ef4e1592f623ec4be8e13848637d2493c9191292249c46d894d047a37d2708cb5d1c1f381c0af815d15a938364e9815d1469382e1228d0e9c13078411a4219843222f26f8c0571be201da703cb411572058c5924e058c8a37c60958df09c0736dc6c54e018256038c0f44dff838a15dc1064dfd89aa17d26fdc0630dd137e657d823517ff01745ff4df79a2e35342f84df589b625bc5d485ea9be70f946904c419882316a6d5c3d11b55307e2fd8c1e82ab35340aa814d00c60dca6f8c03503d1071e0e380cb03d137be2c485f69bdb14fc6c24deb8c9e18ea6b0cd61046936466c881e89bd302f455e4de78aee30dc2ef4de5811a024408783d51325378e2f883ef0b2134060568cea8db71b6c48c44bd977201fa06dc4bd0bc1035e1f48d008007036c00180d69bc335f46efcba9022533c66be8cf1022504860908dca9a3b0ea468e4dc58ba205d411a4db7825a150c0f5496f87da36da263c4c712dd25060508dc48ca304f4577460d8182183432846db91b6367c4a042018486045209fc20103fe04fc36d4ddd968e2c7c0f98b569aa3038c6a84d9f8156090c6cf4d61831e35826edc06317d937262a781ec97eb03740718020890707142418bf5186a15dc6e48bfb09ca139c106820f1826303400f80fe9bb30ea40874dd784a636ca263c0ab120d10fe263843e9bab22c407a881a9ba708bc0f54dd187921762472c0ad11c9373e0e4817a9b9b07ac0f6803d02692556253895497eb07242998bf49b97071c0104dc98a8616ea69cc51b048634e26e3c3c9175e049a310c6870c4137161ea810e9b4f161c6d34bd797ae0b126e1c2cf05a2047a6e0c177036936fe2e685870b0232ae5dd8cab046936f605688fa9b7700e465f4db9839208d26dbc0ab022925c64b880ab121136d620484050b2123be05780ad11dd36ce03b82c0807700ec1374db185e60c52163c2c7057a016c5eb4daf80b205326d6c0ad07d604526d5c0e7021d36a627684189b4f160420c4da5812234b26c4c4ab1b11368e04880c09b4305d46654d9f87ce04526cec4eb199532d601c8cb49b3703d41f381129b33039c050810e9b2b0e4c0738d949b2f043417e443f84ce10fa6cac2650689364e20c8d8b029208326c8c22f0331363e0f081989b1b148435b4d8b8ae215ec20c4d898122061a6b0c10d03d133be1218cee97e717245f9437d850a0df2653c295194d191e22686469ab7111c6b04d5387ba354a622c0491ab51b3e1478c44807f00fc3674d7f8a8a35fa690c2451a412ede1ed8bb698f3110c63c41db8436076a681c3ed1a0532f60178cbc911b0e2444640c9821203222fcc1090bf135f61f68d7c99f7090467d4ce380a6338a692c3c91a49361e1488c56865b00bc196436788b20d9a698c23b1a610d861b183608d4701443514cd783ca335a654c439195132de0208cb69b0b0f5c2ef4c1d8082307264ec5f5193a17ca6c1cd2306d62e9a6c0c3c307f10396072810e9aff07146114d7d848e17a267dc3e519f509b61ea826c9af7276c1de45ff8bfe044a674c11519d2030a6bcc3f71aef0dac2f44bb786f62eda6bac53f0bb935ce18b82fa98db13242f0461389d217c217ac57318d90ba617482f507790df60148421088a01d436986130c2219e4604826106fa357a271c49109c5335e0668cd6994f108462b85a5194d32a601f8ca898f3107463c4c4582be3112649c05717d5191e64686471925304e00c8c129ae3108412f4d6f852e0bba6b6cbd50bb10bbe1778698832f00e40cb4d6b807a18526b4c0410c29359e281845b035a317a0cbc437032e04d269ec50b0856133a30ec45709e118560c98d3c8717168c1c540938126) (q (ReplayFast.packedGroup 6 0x264c4af84a9134d032606484a512a90326064895a97f314bc2ef4bbf879a0c0417f8265062d2e7e1e683bd05d60d1a4cbc527132d2dfe0e6820c836714540d946c18d8212b2588cbef0b812b760e5820e95972eb437883870bd60294565499187a6264256dc0ed0ab213545df4acb89aa06d2562c4a1179d2646261897d8a76178a4bdc3d30bc2177c25984c31965229e22984188f2f137418641b3879e154a044c1b301111d7e1c985c28e7710c409b46c9839a14c45fc4661834a326a31fc12511c918e60b18aea81af091406b45fd90de086c45e458d862e2cc22a0c5410a62038a2b4c5410b8514a611f8d9a87cf090468842e995b6155c59642cd82ce2d72136c041197507fe07a83e703fe3464089421990fe085443741c7801a005403b413f8a821062093c25704a20cfa071c4eb1b5102fe22d84ee811f21fc5d8881a80ab02fc04785cb038e038c02a81c517f614a462c8be70bbe241c106860f0a6e15242c3826c80ab02fc04780e30bb6172c5dd82cd038e0f5c6f686eb1b0a086429b854912c615a426788fb024e08bc0f2810f05e60bdc2fe8055027e13b46dc81b4827f152429b8d551826375a02acc1900c201541604127811e36142a486eb038e02fc2e58bbb0a6e37b42b484cf11f608d45f38cd90352069c06e85f50be20fbc0808591024e117431c806881c716340e2808f038e02fc16686e507ae172c11a860f021e038c06e8be7034e1bac4838c5b027e1d7c5628796827f071462c81a30a92133c10689070a6e14fc2e5823502ee2eec0108d5501f601942288631064a0fc417482c3027e18fa0d1c1a30bc518fe2e58bcf077a133c1738b0115ba02f4565463980d61b22307c10d0c3d1636047858d1b09004e0098009014517f61cd813f169d163604782cd0a7e14dc45e858d12f625f22c6c219117623042af883316c611bc2c64569882a10342758de3193914a61d48c870be90f261f6824702250e9e2a583cf0bc50e1e1238d62859b06ec05f413f917a229c1c3888e811f023c45f41278822115c6e080208247057c55c408f817e023c0e281c70376316409185cd17ce08d4483820d0352069c13f88491176129c0938b9f16220c1c5bf41279b7a068a091c1c7038a33c42fe8c30819312ac4c8409982ee0264601408f917e02fc0dd808f038e21246a188bc811f22fc05f81bb038e1b24424823b1176129c43f808f1036183c460408f8b9a15d40e38849094e08ec2e380bf03361cec39f8833103622c4036806f00e2041c11f8bb1156e0fac07a808d011e024431b86390c7e36ac44d864d175e198445383d507920c6c0878127074e034c28e85290a420b3409181c1027e03242b48d269ba310ac4b14dcd886210b40f74d43903621fc41988bb156e129c2378d430c751b2640d887f07d602b43644dc7871a0c746e1c26517b136f621984cc9b7317d42f883ef1b47117c2c845fd8476206c46088bb114e12c425385fc9aa30fbc2fb4219843220ca678cdab01ce187a0fdcd1903f533660f481810269333e21b84cc8a6707142a185331b2531662e88c5898470c741c683cd04ca0cfa5d8c0ad19d62ada485c0ad12152ade11f8dac95670f345d8490d8b9e36e2002c3cd000902260448cce91ff119427f451f8a3e17ea47dc3d51aa1236e63e8033021d1e0634a83588dcb152c611465197720f543c0464b8a8a308a116c54507a208b230fc18119b207a22fec6e51ba112c61f68247175a1bc4678418183d210ec0f6417f830225ba05fc81b11de071c05f885f02fe21220b5c16d0ca502fe05f80db11de206c42f851b0c76188c0e388491b46226a05fc85f186202fc0b6881b117602ac329412383d608d4091816b030508b60738bb082ff05b432988ba817f206c618817f038e02fc0d181c1020e22fc42f85c7047605b4121851b030318f411640bf820e06044778c3102fe071c45f885f017e171c11d816d0486146c69c808d012218dc26a889b0c5217d41ea81c1076607ac65b8300834707ac21b8dcc82ff147442f817f0866068c2e68bbb0a0602e447785f50be20f642898c3102da17f4485875f11b62adc47f84b1097636f46d3845f0432194447d45fd82da17345dd84330a3a071c12181150c7619540d087411bea20cc258813d1b4e21fa0d1c85f02fe12840d18c3084db043c6098c268347243428e88bf1182206c2fe823b12de151431b8dc7114d05fe0e38ab3011a36ac0c085cd186202440bf88ff07aa043c0f282351b860bfc180831104d905fe559885f038e02340c08c3102da23bc05c8dab03461b94121816d011a147445f8df5114e20cc11d83d507920fac28d8127021e18ec0bf81390caa2ba40d0815d19d106066fc885e817f22fc424881b106608ec0b682430346146c30f864b0c7602fc0c086551bc117f648681c71092230440d8df102da25bc055863b158a19542fe4ab390be37e40e3885f11de212440d816d03462aca6fcc1c71092230440d816d0156138469c4df5917e212444d816d156d37c646088bd10fe206c2af80ab1a0504ee09d820c97630e3c5d84de98aee083a6f0c159034130c60e3884888db11b427f4ab7847634c46188d888ca7137469c41a384862eb4329811503460f646fe4ab38c3e03022fec13b034101d62fe8074921b090c122890c955b2acc5568165156d36f62a1841905ea) (ReplayFast.packedGroup 6 0x16d42d88481086211fc215842f065e2c9c20d85971262252416c8b710cf624f412c8b33172e2d6429583ca8cf724c44a482d916e20b5c193842996662e5c5ac8031085219ec13142d987060dfc49e82d912852c9e41a882d094a165c591cba116be2cdc5b981d500620f2e10f8428865f16c421585dd10710b661e68cfe84470e1429183cb0b8e0c6c1ed8d350d4e1aa43478baf065e175c2e9822305b219ba58ec6d10d592c6e1b583fa962b12cc6654b058986151c2f14af9848e343a57bc0b11a0d2bbe1ed838107ed194e058865295d3017c5f7437d80960df2568c5451b292b1e0bc8d9c86cf01941b3460180a61802081c05d0205269e11b8d44824f0f146b640e987be269c1fb40cf8a8a049c0748ca3019e0d12560c82f155f0e0c41546e387121b8a556c23b0bad2a9e1ef83e111c124161ef83e107b62412552c33703d90c0e055830292ef018c6134201815608024aacca91ba51fc63f883f888c3118420c403b85ee00ea3d7c9550f5d25764ae8ac112ee2b424d4cd7707f1269e68986a6932f006c00680a293130b041288267083124e602f8938917722ec3d7495d92ba2dbc1438b7892ef0a14563495d851a0a4c5b3495587061eca49ccd49195a33223f9c3c307821fca485c42d086207aa484c8ad06f622da47ccd550bc523be1ef8d78824304840f681eb02362fd2472c3d505f122ee1c487ba915710dc672488d878a0f0c3fb41e7996e0d040f3833e8167002c00480b2886b31243dd403b886a00ea2c0c58116fd1fee02d8cc08fe318d4089418987c2062408946398c720e041c288a48fdf173460746e987b60fda328ce111c1e19440ad8167155919465578161164518fe4158389106d18e645a837b115517f65dd8dcb0469164e3f887fb07121fba2a8c40f080a153a280c81f070a205a25ec385105d127e1fc863502290c0e121822085d30f141e183c113110a8e4268381108d086644688b506fe224a102c1ed0a2606060c08dc883b70f6c1ac413f8a6204fa098cd8518c61baa068c433099d03261e78bf70bbd027e0e18628811f015404f8aa50432023c6fb8996811f032406883ef0be617d410c85cd035208d44d381c71986023404740d1843204044bb8b1c8193173405c8d65034e1b9c2c985f0813f2a945fd85cd01a206dc18185fd1176027c2f88c370cc217cc27584ed1aca06b411a83b1076608445bf81cb01fe0024609813101921404419849f1212326a064c5fd0dd6154431c8833093e122c217842d05f20ad458a833f11f2239417481251655027e55283030bfa22ec06881b70b9a2eec2c38581040a076c2758d65035217bc11a84bd03962b6c419809f0a0204cc64d86e908de242204fcaa5036e17f445d88331aca17345dd855105ae026432880e3013e0024098863908de1ba4216863f091601a41518b1511f20324472463f80fa0ae415d8b310c7e2c52374cc9b164e18fe31f88f88c7324244d4895d094e2be204fcaa50bfa15441ea85cd1776008404f810f18fa330a0edcaa50b02161c18188bb01a206dc2fa81db154a374445d88bd093f17f4419846f16b9076e2fe86eb1066154424f8afb121223e447281db1215154618a8550893f1bac41983b307520ec42fe81a70c72127c60988bd08de2d74245842f085a0be415a833f05d22d8231cc6e707660ea405a8c1900161ba40874205840a2f9a181caa501a206dc5fd85cd177615dc69b8c35186e19841d984eb09da35940d6823504222dfc0e580ff003200240218057182604c445d88ef0dd60c0c49c86390902321c18b8955160918e631c8832927302b440d48ef885610cc2dd430388362a9469b83b30aee30dc37583030902321c18b855192aa2d4a181cc350aee165c5fd81f10b8216ec2a0839505020c0c4728551094e242a2a8cb3f16b62ca40ad814286072bbc574814315ed034605c88ef01a217f457d40d1954a2fec0df88bb11de02e42bb8d37186a30dc1d98b1b0aa2084410680d101fe002402b89391906125462e810f0b820c0c2dd49398dd630c418a8aa715e22c140ae88bf094a24e2618c0a112821ba65df80ea8aa306fc3748cc71ace116c004806309e2101c24e8137033202842a84b1b954a34dc1d98577186e30d40df88ef01722fec61880a112822c6c108820d184e034400480eb177e2bd424a8c5d062e0e4c2e04b1b8dd2359c00a8bbf0d360c024cbcb41163620ca10cc219106517f62fe883292ef375443f44bd87ae12f247cc0ad11f12426056890885d30ba44cb897685d314941744b15961a2bec2d48b1499eb2c3458785ab15f51a361eb868c99bb006c0e58cdc95b7081c56d4cc39b6e2bea65dccc3026e10dc2ee4cb38016002405a4c9d8862258a4a6c01b002a02ca31cc94d02d218e2574cae915ee059c4a64c9b95de2ba40ad8af6990f1204217831705f11316262853b0bb930c6477831515e92c6e58d887e9767258c216842b0bb907fe11f8215038607fa56dc0d1134f14640e74993847e07fa072c3d1013a03924bac0ab19d125be122896e92bf2ecc68442e98a4625d2064c833024a17f41748b2d12be02346798de5021e0f54064495f96be04cc596495b99ea04cc2ee465598fa00d400a80ea8a2f117428b462982da08dc31441c1864a06861f883bc814b029456d413b8c6e18ec3148655038204ec0d049558192)))) (q (q (ReplayFast.packedGroup 6 0xedc14a428b938a0a2c535429587760ebc14a8cb705f61424180428384f610bc02183af07720bfc1368bfd05050bfe118854503d90a561dd83af0982143c17f427b852a10bc0218281122a32dc136827b0d310a56021842f06be0a0414a869886bf2ad44e1828513810a56021842f05020d7c4e18285052a27021afc04305020a4c1468a4b052b32dc136827b847a3332030c0670d31010e14080430ff60182033c3bb075e35a41e582fe80872ca40218281052a019c119814502d2058413d8bdd144509ee08d843d08c22882119c233122e09ec2d0896684f70ed4129811b075e17441dd843d0a2e2a82119c5970b9e1734526823306be295a119c5a1146d051612982710ba20eec1da83af0236296c65b843d04da245c34c8ccd02fa118428b81d10882116416b8327028a08cc5388a7d15320cdc54b85110a5a1b5427a8c3d04f6285a119c917088208cc2398d69152908ce34c82d7196e05f435f86bd0d8e13d4119828f892213e42564233846609e66b48a6e84670ed4129811b075e17441dd843d0a2e35bc5d18a7b187a09ec50a4145945a28bc24884f90d8211ca033c04304a609c414085d107760ed41d7811b083611ac20e846908c2145c5168a5b046209b466688a70a8a0cdc1068a3d150207d449440618086042c14089c9138232dc1368699199a0184235841d083e119c23489cb139e13042a2894e80c3046c02189c1087a11844de83b504a60ebc2e883bb0a2e274413681d10502042c4e489c500c21b2c33489bf0b42057c0fa821c80c3245c22c89cd0d320b5c65b817d021627246b789cb15ae31da021c2530ba208cc1dd85cf076a0ebc2e682310236092459484210526019c23085170832110422c828f00860194030805b04f226ec10981b5136e26f44e889cd03f2067c08c896112ca051426f856319110a3e5948293050233044e9427d9592272a033cb29051e0a4c14080670ff62712033c43b086e10142108249046209f45f0804300ca019c02d89bb137a271c4e589cf136e111c55c89cd0922067c20189d104162a92201c1190a2207e4201864902892ca6547810b823610c40854ab98ba2173422c850709dd2a962e785cd08ba2ae2023c0471585298e2778a9088c317442e7825308c108261b182088673333419c8aa48413173c2e6845f041216524f4c5cf0b9a117c2c5432d850a0cb21afc45d06be162a4eeca550b4a29324d7c42105263182453c41d083e2a4c5398d6f14c5040e18389e900ba2faa024c30713d201245008c8f02061842373c6e719b500fe1a5836314f22e241838029004a009c4f48a4f13ba280402e8191007d042e2e885cf04a6229a01cc0390322020a084c109021626bc08c8602959314345644b278ba20eec1da83af14ae292c12985169647108452d49e5804a1b4a4b4c025004e2752300c05d0c01259e2e585970b3224c452283370aa1050614680490b9a1af427a8c09028209cc0cd834b17e2290c183810313c90a264b484d912cd09ae223841f051211d451e8a3b09f209ac5204ad985ba097a516ca27144628946b78a2c959317442e58ac895af17442e584f709f2272c564c193199d2b0e1498c9495730d7c2ca4ab5851a0a4c5254473883a13e42394aaf89b22a6a148ca69050f296c14389d285070a0c4e38a5f050e2932141c28313820a2c525428385060a444e149a99492168455049498b3e16ac52349439472014c510493d944e014c52e49318b42167c51e49178ba2173c08d8251087a106248aca61149e0a1c4e448898842107c52a47f780b23302321c4a5024d18b6316880309561fd2316c4a9094e1fda2b5c34d089215aa0f0c1e119bd181626d8bf28b6302ac08b416b816205aa200c23b094e049a08bc3e1078a127a06ac029084a0982063c2b718f500b6063802d01aa18b430284f50c86100408b444d889a16c456447ff959e2e1c1458b768b6b381c0ae8157156116c65b4829116f511362268ad3050e2dc2226c28305162b0a217c28100f90f2e0c88cb6876f06446dd421f889a3042094c21f0b6210ac09485dd0f790cbe0ab8ab484c70c5c5c3421f88fe16c4240842b043e04a4131807100fa0c5c56742638bba22520eac3e107f20dac6be41298b6a16c42408431085e087c094807d065e098c1948ad91676058c5b041298252087c217847f086212042d885b503aa0eda131c26315850ede19788a9076e2244459837f079510a61238dac876f0c7419f83cd063222443dc8071159d0eb61db83ad067d0f2e04787fe83ab120403e4129843e10ac2188481085211fc0ea85b108361204218842f02520f2a3e7c3df135119ee1e6833e8253129c16b83170251098e5978163169907561e5821f085e10c4240867b094a129c4218263036e0752131c4a51111075603e84a50f6201c45618ab1157a0a0c0ab8ac9198e2ae2094cb3116da2e440ea8031065204a413141d596622e440ea8b568cf7087c2158431090210a6214807d15ad10a659b816316bd0f2e10f8431090216d403e832f96b22ccc0b18ad284b3096441a42d9836e13c212cc80b0f4a02ec41d421f8b6a16c4240843108fe10ac217832f164e106c2cb8259043e0b6455785971646129c16c83cb01422daa1e5c913122a0dfc1e68cff122d0b6604787ce843f0b5c5b88b9708522dc42958b59166600c410f811684b3) (ReplayFast.packedGroup 6 0x15aa017c0370c89008e0218023005e01ec0238a4d147a2a04029816902be271c514845f1852054453e830713cd014e51e85a71362107c22285c518661afc35e86c50cf213d46048617065a097c4ff89c700a628a402c8c7c80a7014c33f8143043e28440f8834b1925011e03d802f0046010c0cd82b70412274c524841f088a30cc35f86bd0d8a19e46048047154108260cd82b7019e2462084c3050cdd011e52d804b0c2e092c2e2804704be00a44d682090211066e03d80cf14920d6c0af819b12310d6e01180430b96173449a8937125e0f14477824711a909ce28380be80bb117c0ae8a2a805f01ec5918023008617141b086bf0d7a1b1433c84f51812185c542802f148a26cc52a841b04be273c02e8a190d3e100a12fc445005231840238d5f04be0c6c1f182c9078e0d6a017c0230086046c21d8cd504e600bc52b89fb04c20adc4e0804b191d098627a85d10b9e17343b789370832117c22b8a2314a61384671402f99aa10ec02185cf0b9610942a7832704c226bc017835e884b16cc550428387760ed41d783b915920a0a1b0ca85088a010c2e785cb153e10ec66a827308ee165c2a7832714b62924503802f04c219dc33e84f50c320d844e9805d143a1a7c0cdc19b14690d860258ac284e7335421d84450046010c2e785cb084a291c51b89f90b6600bc2a7832704c219dc604843706c227a4505834b00a209ca21bc44504e2010c2e68231128628841398161069626fc2c7805d041510960b4815f084a32e44de44258876010c2e885cf0b96046c0cd89d10b66117c2a789e908320e34397441b82d2057c4e78403833628c21afccb913710c4e49a892d0a56247a141ca7b196a0c4a011c02309ee112406782710086296c1af8a79147a24c4210828308e228a435e8c090d462844201841b02d21fdc4e3441b94f224c42ac85c11265100e32082c286bf01ec52d80230806108427b8449008629242d0828302d211c435e8c090d460d7c4e944039492010c22484f70fce1af460486a308420a0c1af8403060e28744f989d31abe0d2c373435f80ba0d7a201c50715350d7e0cd8a08852308340ae8920850f288c51b828380a6112a05fc5d10b9a02fa02ec037056e301a011c05d019e2a3c54d8a5b050e2b2454a85cd178610840218023196a278416e8d710cee19e460486bf0d4630bc50e8283052237ec51a429182c2316c4e942838ba2173c0088037181a274c0b08a348047008c0158135018f06444f0405d80f6017427c80ca80bb033c03d8a85008601741438985129e0adc48c405d819e15642dd859704e2033c02e840500f62a142ac84d508c6112402185d10b96335452d8a07084200bc23886bf0d7a19e4604825f0d460b5c50e84cb00c62a5416e89e1018e246436989d284f729040b489ca833700dc15b869280f7033c547405d819e17442e7811b0506017420c8c13002204d413d8a8f0892092c02185cd050e01ec20e819a850f15644d4407b99aa01ec13e8ac90322294452089690842357203dc01100f509ee08d85cf0ba210640678a8f0b9a010c1258449019e0a1c44480cb033713e413d879b07221dfa065cac9152901ee15b807a80bb033c21b805d152a13e4547405d819e10ec143843708361124021819b150e294454984710d7e1af433c8c09065a1a8c1838a03142a27ac065805d19b631541a58d5f1395066e24880cf050610ec143841b0892092c021819b05220e4444842918b9626143cc89ab071a26645478a9f0a42307a143ca8f0b322a7a0cdc43b08360a0c0678043151e1244224824b0b9a11c435e8c090d9a1a8c18387430bf6144450c89ed00ba0a1c2b1898709c6254415b819b139e2fb40b08a30850f260c6af82b7139d0a0e2248559019e09c41258043076a0ee453c8a4d06da10841418437087629ec53f84f9092214442cc84710d7e1adc2df87988507108402185d10b9e173408d841904f62b2453d427b89f2124437d879d0f1e15742b18c1e819f0a4415a82870862092c1d785cb07722b2428780cf0dba121c57f844108a20d7c1ba833f04f6124414184250806295c54e8a8114660ca46c381191332266c28f8676884b10942118a54880712441da8271077211441b684410b9a2a14125834d185626844d1878d0d0a156c338427b87720ebc19f83b504e20db45498a5114f609ec5d1428385220ad41dc83af08620dd419f82871592143c36e848708a20d7c2208aff0506092c248840314aa29345118a570846046461585111a29100e5428403153d10be0ae8c148807172c2e6832909b2262c252899e86eb173c2e58cd51ac2153a1afc04314a629f45488a990052109461586810cf20dd465e8a9719aa2812067c2830a1e2b2414882b5086217442e783af023611f420c8c13003a004439d80cf0e8e0d7c26c84030e66172c2528750880717442e68a6286bf172c2e687850f421e2c2528a5114f60cac1948a0319aa2a4a189c2dd1af50be652d8a8518ae2a7a148c50f05060c4a145c4dd09c2261a143c9d3057201f213dc3290b360d344ca4043850210bc13d8699050e010c534428385060eec1d78ac9076e0c0213dc42f00860a0413d8ccd05210a0e1dd83af05f6065c17c427b885e010c148828304f6335421780430502245c629845105160bc414a85bd09150a2e1458a5c850709ec14082830916)) (q (ReplayFast.packedGroup 6 0xed41dc804708ae170c2e68953155e253a023c5bf06da24fc4a2837b129501060338023122e110413681d10082010c193805d055a0aac14b8047137e28fc51e8a451472169420f804b00a2291c22b845f148628840b0826b0d7a30240a08c8d1415011e011805d052e0aac156826d046207b4070832700ce245c2208043008e115c22f8053005601ec4e789c7138627344de841f18e2057c18389bb0c0226da015c5a7005501ee0b485c3106d014e011891708be115c136823103da019c2208043151629e44e48a61151228ac2d48c7102ba20dc509857b0af2040a015c02b14fd011e011805d052e0aac13680671706011c1da83b906da2a2c53c8a61151a16a41a688b4808f019c011826d00ba0aac5c18265052e0ab41938053008e05a441b4047876a019c1dc836d0046245c220826d03a2172c13e89cf13a2271c4e1841d0a22092c1a6852d131a1e444d280470da90176011826d00ce245c021807d00f60174524807d0086274c0b4882a80f7008c177807d064e019c48b84410086042c227845108aa01ec4df8a39148228f45218a471442092c2488c2b02321a0452284230a221ada03dc23108a2115410680bf00f620aa05fc3b507720db44de89d11386271c0fa834d12f101ee22a8451007205740258a29071628ca02eca8b147e29e44e485a9112620ac02e8b8280cf008c136823114ee0aa419c40539262252454040518a22314460d852c808b0bfc245402980ce334a011c029004500e651c823108a211545328291144900a659480290047008c5344029805229dc55c8a9a805716942d58a44805329dc05f80510886032c27c841d0086172c4e980cf0cf2035401c8379053a01ec0b48935008a00a40158d710956031c48940458466051201cc0cb083a008c021811b01ee05a423a86bd0d8a13d430b803914aa10ec2308b27085e288a01cc41d008600a40158d71007229fc21d82828073010c0148d7105ae05a433a8c451586011402989df007227b2029c11b0876335402940f7946e28f4522867519aa27e206aca77019602fc02889d3019e010c06a851d0cf20be206aca77019602fc221805113a6033c33c8491083a010c2e58379053a03dc03d8169028a24d43b5876d1b1a035203dc0cb083a010c1188a37005601ec4eb40f78b4e2922067c44309f21074021811b0d7e11d42388d5b02d22884230843b148a16945ee829d147902fe02880cb0046292c4e1844309f210740218231147205a43f386bf0cf200ac4ec807b8322183c2ab405180460144534405388c227da028c2a10ff5011e25185fa805f09141e288ee8047008c53b402b80562b62011c04300460de4017807b088a011c66a80530b2e01441be8c0118161af44dc8c09006e111405f4051808e10ec2e7802306f2335403d8445005e09c402185d1076a0ee408d89fb146e033c1b78a0d00a20d3c64686470ee21a0c51184190c66117c07b81f714ad033e023843b0046335408d8043019e00bc4fd864106f209c416189c10096323c3088c0904c230ac52b404780f61114017802306f2033c13880430b9e0ebc2e585cd0772046c19f8889008e277452a84770d7a1b0c6048669191a283432082c313820c4c6158d5f03a2295c1a58a3704c2087420286f2817f323462d89f4808f01ec017802306fa11140218047065229144e785ab0c82300450c86bd18123232023c07b00460de41dc83af067e00bc0678271008624b4161864106f209c41da83b906de24ec1a78a0b0b56170c49f402f819e2a3c017802306f209c42e783b50b9a0ee402385970b4a167c02989cf153a058436f8a3080a710ec1ba4047888a00bc0118043008e27040b08a2304e62b245298a5118f21af46048c2b191a295c0a98a0c808f011c22280cf00460de4138802f058626fc564816104f628840298a45194e13dc27c80bf1485014e1bc804307760ebc21d8cd5196a35844fc830100a6275a023c445019e008c1bc8271005e0b0c02183bb075e05a40af85ab138226f413e8ac9008e10ec66a8cb51ac226e418089b500a70cac16e897e808f27041bc827105860ebc1dc833f139e0ca463889811376054c2df402f80460de40678043006e00bc21d8cd506ea04d42cb804702a2108402989f902be27dc5648c290322280c50289d518f200ac5e241518086033c0118037005e335421d837906ea011c51b815f0c8a288a029c043019e008c01b802f19aa10ec1bc8375008e10842cb84450cea19e435f847109ee04d41dd83af159206441808314808f165c5278a010656316c509834f18e20ffc5e34001869a00041c5402f80460de406783af07720cfc0178a4f1516011c3208a12808f0ca41bc8271076a0ee4076834f06de2292017c023006e010c222802f008e323462d8a18808f010c34286c5148a057c2d58a31159230a45498c79152d00be017804700a6008c0218445191a1a1436283b904e20ed41bc80ed06de16942e785cd0462082c2ca845702a2057c5218c79159229020a8ca23065231c2029c02f006e316c504815f1415011e01788890046010c0238329050e295a023c02f008e008c1bc83b9075e0cfc06785a518aa0ed4138837907720db402b8a1b069a014a023c3b504e2008c1bc83b906da169422283af067e033c021834f191a1a0c34e80470652014e2dc8994808f295c511851103f2) (q (ReplayFast.packedGroup 6 0xf6407f4119862a00fa070c0e10e8200fc08c831481c300fc10f831702fe14f410f83d1007e10442058253003200441288bcf1b0a01dc24382f301c20b0a0bfc21f03ea0f445dc83d90e8203fe390874708021d4207ec16902ca2ac2023c48d0702181a021c1070b92091c0bf403f807e087c3a3403f808e13dc07f803f082a102c12a825111ca133407e8253003209446c28033057e16dc160403f8e5e08cc021821f008e1054208840b04aa09441ea88e5007e12142664233808e087c07f801918f503fe12a825105f603fc17e421f82321d0205bc6ef0ce60f141fc4047882a102c05b84cf0dd6011c05bc04904a6006400e81bb016e082210ec01d003202dc024825304132ddc5c78307161507e612284e1015e0fa20fac1f503f2094c53441f993e601241838a9a83eb006400e80b483e307c438280ad0eb107c605880af0e0101260248740833703ac0874049823201220c0c18103362e742ce8b5c833716642d38b6283032d845d285a1173503fe20a840b0336133a024cbab0e82054c02480ff07361d040a985cd07a22ee41f78398808f105420584cf0ea2011c5c640ff97561d040a980fd175617340c08415082213c45d5874102a607c40248379081600441f785ef035a0c5c09a82b70822102c243801f003203fc10886510e061d5c3b4823f1aa507c620a841105b107b63b281ed0e250606085831481fb104420582530032004412884871b65012620a841109de0124129801f003200742e680b5062a042c07e83ef0bde03fc5868b7b17322c841ab818083db1e546cf877a80931d04208840b04a609445d581530092121c15e419b87a613320c0c70b015a1d7207ec74102a6094c12b802b07de0db43a0815304a6007c00c825700560dbc2c480fc82a71bfc38c80ad0232007400c80b50e32007c2ba80ff02a61ce439580f515cd054e20a84110aee30d410881ad09e100fe1298251007e2b34142828d157d00fe129825116ca00fc5ba415185920d4c65741458c161ab41fa4143975a14a208cc6ff0e320f7400e8019016a10442058011037a06ec09a8bed0e3e06ec056811919d205061218724823301ac08c8af10a1e194208cc15902c22cc42878aea82170f545dc41038a360b2457b40e18676043a051c067014631b407040f7848625d2070c7250e8e1c840b587188147019c37584150816133c3758d850822102c129801f00320044128868d032601dc5f68b0901d614f419d848700861944161876e80cf0f5c12980190022094406d86eb1b0a12fc051810f0376143428580770582019c1ec801f00220384021833b069237b407540e18e0e1dcc3be875b19de1de206ac50f062d033e0b680b11a71032e25f8bce8147004400e80db0146031e25f86ea817f07146f4407b8386085c2b0899280f30f3c1a040678b960f5c5dc406196da0b7456f405d848a03a2029cbad022101463548baf1a49012e0588b128093010c3974047808e1e0c2558776808f1294253877480870044140801900f2010a022c3ef0779010e1288253089901061f0823f0fe100fe1498a1e8073090c2d8402b8e960e0439c402988ae140c62f40278572143c2454023880a103426740038476129c1e285d88003008c0008003064e00a2001c0011476019c5358023122e010c0018a6d0216114422a80268007000451d806714d6008c48b8043000629c422c845b08ae009e52e893d071629d2001c001005633544fe8027004609b40e880431ad229bc63c86bf0c5e000a015c001004e019c5358023122e09b40e8804314e6107c0158a71007231e413c40398002010c011891704da07440338a6b004e29cc20f823103da119451d84410d7e1af436b8c090a5a144453a845d08be2974513893d18e2057c0a1821f141e07c41a58c93058a0182015c45908b6115c52e893d00a229d2013c067000229ac01189171476168c2d58a7508a229b2000c02304da10f42e785cb0056335402080010b2e153c01386990d62012c14a8044804f292401182ab0002011c0204001804600e414b805d004e2924020802304da00ac66a8917196e010c000894119a500060e883270a8a20dc0b4815f1372270c4de800108be274201cc05d004e2924015802304da010c66685450db624ca013c02300a62924011826d03a2245c21e8251008617441dd83b5075e046c01380390216118428b89c9145619945464039938629841558038804f2924020802304da00ac66a806703a2245c02185cf0b9608c401f8ccd03020aac0138a2b08be1702013ca011392009c35d815d0cca284c5c48a8d0696115c0248a88807f2924020802304da00ac66a89170882074402183270a8a31c403d82ab140227245098001151a115c22f8a891456057401f804880f729240118917008624cc54784551c1901760118053855a01f2025ca49008f16ac547404180ce2a12015c023008233341558a8f004632dc0208cd3199a0c4416b829705560ab4033817d122e10f412880430ba2173c1da83b90056273c4df89c7138609f42d3804702be26f4606845f139a16fc1b689d115ae0d344d04047939e107c4df85a7138e11041da83b91866011c35f84570d8e0a3c4e6402b8046010466982f1199a0a5c0338a49005605a40258a7f14be276c20f89e48097008c48b806700823334155829719a60c4452481690056) (ReplayFast.packedGroup 6 0x107438841db863a0f44124854b074e039c6d58c73068d051639f814504520efc0ed874f057e1d9c11387148453076c3a7814507ae0afc3b38715053208a46a9424987ae0c742a580e7071a0d0a0a2c1450e6d089e0568249044d076e39f81db0e2d0a66127824d020e0f84657424b87ba092c126830883b70f840ed42498d160fea113c24b049a0f7418541db820e093412785c7078a19b435482f4828b1cfc0a283c1078a1cd43a781db0a7a1d220edc73f028a0f0439a83c30e620f143a782ed0492092c3758d850bb612cc29a872702161c5c1ac875303b6158439482ab08b22dec19b8b6883b71cfc127824b03b61a5c33182a10e52161c15584591701051639f824b049e05142ac81db17921aac3744145883e1d3c11381450ea5089e39f83db0696172411387490e7e14f414c41458e7e0f6c39f85f109aa092c12681450611107e39f85c707b6093c1268717020e32ba17fc3c505fe12321f2c3c119610a66124824f049609346578a591506299c14c8394844f0f94113841e87cb1724127824b049a0f942ae86a0884b1d1405d8752884718dc211435186a235f2211c4290e2d10763b180ad08391086250851d0bb9107e127824b07ca15743c08d0e883b092c12683eb17ca045220dc4a10bb910662b0823f01ea17fa1acc3590d2a2be220ac53f1bcd104605780ad11e1063e6d580e719e2063c0f4437d86fa1bba205cb5d15aa05745a541f988060e840fc439d849a093c3364359873e0e742ae8358880709142708bf2803f0f0c00f43ff812205b4306833a87fb0f4c00743e9807a1cea1f1c15716650a4621984970215003e0078290857f003c15f4329801e0ca219cc00f06710aae00782aa8517003c145427b801e09ea03fc00f00fd09f6007827c81a3003c068402b801e00aa139c00f04e50f1e00789888193003c064426d801e09b209fc00f027d09ae007826a84c3003c13040e3801e038a12fc00f04bd0956007825484a3003c1284233801e08ca10fc00f043d0876007821c83eb003c0fa41f1801e07c20f6c00f03d905fe007817e82a7003c0a943bb801e1a9208cc00f0231042e007810a8043003c01043b998d2177a162cb0f02b62bca025c4dd009504762da8b41165a056455e411b82ae2d2a00bcb5d1682056c596400f858a0474007801702361c7403b85b4876b0f8420043af848a0f14302438b8d4e0dd21bec67306eb0f145d343618de22eb41f6836102250dbe09e8af286d72eb437883c906c3346c6be4203840608d214dc29b0d690d7e2b881cd041d0d6e094856886a70f3c216842b0bc50d360008926869300d462d42ed87a62c12043c2ed010d0cfe25b8da0867708ec6c4433987de17dc0bc828a86530fbc19d42bf87de0a420bdc1cd02f509661e1882d064e036c194825910610a4614885f484b30c9c19c83bf160a172c18e82bf04b20fbc1de82cf06770a2c2f94339878220ba194c3c3105a0f04194882e865b34141b58af886530c9c15f839d077e0e841948837160a0cb441d8d050d4e2eb45e882890a52209c41480ad061a13540bc82aa865b0e04195c2471aa50ca629e8327878a20e2189c3e119dd0c1614480ab19d50bfe5e58aee85f32ebc6a542f5878a0fda178c3d7021d0bbe1f082dd8476190a16cc16d0cd50b5610a8b2c818302b406042c594922eea15fc5cb17750ade25782ad8bea0ea45e742ab84aa17c2154c62d0fae1f6425287da84f7042c13d844f05790a8607a82170ac208fc5da417982f22c5214ecd011b590a5e5e58d34852b10a4149c635174d0a4603f85f2851f0f6c13c428b8b0a15fc085428987c20802143c37b06360fd464b833281a30f5c3758d8504fa0342142cbad0a35024e57b851a8103177c1d485f317760942039c081017a024c0394283996e22ac17e427d97f213145e784b5021501fe22b8bcf092a01fa13dc49508b2042a13cc3c107ed04862c887ef0b15021e24b808705a90046008812084e7004447c4271802217f2064c011019109b60088bf4827f004409f426b802225ea130c0110a65038e00880e284bf00442a04257802232aa12ac0111b4d094e0088dbe84a3004417a42338022364a10fc0111b150876008849a83eb00446ab41f180220ff20f6c011097505fe0088d5482a700445ed41418022305a08cc01117ed01fe008807e8217004420c402180220082084c7d5015a238a07fc28b051102d611781e8814704940c24067905e312c419400d801a30fa024c51316fd00ae008858101c5007606b8ba90a3500661f285c906360f041f986a70de21a442f485e706b2089c0844011843e00ac38780110e82012400c825504a2007438080b5036e1c140f884dd04862c1c18a83d501420c0408b84c90e2500ae3a0802b0022019c07f815318da1e7c1e2810a80cf087c0338315043900ae0858741078a0efc2cb8011036e03fc2e68bb907de00ac1fd86a7175a028c0f640ff802206dc07f410b843e00443a080490032007405a83dd036e07c408587610eb21374589410b87f21a9c5d681411b5903fe10f87470eaa1c64709872481c30f7c6904067836e004201fc2450c09007e1ef83f8802303fc033811901fe0f5c5e7803f05e603fc00880e1003e0f5c08780eb1bda019c0fa8411081600646c280a30272079403b848717ce194438f40ff843e04643a081f50216))))) (q (q (q (ReplayFast.packedGroup 6 0xd4161415388fa1204085414587f6189c062414189820c5a09cc4050aa9032e1e283c1019502f65678b0b017a2b7a086c31d027e092c134867a820b050460140d987820f0c44b409781d6008404b82f08017002c07582f0819707e44b5409d812e027205ac8cb070a22ba043cd171a9a3542033c3c507ba13741f98b1d0c49013e26a85591aa1006e10b8215106d004e04381a0801f003c0dd801b011a1ed400988b080770954309401b801e06ec19b801b05e1005600a800901d500ae1288d9880370cdc00780db1b0a32a41eb8bcf095e12e406587b50a1a34f4281802b003618c445881450cce144c2c5845d057a116200dc3370b96003c1eb8bcf095e032c00d80db1a7a14346c28ca9097214f46f680eb0caa002c006811f046a335c10f85c104220e5466382c080570cdc06d8ca90f6a17c415588ed017209446a6810115ea2b945788afd160618c40f9804f0d9e2c02009c819060a2172007c33700560bc41eb87b5179e06540078013011e241417881971b0a10cc250803b0a6a019c1fd83b906f2086425982f705e609ec2268b8e80cf1ab436888b3116a3434418403b8866172c1cb844b170e0bcc20980b50a6e0432009c7b5066e0f5c5e7802b05e2065c0ca84a1011a14f46f6803b0026019c423886d114a049458b8b2e8027023c1fd86a90d5a193431180c5108e061445983fb0d5a1b4427f81671061003e3da808f066e00ac17883d7179e06540df842f001e0ec46c2843312c6065c046813902a60de410c83411b8603640098023020a2f5a0a9c819015a1aca09cc39708c104361cb844b19c22d64080858f16422e640fb887c8057043421b802b02721ed419b808f07ae2f3c0f281531b0a0b1419a8d6b1032172c1488ca5058e12cc06483f102920ef40e08b3116ae2d1c0ab80bb128d0b1e09c87b5011e10dc0db829105460cdc6c2810d00560f5c5e781e5058a14d4318843300460c54243858b15be199c048898c85230cdc6c2810d086e04e401587b5011e0f5c5e781e5058a0cd431885cb170e0c5417381a082a70cdc6c282c50a6a0f5c5e78d6b0c6210cc2e5810119ae163c11a8be704ae05dc0d481530522016c2318027170e2d5c58f8c4717250b1619b83d7179e35ac6c284330b9619542a98515058907966b58d850c6224142e58dab03ca112c5f38b5916662d240ab88d9128e09641fa824706b20d8435341c185ce0c5209cc02b086e0cdc1eb853d1bda36140db86550a5e2f3c2198cd50a7a172c09c84b304d6070466b82c597ce0a4608e88308383087c1198149019a084400680ea827310cc011829104ae03340e0402b886e0cdc1eb87b5179e10bc0db82c709660f5c2ef81b7027218c45e784330b96258c40c802b19ae08d45f38c6f015a2bb41628cf512891186225846080570aac6b3802a88c32ccc5ca8b5902ca20c2163c33707ae177c21786310f6a2f3c219808f19520c540118963058e116610c8b86885f0f5c2174437886e0cdc227cc6d037d10de05c87b511da0c54585401b8036033466843b9886e0fe41e1898e831b0f5c2e58bcf1b0a10cc25a818d0dc20ee40f28552889b22cc26c88b8889718e44584449815a0fac21484d912bd111e0ca82f0888b37ac4b742b789d20adc2ea83a90c2615cc2b6844503ea25f2222c2510be110de00f8898813b0274010442f886e172c6f6842f1b0a1bac297853b0046038c12b8c3519ae10f60e7899705e110be6c2899104d614bc2174437898a09f45fc842f81c615cc2f84425812212a40c3435b86b60942211cc670a32368a20fc289175a1a9c1f08d80883b107420f4313974e18d455b42b9878a0fe45e58d2e83c311bc10d85ae83332bcc57d819902ba0ae4555412382d2048a0cccafb15e6057c587414592da25644818313131904de2e78b84807b2504050814503321024486803d026d05160508941046a07840cc4075828a01d2003c145000d107e0a28670883b0514301433b82da0cea1d3cc9d17290e7628e85d287070e0c452438b921a0482019c03318fa36421acc94519f224921a3c2390c850d0e1e283f90d4e2eb4214433791620d1c1a188b710320f840db8336868f06ec1a1c8b710320f143da885d05270a4c1444337908e1004459413b848e041c2e4896f015605b4681855902750cae04c802085ab049416a4321999225dc5aa430987d6137408142f587be0b2428d80b109c2341a150c7ef04aa04b46e94297852e33f208bc2430162045a14cc6a71b0104661e781190bc505ee2dd847f02f6042a127c13f0b7611fc364810a8103172c6ba853f097212bc040424b8af215bc0854249879e177a114c3211b9d089e27282b6828b1cfc12581450dfa1c5c39a83c107be1724083839d084505163a981450452092c3a7824d0492089a126c3d7057d092e12582290a7a1d3a125c2290e9e1d240a2822905420a6438b814507121cb41ef85c9049e0934083824b0e620f0c3378bcc849707c43a28d2309b21bdc305824a85431d241c0873685330f443a787530e920e0415f873684931d4c39a857506f61cda114c71707c2171c1e28107049a093c337838a844f089c3c983850f0d089e1c0837b0f1105160a2873f044e0f142e482990e2d089e0a2873f044e1c5c11480db0bca10943868b1b1a4508a6114832b0e1108a62e483c30531089e0a28763048e) (ReplayFast.packedGroup 6 0x327c65c82b1054a315401b82fd00ae012c5c68ddd032e01843f4409b8002062c11a8123021a02cc15a843118860412045c01504f60c2c045809b019a2d245ac8c5502be015c19e8b94823731b4375818d088d02ce09182750239026e5698b4902ba2d62045c27b02e22d245ac812d07c500f62ba8015007a31b40a0403d802a15d4279808b071e025c03e803d0236050204bc015032a0474091810d0862025c6e38315159e0d645ab4097862e1224229809a811700542ba819509e602cc03e8391011612041538141067e054c125809718820dca059c0150aea0654279811d02460434000818b086208d40ac80b3072216f4125833f062a1ee43d487bf09b62e3a059c123062e02cc0824195832a31b40e7408b8b86005c045843b02b2371213ac451084d073e3e887cb0f9a1f4c1e1803e83671f7c28d87c4834300543d2403d84ea11f401e41958fa21f2c3e98327007d04be12880590f5e0fec09782850d4d05d63f5880519f22002025c4f3009505060a0804882e31eec26982c4809701241e187f50fba012c3e141418fe614f44464049825e0164024803f05ea1fd2097c7c50f8200fc3e4412b90061f1c6a38808812f160c5bf40598fbe1f046c187e2809320143e483090ff100f62bc8462802b06dc00a403589ca0ca200ac1bd012e31b401a812b002a02e401e804907aa250446d80590282005c013812e8283062c0d08cd518461952097c4f316162e3c20884d902cd032e5fd80870246327408e4015812e06f401a812b017200f4279833f18da01244a080a1021a331c00a8c23071a039414880f902a900566638c6d0092032c5f78c6515fe005415e897081971cf4208816707be032c1fc86ad039e1b4423784fd060e2df2086c123021a047201ec1bd0b9a0fbc5fd85f30bea00a430e8175007904ae0de831716ae0c5c01a848b1716025c636807d159e05a414f40df8d4e1bc45e040bd8be605c42fa409d8b96064c0c58141179e177411a812f025606ca04bc097193e06f418a809d1a82037a04bc1bd062a02746a080bd159e2d5c04b816906b231d45c540bd813a35040de8315017a2c2c5678b57032206540578b310dd6058c16441418b96064c0c5814119750cf614d8486812f20b441a83c3012d0cd607e8ad4828305042ee409d837a00d4279831517f6021c19e840719422d1c5c58b5702be027218cc31906690cf6279861d0cb90cd6245815a8667047461d801685230dcc22f8c91052101162e6804480f30c7403c432f897a20da14dc27508a20dca12cc3a9189d073e14d81ce813b02741e1825911ad0bee1f78dee85ef334c4aa42c9864e0b22169ccc702aa03e41b9429b852a0a6a164c91d052a234214fc32701390a6e487829312e509f602b805b1a1509de0fc882283ef203c6be886683c702b4407419787de16241bb8cc9032d059e05680af11ed022e2e0808b0b8505860948b3082b314540f18554825304a455d8159167904a60b1832e816715e40948488802f005c059815f02ca2c92091c40b02462af40b08b4082b72cc40ad816502ae2d120adcb5102b62cf20a0c1e30469046e611833f027d04360fb83e881f72d3c0ab8b42819b2d241f18b588167046c59a409b8ffe03fa04bc333104d0126553832701360fe414986a71236353c48e403580921bac25a83d704fa36142978c6d1bda14f406385cb0dc206541788015019a025c059839102a609d401a40b3809237b429e86eb032a0bc463680c70caa06dc0598166809306f4024408b8876092a010c3910afa0d842de85c101ca14c40a98dc50396008407d8277190100860ba802105a6022a04dc8e111a200fc46e404980922aa40db8575053602841ea894111f6037427980b9067e043404d8141017a0c5c164829e8583092c2e0414180fa015c164824b02810a7e12581530b810a6e0db8575062a02e406fcb0b015e0d0204ec8270526202a024c1b7013a02e44a083d50142043406f857d0282012407280f8821b0e4403e83170179037e04e857509e60cfc05c894107aa028414d80e501be043404d85bd0b820bdc298833d02a60ecc6b9429b82aa15d400a8bdf02820cd419382c0828305041b885bd0b820dcc14f829b05f50d862be80488167253405980ea813b06dc2ba83150172027458540498b7a17042168555081e01246ed835e86b305745a343358caa34ec08e800119890b0619a8826813b02bc05682c08117008404e808a858323dc47a88e711e20b04475434190c2219c407844910b10cd641a8333807e20ea191c3ef0ba903e607d80f901350c2e2c9826285ef0c741b6806518990b260968543090210fa139c3d304e509be1ee82c906150796071833883af135468441cf921e07e4479410d871e15e4086410597222d5c5a38b931632075c567409b820a026c010406980d207940a7840504dd05c62bf85cd02e2073c6e2828a82e310142048407039e05c2179c3e1093d0b9e431838510b50b1e07d80f900410b163f28b9684f709ec3d942c187be0d1a15ec22f1b1d05061b885bd0d6a0bec0a0830085230eec1614105820a008213dc3850f7509461e283c10ff9048e091840a843f0dcc15d846283ef062c0d041e580d233dc16041c18a460cca0dfc3dd1a1103fe27980ff171d06860008e0883370f141e188a0832f0eac191819a82cf0c6405e40358d36)) (q (ReplayFast.packedGroup 6 0x4fe09f815282db0d2c0a9886282cf0c540a04161837a20f2017c3810aba00ba0adc39105810566057830c81df03bc24e8c0e829b0e040a6415586f622ba0a9c38110b904fe09f8dc700d1053e13d81db086905362ae88ee8283176c1cb8639170d04fe2a28ab2827b0f4c69541398aee30d42dd84e509ce04fa096c557025904ce0e1813d0a5203d40fd412f838a242c2438aff08a22d5208cc119049212cc261853501c60aaa096cc1d02660c0203fc54900fd046656382490232151c27682aa825704ac25984c303ca0a2c29b822882570f4c2f18ac704e615242768338823f195c616407f8a6e01fc0718b5502f205240bf407f87a601fc0bc8254823712cc2618254821b08d40d88212821308bc258410581c617d2081c0af03c503fe35c884481f7159c441408b8636070203dc523063634ca021c5f50be6321422b861d0b220d7423d402990aa2adc3d4400b811606f404581bb1036212442f889b011600a407f8243020e05b411b800b117e171c021887f038601ec3154043801622fc07d88c10f6e25bc6f5833a801708dc0b6800b10fe070c07088c100861eda014c85f1092226c45e8029117e03fc42485251a621bb403dc64f06761eda014c8bd011603fc42f8243020e002c43f821700f6070c458824d1182157c1f680290dea18dc32f85ed070e067c0fe400b846e05b400588c11066049437584a10f6e11140c140ff90de01543db40fb986a34dc26a83d9020503e6420813d1049022e04787b6807723346ef8884806f081c129400b8dd612e406383d7044e173401b803b001500de1138037080a022a065c0e50236032a064c577186a198424e80ee8117139c1554085986a37fc04580be80170aac2738cdd019207d409b80850016047a018c1c50aee30d4241861309ca139c1278395006103ce2a2875e8077089c01d84b9179d03be30e84f108b62d52075c015001d03960e286e4819736142a486eb0fde126406585030555038637583d70bbe10cc015821c80c717340e2823502e6371470082a1002233240318b5481af18c417840cd811a0b6c06640c5984a2b740754079844a109203accc916aa00340318c2719b101ce67d88e91c1623f2018c5c1041e083423c8dda802b035c00a889d0062228c0048843049a015c4504031802a035c44e87b101762052010c2f90d51005600a803100121e8c4068021049a2082010c091004100c600a882307be00243d1880d01220f0c15c88210dd60fe425086a90d0e356200ac01501c209342ba83c307c20fe435686d10c461aa45d786870c9a002403c807301ca03e407d82b91a1a1ef43a688850122010407980ef030a0b8416f80c508da0b2c018807481f70f841fc86a7175a00243d38ab7108103e64648401109903965e982fa802b0384191801481c3035c1f083c300120fe407086a9118e1efc428868709523692070c0d707860f841fc86a70de2348c14a87b881af06ec00a40d1804614ec297825719be10f2029cd3f01da014c32c40cd86620bc2065c3d70dd6008c01b40bd87ce234a059c65b03bd027e3688d0c813b0f84081409b8a7e2aa46ba81f50a1615e42dd4029848a172404f4015802a216400a8029077e066c3d882bf03f2228a014c0150f620a4c40a4021878600a200ac01501360024010409b87ba36043538bad0de22f4428d80d701361e8c1f785f5015e075a04dc2770f91025e4108d2f1019022e22d8dda80f3212c69788c480e71294254884e80d3215c1c48862802b09341e180090dd6128400a83df07f21a9c3548bad0d0e01a43d4807301223562039c109070e238a00ac0b9002a2fa458540698786100a033cd8310cd01863718893070a222a00ac167002900960128072807f0f6c01f405f856e10ba015c40d005501661bd828e80af0f74200404b845e063a016c1d300590126004800e807f0f04143401986f6006201ec21d01a100b60ab802c806f05fc2ef403384ba096c20e4029857234bc25583a30d11008641e802110c9009e11b818680430f7415c4009836e002200ac7e301621f22004c1bd004231b400483cf057e02e40144009802a00846368315004e1fcc019800917f60122004ccc702aa35246d7814d073600240318068806700540108c6d0aea0502010c0b9004e008401e8cc700662fec01b838d09e600a4611833f01ca191407c8290806f122c03e8036807b331c0aa8daf010e053c1c68455006f0c5c07f8b77159e0a345c54033998e0e3c0aa8c810afa018c5884021802a0944010827b0f4a00cc5fd83dd00b20fdc3538bad0de206cc070812b00ce201a019c015004209ec12880271a9a021c0a781750aa211540c087e1007e201a010c027002a15d40ca803d0afa008402f8ae9006e00ca010c03d0afa00542ba8027025e05041c8802111f60b4a01ec0150aea009c0aa8391025d00de63a8939069a2ffc1014033882e2fb409c85ba805300540254027807a00540138c6d013a0c5459881a10632056c0b082b3054e0aec07d827b079e0d4c03c85df090e32841a48c91043d009e01e80370342009c1c6848b00fa048a013c03d006e068400a805700fa327c01484f3004e064c0c88c5504fa0ecc5df804a804f005c01382a7041100a60e383ef17f617cc2fa827d017a00a462a803280af032c04b4037807a00543d2808b07360ccc0c981910136) (q (ReplayFast.packedGroup 6 0xd400789050c72021407d83e501332eb4378813b02a2054a01ac1d1000a00d40e2860f07aa23ec08780dd0132082c5aa82c718b60d8c1b2836905a203bc1de832f150902660d58147065500d601a850104f602d40a7809a806b23ec0e88005006a06ac0d386af01de0fec35386f1017a2b2c41d403583a2001404c80c3006a0fec3538bad0de204ec0a9842900f500d60d288fb0b9600d413840c3827a23ec1ea813f029601ac1fd86a70d5a1bc4311813b018602b403d414b988201ac2f085df0c2a12cc0bf8155002e052a0aac2bb0535052e1fd86ad0c461a9c37887a5017a02b4061413f91f603bc09f4035835a06940a58034813702ec04d829482a7208c55b8886806b24340bc803482a32f042f482411101053e280814f016a02ec0a0c295078222a205ec8e1017a237209fc3fb02261a9a09ec39b04c5044e5d6811282771e8c3dc8d230f7d044e40587a5085220ea000c1c5181e00040f5410b90a2228c15c88cc82132e1c58f834f16ed01fe5a4815d15a501de4ae837f0705016e62d807700b601fa07dcc2101f6232a077c123197e0472065c1c517ce241a057c28104c50096569802515c101fe1a583970c722c845bd8357173100ee1e981c500fe068a01ac2730986042a017c035109d00160028029005e02bc01d834b019635fc0de8108819737b407781c5037a054406586a700b222bc3d988ad108a08ec09d40ef810a01643538bad0de203bc4098cfb104500ee0148005007600ba081c37b112d03ce1ed88a302aa0b8c42840eb975a03962948880807702bc6f680e50076071406586a700b235fc075403b81ca0f6c077803b175a0f145e640e5903a20841d78822815f0f6c0188ded017237dc05780ef175a1a9c02c80e50a8a36ac07381ef07960edc1a280f306f201f41fb8123064d03961ba88ac80f72074039c13f101900be002802900e601ec07281c50696040c01780cb02c100be40f8821005e208a081c6eb0a1a0502072c1c502d6032c353805901d603940a140eb91521ecc70988ae81972eb42588d9f0f7d01ee0398005069601ec0de80b901d60e5c31c8b0d0193040c673407b80e6001401480c900f5022e5778d81113d01ee03d804b0fdd01ee0e283db069618e409e86a70d522eb4347807b0486367c08987bb0f7a09443d980ed01163324069820480f7207c410807b102e088c40a40c98192032a039c029000a054c03986a702b10216042881682b305640a14073975a1bc40778073104505661a585db02b105ae40e881f10460e0458d8df282a700141a5802902a602e46fb80af01de2eb40b0c6a70285056605c8101072e18e45908b0d020630120a9c1010bb60e5c31c8b2102a630120a1c3db1a0a0fe41e288c8827b01641ed834b0c720fdc1e288ac81df14a414487ac80f70f6c40e881f10420e041e2840107f62034354823d12821a3c03d8816810307146648321001a03ba018c5cd00620202084c5451b56039c32581ef039232d46dd84050b2a16ea077c1e90002331466c40eb838a33c2064c5cd07a62f3c077811b0be102c61e1814c810f21e46ef88a2810b21ec6ef88ae8087360444b4005801e0014043403582d62312002c029000a00a401a801501b6010c0588109078a0214064822d117503260738dc68163005406d8293078a03aa021c029006a010c09e40858486339c1104043802a036c01a80c9052500d600a80db048615d41f785f509aa00d40a1808504f60944021408587c2080431d860b05260e840ac4005810a0014058822d01920a4c09ec01d0f7d02c605c8009002a04f40738dc7062e02c4585413d822e0582042c1db002a04f400283e102da0e841e0808509ba024a0b6c16d029e0a5405a416d8486010e0588220800b00540ba83d507de15d42e6816d063a00146d580e705d6010c5ec416d802a0fbc1fe8575022e00240b0c24307c202c408a8bad0d4e05844cd816b12ad058669a88c8810f00a4043815184ee1e8a043c0b917f6021c057c80b0f4602bc1b7881282870f342a6826901ce1b6209fc0571041044600188de8213007440440eb803a2332064c3c5078200744cf40bf878a0f04456409b878a0f044cd4085803a2672040c0bf1bfe03241014063878a0a52014c8530052018c407808110ce021442e8ddf10aa071425886a71afe016442d40858102219c04d8865078a0a543d440818aea0204018885d10ca21541e2806781ea0102031c80f00ce005442c885d07c236043538bad0a5221540e284b110ce10540314067827a21941e28861101e019c031c57510ba21941e283e107f20214353814310a900c65fd80308053203c08383e1005203ac3d4885902da0f0c1fb86a7175a2f4405c810313e204440a8826e8053018c431880f02c2036c43283e104760a5c42d80e7027e0f141f083f70d4e1aa45d68baf155a147468f802880c70424075880f10c61ea4430885907b605b46c083c3065a1a9c3548867175a2ebc294885502e221940c084a5073a018a0b8c5db02a70f5c0b841098212218c0c28009009208f44a0815307b605cc06983f70d521a3c432808b10b5061640783e10303218441e840110c905d62e680ef05f505ce1e283c112d5042643185db101e0f841e985cb05ce1ea442d82790d4e1bc40b881f710ce157c084885482e30afc1cb80b902062c32084c109181d) (ReplayFast.packedGroup 6 0xdf46a5884d019e207a06cc84f01b22082020c7bd0f761e8c3d487a70f5a08e46a582430081029600780b90192024c06a8b0b01c60c4403a82930149038e1cc8219161903563de82ff0f7501ce0398bbc819703ac353409d986a15dc061825f035a032c2dd839300fa0354094409580021eaa040c247011a0a72037c55719e6043a036cbbf16d60e4c1d64007815a05f41ed88390e9a219404e865301020a2407b8305114208ac0b783a1074a18dc31d806d00de250404a83030c16034c30d830f000e0d3c2fc40dd910a070c29486370cb620e44278215024a07fc5d8823703b2156404680d31bb217ca06cc2890156090c08f40cb89d6097c1ad85bc818730d469b857704be0ecc2de812d07261632060c3c30122030200dc2371b0a14740e18529176218dc046865b05e2034c00d81dc818334b431080c081133614375843317f6173408c84b30236154c1cb82ab039a04dc0868089001a30945808db105e102f62868507055902d605c80c9104e215410a80f515c5026e05c83dd066e032404d883d10b2203c42a8091047e33b204dc0a50402026c31b409f986a141409c409b8202026c43c88410d72221204dc243020e070c07a809f13c618a4412402b805615d461a8d370aee139428385030a0a0ec40bd85c1013634741ca83671bb631ac2c083c6815f0cdc17480c9014a0c0c484837b01fe225a052c821102a0ffc406409f842a027a042c085101a0494405409f848604ca04dccc906be15540f6843904b1026617f88c2812f2164430834710c9024e42e886505fe218a045c83b10a201ac465408790b2219441e81bf17c634ba042c0051021005e1bd801681030fac049407393d201ca03fc015113101de06c800a80eb066c005402b880a00aa002c1d1000901ce117842280d711bc0928b3480cf0244051406584d626442f084b308fa056a027c6ad0d561b4430484fd009e16b2030c3db1b010146028805880871bd431b86a900860fda02dc2470021012e5d686f100870d441e4404183860b6201ac8c5109e20e445088c9095200d41f94037870200da01dc03305bd00de11f80f508320e7c0c44031815a0bca016c02d066a2af2016c02d059a2cb2016c16301fa2cd200bc3c100b20c6c64c4001800207440db8004802303a44778221014a0622000c00103a206ec0024001806e0004008889d103a212c46283e10571004601b8001002a005c01d83db002200b4020803102020c540328b1e8083005c01b800100760f6c008802d0336010c6bf80650082012a021c017006e000401d83db002200b40798ddf0096071425886a700b2010a025c3db010e0b74420402d87b6228402d82988023205441082dd101900060258037002e00b40078061078a00043dc8011115235fc03388808023016403186a7118e2eb401880e48003005c01b804b005a018400788fb00d6074400283e1038a00c462c82611a3e000419081770ab2004469480ed18721004428406b878a0f84032840100822102032c3e101ea10044204061801e016c35383fb12120dfc568889480b72eb42948885038a00c425888cc805b012c1f08037002e15d4116802d0f7223141a188c6805b016c1e283e108020fe442886a9175e000c016405b915a0094466404b903a01cc01bcded002d00b642280258782360a00bc017005a066c01d80370d522ebc3538bad008a14a402b81c507b612c40858017005a066c01d80370d522ebc3538bad008a14a402b81c50d2200540e880050fde05dc025812f004a0e5c102855905ee09b469480ed18fe01945db82c300ee222a02bc879108234bc4424045812e205201dc01510322264459884705de22da01bc3db011500d604f86ac805b005c00a8166804b071403a4017804a07440028dab01ce23ec2ed861f009608c40e281c9006e00b40078057002e00d431f83790089005e077807d0d5e099402281b519720aec27680170716185401d4057835a36e201bc0250bb6015c01b8379004a039c1e6831d1b8e079c18b848b0c7e2cc45ab81651715015e0128dab01ce187c0e285db00ae003c482814301f6026435340579b8e0c5c03e848b16ae0fec5c58acf0d4e05a4089404584ca370c1a283b1063e1534082403b84b217ca01bc905001e0a8c652838108022322016c3cd063a0fbc0228b9f059e153429c828b01c63542012c1d1000a009401685010c7209ec030832f1a8202b46b281ad03322c2a016c8fb03a2001401285cd027a015c1cb802d007604bc065808118b600dc13f8267058500ee1cb8b59001e07440028035007617c46da8963026a2e540b28b3280770e5c0d481ad09da2434090805b00fd00b602b839716b2003c47d81d1000a00942f08d850076130c30a851d0a6e04044b18b3301c62c845ca8db902ca2d240f9802d007e248a02bc1d1000a00946a0812b17f606b4042805716b22d240ab815f074e2cca02bc1d1000a00945fd8d41035a23ec095808501de310403583ef027a026c65c8017050602340a287a71bba220402b87ec806b0f6c19383f70d4e1aa45d68baf006a14a4414409b898e0ad41578dcd0856365a042c3fb0d4e1aa45d68baf006a0f843d280ad022a08fc4408911000624aa01ac8dd0222233a012c0350c720e5c16b81d1000a02140e280af150a04bc60780cb17ce069c0068c5b0246183c0128b0c810b)))) (q (q (ReplayFast.packedGroup 6 0x7432680a28023001c41183e10022001c46680050042214420080168023000c0038005002206dc42880db118e00044ad83e110ee00940078019078222bc176853d119602b441d808b0916308c1c68dc70a3a0cf40698052804b001c00880db118e000443b8019078222bc29e88cb0702341435686ab0da2182441d8d0d0842078200cc003000e001400881b710a2000443b823707aa0f841fc86a90c9a00c4112883b024a2b140c14011800e000c45183c307c20fe4354864d000a06dc4288011002f06ec4634011800e000443b80910952028c41d40098066033400480168007001400387bf0f46000c3de83c51b06009a001c01900061ed43d18015000e1efc29e80db0f6600943dc40038f46006401087a7000e1efc00280110f6614f43de83c5003a2ebc001802783761ee2008c019012a00843d38005000e1efc6ef87ad0f4a04941238001078201441bd87bd00220f5c4ad81471b0a2ccc46d85b7005900860db80048033006400387bf0f7602543de83df016e352a00cc095005200643dd802100921ed43d3801501b61e8c3dc8d230dea1be432d867307f622ec6e38c2301a6147469f87a480431eec010855d0f72037c682401980321ed43d980150782036c3d18d830f7100663d987bb0aba0062010c0db0f46091c01a4005800a203c01081f9000a0102010c0050f4500761f08042800b001400e87a90042091c43283c500610086010801d800a0f840158289175a1a9c00e800707f20f144664005800a00dc29e8039004e091c3d4803b001e00540f880691aa500ee12380db10c602c442c4039806e00e420f803b01b601fa01dc037000a00e401382890c7a1be420f853d1c16036c44f40398486001401b802700721ed406d8014807314f406d80358f7602c43d84027806e036c01c4005800a00d4013803b02e60a5201dc005006a07e4013c00710ce001c1218289175a1a9c0138375133d009e1e08030800b001406d8036800b00541f08107006e003c03b80390b92091c0a68005004e216442d872310c6007c1bd831b043a1bac5f987cf05e606243548caf088212842498563009a029c07886870d1e033401d402780ee107c0818302800b01dc01c8247002a003c2e4800507c2041c3d987b10f521eac02c837b0636031c375805d0d52088465787a709420674326868f019a009a01cc0071146219c20f87be806f00e401b804503f2203a022c0370083001c41140398f4600de01b8861006a02ec0108037806a07e400388c7006a0a2431d860b01560f8414983a10f2d00d63d4802b803a00a600387be8043001c433401b80c2341448040098a3a106c16f4007800e06dc00480070056008402f801a804300a401086eb09420934007802b00120004003883f102221cc1c08037015a0304434808910d500a600080090f550086004802b0037000443a883f10e20ed44084009800e06dc0048d850dd610cc126800f000e017c0e8802b00360c542678131004631642f8807315b6322c65981090106035a00dc00700120934007805f03a20084014803503a2256c0158bb30036203440f806b1015006e0e8895b0072213400d8882807300dc420806b105100d637584b31b0a10cc003805f02320aac2a981a9026d00a600380090dd612846c2851d049a003c02f87a70f763414354864d0cb6269c3d24021800e00ac126800f00be20743dc88c3194a00dc05680891101002600381b70042001c01584d100ea005419b83db07f21a9c3548bad175e01142948057001230d418a81af171a2c2c05682a88013008403a802b002a0cdc1ed803900520f4400489090069008600381b707aa0744003802b004215d419b83dd00f601bc0208047078a014420088450f4e209404e8031047e2102023c575066e001c42787bd107203740568125186a06bc57640418056001c2ba833703a22314425883500a20dd409288a90186032a010c02b0082011c01083e100f500861e2840107f20084426404780560f5401c8337008220841f088c9109e0fbc1ea81d1005601bc41c806b08de122c263842d184602fc45683f9070a149c0274041918a207446183c507c22f546a54039805600a400481d100de00e2004c3db0802002201cc029109e232441c8381005f04940358b3109160ad4599402981322312004c2ff1099001e0158009000e00ac2274009862a02e40648b0a800f00bc0158009066e0f6c003802910ca08e41e2812707f2025c049805109421aa4050885b175e01b2003c02f00120cdc1ed80050056001c1e28041010a00e440883f9008e01441a382390d52207c40b8815024e2ebc05084a100db175c28e80b901922efc03682e51615021608b87a280830f1402087b8800f00bc00483370056231441087bd09ba001a020c293103900be015807b030a090c01783c501920bca015c1bd037601040708001014a000406480b9008215d400780e1017a00ac0808df701362b9c57983d500de2bb404280b501ea03e40928828805701040708575186a027c26a802b015e021a05ec7bd0f46045c3d440418376010405c80c9017a2c2a020c001008206e4004800f014a02e4064809301aa038c585831100ea0a4c40f82ff104101060dd80010082029601488750f5600e44084041814a2fec6a084d5017203244f889ef0082033c407886510aa0f1418940cf81b2) (ReplayFast.packedGroup 4 0x140db895b002e204c40682d51015003605d8810800f000400380171021001e0048001000a06dc4ad83d70022005429e8bcf04d62644259840f0af6052411981cb000e019403e811d105e202c56083c100b5001e10883d70b96001c0068325018a004c17840158006004400281b7002a00044ad801905da02ec40f880b00d6049426c86dd167100660008005036e256c00b881f101614040174017800602ec008401581762032004c0110002001400a800f002e21c443583c3003e1a9c35686f10da233ec4348811065a06dc0ea85eb10e6256c41f856509ae14f425488ff0011005e00a800f07ae004400280170032227400f853d179e1aa44548d85094220d4326851d007e034c17881b7011a028c4254019802e00641eb85cb000200145e78d850042034200cc01700060f5c00883df000200844ad853d179e01dc250802307f200f435486ad091e193436884ff09f611942218009102a2034033880a801300441ef807707f21aa434786870d4e2eb40018015001e0f5c2e48005020e091c1b582f303aa012c1e481470152029c2b180f106aa236c657802d105e1c6c004882c802f00540078011002e230c196881c802f000c00a800f0022008400b801b102a207c40686a90786053411b864d00f1005e196889f109a0f0c2548091106e)) (q (ReplayFast.packedGroup 3 0x22001c00300110006000881a8027000442440118002217a007c00110dd0036000888e80170004419400980021eda003c00100150016000808e80070154000c005000600440008007118a018c40e4007800600440008021017601ea000c001000b06ec00240018002001400481b712b6001c438884b001a220416a8834801b001400181b70002256c008800d04d6207441a857b02920204108811d06920bc2006c81d118600140db884b000221c441a8125043600044388005000606dc425823712b600441968b31001e003418b8c231b8e10a428e80d3016618da006c00302820042003c00700060044000800d0002) (q (ReplayFast.packedGroup 1 0x2cc2000c011000202ac0058003037a004c09281d1000e0f5403781bb00fa003405c8aa2801b003400540038006003a006c0710019004600881bb000a) (ReplayFast.packedGroup 0 0x1200140de800303a2001c1ea806f0016004c09280010622))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19232 : (runProg 6 (evenMask 217) (s19232,get4 s19232 0) p19232).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6107 := (m.poolC false [6, 10] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h39 h40 h64 h72 h76 h79 h80 h84 h88 h103 h112 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u78 := (R (R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80) u112 112)
  have u96 := (R (R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80) u112 112)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u94 := (R u96 (R u93 (R u78 Z1529 78) 93) 96)
  have u32 := (R u96 Z1606 96)
  have u95 := (R u96 (R u88 (R u80 Z1640 80) 88) 96)
  have u92 := (R u96 (R u88 (R u80 Z1649 80) 88) 96)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u14 := (R u78 Z671 78)
  have good : Claims4 f s19232 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4898 u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1386,Z6212,Z1386,Z1386⟩,(R u49 Z2494 49),Z3324⟩,⟨⟨(R u1 Z195 1),(R (R Z4998 u12 12) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1818,Z6648,Z1818,Z1818⟩,Z2668,Z3644⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z5282 u79 79),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨Z1975,(R Z7145 u40 40),Z1975,Z1975⟩,Z2867,(R (R Z3984 u72 72) u79 79)⟩,⟨⟨(R Z1116 u24 24),Z5771,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2248,(R (R Z7796 u64 64) u128 128),Z2248,Z2248⟩,Z3038,(R Z4604 u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4935 u12 12) u76 76) u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1470 29),(R Z6408 u92 92),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u49 Z2525 49),Z3393⟩,⟨⟨(R u78 Z293 78),(R (R Z5027 u12 12) u76 76),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1851,(R (R Z6712 u64 64) u128 128),Z1851,Z1851⟩,Z2734,Z3737⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5353 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z2121 109),(R (R Z7382 u64 64) u128 128),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2952,(R (R Z4064 u12 12) u76 76)⟩,⟨⟨(R Z1169 u24 24),Z5857,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u45 Z2299 45),(R (R Z7847 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3061,Z4732⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4954 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1566 29),(R Z6516 u92 92),(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2575,Z3489⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z5050 u12 12) u76 76) u112 112),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1867,Z6841,Z1867,Z1867⟩,Z2776,Z3795⟩,⟨⟨Z959,(R (R Z5403 u84 84) u112 112),Z959,Z959⟩,⟨Z2184,(R (R (R Z7587 u64 64) u92 92) u128 128),Z2184,Z2184⟩,Z2986,(R (R (R Z4104 u12 12) u76 76) u112 112)⟩,⟨⟨Z1254,Z5992,Z1254,Z1254⟩,(R u45 Z2330 45),(R (R Z3103 u92 92) u128 128),(R (R Z4770 u72 72) u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4975 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1736,Z6580,Z1736,Z1736⟩,(R u113 Z2617 113),Z3575⟩,⟨⟨Z495,(R (R Z5207 u79 79) u84 84),Z495,Z495⟩,⟨(R Z1948 u40 40),(R (R Z7021 u64 64) u128 128),(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u39 Z2807 39),Z3866⟩,⟨⟨Z999,Z5526,Z999,Z999⟩,⟨Z2224,(R (R (R Z7731 u64 64) u92 92) u128 128),Z2224,Z2224⟩,Z3009,(R Z4240 u79 79)⟩,⟨⟨Z1341,(R (R Z6100 u64 64) u128 128),Z1341,Z1341⟩,(R u45 Z2386 45),(R (R Z3208 u94 94) u128 128),(R Z4823 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4903 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1406,Z6244,Z1406,Z1406⟩,(R u113 Z2508 113),Z3333⟩,⟨⟨(R u65 Z232 65),(R (R Z5012 u12 12) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1826,Z6660,Z1826,Z1826⟩,(R Z2677 u84 84),Z3675⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5304 u79 79) u112 112),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R u39 Z1998 39) u40 40),(R Z7150 u40 40),(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,Z2878,(R Z4015 u72 72)⟩,⟨⟨(R Z1121 u24 24),Z5800,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2259,(R Z7806 u40 40),Z2259,Z2259⟩,Z3044,Z4663⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4940 u12 12) u76 76) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1476 29),Z6424,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u49 Z2531 49),Z3403⟩,⟨⟨Z305,(R (R Z5038 u12 12) u76 76),Z305,Z305⟩,⟨Z1855,Z6742,Z1855,Z1855⟩,Z2750,Z3759⟩,⟨⟨Z908,(R Z5360 u84 84),Z908,Z908⟩,⟨Z2150,(R Z7517 u92 92),Z2150,Z2150⟩,Z2963,(R (R Z4075 u12 12) u76 76)⟩,⟨⟨(R u88 Z1178 88),(R Z5866 u112 112),(R u88 Z1178 88),(R u88 Z1178 88)⟩,(R u109 Z2313 109),Z3068,(R (R (R Z4737 u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4961 u12 12) u76 76) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z6532 u64 64) u92 92) u128 128),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2589 49),Z3506⟩,⟨⟨Z429,(R (R Z5054 u12 12) u76 76),Z429,Z429⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z6855 u64 64) u128 128),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,Z2780,Z3813⟩,⟨⟨Z980,(R (R Z5408 u84 84) u112 112),Z980,Z980⟩,⟨Z2188,(R (R Z7617 u64 64) u128 128),Z2188,Z2188⟩,Z2990,(R (R Z4111 u12 12) u76 76)⟩,⟨⟨(R u93 Z1287 93),Z6008,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u45 Z2335 45),(R u45 (R u29 Z3121 29) 45),(R (R Z4783 u72 72) u79 79)⟩⟩,⟨⟨⟨Z139,(R (R Z4979 u12 12) u76 76),Z139,Z139⟩,⟨Z1755,(R (R Z6600 u64 64) u128 128),Z1755,Z1755⟩,Z2642,Z3585⟩,⟨⟨Z505,(R Z5223 u79 79),Z505,Z505⟩,⟨Z1956,(R Z7084 u92 92),Z1956,Z1956⟩,Z2822,Z3875⟩,⟨⟨Z1009,Z5550,Z1009,Z1009⟩,⟨Z2234,(R (R Z7740 u64 64) u128 128),Z2234,Z2234⟩,Z3019,(R Z4268 u84 84)⟩,⟨⟨(R (R Z1354 u92 92) u94 94),Z6148,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,(R u45 (R u39 Z2396 39) 45),(R Z3234 u64 64),(R Z4840 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4924 u12 12) u76 76) u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1411 u92 92) u95 95),Z6268,(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,(R u113 Z2513 113),Z3351⟩,⟨⟨Z263,(R (R Z5017 u12 12) u76 76),Z263,Z263⟩,⟨Z1833,Z6676,Z1833,Z1833⟩,(R u49 Z2682 49),Z3716⟩,⟨⟨(R Z746 u16 16),(R Z5315 u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z2068,(R (R Z7166 u64 64) u128 128),Z2068,Z2068⟩,(R u49 Z2895 49),(R Z4043 u72 72)⟩,⟨⟨(R u88 Z1133 88),(R Z5807 u112 112),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2276,(R (R (R Z7816 u40 40) u64 64) u128 128),Z2276,Z2276⟩,Z3049,Z4681⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4946 u12 12) u76 76) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1495 93),Z6440,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2552 113),Z3418⟩,⟨⟨(R u39 Z320 39),(R (R (R Z5042 u12 12) u76 76) u112 112),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1859,(R (R Z6805 u64 64) u128 128),Z1859,Z1859⟩,Z2763,Z3763⟩,⟨⟨(R Z930 u84 84),(R Z5378 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z2158,(R (R (R Z7545 u40 40) u64 64) u128 128),Z2158,Z2158⟩,Z2975,(R (R Z4087 u12 12) u76 76)⟩,⟨⟨Z1187,Z5926,Z1187,Z1187⟩,(R u109 Z2318 109),Z3080,(R (R (R Z4742 u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4965 u12 12) u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6552,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2603 113),Z3533⟩,⟨⟨(R u65 Z446 65),(R (R Z5194 u79 79) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u109 Z1906 109),Z6863,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2784,Z3829⟩,⟨⟨(R Z985 u84 84),(R Z5414 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z2199,(R (R Z7706 u40 40) u92 92),Z2199,Z2199⟩,Z2995,(R (R Z4116 u12 12) u76 76)⟩,⟨⟨Z1307,Z6024,Z1307,Z1307⟩,(R u109 (R u78 Z2362 78) 109),(R u109 (R u93 Z3151 93) 109),(R (R Z4795 u72 72) u84 84)⟩⟩,⟨⟨⟨Z160,(R (R Z4987 u12 12) u76 76),Z160,Z160⟩,⟨Z1765,(R Z6616 u40 40),Z1765,Z1765⟩,Z2649,Z3595⟩,⟨⟨Z525,(R Z5231 u79 79),Z525,Z525⟩,⟨Z1963,(R Z7099 u40 40),Z1963,Z1963⟩,(R Z2836 u103 103),Z3880⟩,⟨⟨(R u93 Z1070 93),(R Z5578 u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2238,(R (R Z7753 u64 64) u128 128),Z2238,Z2238⟩,Z3029,(R Z4292 u84 84)⟩,⟨⟨Z1360,(R (R Z6167 u64 64) u128 128),Z1360,Z1360⟩,(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R Z3259 u95 95) u128 128),(R Z4865 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4931 u12 12) u76 76) u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1422,Z6284,Z1422,Z1422⟩,(R u113 Z2521 113),Z3359⟩,⟨⟨(R u78 Z282 78),(R (R Z5023 u12 12) u76 76),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1846,Z6696,Z1846,Z1846⟩,(R u113 Z2714 113),Z3726⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5335 u84 84) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z2082 u72 72) u112 112),(R (R (R Z7271 u40 40) u64 64) u128 128),(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,(R u113 Z2934 113),(R (R (R Z4056 u12 12) u76 76) u79 79)⟩,⟨⟨(R Z1146 u94 94),Z5847,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R (R Z2293 u76 76) u112 112),(R (R Z7832 u64 64) u128 128),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3054,Z4709⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4950 u12 12) u76 76) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1507 29),(R Z6500 u92 92),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2556 113),Z3463⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R Z5046 u12 12) u76 76),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1863,(R (R Z6817 u64 64) u128 128),Z1863,Z1863⟩,Z2771,Z3773⟩,⟨⟨Z934,(R (R Z5385 u84 84) u112 112),Z934,Z934⟩,⟨Z2177,(R (R Z7563 u64 64) u128 128),Z2177,Z2177⟩,Z2982,(R (R Z4100 u12 12) u76 76)⟩,⟨⟨(R u88 Z1231 88),Z5964,(R u88 Z1231 88),(R u88 Z1231 88)⟩,(R u109 Z2323 109),(R Z3099 u128 128),(R (R (R Z4747 u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4970 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1727,(R (R Z6565 u64 64) u128 128),Z1727,Z1727⟩,(R u113 Z2613 113),Z3563⟩,⟨⟨(R Z483 u12 12),(R (R Z5202 u79 79) u84 84),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1930,(R (R Z6882 u64 64) u128 128),Z1930,Z1930⟩,(R u39 Z2795 39),Z3854⟩,⟨⟨Z992,Z5496,Z992,Z992⟩,⟨Z2210,(R (R (R Z7717 u64 64) u92 92) u128 128),Z2210,Z2210⟩,Z2999,(R Z4200 u79 79)⟩,⟨⟨Z1328,Z6068,Z1328,Z1328⟩,Z2382,(R Z3182 u64 64),(R Z4809 u72 72)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4993 u12 12) u76 76),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1811,Z6632,Z1811,Z1811⟩,Z2659,Z3633⟩,⟨⟨Z554,(R (R Z5242 u79 79) u112 112),Z554,Z554⟩,⟨Z1971,(R Z7123 u92 92),Z1971,Z1971⟩,Z2841,Z3885⟩,⟨⟨(R u93 Z1083 93),Z5666,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2242,Z7776,Z2242,Z2242⟩,Z3033,Z4384⟩,⟨⟨Z1380,(R Z6192 u92 92),Z1380,Z1380⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3317,(R Z4875 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4899 u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1400,Z6216,Z1400,Z1400⟩,(R u49 Z2505 49),Z3325⟩,⟨⟨(R u65 Z221 65),(R (R Z4999 u12 12) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1820,(R (R Z6649 u64 64) u128 128),Z1820,Z1820⟩,Z2671,Z3647⟩,⟨⟨(R Z562 u76 76),(R Z5300 u79 79),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1976,(R Z7146 u40 40),Z1976,Z1976⟩,(R u88 Z2870 88),(R (R Z3988 u72 72) u84 84)⟩,⟨⟨(R Z1117 u24 24),Z5775,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2253,(R Z7797 u40 40),Z2253,Z2253⟩,Z3041,Z4608⟩⟩,⟨⟨⟨Z35,(R (R (R Z4936 u12 12) u76 76) u79 79),Z35,Z35⟩,⟨(R u29 Z1471 29),Z6412,(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u49 Z2527 49),Z3395⟩,⟨⟨(R Z296 u72 72),(R (R Z5028 u12 12) u76 76),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1852,Z6734,Z1852,Z1852⟩,Z2742,Z3741⟩,⟨⟨Z883,(R Z5356 u84 84),Z883,Z883⟩,⟨(R u109 Z2122 109),(R Z7490 u92 92),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2958,(R (R Z4065 u12 12) u76 76)⟩,⟨⟨(R Z1172 u24 24),Z5859,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u45 Z2303 45),(R (R Z7848 u64 64) u128 128),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3062,(R (R (R (R Z4734 u12 12) u72 72) u76 76) u79 79)⟩⟩,⟨⟨⟨Z88,(R (R Z4957 u12 12) u76 76),Z88,Z88⟩,⟨(R u29 Z1567 29),(R Z6520 u92 92),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2576 49),Z3495⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R (R Z5051 u12 12) u76 76),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1868,(R (R Z6847 u64 64) u128 128),Z1868,Z1868⟩,Z2777,Z3797⟩,⟨⟨Z960,(R Z5404 u84 84),Z960,Z960⟩,⟨Z2185,(R Z7605 u40 40),Z2185,Z2185⟩,Z2987,(R (R Z4105 u12 12) u76 76)⟩,⟨⟨(R u29 Z1255 29),Z5996,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u45 Z2331 45),(R (R Z3104 u92 92) u128 128),(R (R Z4775 u72 72) u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4976 u12 12) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1737,Z6592,Z1737,Z1737⟩,Z2626,Z3579⟩,⟨⟨(R u78 Z502 78),(R Z5208 u79 79),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R Z1950 u40 40),(R Z7057 u92 92),(R Z1950 u40 40),(R Z1950 u40 40)⟩,Z2809,Z3868⟩,⟨⟨Z1003,(R Z5527 u112 112),Z1003,Z1003⟩,⟨Z2225,(R (R (R Z7732 u64 64) u92 92) u128 128),Z2225,Z2225⟩,Z3011,(R Z4247 u79 79)⟩,⟨⟨Z1342,Z6107,Z1342,Z1342⟩,(R u45 (R u39 Z2393 39) 45),(R Z3209 u94 94),(R Z4825 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z4921 u12 12) u76 76) u79 79) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1407 u92 92) u95 95),(R Z6252 u92 92),(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,(R u113 Z2509 113),Z3335⟩,⟨⟨(R Z244 u77 77),(R (R Z5014 u12 12) u76 76),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1827,Z6664,Z1827,Z1827⟩,(R Z2679 u84 84),Z3680⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z5305 u79 79) u112 112),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R u39 Z1999 39) u40 40),(R (R (R Z7151 u40 40) u64 64) u128 128),(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,(R u88 Z2879 88),(R Z4028 u72 72)⟩,⟨⟨(R u88 Z1122 88),Z5801,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z2266 u12 12),(R (R (R Z7807 u40 40) u64 64) u128 128),(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3046,Z4672⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4942 u12 12) u76 76) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1477 29),Z6428,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2549 113),Z3405⟩,⟨⟨Z308,(R (R Z5039 u12 12) u76 76),Z308,Z308⟩,⟨Z1856,(R (R Z6747 u64 64) u128 128),Z1856,Z1856⟩,Z2754,Z3760⟩,⟨⟨Z926,(R Z5361 u84 84),Z926,Z926⟩,⟨Z2151,(R Z7519 u92 92),Z2151,Z2151⟩,Z2965,(R (R Z4076 u12 12) u76 76)⟩,⟨⟨(R u88 Z1180 88),Z5869,(R u88 Z1180 88),(R u88 Z1180 88)⟩,(R u109 Z2314 109),Z3072,(R (R (R Z4738 u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4962 u12 12) u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6536,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2590 49),Z3527⟩,⟨⟨(R u65 Z434 65),(R (R Z5055 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u45 Z1880 45),(R Z6856 u40 40),(R u45 Z1880 45),(R u45 Z1880 45)⟩,Z2781,Z3814⟩,⟨⟨Z981,(R (R Z5409 u84 84) u112 112),Z981,Z981⟩,⟨Z2189,(R (R Z7622 u64 64) u128 128),Z2189,Z2189⟩,Z2991,(R (R Z4112 u12 12) u76 76)⟩,⟨⟨(R u93 Z1292 93),Z6012,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u45 Z2337 45),(R u109 (R u93 Z3141 93) 109),(R (R Z4785 u72 72) u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z4982 u12 12) u76 76),Z141,Z141⟩,⟨Z1761,(R Z6604 u40 40),Z1761,Z1761⟩,Z2644,Z3589⟩,⟨⟨(R Z509 u76 76),(R Z5226 u79 79),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1957,Z7089,Z1957,Z1957⟩,Z2828,Z3876⟩,⟨⟨Z1042,Z5570,Z1042,Z1042⟩,⟨Z2235,(R Z7742 u40 40),Z2235,Z2235⟩,Z3023,(R Z4273 u84 84)⟩,⟨⟨(R (R Z1355 u92 92) u94 94),Z6152,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,(R u45 (R u39 Z2397 39) 45),(R Z3235 u64 64),(R Z4845 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4925 u12 12) u76 76) u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1412 u95 95),Z6272,(R Z1412 u95 95),(R Z1412 u95 95)⟩,(R u113 Z2515 113),Z3352⟩,⟨⟨(R Z269 u14 14),(R (R Z5018 u12 12) u76 76),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1834,Z6680,Z1834,Z1834⟩,(R u49 Z2693 49),Z3719⟩,⟨⟨(R Z747 u16 16),(R Z5317 u84 84),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z7169 u64 64) u128 128),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,(R u113 Z2921 113),(R Z4044 u72 72)⟩,⟨⟨(R u88 Z1134 88),(R Z5809 u112 112),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2282,(R (R (R Z7817 u40 40) u64 64) u128 128),Z2282,Z2282⟩,Z3050,Z4683⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z4947 u12 12) u76 76) u84 84) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1497 93),Z6444,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2553 113),Z3427⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z5043 u12 12) u76 76),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1860,(R Z6807 u92 92),Z1860,Z1860⟩,Z2768,Z3764⟩,⟨⟨(R Z931 u84 84),(R Z5379 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z2159,(R (R Z7551 u64 64) u128 128),Z2159,Z2159⟩,Z2976,(R (R Z4088 u12 12) u76 76)⟩,⟨⟨Z1190,Z5942,Z1190,Z1190⟩,(R u109 Z2319 109),Z3081,(R (R (R Z4744 u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4966 u12 12) u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6556,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2604 113),Z3536⟩,⟨⟨Z459,(R (R Z5196 u79 79) u84 84),Z459,Z459⟩,⟨(R u109 Z1917 109),(R (R Z6868 u64 64) u128 128),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2786,Z3830⟩,⟨⟨(R Z986 u84 84),(R Z5416 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z2204,(R (R Z7707 u40 40) u92 92),Z2204,Z2204⟩,Z2996,(R (R Z4119 u12 12) u76 76)⟩,⟨⟨Z1321,(R (R Z6028 u64 64) u128 128),Z1321,Z1321⟩,(R u109 Z2363 109),(R Z3179 u64 64),(R (R Z4798 u72 72) u84 84)⟩⟩,⟨⟨⟨Z164,(R (R Z4988 u12 12) u76 76),Z164,Z164⟩,⟨Z1789,(R Z6620 u40 40),Z1789,Z1789⟩,Z2650,Z3613⟩,⟨⟨Z529,(R Z5232 u79 79),Z529,Z529⟩,⟨Z1966,(R (R Z7106 u64 64) u128 128),Z1966,Z1966⟩,(R Z2837 u103 103),Z3881⟩,⟨⟨(R u93 Z1076 93),Z5585,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2239,(R (R Z7762 u64 64) u128 128),Z2239,Z2239⟩,Z3030,Z4332⟩,⟨⟨Z1368,(R (R Z6168 u64 64) u128 128),Z1368,Z1368⟩,(R (R Z2456 u40 40) u64 64),(R (R Z3260 u95 95) u128 128),(R Z4869 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z4932 u12 12) u76 76) u79 79) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1428,Z6288,Z1428,Z1428⟩,Z2522,Z3372⟩,⟨⟨Z283,(R (R (R Z5024 u12 12) u76 76) u112 112),Z283,Z283⟩,⟨Z1847,(R (R Z6700 u64 64) u128 128),Z1847,Z1847⟩,(R u113 Z2719 113),Z3729⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5336 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u45 Z2084 45),(R (R Z7331 u64 64) u128 128),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2942,(R (R (R Z4057 u12 12) u76 76) u84 84)⟩,⟨⟨Z1148,Z5848,Z1148,Z1148⟩,⟨(R (R Z2294 u76 76) u112 112),(R (R Z7841 u64 64) u128 128),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3055,Z4712⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4951 u12 12) u76 76) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1509 29),(R (R Z6504 u40 40) u92 92),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2557 113),Z3464⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z5047 u12 12) u76 76) u112 112),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1864,(R (R Z6831 u40 40) u92 92),Z1864,Z1864⟩,Z2772,Z3774⟩,⟨⟨Z936,(R Z5397 u84 84),Z936,Z936⟩,⟨Z2178,(R (R Z7565 u64 64) u128 128),Z2178,Z2178⟩,Z2983,(R (R (R Z4101 u12 12) u76 76) u112 112)⟩,⟨⟨(R u96 (R u88 Z1236 88) 96),Z5968,(R u96 (R u88 Z1236 88) 96),(R u96 (R u88 Z1236 88) 96)⟩,(R u109 Z2325 109),(R (R Z3100 u92 92) u128 128),(R (R (R Z4748 u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4972 u12 12) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1729,(R (R Z6568 u64 64) u128 128),Z1729,Z1729⟩,(R u113 Z2614 113),Z3564⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R (R (R Z5203 u79 79) u84 84) u112 112),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨Z1931,(R (R (R Z6991 u64 64) u92 92) u128 128),Z1931,Z1931⟩,Z2796,Z3855⟩,⟨⟨Z993,(R Z5499 u112 112),Z993,Z993⟩,⟨Z2212,(R Z7718 u92 92),Z2212,Z2212⟩,Z3000,(R Z4216 u79 79)⟩,⟨⟨Z1329,Z6076,Z1329,Z1329⟩,(R u45 Z2383 45),Z3183,(R Z4811 u72 72)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4995 u12 12) u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1813 u103 103),Z6636,(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2660,Z3639⟩,⟨⟨Z558,(R (R Z5253 u79 79) u112 112),Z558,Z558⟩,⟨Z1972,(R (R (R Z7127 u64 64) u92 92) u128 128),Z1972,Z1972⟩,(R (R (R Z2864 u24 24) u40 40) u64 64),Z3958⟩,⟨⟨Z1091,(R Z5698 u112 112),Z1091,Z1091⟩,⟨Z2243,(R (R Z7781 u64 64) u128 128),Z2243,Z2243⟩,Z3034,Z4416⟩,⟨⟨Z1381,Z6196,Z1381,Z1381⟩,(R (R (R Z2460 u16 16) u40 40) u64 64),Z3318,(R Z4886 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4900 u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1401,Z6220,Z1401,Z1401⟩,(R u113 Z2506 113),Z3326⟩,⟨⟨(R u65 Z226 65),(R (R Z5000 u12 12) u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1821,(R (R Z6652 u64 64) u128 128),Z1821,Z1821⟩,Z2675,Z3649⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z5302 u79 79),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u39 Z1989 39),(R Z7147 u40 40),(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R u88 Z2873 88),(R Z3996 u72 72)⟩,⟨⟨(R Z1118 u24 24),Z5783,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2254,(R Z7801 u40 40),Z2254,Z2254⟩,Z3042,Z4620⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4937 u12 12) u76 76) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1474 29),Z6416,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u49 Z2528 49),Z3397⟩,⟨⟨Z300,(R (R Z5036 u12 12) u76 76),Z300,Z300⟩,⟨Z1853,(R Z6737 u92 92),Z1853,Z1853⟩,Z2748,Z3756⟩,⟨⟨Z894,(R Z5357 u84 84),Z894,Z894⟩,⟨Z2133,(R (R Z7500 u64 64) u128 128),Z2133,Z2133⟩,Z2959,(R (R Z4068 u12 12) u76 76)⟩,⟨⟨(R u88 Z1175 88),Z5860,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u45 Z2306 45),(R (R Z7852 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3066,(R (R (R (R Z4735 u12 12) u72 72) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4959 u12 12) u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1568 29),(R Z6524 u92 92),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2578 49),Z3498⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R (R Z5052 u12 12) u76 76),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1869,(R Z6848 u40 40),Z1869,Z1869⟩,Z2778,Z3799⟩,⟨⟨Z962,(R Z5405 u84 84),Z962,Z962⟩,⟨Z2186,(R Z7606 u40 40),Z2186,Z2186⟩,Z2988,(R (R Z4107 u12 12) u76 76)⟩,⟨⟨(R u93 Z1281 93),(R Z6000 u40 40),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u45 Z2332 45),Z3105,(R (R Z4780 u72 72) u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4977 u12 12) u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1749,Z6596,Z1749,Z1749⟩,Z2628,Z3581⟩,⟨⟨(R u78 Z503 78),(R (R Z5217 u79 79) u112 112),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1951,(R Z7060 u40 40),Z1951,Z1951⟩,Z2815,Z3873⟩,⟨⟨Z1004,Z5531,Z1004,Z1004⟩,⟨Z2231,(R Z7733 u40 40),Z2231,Z2231⟩,Z3016,(R Z4248 u79 79)⟩,⟨⟨Z1343,(R Z6128 u92 92),Z1343,Z1343⟩,(R u45 Z2394 45),Z3211,(R Z4831 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4922 u12 12) u76 76) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1408 u92 92) u95 95),Z6256,(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,(R u113 Z2511 113),Z3337⟩,⟨⟨Z247,(R (R Z5015 u12 12) u76 76),Z247,Z247⟩,⟨Z1828,Z6668,Z1828,Z1828⟩,(R Z2680 u84 84),Z3684⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R Z5306 u79 79) u112 112),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R (R u39 Z2001 39) u40 40),(R (R Z7157 u64 64) u128 128),(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,(R u88 Z2882 88),(R Z4035 u72 72)⟩,⟨⟨(R u88 Z1125 88),Z5804,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2270,(R (R (R Z7811 u40 40) u64 64) u128 128),Z2270,Z2270⟩,Z3047,Z4677⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4943 u12 12) u76 76) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 Z1483 29),Z6432,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2550 113),Z3412⟩,⟨⟨(R u39 Z309 39),(R (R Z5040 u12 12) u76 76),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1857,Z6793,Z1857,Z1857⟩,Z2757,Z3761⟩,⟨⟨Z927,(R Z5375 u84 84),Z927,Z927⟩,⟨Z2156,(R (R (R Z7521 u64 64) u92 92) u128 128),Z2156,Z2156⟩,Z2970,(R (R Z4083 u12 12) u76 76)⟩,⟨⟨(R u88 Z1181 88),Z5890,(R u88 Z1181 88),(R u88 Z1181 88)⟩,(R u109 Z2315 109),(R Z3073 u64 64),(R (R (R Z4739 u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4963 u12 12) u76 76),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6544,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2591 49),Z3528⟩,⟨⟨(R u65 Z440 65),(R (R Z5056 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z6857 u40 40),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,Z2782,Z3818⟩,⟨⟨(R Z983 u84 84),(R (R Z5411 u84 84) u112 112),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z2197,(R (R (R Z7696 u64 64) u92 92) u128 128),Z2197,Z2197⟩,Z2992,(R (R Z4113 u12 12) u76 76)⟩,⟨⟨(R u93 Z1293 93),Z6016,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u109 Z2360 109),(R u109 (R u93 Z3147 93) 109),(R (R Z4790 u72 72) u84 84)⟩⟩,⟨⟨⟨Z147,(R (R Z4985 u12 12) u76 76),Z147,Z147⟩,⟨Z1762,(R Z6608 u40 40),Z1762,Z1762⟩,Z2645,Z3591⟩,⟨⟨Z512,(R Z5229 u79 79),Z512,Z512⟩,⟨Z1960,(R (R Z7094 u64 64) u128 128),Z1960,Z1960⟩,Z2831,Z3877⟩,⟨⟨(R u29 Z1044 29),Z5574,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2236,(R (R (R Z7747 u40 40) u64 64) u128 128),Z2236,Z2236⟩,Z3026,(R Z4275 u84 84)⟩,⟨⟨(R (R Z1356 u92 92) u94 94),Z6160,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,(R u45 Z2398 45),Z3237,(R Z4847 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4928 u12 12) u76 76) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1415,Z6276,Z1415,Z1415⟩,(R u113 Z2516 113),Z3353⟩,⟨⟨(R Z272 u14 14),(R (R Z5019 u12 12) u76 76),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1838,(R (R Z6688 u64 64) u128 128),Z1838,Z1838⟩,(R u113 Z2708 113),Z3722⟩,⟨⟨(R Z748 u16 16),(R Z5320 u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R Z7171 u64 64) u128 128),(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,(R u113 Z2928 113),(R Z4047 u72 72)⟩,⟨⟨(R u88 Z1137 88),Z5840,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R (R Z2290 u76 76) u112 112),(R (R Z7822 u64 64) u128 128),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,Z3051,Z4688⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4948 u12 12) u76 76) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u95 95),(R (R Z6448 u64 64) u128 128),(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u95 95),(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u95 95)⟩,(R u113 Z2554 113),Z3460⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R Z5044 u12 12) u76 76),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1861,(R Z6810 u40 40),Z1861,Z1861⟩,Z2769,Z3765⟩,⟨⟨(R Z932 u84 84),(R Z5380 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z2172,(R (R Z7556 u64 64) u128 128),Z2172,Z2172⟩,Z2978,(R (R Z4095 u12 12) u76 76)⟩,⟨⟨(R Z1200 u95 95),Z5956,(R Z1200 u95 95),(R Z1200 u95 95)⟩,(R u109 Z2320 109),Z3086,(R (R (R Z4745 u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4967 u12 12) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6560,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2605 113),Z3540⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R (R Z5198 u79 79) u84 84),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R Z1920 u103 103),(R (R Z6873 u64 64) u128 128),(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2787,Z3842⟩,⟨⟨Z988,(R Z5476 u112 112),Z988,Z988⟩,⟨Z2205,(R (R Z7710 u40 40) u92 92),Z2205,Z2205⟩,Z2997,(R (R Z4120 u12 12) u76 76)⟩,⟨⟨Z1322,Z6036,Z1322,Z1322⟩,(R u109 (R u78 Z2364 78) 109),(R Z3180 u64 64),(R Z4799 u72 72)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4989 u12 12) u76 76),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1799,(R Z6624 u40 40),Z1799,Z1799⟩,Z2651,Z3620⟩,⟨⟨Z531,(R Z5233 u79 79),Z531,Z531⟩,⟨Z1967,(R (R Z7120 u40 40) u92 92),Z1967,Z1967⟩,(R Z2838 u103 103),Z3882⟩,⟨⟨(R u93 Z1077 93),(R Z5633 u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2240,(R Z7770 u40 40),Z2240,Z2240⟩,Z3031,Z4336⟩,⟨⟨Z1369,Z6172,Z1369,Z1369⟩,(R (R Z2457 u16 16) u40 40),(R (R Z3261 u95 95) u128 128),(R Z4872 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4933 u12 12) u76 76) u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1437 u12 12),(R (R Z6292 u64 64) u128 128),(R Z1437 u12 12),(R Z1437 u12 12)⟩,(R u49 Z2523 49),Z3375⟩,⟨⟨(R u78 Z290 78),(R (R Z5025 u12 12) u76 76),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1849,Z6704,Z1849,Z1849⟩,(R u113 Z2720 113),Z3733⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5339 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z2110 109),(R (R (R Z7352 u64 64) u92 92) u128 128),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2946,(R (R (R Z4058 u12 12) u76 76) u84 84)⟩,⟨⟨Z1164,Z5849,Z1164,Z1164⟩,⟨(R u45 Z2297 45),(R (R Z7842 u64 64) u128 128),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3056,Z4720⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4952 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1564 29),(R Z6508 u92 92),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2558 113),Z3465⟩,⟨⟨Z354,(R (R (R Z5048 u12 12) u76 76) u112 112),Z354,Z354⟩,⟨Z1865,(R (R (R Z6838 u64 64) u92 92) u128 128),Z1865,Z1865⟩,Z2774,Z3793⟩,⟨⟨Z941,(R Z5399 u84 84),Z941,Z941⟩,⟨Z2182,(R (R Z7580 u40 40) u92 92),Z2182,Z2182⟩,Z2984,(R (R (R Z4102 u12 12) u76 76) u112 112)⟩,⟨⟨(R u96 (R u88 Z1242 88) 96),Z5980,(R u96 (R u88 Z1242 88) 96),(R u96 (R u88 Z1242 88) 96)⟩,(R u109 (R Z2328 u77 77) 109),(R (R Z3101 u92 92) u128 128),(R (R (R Z4749 u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4973 u12 12) u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1730,(R Z6572 u40 40),Z1730,Z1730⟩,(R u113 Z2615 113),Z3566⟩,⟨⟨(R u78 Z491 78),(R (R Z5204 u79 79) u84 84),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1943,(R Z7009 u40 40),Z1943,Z1943⟩,(R u39 Z2797 39),Z3860⟩,⟨⟨Z997,(R Z5500 u112 112),Z997,Z997⟩,⟨Z2218,(R (R (R Z7722 u64 64) u92 92) u128 128),Z2218,Z2218⟩,Z3005,(R Z4232 u79 79)⟩,⟨⟨Z1330,Z6080,Z1330,Z1330⟩,(R u45 (R u39 Z2384 39) 45),(R (R Z3206 u94 94) u128 128),(R Z4817 u72 72)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R Z4996 u12 12) u76 76),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R Z1814 u103 103),Z6640,(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2662,Z3641⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z5255 u79 79),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨Z1973,(R Z7129 u40 40),Z1973,Z1973⟩,(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z3975 u12 12) u72 72) u76 76)⟩,⟨⟨Z1095,(R Z5701 u112 112),Z1095,Z1095⟩,⟨Z2245,(R (R Z7786 u64 64) u128 128),Z2245,Z2245⟩,Z3035,Z4556⟩,⟨⟨Z1382,(R Z6204 u40 40),Z1382,Z1382⟩,(R (R (R Z2461 u16 16) u40 40) u64 64),Z3319,(R Z4887 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4902 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1402,(R (R Z6232 u64 64) u128 128),Z1402,Z1402⟩,(R u113 Z2507 113),Z3331⟩,⟨⟨(R u65 Z227 65),(R (R Z5001 u12 12) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1822,Z6656,Z1822,Z1822⟩,(R Z2676 u84 84),Z3672⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5303 u79 79) u112 112),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u39 Z1996 39),(R Z7148 u40 40),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u88 Z2876 88),(R Z4012 u72 72)⟩,⟨⟨(R Z1119 u24 24),Z5785,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2256,(R (R (R Z7802 u40 40) u64 64) u128 128),Z2256,Z2256⟩,Z3043,Z4651⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4938 u12 12) u76 76) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1475 29),(R Z6420 u40 40),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u49 Z2530 49),Z3399⟩,⟨⟨Z302,(R (R (R Z5037 u12 12) u76 76) u112 112),Z302,Z302⟩,⟨Z1854,(R Z6740 u40 40),Z1854,Z1854⟩,Z2749,Z3758⟩,⟨⟨Z907,(R (R Z5358 u84 84) u112 112),Z907,Z907⟩,⟨Z2136,(R Z7516 u92 92),Z2136,Z2136⟩,Z2962,(R (R Z4071 u12 12) u76 76)⟩,⟨⟨(R u88 Z1177 88),(R Z5864 u112 112),(R u88 Z1177 88),(R u88 Z1177 88)⟩,(R u45 Z2312 45),Z3067,(R (R (R Z4736 u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4960 u12 12) u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1569 29),(R Z6528 u92 92),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u49 Z2579 49),Z3505⟩,⟨⟨(R u1 Z408 1),(R (R Z5053 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1870,Z6849,Z1870,Z1870⟩,Z2779,Z3811⟩,⟨⟨Z979,(R Z5407 u84 84),Z979,Z979⟩,⟨Z2187,(R (R (R Z7611 u40 40) u64 64) u128 128),Z2187,Z2187⟩,Z2989,(R (R Z4108 u12 12) u76 76)⟩,⟨⟨(R u93 Z1286 93),Z6004,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u45 Z2334 45),(R u45 (R u29 Z3115 29) 45),(R (R Z4782 u72 72) u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4978 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1750,(R (R Z6597 u64 64) u128 128),Z1750,Z1750⟩,Z2640,Z3582⟩,⟨⟨(R u78 Z504 78),(R Z5222 u79 79),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1953,(R (R Z7067 u64 64) u128 128),Z1953,Z1953⟩,Z2818,Z3874⟩,⟨⟨Z1005,Z5547,Z1005,Z1005⟩,⟨Z2233,Z7734,Z2233,Z2233⟩,Z3018,(R Z4251 u79 79)⟩,⟨⟨Z1353,Z6144,Z1353,Z1353⟩,(R u45 Z2395 45),(R Z3232 u64 64),(R Z4836 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4923 u12 12) u76 76) u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1409 u92 92) u95 95),(R Z6264 u40 40),(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,(R u113 Z2512 113),Z3341⟩,⟨⟨Z250,(R (R (R Z5016 u12 12) u76 76) u112 112),Z250,Z250⟩,⟨Z1832,(R (R Z6672 u64 64) u128 128),Z1832,Z1832⟩,Z2681,Z3708⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u94 94),(R Z5311 u79 79),(R (R u78 (R Z722 u77 77) 78) u94 94),(R (R u78 (R Z722 u77 77) 78) u94 94)⟩,⟨(R (R u39 Z2002 39) u40 40),(R (R Z7162 u64 64) u128 128),(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,(R u88 Z2885 88),(R Z4036 u72 72)⟩,⟨⟨Z1127,Z5806,Z1127,Z1127⟩,⟨Z2271,(R (R (R Z7814 u40 40) u64 64) u128 128),Z2271,Z2271⟩,Z3048,Z4680⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4945 u12 12) u76 76) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1493 93),Z6436,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2551 113),Z3413⟩,⟨⟨(R u39 Z310 39),(R (R Z5041 u12 12) u76 76),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1858,(R Z6795 u92 92),Z1858,Z1858⟩,Z2762,Z3762⟩,⟨⟨Z928,(R (R Z5377 u84 84) u112 112),Z928,Z928⟩,⟨Z2157,(R (R Z7530 u64 64) u128 128),Z2157,Z2157⟩,Z2973,(R (R Z4084 u12 12) u76 76)⟩,⟨⟨(R u88 Z1184 88),Z5902,(R u88 Z1184 88),(R u88 Z1184 88)⟩,(R u109 Z2316 109),(R Z3078 u64 64),(R (R (R Z4741 u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4964 u12 12) u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6548,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2602 113),Z3531⟩,⟨⟨(R u65 Z441 65),(R (R Z5193 u79 79) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u109 Z1905 109),(R (R (R Z6862 u40 40) u64 64) u128 128),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2783,Z3823⟩,⟨⟨(R Z984 u84 84),(R Z5412 u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z2198,(R (R Z7705 u40 40) u92 92),Z2198,Z2198⟩,Z2993,(R (R Z4115 u12 12) u76 76)⟩,⟨⟨Z1304,Z6020,Z1304,Z1304⟩,(R u109 Z2361 109),(R u109 (R u93 Z3150 93) 109),(R (R (R Z4794 u72 72) u84 84) u112 112)⟩⟩,⟨⟨⟨Z153,(R (R (R Z4986 u12 12) u76 76) u112 112),Z153,Z153⟩,⟨Z1763,(R Z6612 u40 40),Z1763,Z1763⟩,Z2646,Z3594⟩,⟨⟨Z524,(R (R Z5230 u79 79) u112 112),Z524,Z524⟩,⟨Z1962,(R Z7096 u92 92),Z1962,Z1962⟩,(R Z2834 u103 103),Z3878⟩,⟨⟨(R u29 Z1056 29),(R Z5577 u112 112),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z2237,Z7748,Z2237,Z2237⟩,Z3028,(R Z4276 u84 84)⟩,⟨⟨(R (R Z1359 u92 92) u94 94),(R (R Z6165 u64 64) u128 128),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,(R u109 Z2420 109),Z3254,(R Z4861 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4930 u12 12) u76 76) u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1417,Z6280,Z1417,Z1417⟩,(R u113 Z2519 113),Z3357⟩,⟨⟨(R u78 Z281 78),(R (R Z5022 u12 12) u76 76),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1845,Z6692,Z1845,Z1845⟩,(R u113 Z2713 113),Z3724⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5321 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R Z7214 u64 64) u128 128),(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,(R u113 Z2933 113),(R (R (R Z4055 u12 12) u76 76) u79 79)⟩,⟨⟨Z1140,(R Z5845 u112 112),Z1140,Z1140⟩,⟨(R (R Z2291 u76 76) u112 112),(R (R Z7831 u64 64) u128 128),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,Z3052,(R Z4708 u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4949 u12 12) u76 76) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1505 29),(R Z6496 u92 92),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2555 113),Z3462⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5045 u12 12) u76 76),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1862,Z6812,Z1862,Z1862⟩,Z2770,Z3767⟩,⟨⟨(R Z933 u84 84),(R Z5381 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z2176,(R (R Z7560 u64 64) u128 128),Z2176,Z2176⟩,Z2979,(R (R Z4099 u12 12) u76 76)⟩,⟨⟨(R u96 (R u88 Z1229 88) 96),Z5960,(R u96 (R u88 Z1229 88) 96),(R u96 (R u88 Z1229 88) 96)⟩,(R u109 Z2322 109),Z3092,(R (R (R (R Z4746 u12 12) u72 72) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4969 u12 12) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6564,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2612 113),Z3542⟩,⟨⟨(R (R Z482 u12 12) u14 14),(R (R Z5199 u79 79) u84 84),(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨Z1924,(R (R Z6877 u64 64) u128 128),Z1924,Z1924⟩,Z2789,Z3843⟩,⟨⟨Z991,Z5492,Z991,Z991⟩,⟨Z2209,(R (R (R (R Z7711 u40 40) u64 64) u92 92) u128 128),Z2209,Z2209⟩,Z2998,(R (R Z4192 u79 79) u84 84)⟩,⟨⟨Z1323,(R Z6060 u92 92),Z1323,Z1323⟩,(R u109 (R u78 Z2365 78) 109),(R Z3181 u64 64),(R Z4804 u72 72)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z4990 u12 12) u76 76),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1800,(R (R (R Z6628 u40 40) u64 64) u128 128),Z1800,Z1800⟩,Z2652,Z3632⟩,⟨⟨(R Z536 u12 12),(R Z5234 u79 79),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1969,(R Z7122 u92 92),Z1969,Z1969⟩,Z2840,Z3884⟩,⟨⟨(R u93 Z1082 93),(R Z5645 u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2241,(R (R (R Z7775 u40 40) u64 64) u128 128),Z2241,Z2241⟩,Z3032,Z4356⟩,⟨⟨Z1370,Z6184,Z1370,Z1370⟩,(R (R Z2458 u16 16) u64 64),(R Z3263 u95 95),(R Z4874 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z4934 u12 12) u76 76) u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1439 u12 12) u32 32),(R (R Z6400 u64 64) u128 128),(R (R Z1439 u12 12) u32 32),(R (R Z1439 u12 12) u32 32)⟩,(R u49 Z2524 49),Z3392⟩,⟨⟨(R u78 Z291 78),(R (R Z5026 u12 12) u76 76),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1850,(R (R Z6708 u64 64) u128 128),Z1850,Z1850⟩,Z2731,Z3735⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5342 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z2115 109),(R (R (R Z7376 u40 40) u64 64) u128 128),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2947,(R (R (R Z4060 u12 12) u76 76) u84 84)⟩,⟨⟨Z1167,Z5852,Z1167,Z1167⟩,⟨(R u45 Z2298 45),(R (R Z7845 u64 64) u128 128),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3060,Z4724⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4953 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1565 29),(R Z6512 u92 92),(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2574,Z3467⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R (R Z5049 u12 12) u76 76) u112 112),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1866,(R Z6840 u40 40),Z1866,Z1866⟩,Z2775,Z3794⟩,⟨⟨Z945,(R Z5400 u84 84),Z945,Z945⟩,⟨Z2183,(R Z7583 u92 92),Z2183,Z2183⟩,Z2985,(R (R (R Z4103 u12 12) u76 76) u112 112)⟩,⟨⟨(R u88 (R (R Z1250 u72 72) u84 84) 88),(R Z5988 u92 92),(R u88 (R (R Z1250 u72 72) u84 84) 88),(R u88 (R (R Z1250 u72 72) u84 84) 88)⟩,Z2329,(R Z3102 u92 92),(R (R (R Z4750 u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4974 u12 12) u76 76) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1735,Z6576,Z1735,Z1735⟩,(R u113 Z2616 113),Z3574⟩,⟨⟨(R u78 Z492 78),(R (R Z5206 u79 79) u84 84),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1947 u40 40),(R (R (R Z7015 u40 40) u64 64) u128 128),(R Z1947 u40 40),(R Z1947 u40 40)⟩,(R u39 Z2801 39),Z3861⟩,⟨⟨Z998,(R Z5501 u112 112),Z998,Z998⟩,⟨Z2223,(R (R (R Z7726 u64 64) u92 92) u128 128),Z2223,Z2223⟩,Z3006,(R (R Z4236 u79 79) u112 112)⟩,⟨⟨Z1333,Z6092,Z1333,Z1333⟩,(R u45 Z2385 45),(R (R Z3207 u94 94) u128 128),(R Z4822 u72 72)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z4997 u12 12) u76 76) u112 112),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R Z1817 u103 103),Z6644,(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2665,Z3642⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R (R Z5280 u79 79) u112 112),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨Z1974,(R Z7137 u40 40),Z1974,Z1974⟩,(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z3976 u12 12) u72 72) u76 76)⟩,⟨⟨Z1114,Z5754,Z1114,Z1114⟩,⟨Z2247,(R (R Z7790 u64 64) u128 128),Z2247,Z2247⟩,Z3037,Z4576⟩,⟨⟨Z1383,Z6208,Z1383,Z1383⟩,(R u49 Z2490 49),Z3320,(R (R Z4894 u72 72) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19232 ok19232)
