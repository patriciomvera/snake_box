import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s39525 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8120967233) (lf 8707610875103090622472) (lf 57349)) (node (lf 7046750245) (lf 963886874261880899) (lf 9002902910864219226148) (lf 7046750245)) (node (lf 16980091053) (lf 9150503889449974857772) (lf 16980091053) (lf 16980091053)) (node (lf 8929278100447367282850) (lf 1044920335097200652) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1122313) (lf 3391797) (lf 7305649320498383061004) (lf 1122313)) (node (lf 61026184060943) (lf 1080959575597105168) (lf 9076680890955053170744) (lf 61026184060943)) (node (lf 15638077637) (lf 9297978767246163886132) (lf 15638077637) (lf 15638077637)) (node (lf 62129722712141) (lf 1130517865746268182) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 44531361882121) (lf 3211625) (lf 8560036925811680657422) (lf 44531361882121)) (node (lf 16308936883) (lf 95662746484764) (lf 16308936883) (lf 16308936883)) (node (lf 12396716473473078771788) (lf 9298113881832055013440) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 62129722695761) (lf 1130531061630828592) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 253979) (lf 878297596391964716) (lf 8707601875600417259542) (lf 253979)) (node (lf 3825655861) (lf 95668115193886) (lf 3825655861) (lf 3825655861)) (node (lf 1827019) (lf 131955757547606) (lf 1827019) (lf 1827019)) (node (lf 66528440377431) (lf 1130534364192292972) (lf 66528440377431) (lf 66528440377431)))) (node (node (node (lf 1204363) (lf 3244301) (lf 8560117987306438590472) (lf 1204363)) (node (lf 7046897673) (lf 16107462768) (lf 8560081975002093977638) (lf 7046897673)) (node (lf 11806208975238779568176) (lf 9298239971626505338924) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906676901) (lf 828747553117241358) (lf 15906676901) (lf 15906676901))) (node (node (lf 42332338626571) (lf 3227973) (lf 9002803818478277361676) (lf 42332338626571)) (node (lf 131403519221903) (lf 105558351282192) (lf 8560181070686570725444) (lf 131403519221903)) (node (lf 1679437) (lf 8855392017465150701620) (lf 1679437) (lf 1679437)) (node (lf 132507057873069) (lf 882795697320525860) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14161207443) (lf 3252619) (lf 7674737325460087685134) (lf 14161207443)) (node (lf 99517816152213) (lf 918839882200645660) (lf 99517816152213) (lf 99517816152213)) (node (lf 16309182611) (lf 1135019264605536332) (lf 16309182611) (lf 16309182611)) (node (lf 132507057856721) (lf 1130531062167699512) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10551960982613777399822) (lf 11543273516) (lf 9002839852772854530070) (lf 10551960982613777399822)) (node (lf 136901614297269) (lf 112160789856286) (lf 136901614297269) (lf 136901614297269)) (node (lf 6241820701) (lf 1130481580922486792) (lf 6241820701) (lf 6241820701)) (node (lf 9150697582724241866934) (lf 7674476113383164837896) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 10000343173) (lf 3490073) (lf 9076734907762302648328) (lf 10000343173)) (node (lf 59926672416781) (lf 5234720784) (lf 9076734924254977064998) (lf 59926672416781)) (node (lf 1728707) (lf 8265006131814288850990) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 1130485979774369812) (lf 16577798375) (lf 16577798375))) (node (node (lf 112161729912970) (lf 3359055) (lf 9076734909961325903884) (lf 112161729912970)) (node (lf 26941189365777) (lf 138546787237904) (lf 9076870068527682142312) (lf 26941189365777)) (node (lf 130306155323533) (lf 8265060179407863906358) (lf 130306155323533) (lf 130306155323533)) (node (lf 8855504637150434525356) (lf 1107975678689460260) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 954862087049461892) (lf 107214061027344) (lf 7305649324896429572116) (lf 954862087049461892)) (node (lf 9002857885867424645268) (lf 131948912164892) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65427317907527) (lf 136353133035596) (lf 65427317907527) (lf 65427317907527)) (node (lf 16577880243) (lf 1071964473856475204) (lf 16577880243) (lf 16577880243))) (node (node (lf 1400995) (lf 1116992774085738550) (lf 7674593222366639472676) (lf 1400995)) (node (lf 1564861) (lf 131951999451166) (lf 1564861) (lf 1564861)) (node (lf 15101321375) (lf 1130512367248523272) (lf 15101321375) (lf 15101321375)) (node (lf 136905775554745) (lf 5534689829625983565832) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 2617368583) (lf 3309863) (lf 6051198665889813790732) (lf 2617368583)) (node (lf 130304007577765) (lf 10603446288) (lf 8560181059691454447664) (lf 130304007577765)) (node (lf 12027736546106338197510) (lf 116559910174766) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712016103) (lf 1130533258775068692) (lf 16712016103) (lf 16712016103))) (node (node (lf 81605370723245044590043142) (lf 3391835) (lf 7674521152677973508110) (lf 81605370723245044590043142)) (node (lf 91882494649641645491191824) (lf 810734797835190300) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 61028331806735) (lf 131953610063926) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080995317913796782) (lf 1071947981182058534) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118209782210711) (lf 107215269134364) (lf 9002839851673342902292) (lf 118209782210711)) (node (lf 101717107859607) (lf 1135043453861691420) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843413) (lf 16912449614) (lf 1843413) (lf 1843413)) (node (lf 136905641320629) (lf 1130531063778312272) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1368103) (lf 1080976071694614604) (lf 8560118002699601379364) (lf 1368103)) (node (lf 1548349) (lf 98967589650476) (lf 1548349) (lf 1548349)) (node (lf 942115) (lf 1130484879725854732) (lf 942115) (lf 942115)) (node (lf 114852565098911132447113276) (lf 9076473698983914684424) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 90119) (lf 3187075) (lf 6789194527430081380360) (lf 90119)) (node (lf 3825524745) (lf 14228676692) (lf 8781587017975575740452) (lf 3825524745)) (node (lf 4362592287) (lf 11543363628) (lf 4362592287) (lf 4362592287)) (node (lf 7047258181) (lf 1071941932861472780) (lf 7047258181) (lf 7047258181))) (node (node (lf 9195012228) (lf 3359031) (lf 8781388846397831544844) (lf 9195012228)) (node (lf 61026049777679) (lf 98961281417232) (lf 8781541992974418231352) (lf 61026049777679)) (node (lf 15637979273) (lf 9150449850652492824628) (lf 15637979273) (lf 15637979273)) (node (lf 68727060930637) (lf 1130533258909286422) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10035389073414974177288) (lf 3309933) (lf 7305703364793423233038) (lf 10035389073414974177288)) (node (lf 8929043885775664726162) (lf 864790088797028380) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12396716473473078755344) (lf 9150593972437638709312) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 62129722499121) (lf 1130534360165761072) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1269899) (lf 918841537910636588) (lf 7305658333195195957270) (lf 1269899)) (node (lf 466999) (lf 9297969747952281223198) (lf 466999) (lf 466999)) (node (lf 2056403) (lf 9298240000213807661152) (lf 2056403) (lf 2056403)) (node (lf 13798705064518622036022) (lf 1130538762238869612) (lf 13798705064518622036022) (lf 13798705064518622036022)))) (node (node (node (lf 1597587) (lf 3293455) (lf 9076626821371245559816) (lf 1597587)) (node (lf 3154485291) (lf 16644333688) (lf 9076590809066900946982) (lf 3154485291)) (node (lf 106115557171377) (lf 138550008840236) (lf 106115557171377) (lf 106115557171377)) (node (lf 9003074085041038983332) (lf 891797947900542990) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 42333143965709) (lf 3162439) (lf 7674674273965792755724) (lf 42333143965709)) (node (lf 105015105872015) (lf 1116998268757737488) (lf 9076843027138708570180) (lf 105015105872015)) (node (lf 59928820162573) (lf 8855446060660679245876) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091621) (lf 891802894427799588) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1946329107) (lf 3219847) (lf 9076734911060837531662) (lf 1946329107)) (node (lf 103916265447573) (lf 1116998268757737500) (lf 103916265447573) (lf 103916265447573)) (node (lf 51132995510293) (lf 9298113888429124780108) (lf 51132995510293) (lf 51132995510293)) (node (lf 1085498367919587536) (lf 1130534360702631992) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14966579343) (lf 918841538044854318) (lf 9076689879462610255894) (lf 14966579343)) (node (lf 136351858475188) (lf 1116979577060179998) (lf 136351858475188) (lf 136351858475188)) (node (lf 15101305037) (lf 1130485978969063432) (lf 15101305037) (lf 15101305037)) (node (lf 8121147509) (lf 5460875831733246869512) (lf 8121147509) (lf 8121147509)))) (node (node (node (lf 11074117765) (lf 3473693) (lf 9076842994153359736840) (lf 11074117765)) (node (lf 90673421184014633310388236) (lf 136347495137296) (lf 9076861025044543668262) (lf 90673421184014633310388236)) (node (lf 11953940561512599404548) (lf 105564793733166) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040911047) (lf 792718756500865044) (lf 16040911047) (lf 16040911047))) (node (node (lf 25839664226315) (lf 3211601) (lf 5534689832924518449166) (lf 25839664226315)) (node (lf 7583703087) (lf 14227767312) (lf 7583703087) (lf 7583703087)) (node (lf 130306960629901) (lf 1116992771199713334) (lf 130306960629901) (lf 130306960629901)) (node (lf 1957999) (lf 828753601303609382) (lf 1957999) (lf 1957999))) (node (node (lf 3691175955) (lf 112163272884240) (lf 6494001592850987663380) (lf 3691175955)) (node (lf 65424633159703) (lf 1080980466318344220) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134423) (lf 14227767374) (lf 14430134423) (lf 14430134423)) (node (lf 68727597867123) (lf 1130538759554515012) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3020201989) (lf 918841539252813888) (lf 9076545771971115532324) (lf 3020201989)) (node (lf 2056381) (lf 7084333445201925619756) (lf 2056381) (lf 2056381)) (node (lf 1843423) (lf 1130531058946473992) (lf 1843423) (lf 1843423)) (node (lf 16712114409) (lf 6789068426640514777096) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 4765048839) (lf 3375405) (lf 8559955859918876213260) (lf 4765048839)) (node (lf 103915460010125) (lf 94563234840592) (lf 8781587024572645507120) (lf 103915460010125)) (node (lf 14430036103) (lf 9150593962542034059310) (lf 14430036103) (lf 14430036103)) (node (lf 16712081641) (lf 1130538756333289492) (lf 16712081641) (lf 16712081641))) (node (node (lf 86871016292486) (lf 3375457) (lf 6493992582353198022670) (lf 86871016292486)) (node (lf 132504104607917) (lf 1116979577059786780) (lf 132504104607917) (lf 132504104607917)) (node (lf 100949364644900102929465358) (lf 7896125303430559924288) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1974385) (lf 1107976778201088038) (lf 1974385) (lf 1974385))) (node (node (lf 963870385950048390) (lf 117653516083228) (lf 9003056024455457079316) (lf 963870385950048390)) (node (lf 135801968418983) (lf 774706002561171486) (lf 135801968418983) (lf 135801968418983)) (node (lf 778333) (lf 8855446078252865290324) (lf 778333) (lf 778333)) (node (lf 139104933028053) (lf 1130534362313244752) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 88859811120685952352403462) (lf 13691543628) (lf 9076626836764408348708) (lf 88859811120685952352403462)) (node (lf 8389140541) (lf 100067101294636) (lf 8389140541) (lf 8389140541)) (node (lf 1990885) (lf 747682759690207244) (lf 1990885) (lf 1990885)) (node (lf 1139548161054703804) (lf 7305649318299359805448) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 8560081958509419560968) (lf 1138821)) (node (lf 3288637449) (lf 14362894422) (lf 8781695104366632828964) (lf 3288637449)) (node (lf 12953575607) (lf 116559775957036) (lf 12953575607) (lf 12953575607)) (node (lf 7852564517) (lf 698139315632504846) (lf 7852564517) (lf 7852564517))) (node (node (lf 9597722763) (lf 3473723) (lf 6789149493632830849036) (lf 9597722763)) (node (lf 97318524510375) (lf 1135006070465789968) (lf 8781587028970692018232) (lf 97318524510375)) (node (lf 1908873) (lf 8265060178308352278580) (lf 1908873) (lf 1908873)) (node (lf 68726792233005) (lf 1130537656955863062) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1204243) (lf 3309935) (lf 9002803819577788989454) (lf 1204243)) (node (lf 64324987297813) (lf 1008905279020367900) (lf 64324987297813) (lf 64324987297813)) (node (lf 16175079633) (lf 9298239982621621616704) (lf 16175079633) (lf 16175079633)) (node (lf 7583965233) (lf 1130538758212337712) (lf 7583965233) (lf 7583965233))) (node (node (lf 10478164980977407000588) (lf 963877534184423468) (lf 8560081966206000955414) (lf 10478164980977407000588)) (node (lf 4362543157) (lf 8264961087021922041886) (lf 4362543157) (lf 4362543157)) (node (lf 9224371956932425629850) (lf 138553498501216) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905775538359) (lf 5239505895649074839560) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 2483101701) (lf 3457297) (lf 8781532959386884407304) (lf 2483101701)) (node (lf 11611234443) (lf 16912449603) (lf 8707691956389057855526) (lf 11611234443)) (node (lf 869299194305118384) (lf 98967723868206) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047274567) (lf 1044920335231418382) (lf 7047274567) (lf 7047274567))) (node (node (lf 81000833945388945089052676) (lf 3293511) (lf 9002839847275296391180) (lf 81000833945388945089052676)) (node (lf 7010555477762724118670) (lf 954875276826345488) (lf 8707908152260916215888) (lf 7010555477762724118670)) (node (lf 100344827939109294114947084) (lf 9150666023434607001652) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091565) (lf 936838890701586468) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5704491029) (lf 3506557) (lf 6051207677487115059220) (lf 5704491029)) (node (lf 134702591025301) (lf 954875276826345500) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308438262509879316) (lf 117661435084876) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1085498367650955440) (lf 891820488761327684) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1835166) (lf 11678277678) (lf 9076843001849941131286) (lf 1835166)) (node (lf 499763) (lf 9298113863140357341214) (lf 499763) (lf 499763)) (node (lf 16980353229) (lf 1130494775062216712) (lf 16980353229) (lf 16980353229)) (node (lf 8121147449) (lf 6493893499862860808200) (lf 8121147449) (lf 8121147449)))) (node (node (node (lf 13221798021) (lf 3408159) (lf 6051171644292049518604) (lf 13221798021)) (node (lf 97318390292645) (lf 783713199668314128) (lf 8560118009296671146032) (lf 97318390292645)) (node (lf 13758931077) (lf 112161863598126) (lf 13758931077) (lf 13758931077)) (node (lf 15503777959) (lf 882790749048438804) (lf 15503777959) (lf 15503777959))) (node (node (lf 43432789811215) (lf 3424597) (lf 7674512145478718750734) (lf 43432789811215)) (node (lf 3288702993) (lf 15033171984) (lf 3288702993) (lf 3288702993)) (node (lf 8707854109071898132620) (lf 9150548930943806783542) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 61030076637231) (lf 891803996086911014) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 3691175943) (lf 131952334995472) (lf 8560081965106489327636) (lf 3691175943)) (node (lf 93696104703966975552176150) (lf 14362001436) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16577650839) (lf 14362001486) (lf 16577650839) (lf 16577650839)) (node (lf 68727597867061) (lf 1130531063107223622) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 125906229502117) (lf 12886237248) (lf 7674638258362913259556) (lf 125906229502117)) (node (lf 2056383) (lf 8855220876281263800364) (lf 2056383) (lf 2056383)) (node (lf 876645) (lf 1130534357481406472) (lf 876645) (lf 876645)) (node (lf 1121531563521933496) (lf 6124994647185017716744) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 13355786375) (lf 3506477) (lf 7674521151578461880332) (lf 13355786375)) (node (lf 8707709976289488486564) (lf 1116987273641295888) (lf 9003056039848619868208) (lf 8707709976289488486564)) (node (lf 15637995717) (lf 9298239972726016966702) (lf 15637995717) (lf 15637995717)) (node (lf 16040960235) (lf 1130494776001740822) (lf 16040960235) (lf 16040960235))) (node (node (lf 783713206178758790) (lf 3514795) (lf 7674584203072756809742) (lf 783713206178758790)) (node (lf 131954281685166) (lf 963864884028997660) (lf 131954281685166) (lf 131954281685166)) (node (lf 44535523155985) (lf 963875879145553984) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129856946225) (lf 1130504673351368752) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3825393673) (lf 548892) (lf 9076897043945958047764) (lf 3825393673)) (node (lf 7010591510958326464662) (lf 9297933719155262193694) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778315) (lf 9150666041026793046100) (lf 778315) (lf 778315)) (node (lf 139104664461493) (lf 1130538760359821392) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 819750800901554310) (lf 117653516173347) (lf 8707745998485074772004) (lf 819750800901554310)) (node (lf 4094009373) (lf 8855301941074556616748) (lf 4094009373) (lf 4094009373)) (node (lf 1990887) (lf 828747552983023628) (lf 1990887) (lf 1990887)) (node (lf 8389599345) (lf 8781388844198808289288) (lf 8389599345) (lf 8389599345))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 9076590792574226530312) (lf 1138823)) (node (lf 7046733833) (lf 15033983072) (lf 6789194543922755797030) (lf 7046733833)) (node (lf 12819292319) (lf 9150593961442522431532) (lf 12819292319) (lf 12819292319)) (node (lf 15638241477) (lf 747682759824424974) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624270987) (lf 3440961) (lf 7674638245168773726220) (lf 13624270987)) (node (lf 97318524477583) (lf 1008906378532012048) (lf 9003056044246666379320) (lf 97318524477583)) (node (lf 5302214667) (lf 1080962874132250676) (lf 5302214667) (lf 5302214667)) (node (lf 110016824881924623630434348) (lf 792723704772952100) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 10134659219) (lf 3277173) (lf 8560117990604973473806) (lf 10134659219)) (node (lf 93091568025198314593222676) (lf 12080021532) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14430150867) (lf 138551351017536) (lf 14430150867) (lf 14430150867)) (node (lf 132507192107185) (lf 1130512370469748792) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1302559) (lf 1116987276527599660) (lf 7674674279463350894614) (lf 1302559)) (node (lf 532537) (lf 918821190637289502) (lf 532537) (lf 532537)) (node (lf 8389402717) (lf 138555109113976) (lf 8389402717) (lf 8389402717)) (node (lf 135805189939383) (lf 6124949611188743929864) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 4630618117) (lf 3375385) (lf 8560226073697495678984) (lf 4630618117)) (node (lf 8633859947400709554314) (lf 98959536390160) (lf 9076680881059448520742) (lf 8633859947400709554314)) (node (lf 680003) (lf 100067235512366) (lf 680003) (lf 680003)) (node (lf 7449927719) (lf 1071941932995690510) (lf 7449927719) (lf 7449927719))) (node (node (lf 112711552835717) (lf 3440973) (lf 8560181039900245147660) (lf 112711552835717)) (node (lf 8781505959783715618958) (lf 1135019264605519888) (lf 9076861048134287851600) (lf 8781505959783715618958)) (node (lf 112713566560397) (lf 7822284278442500816950) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307497500845) (lf 1062939682415673380) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117110136283283) (lf 13086457872) (lf 6125057704176870785044) (lf 117110136283283)) (node (lf 9002857885867424759972) (lf 1117004865827602460) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295802005) (lf 9150666036628746534988) (lf 14295802005) (lf 14295802005)) (node (lf 16577896691) (lf 1044942876092203076) (lf 16577896691) (lf 16577896691))) (node (node (lf 303139) (lf 1008905279020490804) (lf 6494001601647080685604) (lf 303139)) (node (lf 516139) (lf 117658348077086) (lf 516139) (lf 516139)) (node (lf 6510338079) (lf 1130504670667014152) (lf 6510338079) (lf 6510338079)) (node (lf 66528306077753) (lf 8559928836122088685576) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1543577607) (lf 3522847) (lf 8559928838321111941132) (lf 1543577607)) (node (lf 130303739125925) (lf 86866653331472) (lf 9076626843361478115376) (lf 130303739125925)) (node (lf 56630687948871) (lf 1116988373153202222) (lf 56630687948871) (lf 56630687948871)) (node (lf 8121098345) (lf 1130517865612050452) (lf 8121098345) (lf 8121098345))) (node (node (lf 43433863667727) (lf 3424599) (lf 6051207674188580175886) (lf 43433863667727)) (node (lf 4362477585) (lf 1135043453861691408) (lf 4362477585) (lf 4362477585)) (node (lf 44535523139599) (lf 9298167919530025418806) (lf 44535523139599) (lf 44535523139599)) (node (lf 132507192090799) (lf 1044926383417786406) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 100615985488019) (lf 1597456) (lf 7674674278363839266836) (lf 100615985488019)) (node (lf 135802102669491) (lf 15033171996) (lf 135802102669491) (lf 135802102669491)) (node (lf 16711868629) (lf 1117024657037197390) (lf 16711868629) (lf 16711868629)) (node (lf 112434676557187077582389332) (lf 1130534361642156102) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1026919682631049378) (lf 112163272900684) (lf 9002803831672416895012) (lf 1026919682631049378)) (node (lf 1400987) (lf 7527082324569524437036) (lf 1400987) (lf 1400987)) (node (lf 876647) (lf 1130538755527983112) (lf 876647) (lf 876647)) (node (lf 2056427) (lf 7674521149379438624776) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11208417415) (lf 3506479) (lf 6125057699778824273932) (lf 11208417415)) (node (lf 8707709976289488437388) (lf 918829986595848208) (lf 9076861030542101807152) (lf 8707709976289488437388)) (node (lf 1908935) (lf 138550143057966) (lf 1908935) (lf 1908935)) (node (lf 16040943787) (lf 882790749182656534) (lf 16040943787) (lf 16040943787))) (node (node (lf 26939175854089) (lf 3228003) (lf 9076536752677232869390) (lf 26939175854089)) (node (lf 3691405331) (lf 1135001672419213340) (lf 3691405331) (lf 3691405331)) (node (lf 62128917192781) (lf 12885540928) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211025) (lf 1130512369932877872) (lf 7584211025) (lf 7584211025))) (node (node (lf 153935386165268) (lf 10940039198) (lf 7231862349700968775702) (lf 153935386165268)) (node (lf 9076653869361651826838) (lf 8264925058224903012382) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810643) (lf 136353669906516) (lf 1810643) (lf 1810643)) (node (lf 9298276040563618382004) (lf 1130534363923857512) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 8486322024707295297670) (lf 136352529055822) (lf 7674737337554715590692) (lf 8486322024707295297670)) (node (lf 12953559213) (lf 918828887218683948) (lf 12953559213) (lf 12953559213)) (node (lf 1925315) (lf 891797947766325260) (lf 1925315) (lf 1925315)) (node (lf 8389533761) (lf 6789149491433807593480) (lf 8389533761) (lf 8389533761)))))) (node (node (node (node (node (lf 90117) (lf 7584096321) (lf 8781397851398063046664) (lf 90117)) (node (lf 3825606695) (lf 1135023662652096579) (lf 9076689887159191650340) (lf 3825606695)) (node (lf 1564735) (lf 9298077842039919706156) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 1130531059214909452) (lf 1876069) (lf 1876069))) (node (node (lf 73735) (lf 3424565) (lf 7674584201973245181964) (lf 73735)) (node (lf 25841409253391) (lf 1116988373152940048) (lf 7674737348549831868472) (lf 25841409253391)) (node (lf 14027366537) (lf 7822284277342989189172) (lf 14027366537) (lf 14027366537)) (node (lf 68726792478797) (lf 1044920335768289302) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 44533509398541) (lf 3309929) (lf 8781397854696597929998) (lf 44533509398541)) (node (lf 12282388627) (lf 1008901980485435420) (lf 12282388627) (lf 12282388627)) (node (lf 12396644407632502292496) (lf 116561118134336) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 62129722695729) (lf 1062946279485440048) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 221195) (lf 810742501865848876) (lf 9076536757075279380502) (lf 221195)) (node (lf 66524279136309) (lf 7822230222052832739358) (lf 66524279136309) (lf 66524279136309)) (node (lf 2056415) (lf 136353804124246) (lf 2056415) (lf 2056415)) (node (lf 66528440148023) (lf 1099008061853302892) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 1335435) (lf 3162383) (lf 8707691939896383438856) (lf 1335435)) (node (lf 10920940896786848202760) (lf 16107044931) (lf 8707655927592038826022) (lf 10920940896786848202760)) (node (lf 106115691389105) (lf 131952938975276) (lf 106115691389105) (lf 106115691389105)) (node (lf 16443547845) (lf 1130504671069667342) (lf 16443547845) (lf 16443547845))) (node (node (lf 24740957888523) (lf 3260741) (lf 9076590794773249785868) (lf 24740957888523)) (node (lf 96218744414351) (lf 954868679756480528) (lf 8560226106682844512324) (lf 96218744414351)) (node (lf 42336231399437) (lf 9298113875234985246772) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127639757) (lf 1130511269615927332) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14161436819) (lf 3309943) (lf 8560226076996030562318) (lf 14161436819)) (node (lf 134702322573477) (lf 954868679756480540) (lf 134702322573477) (lf 134702322573477)) (node (lf 8929188018558074372242) (lf 13690847308) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507057856689) (lf 1062950677531951160) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10671546511) (lf 13087637548) (lf 9076626829067826954262) (lf 10671546511)) (node (lf 136902151184567) (lf 963857187447881758) (lf 136902151184567) (lf 136902151184567)) (node (lf 8389369933) (lf 698139315229851656) (lf 8389369933) (lf 8389369933)) (node (lf 1117028512710705334) (lf 8559919828922833928200) (lf 1117028512710705334) (lf 1117028512710705334)))) (node (node (node (lf 11074084997) (lf 3375389) (lf 8707908112678497615880) (lf 11074084997)) (node (lf 59926403915789) (lf 116553869918224) (lf 8707908129171172032550) (lf 59926403915789)) (node (lf 1613893) (lf 8855301942174068244526) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 738675560972320788) (lf 15638257863) (lf 15638257863))) (node (node (lf 918828891447050372) (lf 3457359) (lf 8707908114877520871436) (lf 918828891447050372)) (node (lf 62125695688749) (lf 638992) (lf 9076870070726705397868) (lf 62125695688749)) (node (lf 130306960629957) (lf 112162400469046) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007368015970476) (lf 792724804284579878) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 116560313360516) (lf 98966985670672) (lf 7674584206371291693076) (lf 116560313360516)) (node (lf 1499191) (lf 639004) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 138552156323916) (lf 65426780905495) (lf 65426780905495)) (node (lf 16309182643) (lf 1130534361507938372) (lf 16309182643) (lf 16309182643))) (node (node (lf 1466531) (lf 12215148598) (lf 8560036937906308562980) (lf 1466531)) (node (lf 1548467) (lf 9298275992726942973982) (lf 1548467) (lf 1548467)) (node (lf 14967038111) (lf 936833943771676680) (lf 14967038111) (lf 14967038111)) (node (lf 16712130793) (lf 6051198663690790535176) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 4764852231) (lf 3326247) (lf 6493920523659648335884) (lf 4764852231)) (node (lf 103915728511117) (lf 783720896249823248) (lf 8707755012281399296048) (lf 103915728511117)) (node (lf 12027736550504384708614) (lf 8265105211006091182126) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136905372803301) (lf 1071941933398343700) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 96217938911371) (lf 3490139) (lf 8559964868217642598414) (lf 96217938911371)) (node (lf 106114751783085) (lf 918821190502694940) (lf 106114751783085) (lf 106114751783085)) (node (lf 43435743043599) (lf 9298276005921082507318) (lf 43435743043599) (lf 43435743043599)) (node (lf 131957436268718) (lf 1130534359494672422) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 819742003734659206) (lf 112161125400604) (lf 8560226080294565445652) (lf 819742003734659206)) (node (lf 135802102669479) (lf 16643981340) (lf 135802102669479) (lf 135802102669479)) (node (lf 2040021) (lf 8855401042256591503444) (lf 2040021) (lf 2040021)) (node (lf 139104664576181) (lf 1062963871671484496) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3691372583) (lf 1080976073842098252) (lf 8707691955289546227748) (lf 3691372583)) (node (lf 4362575925) (lf 7527091331768779194412) (lf 4362575925) (lf 4362575925)) (node (lf 106994141370981130044981282) (lf 698140415009931276) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139104664527069) (lf 6125057697579801018376) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 155659) (lf 3195139) (lf 7231916385199915925512) (lf 155659)) (node (lf 7046897703) (lf 1117010368419266646) (lf 9002947946860493013028) (lf 7046897703)) (node (lf 4228309039) (lf 8265096202707324796972) (lf 4228309039) (lf 4228309039)) (node (lf 7852630117) (lf 1130534357749841932) (lf 7852630117) (lf 7852630117))) (node (node (lf 1138699) (lf 3506487) (lf 9002749775282748817420) (lf 1138699)) (node (lf 91276186993368266130636814) (lf 954862082686615568) (lf 9076689898154307928120) (lf 91276186993368266130636814)) (node (lf 1908945) (lf 9298023803242437673012) (lf 1908945) (lf 1908945)) (node (lf 68727060930605) (lf 1071941933532561430) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10035389090457605750796) (lf 3162479) (lf 7674638246268285353998) (lf 10035389090457605750796)) (node (lf 1482805) (lf 918833285130780700) (lf 1482805) (lf 1482805)) (node (lf 15101206733) (lf 9298167925027583557696) (lf 15101206733) (lf 15101206733)) (node (lf 7584161873) (lf 1098975076504469552) (lf 7584161873) (lf 7584161873))) (node (node (lf 33537050976269) (lf 94568939372588) (lf 8560036930209727168534) (lf 33537050976269)) (node (lf 8120639543) (lf 98966650126366) (lf 8120639543) (lf 8120639543)) (node (lf 1728667) (lf 131956428636256) (lf 1728667) (lf 1728667)) (node (lf 113038991888536552793096246) (lf 1130537662861443182) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 7158066364012550996100) (lf 3375377) (lf 7305793433487435923464) (lf 7158066364012550996100)) (node (lf 3154468875) (lf 16643981379) (lf 7305739406784581795878) (lf 3154468875)) (node (lf 12953559225) (lf 7084360467899201519662) (lf 12953559225) (lf 12953559225)) (node (lf 1892455) (lf 1130512367651176462) (lf 1892455) (lf 1892455))) (node (node (lf 42334217707533) (lf 3211591) (lf 8560117989505461846028) (lf 42334217707533)) (node (lf 131404458746023) (lf 1135012667535654928) (lf 9076861041537218084932) (lf 131404458746023)) (node (lf 59928551661581) (lf 9150593965840568942644) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823949) (lf 1130512369127571492) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5704425491) (lf 3391869) (lf 8781695092272004923406) (lf 5704425491)) (node (lf 134702859493557) (lf 1135012667535654940) (lf 134702859493557) (lf 134702859493557)) (node (lf 64327135043605) (lf 116561923440716) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085498367919587504) (lf 1098979471933243419) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 8191210140077751713934) (lf 95662746656814) (lf 8560226081394077073430) (lf 8191210140077751713934)) (node (lf 136352328261814) (lf 1134993975838097438) (lf 136352328261814) (lf 136352328261814)) (node (lf 16980386013) (lf 738675560167014408) (lf 16980386013) (lf 16980386013)) (node (lf 66528440393833) (lf 5534662808028219293704) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 13221601413) (lf 3490077) (lf 9076861008551869251592) (lf 13221601413)) (node (lf 90673421238059478307651596) (lf 138546786828304) (lf 7231952435987167510576) (lf 90673421238059478307651596)) (node (lf 11953940565910645915652) (lf 918829986730311726) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911015) (lf 1130500273425743892) (lf 16040911015) (lf 16040911015))) (node (node (lf 43431850270731) (lf 3244369) (lf 6051198666989325418510) (lf 43431850270731)) (node (lf 35737416622097) (lf 1008923970718318608) (lf 35737416622097) (lf 35737416622097)) (node (lf 8707854109071898132676) (lf 12214452278) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856929871) (lf 1130504672680280102) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 5838659603) (lf 5234778128) (lf 6789149498030877360148) (lf 5838659603)) (node (lf 93694038668630720082395158) (lf 1117009263874179100) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14967038103) (lf 1008923970718318670) (lf 14967038103) (lf 14967038103)) (node (lf 68727329415253) (lf 936857584546742342) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 3557072901) (lf 107215269249088) (lf 6789194542823244169252) (lf 3557072901)) (node (lf 1564851) (lf 7527055302971760164908) (lf 1564851) (lf 1564851)) (node (lf 1843421) (lf 1062934733338279944) (lf 1843421) (lf 1843421)) (node (lf 136905641238713) (lf 7674512142180183867400) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 9597689991) (lf 3391789) (lf 9002677717688710758412) (lf 9597689991)) (node (lf 130304812884133) (lf 954857684640038928) (lf 9076734929752535203888) (lf 130304812884133)) (node (lf 15503777927) (lf 9298167915131978907694) (lf 15503777927) (lf 15503777927)) (node (lf 1117024664621465828) (lf 738675561106538518) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 95667109314694) (lf 3408225) (lf 6789140487533087719438) (lf 95667109314694)) (node (lf 105564995961004) (lf 10603446300) (lf 105564995961004) (lf 105564995961004)) (node (lf 100949364644900102929432590) (lf 9150503900445091135552) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856946281) (lf 1130538757541249062) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 963870386419851398) (lf 138546787147804) (lf 9076843000750429503508) (lf 963870386419851398)) (node (lf 105015642742935) (lf 8264916051025648255006) (lf 105015642742935) (lf 105015642742935)) (node (lf 761939) (lf 9150593983432754987092) (lf 761939) (lf 761939)) (node (lf 139104933028021) (lf 1098992668690514000) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 100617059360903) (lf 13690830915) (lf 7305793448880598712356) (lf 100617059360903)) (node (lf 4094074925) (lf 7822284272944942678060) (lf 4094074925) (lf 4094074925)) (node (lf 1876163) (lf 1130494775330652172) (lf 1876163) (lf 1876163)) (node (lf 1139548161054572732) (lf 7674584199774221926408) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 1204357) (lf 3326211) (lf 8707655911099364409352) (lf 1204357)) (node (lf 7046832165) (lf 15033172003) (lf 9003056033251550101540) (lf 7046832165)) (node (lf 12953575599) (lf 8855401020266358947884) (lf 12953575599) (lf 12953575599)) (node (lf 6778560549) (lf 1130485979371716622) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476770955) (lf 3506491) (lf 7674593209172499939340) (lf 11476770955)) (node (lf 97318524510351) (lf 12080021520) (lf 9076734934150581715000) (lf 97318524510351)) (node (lf 1044949476048404616) (lf 8855355988668131672116) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 110016824881924623630630988) (lf 1130538756467507222) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1543675923) (lf 3482023) (lf 7231952417295469838350) (lf 1543675923)) (node (lf 93089501971846011145191444) (lf 1080962874132037660) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 131956429430988) (lf 131954281152576) (lf 131956429430988) (lf 131956429430988)) (node (lf 111225344864161882050265136) (lf 882806692436803640) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10478164998020038606868) (lf 1008900885470511148) (lf 9076590800270807924758) (lf 10478164998020038606868)) (node (lf 66524816023605) (lf 8855256897381701435422) (lf 66524816023605) (lf 66524816023605)) (node (lf 1810525) (lf 9298276037806919712880) (lf 1810525) (lf 1810525)) (node (lf 136905775440055) (lf 5460866824533992112136) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 4630585349) (lf 3490065) (lf 7674737322161552801800) (lf 4630585349)) (node (lf 15772000427) (lf 16913031292) (lf 8781478932684030279718) (lf 15772000427)) (node (lf 565315) (lf 7896026214343152943150) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 1130531059349127182) (lf 7047274535) (lf 7047274535))) (node (node (lf 81000834017446539126980612) (lf 3342663) (lf 9076626823570268815372) (lf 81000834017446539126980612)) (node (lf 8781505959783715651750) (lf 1008918473160097808) (lf 8781695128555888640080) (lf 8781505959783715651750)) (node (lf 100344827939107644646129676) (lf 131953475846196) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057627309) (lf 1130517866685792292) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5704425477) (lf 3539325) (lf 6493929535256949604372) (lf 5704425477)) (node (lf 103915996881045) (lf 963882476215304220) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974726246480931749908) (lf 8855446073854818779212) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1085497268139327664) (lf 1130512371275055172) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 15033958558) (lf 13087653934) (lf 9076861016248450646038) (lf 15033958558)) (node (lf 499755) (lf 116558836432926) (lf 499755) (lf 499755)) (node (lf 1135030266232471756) (lf 792718755695558664) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 66528440295481) (lf 6789041405042750504968) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 7231862348606289805445) (lf 3440927) (lf 6124958620587021942796) (lf 7231862348606289805445)) (node (lf 97318390292621) (lf 819741997224149008) (lf 8707691961886615994416) (lf 97318390292621)) (node (lf 117111747289221) (lf 954858784151945262) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870068535266164902) (lf 891797948303196180) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 43433863553039) (lf 3539285) (lf 8559955861018387841038) (lf 43433863553039)) (node (lf 7583703085) (lf 1117024657037197328) (lf 7583703085) (lf 7583703085)) (node (lf 8707854107422429315212) (lf 117659958689846) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 61029808201775) (lf 1130512369261789222) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 5838921751) (lf 131954482479120) (lf 9002803822876323872788) (lf 5838921751)) (node (lf 93696104730989123407757334) (lf 1080987063388209180) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798001593970114710) (lf 1080987063388209230) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528305913909) (lf 1062958374113345606) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 125905692565637) (lf 12885450816) (lf 8560081973902582349860) (lf 125905692565637)) (node (lf 1466539) (lf 9297942734051098345516) (lf 1466539) (lf 1466539)) (node (lf 942181) (lf 1098963530357309448) (lf 942181) (lf 942181)) (node (lf 1024123) (lf 6493929528659879837704) (lf 1024123) (lf 1024123)))) (node (node (node (lf 10134610055) (lf 3359023) (lf 8559964867118130970636) (lf 10134610055)) (node (lf 8707655931444491223180) (lf 1135001672419213328) (lf 9076843016143592292400) (lf 8707655931444491223180)) (node (lf 13356277897) (lf 131953073193006) (lf 13356277897) (lf 13356277897)) (node (lf 15906726091) (lf 792718756635082774) (lf 15906726091) (lf 15906726091))) (node (node (lf 9346855575561) (lf 3539297) (lf 8560027918612425900046) (lf 9346855575561)) (node (lf 131954281685164) (lf 1008900880973791260) (lf 131954281685164) (lf 131954281685164)) (node (lf 62128917192783) (lf 1080969471202017344) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211049) (lf 882802294390292528) (lf 7584211049) (lf 7584211049))) (node (node (lf 3825377289) (lf 1597468) (lf 6125057705276382412822) (lf 3825377289)) (node (lf 9076653869361651925158) (lf 94568603549726) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 680011) (lf 9298239993616737894484) (lf 680011) (lf 680011)) (node (lf 139104664330421) (lf 1062977065811017832) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1035927981531652258) (lf 117653516173379) (lf 8781532974780047196196) (lf 1035927981531652258)) (node (lf 8389107757) (lf 9150449846254446313516) (lf 8389107757) (lf 8389107757)) (node (lf 1892547) (lf 1130504670935449612) (lf 1892547) (lf 1892547)) (node (lf 8389599329) (lf 9002749773083725561864) (lf 8389599329) (lf 8389599329))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 7231952413996934955016) (lf 1204359)) (node (lf 3825606665) (lf 1117024662070427760) (lf 7231916401692590342182) (lf 3825606665)) (node (lf 12819226783) (lf 9298167914032467279916) (lf 12819226783) (lf 12819226783)) (node (lf 15638241445) (lf 1130494775464869902) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624500363) (lf 3547567) (lf 8560081960708442816524) (lf 13624500363)) (node (lf 131403519221927) (lf 1080963973643681808) (lf 9076861034940148318264) (lf 131403519221927)) (node (lf 15772262603) (lf 12080234548) (lf 15772262603) (lf 15772262603)) (node (lf 110016824881924623227781164) (lf 1130500274499485732) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 12013707411) (lf 3309941) (lf 8781478919489890746382) (lf 12013707411)) (node (lf 101716973740197) (lf 918834384642424860) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309199059) (lf 1008918473160114252) (lf 16309199059) (lf 16309199059)) (node (lf 132507192074449) (lf 936849887965347896) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 34636696838159) (lf 1135001675037114412) (lf 8560117995003019984918) (lf 34636696838159)) (node (lf 8120705081) (lf 8855355976573503766558) (lf 8120705081) (lf 8120705081)) (node (lf 6510321693) (lf 698134917183275016) (lf 6510321693) (lf 6510321693)) (node (lf 1117028513516142806) (lf 6493884492663606050824) (lf 1117028513516142806) (lf 1117028513516142806)))) (node (node (node (lf 4630683653) (lf 3408153) (lf 8707800026287440527368) (lf 4630683653)) (node (lf 1417261) (lf 100059182235664) (lf 8560181054193896308774) (lf 1417261)) (node (lf 1614019) (lf 7527136368864564609070) (lf 1614019) (lf 1614019)) (node (lf 7986798663) (lf 1130534357884059662) (lf 7986798663) (lf 7986798663))) (node (node (lf 94567463469188) (lf 3457357) (lf 8560226075896518934540) (lf 94567463469188)) (node (lf 8781505959233624260750) (lf 13690830864) (lf 9076870055333542608976) (lf 8781505959233624260750)) (node (lf 130305886871693) (lf 8265006136212335362102) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127393965) (lf 1130533259848810532) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 98966046916740) (lf 94568939094032) (lf 6493992585651732906004) (lf 98966046916740)) (node (lf 9002857885867424759956) (lf 1135019264605519900) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443416725) (lf 9298239989218691383372) (lf 16443416725) (lf 16443416725)) (node (lf 16443662547) (lf 1130531062973005892) (lf 16443662547) (lf 16443662547))) (node (node (lf 319523) (lf 12080930868) (lf 6789149506826970382372) (lf 319523)) (node (lf 1007679) (lf 123155906297886) (lf 1007679) (lf 1007679)) (node (lf 6376054863) (lf 882790748243132424) (lf 6376054863) (lf 6376054863)) (node (lf 8121032761) (lf 8781289765007005958152) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 2617319431) (lf 3309861) (lf 9002650696090946486284) (lf 2617319431)) (node (lf 130303739125901) (lf 954849988058529808) (lf 8560172052492199690288) (lf 130303739125901)) (node (lf 47834057990151) (lf 1135002771931119662) (lf 47834057990151) (lf 47834057990151)) (node (lf 13282196226605860044900) (lf 1044920335634071572) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 81604190059559036492267526) (lf 3490135) (lf 6124994650483552600078) (lf 81604190059559036492267526)) (node (lf 7583834161) (lf 16643981328) (lf 7583834161) (lf 7583834161)) (node (lf 61028331806791) (lf 123157516910646) (lf 61028331806791) (lf 61028331806791)) (node (lf 132507192058031) (lf 1130531060959739942) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118208171532435) (lf 94568939094044) (lf 8560117993903508357140) (lf 118208171532435)) (node (lf 105015777091751) (lf 1117024657037197340) (lf 105015777091751) (lf 105015777091751)) (node (lf 1843415) (lf 1135039055815114830) (lf 1843415) (lf 1843415)) (node (lf 112434676557187077582389300) (lf 1130537660177088582) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1026915284114751620) (lf 954875276826345507) (lf 7231952429390097743908) (lf 1026915284114751620)) (node (lf 2056363) (lf 7822230229749414133804) (lf 2056363) (lf 2056363)) (node (lf 942183) (lf 698136016963354636) (lf 942183) (lf 942183)) (node (lf 2072701) (lf 8559964864919107715080) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13355901063) (lf 3211569) (lf 6493992581253686394892) (lf 13355901063)) (node (lf 1433647) (lf 95662746484752) (lf 9076870037741356564528) (lf 1433647)) (node (lf 1630345) (lf 7084369478396991160372) (lf 1630345) (lf 1630345)) (node (lf 15772246187) (lf 1130511268676403222) (lf 15772246187) (lf 15772246187))) (node (node (lf 44531361898505) (lf 3309923) (lf 6494001589552452780046) (lf 44531361898505)) (node (lf 7717969971) (lf 11543085084) (lf 7717969971) (lf 7717969971)) (node (lf 53331750395921) (lf 8265096213702441074752) (lf 53331750395921) (lf 53331750395921)) (node (lf 7584210993) (lf 936845489918836784) (lf 7584210993) (lf 7584210993))) (node (node (lf 153935386165256) (lf 10603749406) (lf 7305649325995941199894) (lf 153935386165256)) (node (lf 9076653868811560468630) (lf 8855220868584682405918) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810635) (lf 138552693194836) (lf 1810635) (lf 1810635)) (node (lf 9150688575524852891828) (lf 1130537662458789992) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 3288653861) (lf 138551552344142) (lf 8560181053094384680996) (lf 3288653861)) (node (lf 16980123837) (lf 7822338316140471222316) (lf 16980123837) (lf 16980123837)) (node (lf 1925283) (lf 1130512367516958732) (lf 1925283) (lf 1925283)) (node (lf 8389402689) (lf 7305658325498614562824) (lf 8389402689) (lf 8389402689)))))) (node (node (node (node (node (lf 155653) (lf 1729450434685173824) (lf 9002758780282980319240) (lf 155653)) (node (lf 3288653833) (lf 1135023667417153620) (lf 8560226089090658467876) (lf 3288653833)) (node (lf 4362592311) (lf 112161729380396) (lf 4362592311) (lf 4362592311)) (node (lf 7315726437) (lf 1062934733606715404) (lf 7315726437) (lf 7315726437))) (node (node (lf 73733) (lf 3473717) (lf 8560027917512914272268) (lf 73733)) (node (lf 61026049810447) (lf 1135002771930857488) (lf 8560181064089500958776) (lf 61026049810447)) (node (lf 1908933) (lf 7896071253637961613364) (lf 1908933) (lf 1908933)) (node (lf 68726792478765) (lf 1130531059885998102) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 44533509398537) (lf 3195245) (lf 6789194530728616263694) (lf 44533509398537)) (node (lf 16308953267) (lf 1135002771930857500) (lf 16308953267) (lf 16308953267)) (node (lf 12396716465226540220432) (lf 117660629778496) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 7584194641) (lf 1130533260654116912) (lf 7584194641) (lf 7584194641))) (node (node (lf 1302683) (lf 878300894926897196) (lf 6494001593950499291158) (lf 1302683)) (node (lf 4362543159) (lf 8264952079822667284510) (lf 4362543159) (lf 4362543159)) (node (lf 1826971) (lf 138552827412566) (lf 1826971) (lf 1826971)) (node (lf 13798705064518622167126) (lf 1130537662727225452) (lf 13798705064518622167126) (lf 13798705064518622167126)))) (node (node (node (lf 1597579) (lf 3211535) (lf 8781478916191355863048) (lf 1597579)) (node (lf 10920940896786848186376) (lf 16107724912) (lf 8781442903887011250214) (lf 10920940896786848186376)) (node (lf 12953575609) (lf 9298276000423524368428) (lf 12953575609) (lf 12953575609)) (node (lf 16443547813) (lf 882790748645785614) (lf 16443547813) (lf 16443547813))) (node (node (lf 42334217674763) (lf 3293509) (lf 7231952416195958210572) (lf 42334217674763)) (node (lf 131403384971431) (lf 1008911876090232848) (lf 8707908145663846449220) (lf 131403384971431)) (node (lf 59928820162629) (lf 116560312827956) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127639725) (lf 891802890870751259) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7748434236364146507923) (lf 3449251) (lf 8781587005880947834894) (lf 7748434236364146507923)) (node (lf 134702322573461) (lf 963875879145439260) (lf 134702322573461) (lf 134702322573461)) (node (lf 1744981) (lf 8265096220299510841420) (lf 1744981) (lf 1744981)) (node (lf 132507057660081) (lf 1130533261190987832) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14966579351) (lf 918829986595848227) (lf 8560172038198548529174) (lf 14966579351)) (node (lf 136902151184565) (lf 1008893184392675358) (lf 136902151184565) (lf 136902151184565)) (node (lf 6241755165) (lf 1130484879457419272) (lf 6241755165) (lf 6241755165)) (node (lf 1112522164304265398) (lf 8707493781512778776584) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 13221568645) (lf 3391773) (lf 8781695088973470040072) (lf 13221568645)) (node (lf 90671650296583557193433100) (lf 123151744991248) (lf 8781695105466144456742) (lf 90671650296583557193433100)) (node (lf 11953940565911115702338) (lf 9150449847353957941294) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15638257831) (lf 747682760227078164) (lf 15638257831) (lf 15638257831))) (node (node (lf 112161729912964) (lf 3539279) (lf 9076842996352382992396) (lf 112161729912964)) (node (lf 4362477615) (lf 1117009263874179088) (lf 9076897092324469669996) (lf 4362477615)) (node (lf 121509793800333) (lf 963870381587415094) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298226494919463764140) (lf 1130500274633703462) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1237015) (lf 107215269134352) (lf 8560027921910960783380) (lf 1237015)) (node (lf 65424767508503) (lf 963886874261880860) (lf 65424767508503) (lf 65424767508503)) (node (lf 12617996332616565440534) (lf 1080980466318344270) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 9224480056519836713138) (lf 1130537660042870852) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1351717) (lf 12214362166) (lf 8707610890496253411364) (lf 1351717)) (node (lf 1548459) (lf 136350046027806) (lf 1548459) (lf 1548459)) (node (lf 1843297) (lf 1130517864806744072) (lf 1843297) (lf 1843297)) (node (lf 136905775456441) (lf 6124985639985762959368) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 2617434119) (lf 3424553) (lf 6789068428839538032652) (lf 2617434119)) (node (lf 130304812916909) (lf 864785690750451728) (lf 8560226095687728234544) (lf 130304812916909)) (node (lf 98531217821735768159698950) (lf 117659421818926) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175145189) (lf 1130534358286712852) (lf 16175145189) (lf 16175145189))) (node (node (lf 96217938911367) (lf 3539291) (lf 9076473702282449567758) (lf 96217938911367)) (node (lf 132503030849709) (lf 86866653331484) (lf 132503030849709) (lf 132503030849709)) (node (lf 61028197523471) (lf 136351656640566) (lf 61028197523471) (lf 61028197523471)) (node (lf 131957436235950) (lf 1098969578946330662) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 963857191810515078) (lf 112163272884252) (lf 9002947938064399990804) (lf 963857191810515078)) (node (lf 135802102669463) (lf 16912449564) (lf 135802102669463) (lf 135802102669463)) (node (lf 2040033) (lf 9150548947436481200212) (lf 2040033) (lf 2040033)) (node (lf 134706483601589) (lf 1130533262801600592) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 6912663591) (lf 1135019267223158860) (lf 8781478931584518651940) (lf 6912663591)) (node (lf 4362575917) (lf 8264961094718503436332) (lf 4362575917) (lf 4362575917)) (node (lf 1892581) (lf 738675560435449868) (lf 1892581) (lf 1892581)) (node (lf 139104664527037) (lf 6493992579054663139336) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 7305703361494888349704) (lf 77978150488493595035746308)) (node (lf 7046750217) (lf 14362001443) (lf 9076734923155465437220) (lf 7046750217)) (node (lf 4228309023) (lf 8855392013067104190508) (lf 4228309023) (lf 4228309023)) (node (lf 7315693637) (lf 1130537656284774412) (lf 7315693637) (lf 7315693637))) (node (node (lf 1006739467) (lf 3359035) (lf 9076536751577721241612) (lf 1006739467)) (node (lf 91277957943850287122169894) (lf 1008905279020367888) (lf 8560226100085774745656) (lf 91277957943850287122169894)) (node (lf 1712265) (lf 105565196386356) (lf 1712265) (lf 1712265)) (node (lf 62129722466349) (lf 1130534358420930582) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10035389090457605750792) (lf 3244399) (lf 8560081961807954444302) (lf 10035389090457605750792)) (node (lf 64324987412517) (lf 954862082686615580) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948557) (lf 123158187999296) (lf 16174948557) (lf 16174948557)) (node (lf 7584161841) (lf 1130537658700693552) (lf 7584161841) (lf 7584161841))) (node (node (lf 51129237020685) (lf 107213927071788) (lf 6789194535126662774806) (lf 51129237020685)) (node (lf 8120639543) (lf 7084369466302363254814) (lf 8120639543) (lf 8120639543)) (node (lf 2056395) (lf 9298276029010826690656) (lf 2056395) (lf 2056395)) (node (lf 13798705064517816729654) (lf 1130538762373087342) (lf 13798705064517816729654) (lf 13798705064517816729654)))) (node (node (node (lf 1089541) (lf 3408145) (lf 7674728314962298044424) (lf 1089541)) (node (lf 7181033515) (lf 16644595832) (lf 7674674288259443916838) (lf 7181033515)) (node (lf 12953559217) (lf 8264952088618760306734) (lf 12953559217) (lf 12953559217)) (node (lf 7449944167) (lf 936833944174329870) (lf 7449944167) (lf 7449944167))) (node (node (lf 42334217805837) (lf 3227975) (lf 8707691942095406694412) (lf 42334217805837)) (node (lf 131403384938639) (lf 12885426192) (lf 8781695123058330501190) (lf 131403384938639)) (node (lf 100344827939109294114947140) (lf 9298167918430513791028) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057823917) (lf 936838887815544859) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 46731190509587) (lf 3416479) (lf 9076842997451894620174) (lf 46731190509587)) (node (lf 101716973625493) (lf 12885426204) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308438262509879364) (lf 8265105227498765598796) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8892402629997261095088) (lf 1130537659237564472) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 15101075615) (lf 107214061289518) (lf 9076734915458884042774) (lf 15101075615)) (node (lf 136352328261812) (lf 10603839518) (lf 136352328261812) (lf 136352328261812)) (node (lf 14832804045) (lf 1130493675550572552) (lf 14832804045) (lf 14832804045)) (node (lf 66528440393785) (lf 6051171642093026263048) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 11074183301) (lf 3522845) (lf 9076897037348888281096) (lf 11074183301)) (node (lf 90673421238057828838834188) (lf 229392) (lf 7305739412282139934768) (lf 90673421238057828838834188)) (node (lf 97926681115943859833552900) (lf 8265060175009817395246) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781959) (lf 828747553519894548) (lf 16577781959) (lf 16577781959))) (node (node (lf 43431850270727) (lf 3342673) (lf 6493920524759159963662) (lf 43431850270727)) (node (lf 62125695688721) (lf 1117010363385823248) (lf 62125695688721) (lf 62125695688721)) (node (lf 8117504253868195217548) (lf 8265096208204882935862) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856929839) (lf 882796796832153638) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 3691241495) (lf 13086867472) (lf 6789194534027151147028) (lf 3691241495)) (node (lf 93696104730989123407855654) (lf 1135023662652096540) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16577650887) (lf 1080981565829988430) (lf 16577650887) (lf 16577650887)) (node (lf 68727329415221) (lf 1130517868967493702) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 88255274414894044026257412) (lf 1080971125838446656) (lf 7231916400593078714404) (lf 88255274414894044026257412)) (node (lf 1564843) (lf 783720898397323308) (lf 1564843) (lf 1564843)) (node (lf 1843409) (lf 1130533257969762312) (lf 1843409) (lf 1843409)) (node (lf 16712114361) (lf 8707529810309797806088) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 10134560903) (lf 3440941) (lf 6051207673089068548108) (lf 10134560903)) (node (lf 130303739076749) (lf 1008900880973791248) (lf 8707908134668730171440) (lf 130303739076749)) (node (lf 1035945575395639430) (lf 123156980039726) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925227) (lf 1130493676490096662) (lf 1925227) (lf 1925227))) (node (node (lf 95668115988618) (lf 3440993) (lf 7231862345302922264590) (lf 95668115988618)) (node (lf 1080969475564880044) (lf 819749693805658140) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1712209) (lf 9298077853035035983936) (lf 1712209) (lf 1712209)) (node (lf 7584211053) (lf 828759092217905179) (lf 7584211053) (lf 7584211053))) (node (node (lf 1543675913) (lf 138551552344092) (lf 9076861015148939018260) (lf 1543675913)) (node (lf 135802505322663) (lf 8855211861385427648542) (lf 135802505322663) (lf 135802505322663)) (node (lf 761931) (lf 9298167936022699835476) (lf 761931) (lf 761931)) (node (lf 136905641205941) (lf 1130537660848177232) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 127005875364007) (lf 13691805772) (lf 7674728330355460833316) (lf 127005875364007)) (node (lf 4094074909) (lf 7896071249239915102252) (lf 4094074909) (lf 4094074909)) (node (lf 1876131) (lf 792718755963994124) (lf 1876131) (lf 1876131)) (node (lf 1139548160517701820) (lf 8560027915313891016712) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 8781442887394336833544) (lf 1335429)) (node (lf 3825508361) (lf 15033720928) (lf 9076843009546522525732) (lf 3825508361)) (node (lf 12953575583) (lf 117659287601196) (lf 12953575583) (lf 12953575583)) (node (lf 15906709733) (lf 738675560569667598) (lf 15906709733) (lf 15906709733))) (node (node (lf 13624254603) (lf 3350935) (lf 6789194529629104635916) (lf 13624254603)) (node (lf 131403519221931) (lf 918834384642424848) (lf 8707908139066776682552) (lf 131403519221931)) (node (lf 1663051) (lf 112162266251316) (lf 1663051) (lf 1663051)) (node (lf 110016824881924623630630956) (lf 747687708499165220) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 3422724115) (lf 3539313) (lf 7305739393590442262542) (lf 3422724115)) (node (lf 93091568025198314593337380) (lf 1116991671687872540) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839167571) (lf 9298276011418640646208) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107241) (lf 1130511270958104632) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10478164998020038606860) (lf 1080958479508570156) (lf 7231952421693516349462) (lf 10478164998020038606860)) (node (lf 466997) (lf 9150404802561591132190) (lf 466997) (lf 466997)) (node (lf 6510321749) (lf 136355548954736) (lf 6510321749) (lf 6510321749)) (node (lf 136905775308983) (lf 5534653800828964536328) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 1409392645) (lf 3522833) (lf 8560181037701221892104) (lf 1409392645)) (node (lf 11745452171) (lf 86863432089616) (lf 9002839861568947552294) (lf 11745452171)) (node (lf 581699) (lf 8264961095818015064110) (lf 581699) (lf 581699)) (node (lf 7986864231) (lf 1062934733740933134) (lf 7986864231) (lf 7986864231))) (node (node (lf 81000834017453136398098436) (lf 3375437) (lf 8560172032700990390284) (lf 81000834017453136398098436)) (node (lf 8781442908838841073806) (lf 1080976068271767568) (lf 9076843033735778336848) (lf 8781442908838841073806)) (node (lf 130306155323595) (lf 136351522422836) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127590605) (lf 1044925283906158628) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5704687637) (lf 3383707) (lf 7674521155976508391444) (lf 5704687637)) (node (lf 134702322458773) (lf 1008918473160097820) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544308438262509764628) (lf 9298167931624653324364) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1990771) (lf 936856485035114564) (lf 1990771) (lf 1990771))) (node (node (lf 15033958558) (lf 918841538447507508) (lf 9076870023447705403414) (lf 15033958558)) (node (lf 1007677) (lf 8855401012569777553438) (lf 1007677) (lf 1007677)) (node (lf 6510338135) (lf 1130500272620437512) (lf 6510338135) (lf 6510338135)) (node (lf 8121131113) (lf 7305550239107557474312) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 1105927) (lf 3473695) (lf 6789041407241773760524) (lf 1105927)) (node (lf 130304007577771) (lf 864777994168942608) (lf 8781478938181588418608) (lf 130304007577771)) (node (lf 8412670172895966150788) (lf 1008901980485697582) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1908841) (lf 1130512368053829652) (lf 1908841) (lf 1908841))) (node (node (lf 25840603750411) (lf 3359063) (lf 8781316789903305113614) (lf 25840603750411)) (node (lf 35737416605713) (lf 1135039055815114768) (lf 35737416605713) (lf 35737416605713)) (node (lf 8707854109071898083468) (lf 8855446061760190873654) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13503521126143666995246) (lf 936839992360697894) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 47832447049751) (lf 1335312) (lf 7231952420594004721684) (lf 47832447049751)) (node (lf 101717107957927) (lf 1117015860944044060) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101255893) (lf 1117015860944044110) (lf 15101255893) (lf 15101255893)) (node (lf 68727329300533) (lf 1130533262130511942) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 125906229436549) (lf 13087801408) (lf 8707655926492527198244) (lf 125906229436549)) (node (lf 1466523) (lf 95669054717996) (lf 1466523) (lf 1466523)) (node (lf 827459) (lf 1130537656016338952) (lf 827459) (lf 827459)) (node (lf 2072827) (lf 6789077433839769534472) (lf 2072827) (lf 2072827)))) (node (node (node (lf 11208351879) (lf 3408175) (lf 8707538819708075819020) (lf 11208351879)) (node (lf 8707709976289488486540) (lf 11543085072) (lf 8781713125362212110384) (lf 8707709976289488486540)) (node (lf 1712327) (lf 9298276001523035996206) (lf 1712327) (lf 1712327)) (node (lf 15906726059) (lf 828747553654112278) (lf 15906726059) (lf 15906726059))) (node (node (lf 26939175854093) (lf 3162467) (lf 8707601871202370748430) (lf 26939175854093)) (node (lf 1466419) (lf 1080958476085461020) (lf 1466419) (lf 1466419)) (node (lf 53331750412305) (lf 1116998268757852224) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856913489) (lf 1130511270421233712) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1261038683465875464) (lf 774708756708950046) (lf 6493992586751244533782) (lf 1261038683465875464)) (node (lf 9076653869361651925142) (lf 6641611579735509680158) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608356753915930) (lf 131955623329876) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9298276040563618513108) (lf 1130533264412213352) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1035923583015338118) (lf 131948912164899) (lf 9002893903664964468772) (lf 1035923583015338118)) (node (lf 8389107741) (lf 9298023798844391161900) (lf 8389107741) (lf 8389107741)) (node (lf 1892515) (lf 882790748511567884) (lf 1892515) (lf 1892515)) (node (lf 8389599297) (lf 9076536749378697986056) (lf 8389599297) (lf 8389599297))))) (node (node (node (node (lf 1335431) (lf 3358987) (lf 7305739390291907379208) (lf 1335431)) (node (lf 7046897713) (lf 1135039058432458864) (lf 7305703377987562766374) (lf 7046897713)) (node (lf 1581121) (lf 123156845821996) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 792718756098211854) (lf 16443613413) (lf 16443613413))) (node (node (lf 7453250302387237781643) (lf 3178821) (lf 8707655913298387664908) (lf 7453250302387237781643)) (node (lf 105015240155279) (lf 1135007169977434128) (lf 9003083065844430651448) (lf 105015240155279)) (node (lf 13758980235) (lf 7896161325630509187124) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091627) (lf 828752501791981604) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14161191059) (lf 3162487) (lf 9002839848374808018958) (lf 14161191059)) (node (lf 101716973740181) (lf 1008906378532012060) (lf 101716973740181) (lf 101716973740181)) (node (lf 16309215443) (lf 1080976068271784012) (lf 16309215443) (lf 16309215443)) (node (lf 132507192074417) (lf 1130517868027969592) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10551960965571011592206) (lf 1135014320024813612) (lf 8707691947592964833302) (lf 10551960965571011592206)) (node (lf 991289) (lf 9150503881753393463326) (lf 991289) (lf 991289)) (node (lf 6241820749) (lf 1130480481410842632) (lf 6241820749) (lf 6241820749)) (node (lf 1117028513516142774) (lf 6789032397843495747592) (lf 1117028513516142774) (lf 1117028513516142774)))) (node (node (node (lf 4630814725) (lf 3424537) (lf 8781587002582412951560) (lf 4630814725)) (node (lf 26941055082509) (lf 105557411463184) (lf 8560226090190170095654) (lf 26941055082509)) (node (lf 1630403) (lf 864786791201767470) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 1130537656418992142) (lf 6912794663) (lf 6912794663))) (node (node (lf 112159649513604) (lf 3490125) (lf 8707800028486463782924) (lf 112159649513604)) (node (lf 1450033) (lf 117653516173328) (lf 8781713156148537688168) (lf 1450033)) (node (lf 130306155323589) (lf 9150449851752004452406) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298240007368016167116) (lf 1071946881670430756) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 116558232961156) (lf 107213926793232) (lf 6789140490831622602772) (lf 116558232961156)) (node (lf 9002839869819446395028) (lf 13690830876) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002017000365523092) (lf 131955086458956) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662515) (lf 1062957274601717828) (lf 16443662515) (lf 16443662515))) (node (node (lf 1351843) (lf 12080144436) (lf 7231871364596804927524) (lf 1351843)) (node (lf 417835) (lf 9150666011339979096094) (lf 417835) (lf 417835)) (node (lf 6376054815) (lf 1130511267736879112) (lf 6376054815) (lf 6376054815)) (node (lf 136905775554793) (lf 9002650693891923230728) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 4764803079) (lf 3162407) (lf 9076437672385918910476) (lf 4764803079)) (node (lf 103915728511141) (lf 1116979577059786768) (lf 8707746005082144538672) (lf 103915728511141)) (node (lf 12027736550504854511682) (lf 11677581358) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136905372803303) (lf 1130531059751780372) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 81605370651179753903570950) (lf 3539287) (lf 6493929531958414721038) (lf 81605370651179753903570950)) (node (lf 7583703057) (lf 16912449552) (lf 7583703057) (lf 7583703057)) (node (lf 44535523106831) (lf 9150666024534118629430) (lf 44535523106831) (lf 44535523106831)) (node (lf 131957436268774) (lf 1062940781927301158) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 100615985488007) (lf 107213926793244) (lf 8707691946493453205524) (lf 100615985488007)) (node (lf 105015777091735) (lf 1135039055815114780) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711950551) (lf 16107044942) (lf 16711950551) (lf 16711950551)) (node (lf 112434528969722038816768052) (lf 1130538759688732742) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1026919682161262724) (lf 963882483530252364) (lf 7305739405685070168100) (lf 1026919682161262724)) (node (lf 2056347) (lf 8264952087519248678956) (lf 2056347) (lf 2056347)) (node (lf 942187) (lf 1130481581190922252) (lf 942187) (lf 942187)) (node (lf 8389566573) (lf 8707538817509052563464) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 13356032135) (lf 3244337) (lf 6789140486433576091660) (lf 13356032135)) (node (lf 26941189316623) (lf 954858784151683088) (lf 7674728341350577111096) (lf 26941189316623)) (node (lf 15637995657) (lf 8264961099116549947444) (lf 15637995657) (lf 15637995657)) (node (lf 9224444023324234301610) (lf 891797948437413910) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 44533509398543) (lf 3342691) (lf 6789149494732342476814) (lf 44533509398543)) (node (lf 12282405043) (lf 864786790262095900) (lf 12282405043) (lf 12282405043)) (node (lf 62127843418129) (lf 8855392024062220468288) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856716849) (lf 1130517867491098672) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 153935386148872) (lf 783720896249823267) (lf 7674584207470803320854) (lf 153935386148872)) (node (lf 1515577) (lf 9150368773764572102686) (lf 1515577) (lf 1515577)) (node (lf 2056413) (lf 8855446079352376918102) (lf 2056413) (lf 2056413)) (node (lf 9298276040562678857908) (lf 1130538761970434152) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 3825524773) (lf 639043) (lf 8707755005684329529380) (lf 3825524773)) (node (lf 12685058221) (lf 7896125292435443646508) (lf 12685058221) (lf 12685058221)) (node (lf 1990851) (lf 936833944040112140) (lf 1990851) (lf 1990851)) (node (lf 8121098337) (lf 7674593206973476683784) (lf 8121098337) (lf 8121098337)))))) (node (node (node (node (node (lf 286725) (lf 3162371) (lf 9076545756577952743432) (lf 286725)) (node (lf 7046832167) (lf 14227767363) (lf 8707800041680603316260) (lf 7046832167)) (node (lf 4362592303) (lf 1008900880974069804) (lf 4362592303) (lf 4362592303)) (node (lf 7852597349) (lf 1130533258238197772) (lf 7852597349) (lf 7852597349))) (node (node (lf 139273) (lf 3506485) (lf 8707601870102859120652) (lf 139273)) (node (lf 34637770711055) (lf 11677319184) (lf 8707755016679445807160) (lf 34637770711055)) (node (lf 1613961) (lf 8265006135112823734324) (lf 1613961) (lf 1613961)) (node (lf 59930564993069) (lf 1062934734277804054) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 10035244958226898321416) (lf 3244397) (lf 7231916388498450808846) (lf 10035244958226898321416)) (node (lf 16308920467) (lf 11677319196) (lf 16308920467) (lf 16308920467)) (node (lf 12396716473473078771728) (lf 8855446067257749012544) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7584194609) (lf 1071953478740197424) (lf 7584194609) (lf 7584194609))) (node (node (lf 1269907) (lf 918828892922937388) (lf 6789149499130388987926) (lf 1269907)) (node (lf 4362543159) (lf 9150395795362336374814) (lf 4362543159) (lf 4362543159)) (node (lf 1728715) (lf 9150666047623862812768) (lf 1728715) (lf 1728715)) (node (lf 13798705064518622167094) (lf 1108015261108060268) (lf 13798705064518622167094) (lf 13798705064518622167094)))) (node (node (node (lf 1335443) (lf 3244303) (lf 9002839845076273135624) (lf 1335443)) (node (lf 1400875) (lf 1135043456478969976) (lf 9002803832771928522790) (lf 1400875)) (node (lf 12953575601) (lf 136350985551916) (lf 12953575601) (lf 12953575601)) (node (lf 15369543845) (lf 1130511268139532302) (lf 15369543845) (lf 15369543845))) (node (node (lf 24740957921293) (lf 3342661) (lf 7305739392490930634764) (lf 24740957921293)) (node (lf 131403384971407) (lf 1080969471201902608) (lf 8781695121958818873412) (lf 131403384971407)) (node (lf 44535388872717) (lf 117659824472116) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307900154029) (lf 891802896575283236) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1220629) (lf 3187075) (lf 9002947934765865107470) (lf 1220629)) (node (lf 103916265447589) (lf 1080969471201902620) (lf 103916265447589) (lf 103916265447589)) (node (lf 46734814781461) (lf 9150539935839179931724) (lf 46734814781461) (lf 46734814781461)) (node (lf 132506789224625) (lf 1071957876786708536) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12819095695) (lf 918829986596020270) (lf 9076680872263355498518) (lf 12819095695)) (node (lf 105565532897460) (lf 1080950779504345118) (lf 105565532897460) (lf 105565532897460)) (node (lf 8389369885) (lf 698140414741495816) (lf 8389369885) (lf 8389369885)) (node (lf 2039929) (lf 9076428662987640897544) (lf 2039929) (lf 2039929)))) (node (node (node (lf 10000375941) (lf 3440925) (lf 9003056017858387312648) (lf 10000375941)) (node (lf 90673421238059478307651620) (lf 131948911755280) (lf 9003056034351061729318) (lf 90673421238059478307651620)) (node (lf 11953868503918561476612) (lf 9298023799943902789678) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16577847527) (lf 1130494775867523092) (lf 16577847527) (lf 16577847527))) (node (node (lf 1171471) (lf 3178833) (lf 9076861010750892507148) (lf 1171471)) (node (lf 3288719377) (lf 1135023662652096528) (lf 3288719377) (lf 3288719377)) (node (lf 130305886822541) (lf 1008906378532208694) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007367613317292) (lf 828753594659684379) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 2080563219) (lf 112161125400592) (lf 9002749779680795328532) (lf 2080563219)) (node (lf 30239992635415) (lf 1008922871206674460) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104422856248672278) (lf 1117009263874179150) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2007157) (lf 1107993270875504708) (lf 2007157) (lf 2007157))) (node (node (lf 3557138469) (lf 13087719478) (lf 9002758795676143108132) (lf 3557138469)) (node (lf 1548443) (lf 138549069316126) (lf 1548443) (lf 1548443)) (node (lf 1585320401457348688) (lf 1044920334828765192) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 16712130745) (lf 6493920521460625080328) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 4764917767) (lf 3457321) (lf 7674512144379207122956) (lf 4764917767)) (node (lf 130304007577741) (lf 918828887084204048) (lf 8707800048277673082928) (lf 130304007577741)) (node (lf 15503909063) (lf 8855446057362144362542) (lf 15503909063) (lf 15503909063)) (node (lf 16712016101) (lf 1130537656821645332) (lf 16712016101) (lf 16712016101))) (node (node (lf 783713206178758790) (lf 3318163) (lf 6125057700878335901710) (lf 783713206178758790)) (node (lf 132504104607919) (lf 1080950779503951900) (lf 132504104607919) (lf 132504104607919)) (node (lf 100949364644900102929465414) (lf 138550679928886) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 131407344877742) (lf 1130537658029604902) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 963870386419851410) (lf 116553870237724) (lf 8781695095570539806740) (lf 963870386419851410)) (node (lf 100617327796375) (lf 7527046288075924013086) (lf 100617327796375) (lf 100617327796375)) (node (lf 136354475983060) (lf 117661971955796) (lf 136354475983060) (lf 136354475983060)) (node (lf 139104933028069) (lf 1071971070926241872) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 30239724199943) (lf 1135019269370642508) (lf 9002839860469435924516) (lf 30239724199943)) (node (lf 4362575901) (lf 9150404810258172526636) (lf 4362575901) (lf 4362575901)) (node (lf 1925349) (lf 1130493675819008012) (lf 1925349) (lf 1925349)) (node (lf 1139548161054703836) (lf 6789140484234552836104) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 1106053) (lf 3293443) (lf 7674638242969750470664) (lf 1106053)) (node (lf 3825606693) (lf 14362001475) (lf 8707908128071660404772) (lf 3825606693)) (node (lf 4228243487) (lf 9298113870836938735660) (lf 4228243487) (lf 4228243487)) (node (lf 7852564549) (lf 1130538755796418572) (lf 7852564549) (lf 7852564549))) (node (node (lf 80396297311661228071944203) (lf 3391803) (lf 6494001588452941152268) (lf 80396297311661228071944203)) (node (lf 91277957943850287122169870) (lf 1116991671687872528) (lf 8707800052675719594040) (lf 91277957943850287122169870)) (node (lf 15638077577) (lf 7822338320538517733428) (lf 15638077577) (lf 15638077577)) (node (lf 68726792429613) (lf 1098963531296833558) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10035389090457605734408) (lf 3285391) (lf 8781442890692871716878) (lf 10035389090457605734408)) (node (lf 64325255864357) (lf 963869282075574300) (lf 64325255864357) (lf 64325255864357)) (node (lf 132506252353741) (lf 9150666030031676768320) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129454063665) (lf 1107982275759226928) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10478020865789331144716) (lf 954870334929666092) (lf 7674638250666331865110) (lf 10478020865789331144716)) (node (lf 4362543157) (lf 819741998834958366) (lf 4362543157) (lf 4362543157)) (node (lf 1663131) (lf 136354475212896) (lf 1663131) (lf 1663131)) (node (lf 13798700558169410289718) (lf 1130538762775740532) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 872488965) (lf 3440913) (lf 8707745983091911983112) (lf 872488965)) (node (lf 11745468587) (lf 16912769148) (lf 8560118003799113007142) (lf 11745468587)) (node (lf 12953526449) (lf 9150395804158429397038) (lf 12953526449) (lf 12953526449)) (node (lf 7986815079) (lf 1130517865209397262) (lf 7986815079) (lf 7986815079))) (node (node (lf 80999653353768227677749252) (lf 3260743) (lf 8781478918390379118604) (lf 80999653353768227677749252)) (node (lf 131404458745999) (lf 112155421147152) (lf 9076861042636729712710) (lf 131404458745999)) (node (lf 100344237589254090412032012) (lf 123157382692916) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104396091597) (lf 936838892849070116) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 3557007381) (lf 3473789) (lf 9076861011850404134926) (lf 3557007381)) (node (lf 134702591025317) (lf 112155421147164) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544200348022960848916) (lf 8855401037858544992332) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1085498367919390896) (lf 1130538758749208632) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1573022) (lf 1135014320159031342) (lf 8781695096670051434518) (lf 1573022)) (node (lf 516157) (lf 9150539910550412492830) (lf 516157) (lf 516157)) (node (lf 16980353237) (lf 747682759421771784) (lf 16980353237) (lf 16980353237)) (node (lf 8121147497) (lf 6124958618387998687240) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 13221666949) (lf 3359007) (lf 5534662810227242549260) (lf 13221666949)) (node (lf 90673421238059478307602444) (lf 774706000279355408) (lf 7674674293757002055728) (lf 90673421238059478307602444)) (node (lf 15369609413) (lf 8855355985369596788782) (lf 15369609413) (lf 15369609413)) (node (lf 16577781927) (lf 1130504671472320532) (lf 16577781927) (lf 16577781927))) (node (node (lf 25840603766799) (lf 3391829) (lf 6789068429939049660430) (lf 25840603766799)) (node (lf 4362477613) (lf 14362001424) (lf 4362477613) (lf 4362477613)) (node (lf 8707800064226900869260) (lf 8855401025763917086774) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856700463) (lf 1130511269750145062) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 5838725143) (lf 123156241842192) (lf 7674638249566820237332) (lf 5838725143)) (node (lf 93696104730989123407855638) (lf 14227767324) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430036119) (lf 1117010363385823310) (lf 14430036119) (lf 14430036119)) (node (lf 68727597867093) (lf 1044943975603830854) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 99517413499013) (lf 1116999922857476160) (lf 7305703376888051138596) (lf 99517413499013)) (node (lf 1564827) (lf 8264925065921484406828) (lf 1564827) (lf 1564827)) (node (lf 843877) (lf 1071941932593037320) (lf 843877) (lf 843877)) (node (lf 16712016057) (lf 9002677715489687502856) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 11208302727) (lf 3457325) (lf 6789077436038792790028) (lf 11208302727)) (node (lf 6936768500368374268044) (lf 1080958476085461008) (lf 8781695110963702595632) (lf 6936768500368374268044)) (node (lf 1630405) (lf 9150666020136072118318) (lf 1630405) (lf 1630405)) (node (lf 7449976939) (lf 747682760361295894) (lf 7449976939) (lf 7449976939))) (node (node (lf 95668115988614) (lf 3473761) (lf 7305649321597894688782) (lf 95668115988614)) (node (lf 131953275027628) (lf 918828887084204060) (lf 131953275027628) (lf 131953275027628)) (node (lf 53331750412365) (lf 112163071557696) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856946257) (lf 828759098861748272) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3825393685) (lf 1335324) (lf 9003083046053221351444) (lf 3825393685)) (node (lf 135801968320663) (lf 9150359766565317345310) (lf 135801968320663) (lf 135801968320663)) (node (lf 778323) (lf 123159530176596) (lf 778323) (lf 778323)) (node (lf 136905641074869) (lf 1107999867945271376) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 127005875298439) (lf 116561319460942) (lf 8560172045895129923620) (lf 127005875298439)) (node (lf 8389107765) (lf 8265006130714777223212) (lf 8389107765) (lf 8389107765)) (node (lf 1925351) (lf 1130500272888872972) (lf 1925351) (lf 1925351)) (node (lf 9335178535360133824700) (lf 8707601867903835865096) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 9002803816279254106120) (lf 1597573)) (node (lf 7046897701) (lf 15033172035) (lf 9076861023945032040484) (lf 7046897701)) (node (lf 12819292335) (lf 8855446056262632734764) (lf 12819292335) (lf 12819292335)) (node (lf 16443580645) (lf 1130493675953225742) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476787339) (lf 3408193) (lf 7305703363693911605260) (lf 11476787339)) (node (lf 105015240155303) (lf 100060793061392) (lf 8781695115361749106744) (lf 105015240155303)) (node (lf 5302231115) (lf 1008905279020580916) (lf 5302231115) (lf 5302231115)) (node (lf 110016382146554406048989228) (lf 1130494776941264932) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5570207763) (lf 3195253) (lf 7674674275065304383502) (lf 5570207763)) (node (lf 93091568025198314593337364) (lf 1135006070465789980) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5704933395) (lf 136352327729216) (lf 5704933395) (lf 5704933395)) (node (lf 132507192107217) (lf 891813891691561016) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 85837127663780156267462668) (lf 1080971124496269356) (lf 7305739397988488773654) (lf 85837127663780156267462668)) (node (lf 8120639541) (lf 100066161770526) (lf 8120639541) (lf 8120639541)) (node (lf 6510321741) (lf 138554572243056) (lf 6510321741) (lf 6510321741)) (node (lf 135805995245751) (lf 6051162634893771505672) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 2483134469) (lf 3277079) (lf 8781541966586139164680) (lf 2483134469)) (node (lf 15772016811) (lf 95660598853648) (lf 8560172046994641551398) (lf 15772016811)) (node (lf 614467) (lf 9150404811357684154414) (lf 614467) (lf 614467)) (node (lf 7449927751) (lf 1130533258372415502) (lf 7449927751) (lf 7449927751))) (node (node (lf 112711552835723) (lf 3391821) (lf 9076680866765797359628) (lf 112711552835723)) (node (lf 8781505959783715651726) (lf 1117004865827602448) (lf 8781713142954398154832) (lf 8781505959783715651726)) (node (lf 130305886871749) (lf 138550545711156) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590573) (lf 1130531060825522212) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 46732801187861) (lf 3211649) (lf 8707538824106122330132) (lf 46732801187861)) (node (lf 6936804533563976614036) (lf 1080976068271767580) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443416773) (lf 123158993305676) (lf 16443416773) (lf 16443416773)) (node (lf 7986913395) (lf 1130517868833275972) (lf 7986913395) (lf 7986913395))) (node (node (lf 1835200) (lf 1008905279020367907) (lf 9076897045045469675542) (lf 1835200)) (node (lf 516147) (lf 9150548917749667250206) (lf 516147) (lf 516147)) (node (lf 6510338127) (lf 828747552714588168) (lf 6510338127) (lf 6510338127)) (node (lf 8121131065) (lf 7674485120582419595272) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 1006706695) (lf 3490079) (lf 7674485122781442850828) (lf 1006706695)) (node (lf 95119232770189) (lf 918821190502694928) (lf 9002839867066505691184) (lf 95119232770189)) (node (lf 1630279) (lf 1080959575597367342) (lf 1630279) (lf 1630279)) (node (lf 8121032805) (lf 936833944576983060) (lf 8121032805) (lf 8121032805))) (node (node (lf 43433863536651) (lf 3408215) (lf 9002677718788222386190) (lf 43433863536651)) (node (lf 62125695672337) (lf 16107044880) (lf 62125695672337) (lf 62125695672337)) (node (lf 61028331806795) (lf 9150593966940080570422) (lf 61028331806795) (lf 61028331806795)) (node (lf 110620845065368920025317422) (lf 1130517866820010022) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 84023517546408279781031942) (lf 548880) (lf 7305739396888977145876) (lf 84023517546408279781031942)) (node (lf 101717107957911) (lf 1135030259721961500) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761493) (lf 15033172046) (lf 1761493) (lf 1761493)) (node (lf 68727329169461) (lf 1071965573368102982) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 810742502000967812) (lf 112155421147171) (lf 8781442902787499622436) (lf 810742502000967812)) (node (lf 2056371) (lf 7084360466799689891884) (lf 2056371) (lf 2056371)) (node (lf 827427) (lf 1107970729612066824) (lf 827427) (lf 827427)) (node (lf 2056435) (lf 7305586267904576503816) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13355835527) (lf 3457327) (lf 9076473701182937939980) (lf 13355835527)) (node (lf 8707709974640019669132) (lf 864786790262095888) (lf 9003074054247129382960) (lf 8707709974640019669132)) (node (lf 14027382921) (lf 136351119769646) (lf 14027382921) (lf 14027382921)) (node (lf 16040943819) (lf 1130504671606538262) (lf 16040943819) (lf 16040943819))) (node (node (lf 44531361898509) (lf 3195235) (lf 8781388847497343172622) (lf 44531361898509)) (node (lf 3691421747) (lf 1116987273641295900) (lf 3691421747) (lf 3691421747)) (node (lf 62127843434513) (lf 1135012667535769664) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856913457) (lf 891809493645049904) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 153933104447496) (lf 878296495940796446) (lf 6789140491931134230550) (lf 153933104447496)) (node (lf 9076626847213796245654) (lf 783713201815928862) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827037) (lf 9298276022413756923988) (lf 1827037) (lf 1827037)) (node (lf 9298276040563618513076) (lf 1071984265065775208) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1035927981061849222) (lf 131954482479182) (lf 9076680879959936892964) (lf 1035927981061849222)) (node (lf 12953559221) (lf 105564659515436) (lf 12953559221) (lf 12953559221)) (node (lf 1990891) (lf 1130511268005314572) (lf 1990891) (lf 1990891)) (node (lf 8389533793) (lf 6494001586253917896712) (lf 8389533793) (lf 8389533793))))) (node (node (node (node (lf 1597575) (lf 3195149) (lf 7674674271766769500168) (lf 1597575)) (node (lf 7046832137) (lf 16107044899) (lf 7674638259462424887334) (lf 7046832137)) (node (lf 4362543153) (lf 9150666019036560490540) (lf 4362543153) (lf 4362543153)) (node (lf 15906676933) (lf 1130500273023090702) (lf 15906676933) (lf 15906676933))) (node (node (lf 1155085) (lf 3195205) (lf 8781442889593360089100) (lf 1155085)) (node (lf 131404458762415) (lf 12214255632) (lf 9076870042139403075640) (lf 131404458762415)) (node (lf 1053954476615417994) (lf 8265096207105371308084) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132507057873101) (lf 1130504672546062372) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12013723795) (lf 3211639) (lf 9076626824669780443150) (lf 12013723795)) (node (lf 134702591025331) (lf 12214255644) (lf 134702591025331) (lf 134702591025331)) (node (lf 14430134419) (lf 1117004865827618892) (lf 14430134419) (lf 14430134419)) (node (lf 132507191877809) (lf 1044936279022436408) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10551960982613777399830) (lf 11544059948) (lf 8781478923887937257494) (lf 10551960982613777399830)) (node (lf 106115288719541) (lf 9298077834343338311710) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389369941) (lf 698136016694919176) (lf 8389369941) (lf 8389369941)) (node (lf 1117028513516011702) (lf 7231754255613330292744) (lf 1117028513516011702) (lf 1117028513516011702)))) (node (node (node (lf 9463472261) (lf 3473689) (lf 9002947931467330224136) (lf 9463472261)) (node (lf 59926672416805) (lf 112155286536208) (lf 8781587019075087368230) (lf 59926672416805)) (node (lf 1663171) (lf 7822284274044454305838) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 1130538755930636302) (lf 16040927463) (lf 16040927463))) (node (node (lf 918828891447050372) (lf 3539277) (lf 9002947933666353479692) (lf 918828891447050372)) (node (lf 3288719405) (lf 136347495546896) (lf 9076861061328427384936) (lf 3288719405)) (node (lf 114912724033677) (lf 105565330604086) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298240007368016167084) (lf 1130534359360454692) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 116560313360530) (lf 95668450738192) (lf 7231862348601457147924) (lf 116560313360530)) (node (lf 9002857884217955877012) (lf 123151745400860) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 9298276018015710412876) (lf 1761367) (lf 1761367)) (node (lf 16577880275) (lf 1130533261996294212) (lf 16577880275) (lf 16577880275))) (node (node (lf 1368227) (lf 13087703092) (lf 7305658340891777351716) (lf 1368227)) (node (lf 94905178124558540946620442) (lf 9298239963929923944478) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6375989279) (lf 891797947497889800) (lf 6375989279) (lf 6375989279)) (node (lf 16712130805) (lf 9076437670186895654920) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 1543626759) (lf 3211559) (lf 5534689831825006821388) (lf 1543626759)) (node (lf 97318390243469) (lf 1134993975837704208) (lf 8781532981377116962864) (lf 97318390243469)) (node (lf 12027664488512300269574) (lf 8265096203806836424750) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175145191) (lf 1062934734143586324) (lf 16175145191) (lf 16175145191))) (node (node (lf 81605370723237347941498886) (lf 3359067) (lf 6789077437138304417806) (lf 81605370723237347941498886)) (node (lf 62126769446929) (lf 774706000279355420) (lf 62126769446929) (lf 62126769446929)) (node (lf 52232238784527) (lf 9298239977124063477814) (lf 52232238784527) (lf 52232238784527)) (node (lf 1080995317913796782) (lf 1130533259983028262) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118208171532423) (lf 107214463729692) (lf 8781478922788425629716) (lf 118208171532423)) (node (lf 135802505339063) (lf 16107044892) (lf 135802505339063) (lf 135802505339063)) (node (lf 2040023) (lf 16643981390) (lf 2040023) (lf 2040023)) (node (lf 139104933028083) (lf 1044949473161969744) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 8412526040113556504708) (lf 1080976068271767587) (lf 7674674287159932289060) (lf 8412526040113556504708)) (node (lf 9224227824150015983770) (lf 9297969755648862617644) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 942147) (lf 698139315498287116) (lf 942147) (lf 942147)) (node (lf 8389501021) (lf 8781325793804024987656) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 7305658333200028598407) (lf 3309873) (lf 7231862344203410636812) (lf 7305658333200028598407)) (node (lf 61026184060967) (lf 1008901980485435408) (lf 8707746009480191049784) (lf 61026184060967)) (node (lf 1712325) (lf 9150404814656219037748) (lf 1712325) (lf 1712325)) (node (lf 1941613) (lf 936833944711200790) (lf 1941613) (lf 1941613))) (node (node (lf 26939175837705) (lf 3178857) (lf 7674593210272011567118) (lf 26939175837705)) (node (lf 12148170899) (lf 918829986595848220) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192721) (lf 9150539929242110165056) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584194665) (lf 1044931880975925296) (lf 7584194665) (lf 7584194665))) (node (node (lf 237595) (lf 783720904101576748) (lf 8560027923010472411158) (lf 237595)) (node (lf 3825655861) (lf 9297942726354516951070) (lf 3825655861) (lf 3825655861)) (node (lf 1810587) (lf 123159664394326) (lf 1810587) (lf 1810587)) (node (lf 2023543) (lf 1071986464089030764) (lf 2023543) (lf 2023543))) (node (node (lf 2617548809) (lf 1597518) (lf 8781541981979301953572) (lf 2617548809)) (node (lf 16980091061) (lf 8265060173910305767468) (lf 16980091061) (lf 16980091061)) (node (lf 1990819) (lf 1130517865075179532) (lf 1990819) (lf 1990819)) (node (lf 8121098305) (lf 8560036922513145774088) (lf 8121098305) (lf 8121098305)))))))
set_option maxRecDepth 524288 in
private def p39525 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x249c4308807115207a4231827b029600349eb9392a85f03ac878530d8cd61ba438e8485241247b43ee866f09564c32a16c0470126094c05d54038bd21cd433585e30e3a500aa15c05d086a06fc322934703ee07d48be836306b648341bc88ab1252227c21a940702da450ca0794051d663abc22484a10956420c0238143027a4b4401080c2a85347e402e84350412086c8e091d1037e19140fa9401282609ec904866f0c6e1184a13c8b111ce244437686d6a84b185433554238ce21b02a10c27f0dad507e1b181f6a83b10cc019844aa8371c5431f86e0a8331c549905417906621423c6c23707bd1e263c685db0f11505639a873724161f2430b877aa827500414c920909ca43c29c9d39321e150463229346a81f149429c844b23d9503649688eb0b8d502e3229409837e07daa03c033280b12148f654038cde4822a00c29b26894ffe39b878aa7fb003c00d93fb8a7204f29fcd3ed27ef1ed490553f584c6094c1ef53f3a7c61e9c1b285510f3d4fc698188aaa7df05c48be53ed801e006c9f5c53b066205029f4c42f07554f9e4738860a7bf22c49ef865aa7cb160426553e38f5e48329f0c5f70dbd152e2fb86e68a93152c2a48590a7bf239c48153dda6de23fa365c6cb0da231ca9edc5f70ee9055e0ab81710332477c9ecc42f035d0de631d854308c50dde1bb83cb06f14f5e02f808d00194f563ba83010d8d4f4e4908826a7a3004c0078162a79f003c0b253cd8bfe17c414c807503e90d0639c87c10f410cf61a083c306794c0603e930097bf178c3c288f71252247a5ebcbdf19160fcc5eb4bdf87d20f8c1f28bde82d700fc0448019017d059e0b5801b02cd4f2e1c7909ea79318bc30387370cb623fc493891d0f0d4f1e0de804903ad427e1ce839919111df684d90990dea427a3bcc7570ea22d2a363c77d0bd21de2361c6c70bce1b0a9e2c50b0b521352497c92f10df244c43753c38ea21d4c68053c184520a3a9dfc62703bd4ef633886dea777024405d53b9882e0dc29dbc11902c94ed62f386dea76713dc06986cf22494ec627b84ff09fa346a9d7c0ab16694eb630f92f2a75704640a053a98122039a3d1c091017d1e7e3cf85f10f454e9e93392690dd649929acc41326b14e961388279046202f29d1c09101794e860c480bc922f24a448b539f812203a29cec31d02754e6e0e0823100554e6600e8600a72f18f49cac43508c14e4e04580eaa72310d403484629233243c48c538f85fa0f7a9c6c04f02794e2e0df864b0c014e2602d805d24754e1e09085490a454e1608d813aa707192c03781f4a70309f453d537fa6fe2a443a78a8aa6ff1d443a98ac690fb248443e537da6de231a9a0c01b26814dee3d58f70a6f308bc15848d1924a23429bbc6010fae1cfc2c853758c7e19aa9b9c1b925fe07329b8c4330891117621a845ca6df249c454536d8afe163c26653658fae4d929b5c31f07bd4da6219860908914d9e12a83dea6cb1cec2c853638ee61faa062c11902790306060801101894d860c0840d029a067a9afc181081e03640d0535d8cd24d6e2868732a6b308bc17182b6a6af16f40c0814f033a4d562a3881510a54d4e6c587f11b1d4d466868d8b0ff236429a7c5b10fd94d363ea87eb0fda1ce430e8600827f04fc0098142800b002c00284a701614d2e0de80430c4a0cbc0ee480d801a2034405534991da20f6492883ca68f06fc1b081f6a68b06fc32281f4a687185c3355341804203a299fc30507bd4cf617e83729673068c073802102c92bde55b8b3901562bda99dc299266d246e21d81bd00a200aa485c92712152046408891a9c7338ec71c8590a673239c4525337834603b299ac7390f414cce08d83dea647068c991409d83120272998c29705220f7a997c0a901562bd2996c09901d14cae316862f24f54ca6324865105654c9e61387f318514c962098430a64703a40108162a64319c436e531f8c9e07da0fcc1bf03f14c7608f8162a63704640b15319845e0ada98bc64d08db10f42365315887a194423653138b52142c266531187f210c2987c8a11043248441048c1926a2302986c44911b61a4a483c921120d4c2e2d484cca61316ac983c3ff260b1f543f653039252227a980c65103ed236e48389211141235649a88d4918720cc4754817902e230a435c92d10d5236644f880d126e201240ac81511b1222e46d88f111154bfe45288e710b54bf61fc92e4a5f7220c4928846a597178c965889ca5f3227c4948900a5ef06140c480e8a5eb4bb4979c6710d7d4bc611782b2a5df17c42fb86dca5db17942f386dc9263212c49852eb8c8e1e72974c3d305754b9e0e081c307bd206e2b6883509d2206c46252e5845e09d2971c49d0b214b863ea84010d761fba96fc01101d14b7603980e8a5b7205c418810a908b225c419c92d1089206640c8832a5b3225c440c92d11014b5e21f84410b214b5628a8546a5a70c6c47a52d185fa23d611783fd07bd1b960bf85a703251b8e493885c81df1b8c2f786e481db03b400c80ee9013202447a85e290ef244c43b4873926a21ca495c92d12554b3e03580e8909f24d4427485791e2215a966c3fd04e14b2e49388f49097206442552c982fe029c0ca810b18032114496882c956f2adc60080a914e12ade05380ad156d4b1e24d84ca9a734b1c69c84ef1ab14b1e27984f91a3d) (ReplayFast.packedGroup 6 0xbb23c3c349284d1a5625080bc8d031f7460142eda40a1a043c387cf05d918662f7866a85db48147f594070d021e1ca2791c123f218f434a820523a201cc87881bb00aa3acc757842f075a0eac17e834306ba0bb419483df0c3207a443188951166515c904871d052a0bc230cd1d1240a09ec14492090c7e1c7433c86e085db18f40dd843522860bb40f4885f10c624a444a889f1166515c904863f0e3a19ac301861923da1e3c22542ed84f60a24904863f0e3a19ac176861707fa0cfa34acfeb22fa1e1c0b6914327da482ca03944f00fe47e48e0863d037610d402a820523a210bc1d58343261a118c45588b11252239c482886103d209ec17582f104761ba438e872324121a54903530d8f0e10bc8fc853f0a864c34906545f83760d0ca0a839f03d209ec17546958cde182c3ee8694a61b51841788723240e3abc759878707560baca0a908306b20eb432091f9086a517c9f6879b2416182c2f4930ca8c303940d7545f8c820bac1fe833f28bb1ce43cd478f8c32185c3c791eca89f513c7f5545989ca512ca2b544f80ea43c403c917d0f0e19148fc8055003a003c00d94070f9e05b48a193ed28b25174905843506860d8c906863b06f21cdca27545d886a3acc75783a9075607cc18e832908260f7c152920928ae516e4558929113e503c09e54598a7e150c90683630f3d1e1e2488feb23be1e1c03c82092381504e30a86710e2a1b02a07d413281d515e31b84e5272951560df9300a8a71e541bb545187f209ba340c6811fd61244902544f9162239c49187a90f1551369ca944b81be4f4c45654498c8219aaa23c3d3056151160208088a88719ac30082370db20adaa20c03f011150fe1e282b08d03021c34054279162509c3c5543d89ca1b5aa09c5390a76504c8f6543b8aa20d940b3543986ca0eaaa1bc42f285a06bc1d683ab083250d6194831d07bd50ae3378696a59719bc965541586b20d7c9fa540586860eaaa00c1a301d14fbe14c9344a7d317cc2fa802aa7cf4f9c458491d898a12e42c8478f8a56482a3c3d3ef23bd1a0690286810f0e180ca1591c1040a47443c7864308e219ac8f687230c1a481a3c7c91d285647048fc9405282a17c42fa85ef0c7e482410291d10412477ca028723241a016ca03848523da4fa4307920b0bae174c2e78eb31d5e0d0c3c7917d06ae0d74a1a81e910be218c4948895113e22cca00939507be13948789431852650c2a1aceb31d5e09ec14490f128620f7c132842905d950c612a80970471247648e9405a40e1834a02542b8c8a12148f6860d240e505423c91f8a827183c90554038e7a0f7a1b6c36906da0f7aa00c6030baa1f943bb877507fa149436184a1088d247e391866a8d0348143408787a8061f0c9068209043647048e881bf0c8a07dc0fa8343053243c402b9401241218d43d384790f9247e490584352826118439b88b10d97509c3c3468188f21a0448e91f9282a17c42f786450c7e1b2c8e046cd885e0bc2365c20523a208248ef93e90e4612148f694070376483431d805d086a18547598eaf06861b2c13d841703d2217c4318929112a227c459844906f212848be86c106ae09949b346cb868606ec904920d0c7610d4365920b0e6e1ea43c38c771b2a247c36688f7925223dc2f146cb868606ec31d805d086a1b2ca1588a5113a239c4938861115207a49cb84630d9e1e046ca542b9d663abc224844b0942149435e86c10ef61f9412a82fd06620f7c8a1835d02da45f2365c343037618ec21a8eb31d5e1e3c8be835706ba50a42508449114a2274473892711f622a42f186cb272d50a635e86c10fca4d9a3c7c63b086a0de42a188b10f1e509e4738922a82b2474906863b00ba10d430a866b0dd21c54391920923a2086c10291df23824d1c0df81f703ea45f41a1827b06f2150c45888e71222248c36a85dd0f1d247630a86410cd61c8c8e8821b040a477c8e083632811204640888a48fdb249c48e468188f2481c8fc86810fda19148e0820928071f3c8ef5393809e4eaa3f6c05d086a1f0c3e7920d23be18ec104821b238247440df81f5280209eca09920908c219bca13468791621b5c47389108d0347e4903942923be1a04903863f0cbe48243768ad68d03481ca1591c1040a47449f49207280e50ac8e0863d0376017421a8343272648343f685e70c32185c8f6920b0e6e1a0445288e711f621842f181e90cde1a1a340d20d24161cdc1a191c10c7a06ec21a9207089212ac84186810bc623dc494885f286a07a4343d20904f61c743704681a41648349038eb30cde1a04343868324121c743d48d93183e10043f447eda40e50ac8e09393241a0d0c31e81bb00ba10d4335871d090a48248f6866f0fda229444e889f11ce249c49488fb115250d4a0185e308c6420c3c084ab145a28a46a086010936133a3f6d2070cd61c74904866f285647049c9920d090a47b41a194070c7a06ec02e84350892112c2558525210650c48be9435125223dc2f187ed282a159c1cf8161036550d631e81bb10be07a413d828921e250ce04880ea8fdb481c335871d241219bc75994030bc61cdca0a920b06561dd42d587eca863150c21781b70ab62b3a9c9c343280e18f40dd805d086a3acc757836506b20d7c8be816d228610bc1d683310652482c1ef942d21064c3430c91ed09561124452889d11ce)) (q (ReplayFast.packedGroup 6 0x7dc8ef4357a8c602820fbc00b121e51ba0a5c041240d028600580a122fa07dc24391ed00da248c8a191f905da0224009814b0f8e1f342af920d2416174c0b4414b8016020405081f706fa05ec41c893511be17848e8842f1246450c8be848723da00ec96f82ed23f218c421a8eb31d5e3ac475683ab28720eb41ae8357241a4b44374865b120223fc4948927113e22a4225844908c611842948527092e15042ba40a19246450c0fb92df01420bb48fc863100163acc75786cb0226081c8e8842f07560eb4243834305fa47b401d814b0cb61ba4178841725a1052e0dd82ed23f218c421a800b120223fc494892710162174454800d03d2118413d878505da47e4318800b0112004401f9083029650ba968c2f111ea0bca491c00b0082248c8be920780da0222491c00b03ee17848e8848723da248c03590f123f2028436592df03760bb43188eb31d5e10bca1b83ab075a420c01c814b0cb61ba47f5c2f105e629c620b92d092475114005414b886a240447f8929124e202c45493d70296118a2f0c0a10b67081c17641f785da028410591de825723c444940a1a382028409541a580de06fc9c1864b054a0aac0fb412b8016450c02080a580de0222050d1c105da47e431880a1014a22c4473890323820bb496f865b037e002c176870d0de64744904829b27050296005890f241a01bc17691f90c6210d423183790a7e45f41b085b28143002c03791df02de45f414b91df25be05bc8be800b00de0bb48fc8631086a48349038feb23a2121ca20808923da420c008802d034a14fc23188ab11620e241cc892911ce227c4058923089611243c5812b0bc20034052808d014229c48788aa905c6068c07352df80160bb4304848723d9481e8ef816f22fa47e4005920723a2121c8f6855f0349481e8ef8feb843a0bb2487c06f283d22be44a8862914b106c0da4837893a1342413c719240d07de0fb87e586aa0f7a3c4c06b0f0f022400880ea8f0b035c3c2431d80163acc75784a109560c74841478580d643c2365c2ed0c6210d43e387cd241a482c39b85430f0e0de22e9c3430e6e181c3188435007614ac22586cb114910a603684288b67002c214c1690026022218ed3f502d50a5e0df836f263d0696005806d0112004c00b9441210600ec17686090c6210d47598eaf02ca05a420c81a503460d9c8788297115622c449488e7113e240c224844b0cb6128425585250a561ba4903920b0c3a50a42fb86750ce64e1c1ef85910fca172c2d94297837e51aca2b81f50c9648220abd2df0111022e40688aa810b1efc99a400b85da3fac11091df00160174a3291f880173fac176822123be51a48e88eaf1d6608348e0800b00fa1944a3b8429260245f40b69143065204fc2b183ac8017022c8a182ed23f218c421a8feb010a14fc23188ad1242209c10691c1037e08848ef946923a2002c8be836100f24d1c98d81f10c96066413d8299241243c4272808701c1002e7f582ed0442477c045914323f218c421a80850a7e118c45888e7124608348e0946923a210bca3e920d28ce002c9f6920b0e6e1e12005cfeb05da08848ef820d238251a48e8842f28fa4834a33808723f218c421a80850a7e118c457890f106e22b449088271162239c4918903052e43c418e827b0536482427280df01c2002c0a68156863b3fac176822123be08348e0946923a210bca3e920d28ce06fc0f883430f110a5e0df829903e20bc41a186e90f16174c32d408b9fd60bb48fc8631086a021429f8463115a2484413820d238206fc11091df28d247447598eaf28ea45f41b08079268e07c4325827b052e0a6490490f109ca021c07080df0332022c04693d1263a0c72042c2ed1fd647e410691c1037e08848ef946923a202141b0807903ee07c4325829928d6482487888ad09ca2484413946923a20bb47f5820d238201e40df822123be0d840f8829921e20a5c13d8eb31d5e059c0b481990042004c08f80e101e60c7684193f5017502161768feb041a470418e800f003645f4a3a914323f210d411091df28d24744042842f28fa4834a2d8378a8fb0d8c3e383aaa81f06fc1b1864f03e50c768be91f9086a0bb47f5822123be08348e0941f241a0de44558929113e51d48a181bf28d2474432a8eb31d5e0214a07842f0926013c0a1947d03e20e9c18e9330a8fb0bb47f5820d23823abc759946923a208848ef9475228647e421a941f241a0de44558929113e0214a0786550a86202c0438493009e050ca3b864b241222b4490882706aa0d6c0f683df285a420ca3c90f109ca02344f8800d28f7051c06e5479812e03aaa3bc1bf03ee07d41aa933082870ca40a1547582da3faaa0fc1bf283d233e49688ce908b211421043418c9e0d8c1a04121a6ca16440908522a7c34f843cd54738866112aa18c675286151c61ff83dea8df519c906546d86c20eaaa35c299053643c4a2b9208a8d33fac10f82eca60306fc980546580b651940df91c0a8cf1ebc176546580b601648e0917d26030d8498054638f760bb2a30c07708d95036a0688cea83f193ca0f544f80fa4c52a13c7dd1b25501e20e81ae920b24a448254018c1e14ac3ae530d83320592411c92710452436490890ca40b090430684ab2855300e0d18164911b0044a00485f926a22341df42eda40a11e4176478f885e0bca176d2050922) (q (ReplayFast.packedGroup 6 0x47f68ed86cd8c124b7a06ac92326de23fc45988af115a4f4c45592c90376018c26e843500da22a49eb80d5277e0374070808d04f60a24843908904161c64366831ca3d747ec8df91eb0c660184105860923ba10bc9f680f7210222a4a2092df23fa45ea9f6d1bf23f618cc8f5820b23ba10bc304806127e645ec56580db2102510496f91fd920223fc48293030dc6208c0f4827b05d60bc411d82670dd247f4252869b26d21f7401d920127da4502411c34306920eac3e3920281b702348418039094e227445088231042036c059827b04760baa565c199036a17140a78acaa7ef01842d9814715994fce8f58433237e01840dd91fb0c6601b44549207210200b4020808d261a218400253efa3e247cc9f1c2670e320bba8c0d17923024da413384a102d503569818061037606640b28167276e04441a181e901aa20349f0907f007641829f0d083006a44fa902c4a1094a05ac13391fc959b10cc03081bb24092b2e5668565159516ce04685b3210533165d1814d19894f5e0369441210a023406e819902ca4edc0889145006a204a9e5c5ab0fcd4f26302870127bd218603081bb033203640b2816702220d0c407886103d14efe30287010cb54e7603693b6a72f19242365387a88241429c1c199035d4c36219808d210600e4986889ca6c74c0c48092dea6bf099c8f1534f9122210a986c823001a0374088930ca68f121c8f553358a4a04fa991c5a909954c7e0cc80dca40b023401c9204863b478483e831d23b54c768e991cd063a41ea841c03921054bbe1bc90f8a5c3183ca3952df8e16196a964c6330c7a47ea232c14f08c945ce8b9917f040e45d23dec6410f7a5172906c303024924d649a91e12376081c8e55205a40a420a905c0390c62420c836d3f108c50c7601c90830c620c72754c06f12593a96836917f22f645e431884dd00c600e418e90828aeb232c450428790b215d2045c08b27290a0e27084dd23fd063624e809c83173a9c75585908257129c9b84117a6e2173c9ca411581fa03dc83d400589ba136426f91fb1d4a3aa484091eb228246fc0468433210606ec030889d114200344118821022e045400280db031a062c14182870255482638786f521d224b487b5205801a2272759ceb323b916ce2d980dca3f347ec8df8207239d47b683c84a72379477e8ed84a720f947468a18862a38318c49ca48cd915e23328bec6310e1e4e548a1d37d0a0d43c638786fd2421420e25393688f871f0c3e487450c013ace8e7821d23f53ac659c90ef09c247fa757d2ef0f353ab631f93209673137426d90f6926b24d48e98203238524d6105821d237124b614d89298c9607d2493d1cf0e1e47ea492c34302cd048696b812092430fc4964491f8c8e4f82489c637287923f63d593c891f701cc59c48f980e64c8a478c06b0111239e378920491cb185448f4379886a0de2470c41d279522f608d939c91371f549b1419382fe064a0d0c18103411f863e987e0839b06e40e6419582fe06520cbc17f032d063e0bf818e832305fc0c8444588661112223c433088d1136219844c833f06040cf419d830206720f4c1bb03d1118e21a846288bf10d422f4465886a119242cc89b10b1213644d884c906b226c41a489591e222f2420c8f11081204e44a8812901f239c40748b191ce22c2414c8e7105122ee48988ba90cf244c4334831922620c2441c925110521964928864911f24b44474807925a201a45bc92d116d224649a8890811f24d40474889926a2222465c9211195207e494881e801b249c00645e391fa178a46fc8fb0bc5224e47c85e28aeb23942ba489191be15d2447c8e10ae90efe44983be903b22441df4807911e0efa047c81d011d0036403800c901f203c006481390260032491c63d00d213749ca48e380c6515a454c06d2881229e0de93be913f06fc9c1488d88824e1a431c069272d21763ea934e904f16fc9af480b80f24d1a092c18702491d163eb87448473070411c41f5837e07d20f9c1bf03e5127e21f849e83bf06f40ef41dd837a07720ecc1bd03b1076e0de81da83e306fc0f844558876115233ec7d90cf91fae3ea87ea8fd31f543f447e78faa1f9a184c1c30611148e220852283af06f40eb41ab830a06aa3f7c7d50fdd0a5e03c82968f0b01e4a0846cb838250c22f0c07527dd174e2d892e083ef018c03490e681430f4c1e683728017174c8fc80a1001607dc036806321e2223404445d388f6002a2d9c823113914a60cc80e084f3174436b427384e60f1413c41f7801607dc005917d00ce11ec8fc452780e20222230c6eb0cb504ae2ba83bf0256238a225c7ab27fd0d5e04680de85db008405d41f788f602861ab91df05da02849f981f6889319c435e41f781420bb49f180a122fa112c8a1816f23be11848e885270f4e10bc1d683ab05fa0d7c0fb844921e1149e3d3842f075a0bb419593f68893002c0358eb31d5e0f7c1499478863b4fc49ca41f79d5e3acc8be844b228605bc8ef800b08c2474405087a7085e0eb41d582fd06be4b440fb91c10376121c8f6803b25be044c17691f90c6210d418e88951026218c9eb945f21050c768fc84351166229ca2b844924120c7441341f7814245f4225914302de07da230d17d0896450c0b791df01420bb400585b32382243c9f1444b8142518c00591df00820bb49fc808883ef) (ReplayFast.packedGroup 6 0x43d4a209084a263104421850f58072129c08bc5051192231c981936f022d432e005831d000a01bc06d84871cda1c448e94e6d80c613743189395115a232c86590f51cda03f4282821d2882477a87ac70f1cd9432e318939526de23fc865870f0cb6182410e91daa197510498e508180c6238c140944a95131c3c37a91d6863b036c031800b09ba00140379445090e510418e8a8901ee1b3483f90850c624e549b788ff0dea18243dd865a95130e241cc8395152e2a84544842d1d670bf419b4927808a0292161c64f03e9036e002806f001611ec8f882c30c123acc48794412406420431790832606240406d892705071ebc32d40db80de24b414180da9d6711ec002806f0016432c1418ea91d65432e23d82c323e200140058eb301b701bc496944123fe420437a80f701b50d5e8bc907f00be0d5a75dc2370c010a0e98a82829d5f240432d452986c207c40b3827b0a5139b68e987bb2395385e9be9394924b4f7c9ca486185021b5a366c06f125a51048444695800a01bc98a4657812608e2161c47b092247ea06dd083094e2182030d2f90cb50016002806121ce43a424880da81c3191c75740db840e43ca030c0050016195c26e806301b646e407e8491090e470c318870f272a22ac456881f27a6232c0708505007e5104250806081c346f407e907923da023401c850501660b0c06f40db8922195c0058923116622bc45693d30c7a018c26e80050d2a03f413e80e103d2036c0a691728d2b001432b800b1246474c031936f11fe18f426e8487239a4c74304803f2882006436687a70cb21a5475d40db81b60382489c5752105208e306808d00720904059930f26e1195e002847b092247e21afd2ed26e9036e0cc892503d1035631f86150e2a19aa002c00b01aa1e9c0028e151c2e439c23d90ef03ee18f4248848721e643b43dd90eb085e0eb41d5882321b2036c32b8b3906be50dc865803b26d22274371936f28be4bba1afd0d90f4e10bc1d58343075a0bf431e8e171c2a4144841920b113a150c37190f903d2191c1af827b25a20bac38c83fd04ee19e437340db894e036c82848238f4e10bca1c87af21f1195e30487a710c61c2c75d40db894212940b5826721e90016248800481af00fca208061803202f2002c0d50f4e002c00284dd00c6018474a8e97238618c49ca88ad27a6232c24391bd0c1247ac83c870b0f761ebc75d91bb2392128421783ab282a05aa030c0630016137449188ab115a4c0c9e988cb00c2121c8f791eb228901860058923116622bc45593030c7a018c26e84570f4e018406b842f07560eb41a181e90cb2195c13d82eb01b6121c411803f04ce244c75d87af1cd93aee45688cb11564c0c22285010a4a3aae2e285669cdb128425293a1242e3aeca2f4acd84ce1ca2489cea31d42517c3d791f6904710bc0318923116622bc31e87a707560d0c0f4827b05e20a241d688ad11964f4c26e88230662244c8f587b52115244e3da91f49047248c45688cb27a622ac98181bb00c6137408891eb20c2422401d871926d212948434111a606018c21a913f20fe044c04693e11019036e7368e6b090e45e475294372262460206bc92311564c0c03184dd0416121c18e91db007e5104304801b01ae4da4222803b0a4a04f489e40d7894212949af816a80c3248c45988af115a232c9e9863d0376018c26e806d1152481c009804502d20d0c0f48659041609ec144831d085e0d94178806101ee1ebc8464061a40e0114454806d12264c342829089094a1c6484340058222002c06a800500c211ec8fd4061a3e201843d3921108f63a9c755917b0f764774217882301ae4504a1b908101ee2b340a380da81af18cc21980610376044c01d8acd210248149b4889d0dc6003406b81e8a42347c43d3847b1d4e3aac8bd87bb23ba10bc41192c9228250dc9089080a59318cc21980610376044c01d8acd210248149b4889d11421b8c00688cb03d219640648504a42303dc9fb40059152001407b847b210146068c09201894a4da28fed36910c315d42824005800a044623d91be800b47c4219844300da06ec030847b23f64204964808d00724c3456688610222082c002816923ba01041b293eb24061eac90051f188f64d1a06ac49101a947ae07b93ee95971c749ba491380da22a4903907f0026023498f816481ab002c23d80d51c2a385c87390f321de4b2424381f721da18249b1908320a222a496f90d911fe1b8c9b7820b06f243ac87c842f0f8e0eaca2f83ac81ab11ec005848723d613740318acb1246035445580f72606244c8f79145a10a00fca20801900364514907826701754516252860d088a4dc4292803b027a4512489c4dd00c62b2c491936f11fe22b448692c9277e484410591fd085e1b348f8826705e60bac374871904f6196c8f985d11225484626e80631596248c9b788ff01ee4b24366907e9597470c8de86310c124e549b788ff25bd03568f5806309ba4b2449188ad11664f4c46588af01aa2b2c8f7917f27de421490880e1029a07a2908c27b051248449f1920f094a1c1428253ef811a129c06e850327db06649ebc5c503612b2e8f580d512464dbc47f88ad27a64b2403184dd277e082c8fe842f15964e0c070827b05120bc49f786e90c12196a898c03b22612b2e7528acb01ba0384046827b0512421c17887192111)))) (q (q (ReplayFast.packedGroup 6 0x1b3631380510d9945ee08a904b043e49e2876c62700a211527c4c211242d3e1e18e864b022a412c7c48f87053607d40f98019001e45ec38e92bf0442086494d921706b60d5487683df04a245f633c8238a2f70c7414d80ef063945e62fb85e70ef545ce08c832d0281451613d9336a283013419a9084a27f0cbc0ee512f853250ca87cc5cd06ad43be30d90c7865a0772844c61326e11e1e0b9929a8257184c0954423893619f2194c2fd06e90c76961811520960c7419492bf0846431c024921703fe084410a908888470ca495f81152096108c93c820504360844924929b242e1e1402686952365108e19492bf005a003c08a904b084649240ff8209242e4a6c028804d255645b423c92af09164ae426d84a710c622ac981842f0f9e111c1d6852b065e4b12211c115209617849a2912f04f6015c04680f328b211e49574329801e0454825820d0442087c10c9249253649e490b804d009245b48638329255e017421191b306c207c413d8299225e02340799458884704540b6904a86530454825822125360834924930102da46ca18ed2c3063a431c08a904b005e3e247c38083010e43bc95f8423242e06e40ff8211042a492493c929b0c8a17843c2912f236602340b6916d090a10bc3e792ab075a10cc194947700fa4abc27288e3115622b440693d328f5108e08a904b1f123e1c30d81dd03b60ff487c91b30f0e49241048205253649e412884228f0f01e43c34423a1f246cc7c48f8706360f7c211835d0f9e0eaa87cc115209605c40b6929b065a45b2877c11520963e247c3820d0442087c10c9249253649e490b90ef003601e48d9816d22da43de196813aa1df43b4a3b85e503ba076c18d825126620f7c1ad81f0a1db097419381d6a1b319440fa50cb84a20f7a18ec11520960c7490b821903fe084410a92bf2113492493c929b0f0a46cc08a904b1f123e1c0b6916d0f9e50da55ec5c5036d2a5e0a68a96863b0454825908925360c74924820d040a2af2844c1152096086c1108abda4f24afc12f8928863b04548258f891f0e0c7493c821f257e186c3c281dd23660cb434ac16d22d90c76134825f03b64f1c2f285e7063651dc998801903e608e41ad83de84d30c9c1344115822a0c7493c8491257e081c34a4115822a123495c4115890e0c7493c90c7020604548d992ab0072129c18e927908f6124495792bf00ce1c3c10381172112492208ad0c7157a4a6c18e927900da121c955847b091a124495792b9257e040c25390830e1e228446582070a0a492426d84dd06c24b0c08a912ea11b010c0ed4abd863a49e455e820324912af618e9279157a087495f508980de136c26e92c3022244ba842c62503b92af618e92791f123e1c55e820f242d41fe03781b49d4b0bf420b83749d470ff49724abd808601bc3c349298c36076a493c4dd22f909a613481d690c300fc47847878c8a186c366d40903ea077453881da899f189c0ee431d899e492475492c300de0c74897847b255e018c47184e5115622b498193d30d9a431c046848d257203dc06f827b268a4afc841892725551b362678695a492175e03794408b67189c0ed452984be076a267c31d225e133c8b6848708f6123424892ab255e4ae495f803b124622ac981936921061284863816b04be080490b44d58086075a267c4cf08f64aba267c041014a492424392ab09224afc24692b9063a44bc031863109ba4e5445593032106431c020820b2536080490b825f065a075a1abc42f036d0c760358089063a492402192170402124495f431d80d60a643c3428380d606d602180888287133c2bd84d4822b0ab432581f882230ab4494400588320dd2001c00500de000c088931521dd04460888003000a01bc00580890026011401f90ed20a2040c874892d21ee2ce408a849121e5045631b86f50c12420c44e930326de24049ca865b00ce436414b816921f20d843d990ea810b193c1b780848223002c00280030d2a43bc08a90d900ce01bc248848721e643b408890eb121e43e42a1920b270d0446001848721da1244879800b000a1a54877811116723aa410e90e8822b000c34a90ef000a002c0378491090e43cc87681111672192c754940921d20d8410e90ea822301bca209051094e420c45088cb24121412001c4910005036e388850480070014037800b01b61374031831d121e51040019215210a18ec07b9395115a4f4c294917f0a862af2001c31d000a01bca20890f01b6018c00584dd0c624e549b788ff000603dc08a80890d9a423402286f520fe182414140038016036c26e80630c624e549b788ff115a243446593d311564c0c18e800500de510422b8529090e3a9486585070b8a06d498e81110cb61e9c2b385250286227c13d835701be000ca39414389ba018c318939511564c0c0a1907f211251cc0019080828713740318631272a22ac981808d210642048f941118c6201bca2084dd0ba2175c303860910c247d47518ea1022247cc0d280410a76050a0dac00b01b613740318631272a22b44658005063a22ac9e9806f0a52121c86585070b8a115ca208ea5121e10bca2281b5157a252c0cc8543022216cc84650cb80de510437a90cb125a1b349f791f2a1971c3c544907b113e023413d80de9cdb19d432b431d80160c74002806f01b6121c73691d301fa47bc03184dd2196) (q (ReplayFast.packedGroup 6 0x3a415b5479a8f201440228daaa8f336ec0218ea089070f641e784831bc74bdc15b498186c24f4249ec187030a05cc0b68e9d1cd60d840b14483890624f44c08bca9bbf013c7214bcb9b56520410f81f50c8a3ad24c0c93d09065204108821303ea19146e349779bbe05b46f1493d890624f46f2821303f638049a28de8927b15fc2c78481008a134c1e383d904ea120c4d7804512ee24f47504977808a084c0fd897709563ce49a28ecc92ef2f2c1638a66890715fc2c78189030e246c269848100860f1c1ec82750906366c1028de903ea191410f8e0089070904241893d89563012241cdbb040a3b340fa8645043e3ce2240c3c707b209d438d8481078e0f6413a8187079e0624241893d135e25dc15981bf134600aa4bbc9af031206144c089771efe0a040738e3492ef26040c4818501e2061c0c4898d037e00ac21d8976935f26bca3c8e04927b120c24083c707b209d42c78187079e15fc0c484d3087600ac0df82b312ea26344c089af127a38124d7c23d04823ae24c6c98d050209f4770498d8b1e16142bf858b1c3209fc71c497583120614078448389020f1c1ec82750b1e061c1e7857f031206147818ded1e0e3a644c6824309a610ec01581bf05663b0c4c0828901e23872240c3c707b209d42c781870afe06242408f031bda25d474c898d09a2120c269498d9d32090c0c38189131a12a42558efb1de6120e21d802b037e3b0c241898983fe36ca4bacded1e060f1c1ec82750b1e061c2bf8189037a246c01584d31de612ac4c48965014e252249ecde91bb6379413e823f13011c6e0c3818912e9120649e83c707b209d438d81870312120411f82411bca06f401582410312061c11f8de5123615fc2c784d31bd20f641e792f70562376c4d7827d0d2226a24d7cde907b20f1c1e7857f0562376c13e9305135d25d60ed81bd0bd600aa240c3c707b209d438d893d090215fc2c784d325ee25d24c6c1870312261c4c4802a9317262c25484a51be9262e6fe84ab1e6925d61ec8187079e06240c282b1130225dc015898b12ea520c4c34977830a26344c489772907036471284ab1bb512061e383d904ea1c6c2c781870afe062421d891b0056262c4ad848109a2261c49d84f1015237f2a40d48103f608446d754819d2a08146d54481890251eea3d8213040e3a52a3dceb503f63b6249ec3c707b209d438d818703123b7449e802b037a51ea49ec3c707b209d438d8edd127a51ee0fd8eb8927b17ac0ed471b8b1e061c2bf8189037e00ac21d85eb09a61c6c702893d03b63ae249ec23d28fd1c6e2bf858f0876134ca3d823f131224f438d89978426380238dc57f0b1e10ec269823f131224f46fa84a50e3637f249ec23f12ba02a449e471b8e361c1c4cb493d847e24f2a3dc5eb28f60904a3fc98912ba51f6054893ca8f7076c6f24981830e06244c0897f005551e611f8de4833b053c0ce489b8b5e0ffc44d5477865e0762a3ac0ad03291a7e34f86ab0c0151c62778597015a06548f99466a8df166c904433582b6057c01541df866a077aa35c235056d51a621d843f0995519e2cb9362a8cb1aa434e8600a8c71d8c3b88600a8bf0b44a2dc087021d515e2da8d0491e717c42f2877a8767166ca25424f906a23ca124c24f07660922a25c3f1014e0652a11c717284550f6339849ea86f145429842b9a7aa0cda0efc62503bd0ad615c83cd056950ce15f8229049550c635784caa85f1454448542981420acaa0ac5ab2609504632781f2a7ff1d5c18b53f987f64c129fbc07503e14fce4418314a7c318840ed459d87e216743ab884d12664f828b6c61d22da1b0298dc36100f24c6a9f7c07903e14f7e1f582f706fe071c18993df049d4fae31081d890f3215c43c53e3877a0c520cbc8711096065a9f0c6910b461f829efc88310d94e1e1db8316a6c7125c258535f8ed61faa9a3c56f0a614c7e0f593b8a63b203c46f53158d5a4c3e3508600a58b1004962530d85fa0cea977c81709d14b863b492df88024b262d587eaa58b16ac90b52c38c9607ca95fc075056d4ae647b88aaa55f07fc91048d3909a234a955c26f253718840ee5279892e13a2924c0750055485e3589304903b0bdc0f1881d10ee0a3290ac6470f35484633f84b0a41304bc0c95205879a09c2901c57109612d763488b5c869f104c15b430d82a60d3a126c30d049916761f5859d015a47fe09b8196a3f319140f951f7a3d605d28fac4b123e722ec42451f18c4a07628f6c49f0b2147ae419883aa37b01340eb51898c3607627ebc1d903ae179400781f49fa320c442a4065a312019403480671fa101968c48ffb00ca3f5a8c4c05900b601748c451b38c364232877c77b0eea0bf4a384f8789ee13f47c3504b865a04fa18ec52b25c1044603a8110822b0454825869524920c740ff90ef009a485a8b6c5f70ef543be18e86952492045482581ff0412083490b929b21de4afa3c3c04903b50c768b6811520960c743c3517b8c364dd27c3d37127e2218a18ec31d257e1a549248115041a412a18ec11520961a54924831d03fe485a18ec31d0c363e1c93c8f898e3a1f3c9ba4f87822a412c34a820524911a5608a904b22f64afc8de929b0f0a46cc34a917b257e46f494d8f8724f204548258f8923bf013487751bd822a412c7c3821b24f146061ef917f8e7a0c228bdcf8722f5) (ReplayFast.packedGroup 6 0x18dc051843b12363a5475e94b11d392bfe21a848105a60b3c15f821b040a08f40c3818909b61374051891b1d2a3af45e582ad1c29028e240823d0476510c6f194a1296e11342c7857f099a504c7a080a313bf3af479391df1cc5028e01783d9078e0f3c0b680a315fe2c8459b871508620acc3c28e8a8147061c0c280a3026204a4223889d001a276c4ef85570e2a0594745412da60620340968446a96f371c0c3818904223ad448d8492a9431204a2184791b8e06240c3843d294206fc01582111d6a013472d94b50312061c21e81bf0056084475a804d1cb64c040b98f1ea96b05b474154b1837e1f2e30a83d50b1619c406a86010f961f143a254a188f25282a54c16d1d155286a2194a89bc711d4a21848b29420f641e78f4f1bc652c287bc187009a43daa59c21b1e3d52c6a21848b29423ddc70084810312061484080f11c6152a66e394a9090152be6f48ee11da2420470c54ad805e00cc6fa54ab8422086c74e54a58f9619aaa51c3c707aa191433591890e3650243b5804d07420cea0efc04d03bd5286226944309025284a5294a30c9652a61028ed8a94b529422654a78c7e1b72a52c63f29471c5c99054a1a886525a4d3c2031b6d26964d289a71019523e0b68e78a887120410f9442a91b192436e5487820a03fc6fe5443a91a1204a218dbb1b3611d4a438dc2a91b510c32a94990925420604680f509ca4202a44c64b0db9521e386860921064c0c48094870cb6081c10e87af1b5e36dca0f8dd6a90f18ac31786311bae36fc2a6846ca88712040c3818912364fa61098daaa7a3017423149e9830e013409e49818ce24e2a340c3c7079e061421881ae8903120477f8ded030a27a49e88ef70c621a046d9804500863bcc74c8217040252647778ec31df6243c84189811e1e2274739936f00ce150c2314681843208841068e991dde3b0c0268e49030a260434053d193d2120477f847b1b6608649e88e99009a39229e8c221041a3bbc76193010d014dce0c2810129263bea98dc22104323bbc8638e9893d352644f44a0b8a86282a7b1c187027927a62408eff030e06244f4802b037a06fc625ce9904023b0a4f4c481087610f4241c089092512066f6844d0b1e061c2bf818909021f0c4f4802b087610f47798ef709163bec26684911b66040402e8c4b0e2a120c7834c4b8bf218541e3857f0d7a1fac3e4866a93d3122c6f6858f0afe3bec2428ef3099a129c4f44bd98ed21faa3e1c18703124fa2240c4911b6612147798015002e37b422683d9079e122c77d936d0202129c23c8ef700ba1f0c31f864509023c1c76182b31c3a136c577c28918951f0e30a83d50b16120c78386710f860352241c4db0df243d2240c3d9079e06240c2863f0c8a0acc078444d8902120c2268ef300a2011474c8db30432121477f468182da39ca226c4831bda3c0c24083c707b209d42c7857f088612ac269844d04863a640268e49088615fc2c5868103b21894785853d0a56323c0978b308d03013472480431b66061c0c2816d02e639cc77793d102ca0e7c2ad81b2889b15fc2c7844309a6120c6f68f03095612041e383d904ea1134021804d1b66392434081731ddd1a063408e49065e52245ec46819c92110c2bf858b1e1614f4a46444d8afe163c22184d3090637b478184ab0c1a12041e383d904ea3a642268db300a63d8c57783310fde1a047854f639b663a6410a8eee95df12ac0c28b67027e07fc761931b1ce6053c2ab8bfc889b3a64577802d0082392409781cd10b64ce4a43844c935f52249b99370890712041e383d904ea163c2bf84831c0a523c2698f3d2886372c02189af1d72527c7b1848f04263dcaa4fc103094e299aa4ed2f71c695256a4c8f62a887120c1e383d904ea120400b80152886521610f8f72a887084475c861b0b1e0f641e782050436076476e8f230c8a07d4a4294090c020e8433e81112885523e02880451d7208446e5548782622bba772c08d01ea02ca241c3c707b209d424084831dca521c120858f0afe523ca4e84d11b8612a4a4a549d9dca0f1c1ec82750902120ca479487293a4bdc6cf80f5104552761e383d904ea12042418ee5291e11fc6dd549b8426525e2458dc6a91f521c2c7857f008a134ca47949729330614a495497808a09044c594951e69523e2bf858f008a134c12084ab291d52560818a66a91f0614a4794938b9a06c2a47c0430922299ca3d80f50206044471654879b36010c6f2821309223802772cee509064bdc10f8e010c7e38042408015002e0f1c1ec8275079e0814108821b1bd23794a438df103ea502430d81d90bee0e84a214ee589023b94a47821f25ee38c2a47c21f291e3ce4028949184223ad2a47c0ff1045522e25593709dcb08447725489825e2bba772d489010252041208481078e0f6413a858f030e15fc2c581891236013430d84d30436522ca3b853d040a3b347228ee5095652362958bfaa917081476454898436120c31f80ff0482120400a8017078e0f6413a8187079e062408881f52812523448d861b2312522c2fb944307425222a46c48b078e0f6413a858f0afe134400584a914cd522e0888017030e062448d861b27165214a44ce211e26208e2558822a90b0f542c5941f2909521e1ea858b1bca38046f8861b0c8a507ca43490992124ce49b854878c025216a3b8744a907))) (q (ReplayFast.packedGroup 6 0x6fc0fb80a31e6a02d43258481089a061c2c2857f0b160624a0480db0c42010c0ee802b087a3d2c10e8f1b283e202c9a5832d07423dbc73f85531ed6395c29e85430f5614ac6b2471b8a4a04c44f48e5681b7028c49e8480814726444bb805b016a192c0fa827b0902244c08186c900b206fc0fb81e101b63cc4051863100c6023426e944c81b706240c3805b037e1c6c01584811226040c2c7857f00b207dc26680da8e37264424089770e1e113402d8059037e07dc05a89410222244c08180430e36129c84188a1119614141098e1509ba3a9a4c8c48112ee1c3c226805b00b206fc0fb80b51282244c08181870312061421e802b0e36129c84188a111964f5c284471b80861c6a4bbc44d00b6163c2bf8059037e07dc26680b512820444240891302060f640c383c703123ce4253803912ee10f40158043008209bc75a8e5b047a184c4d749779c623d3c26e8aae9283192ca0c491380b602d4325844d0ce2244c7268e009227120402d80b50222376c07e8059037e061c0c48913008600ac21e8df909ba2532489c2131bc902d64c8805900b606fc2408187031202d47af8913087a00ac021893d8426002a489c0b51ece37f42408189030a3d2c84080e91c5902d602c805b07b20f3c0c48185016a010c3e18976816b120402c805b132202d42c7857f037e07dc26683d9078e09bc4cb949f0e373ce41098ea0816b08ec05a8941037e1c6c23d893c8e3707dc38d8913132f265c6f24913820608f42538eb51d7a244c590499180b60f641e78189030a19144bbd48303e925066fe823d00151c6e38d8df48013129c004493d8b1e16142bf858b1bf208f40c548c79c6209f476c42798ce2506a0fbc187031210ec022802a80b7120402d827900b2163c2c2857f0b1651ec23e8ed103f6062a02dc05b09020f641e792f7056207dc6f48ddb01fa13749c041f7879e0f6497b82b10b1e0f1c13c826f00b60164240857f090e133446381f7047a527a0fbc1031d2a07dc70a863d09ba023413e944c918f3a847128ecd047a137413e8bcc8e3708f4750427980b60164240844d0b1e0f640c383cf0afe06240de891b008613343e1802b04f24bdc158871b0206231c4c693bd0dd21c5449e8e191d9a137403190f4927b09f41038e30918f26a44d684a709ba389238dcde91bb6137413e89ac84f310f42408df91e62040c06dc4a71291016e6fe848100b603d497b8e2c816b010c38d405ba5ee3b546fe805909020f640c383c7079e06241588e2d04fa250449f802b008609bc005823d14c5016624083d9079e06240c28de3294201646e18f4b290e016c7b380b505663b54078827f1c5a139453d40b58902378ca2194a1296e01646e182110436002c78d91df0f0a395c0b68e7e80b7378c02c8dc3089a1204a2194a1296e185438a820504363b5459b8f1a80b3016ca5080590902378ca2194b7040a084410d8de91bca37c48ef878512ed016602d80590902510c6f194a1296e129c05a82050422086c7668ea11e26477c3c28bca816b12046f1944329421214a5b405b80b2128424094431bc65284a5b844d07b2061c1e381891b3636fc08184a71b76246c1378dab282608f405a4059889a1204a218de3294252dc2c781870afe062402c8d9b00b636ac48d84cd1b7609e406d40098072141487a88c90012207c05942798c7e1c5433881bd1b7e1b8413c84dd1b3e0ab46d7871113c61f2c4d342798e2a1c4468e40db9b7e00e40818189030a373c37e84db0c6e42045908d9f1192231c0789303121609ec13c937080b701641e383d9038a09bc6cd8481047a040ca508dbf00b602d66e784db14d1016e1e383d9038a09bc6cd8481047a1134a218de3294252dc0c381890e2a504c9b6843b08a2016c01540598902378ca43844d28865284a5b8615030e062402c8df900ba0814108821b1bd237946f8891b166e52b46fa86e90e2a045c26d8e0880b31204108805880b71c444ca405980b212046f19443294252dc2c783d9030e0f1c2c2857f0b16062402d826f03165204a5581bf0f0a507c73585531d82150c4c88bfd127a00ac6ef936c80b712046f19443294252dc02d820504362bfc768405b9bc606240c3891b00b200bc240948728865284a5b805b115622b4981881f11963b9405a82050436036c26d80a3088e149409889e913bd028e7a080a31c49277e4ef8e450222384202dcde300b21204a439443294252dc226821b00b5028e0888ecc80b700bc051805a9ca319c431f8e4d8e2a1b725e5d48f1ca1028e8ef805d0312061c48d820517961e14a0f80a31cf20de47a34bcb830e0614722816d1cde50ec0b28ee90a7e18ec9e840a380ba18543c280a309b62cdc38a94a913bd2cde32287cf0cd5028e388811680b701740c48187123600bc78982051d92016c46480a3114220847728e2102223c9c590c6fd09b61412051c189030e246c789818526e2111c2e7852527a227a429f8e4d02ca05b473a405ba606207c9b88ee50b9e38849ca811109b63c9a02cc481047a08ec6f19443294252dc051805d00b601647688ea71cfa1c6c3c2804d1e2e05cc72940a3890208f46f19443294252dc102821b01463b447538aff9e2e1e148ef8e7d02da394a051c48105a60b3c15f821b040a08f46f1948728865284a5b844d030e062421a8aff0a0a231c9b793950c56) (q (ReplayFast.packedGroup 6 0x77e09680b109123dcc06e8eb9037e051e1008edc825b372c06e8eb9016208642428f72816303740588e0509da0f641e3812909da15fc2c784cb016238140c4812d007e02f2096c1851b9604b49ec8f22825b037434a412984e2163c2bf8189018202ec02584ca81bb02c470284ed0b1e061c2bf8189009204a40a38f53025a3b740588e0507b20f3c06e8e3509ba077c78182b101fa4e020efc0490312077a06ec0b11c0a01240c480dd1e06077e12f80ba81bb01ac06e414780e2372c0968edd01623814276814704be0814781412d81623814276812d00de051c12f8f0301bb077c24280b11c0a13b42c780490afe03720efd4851b95051e024858f0afe062406185b3099504b60588e0503120124276857f0b1e061c094c91b01bb132c9d040b1813e02c471a80dd025a3b7206ec0dd1b96078409480b11c6a08244d48f2323be397c0a3807302da3a1a0a3c0b1293904a606e8dcb1d7204a410c8f72825b06240c28075089a0a6407340f1853203c2094c0b11c6a027c0948edd0bc201d402c41299d7203740ff8dca81bb02c44be8e34816313b42c7857f013e13440c3818901ee02c46e580dd1dba04a426e8f53087a01c42398f3d08fa129c7b9812d128e00aa096c043135904a60588dcb01ee13b42c7857f013e134406f84871e79037e2538aae81bb02c46e580f709da163c2bf809f09a206fc03781f7089a3cf475484a71efe138455740b181ee13b42c7857f013e13441ec83c7025202c402c827500fa26bc7a940b1825200bc02b80f7011a13b42c7857f013e134406e8f23028e3dfc27080df2606207c34a82211ee6121479e8433094e275c9b880b10166183c096823b1f06077c72f4695842a3ae20a3c0dd1e4604a4496807902e23a1a06ec08d01ee04a44129303005e26ac4ef8f7f01ba11bc79e908308f23dca06ec4e100ae3d4ca2c88e304f622b4a0793d30d2a03740a38e8713e301e41b081f0828f16142c581450a86051c2a989f11019277e02b85850b160614325829b101621f4a078e870aa63d4c34a84dd06f2150c4598ba313e2051c409482580ae22ac06f8f7f0c960a6c405887d281e3a1c7a983790d29037e455882500ae138406f827b10fa238c7a949ab886a10cc7a9846f1e7904a676e81bb005e015c07b808d018e0f641e78209135208140ff8f231e063ae48ef861b1cbe277c52c80df104a3e2415d8b01135604a44064a5985123e247bf49df89ba11e47a949af89ba20a24d6c2011d7126a676e820d1ee5269e49480da932f15d49b840f18312061403a80f09323196c97c908292fb01ac97b497795a22ab44008ada92970acc07648c799f2231c6af49419226081476a84db1da1244e77d84db1ded231e16288011df63bdc76184db23a1225e78382051dc121fe25184e109ba3d5a43ec07d21b121ee44b84209053290453480ad155d208e55b8a488f971f2c41180f301ee370a411cd9b01f637f23e5cd9f1bb6040471644a38b1e16142bf858b1c5a38e426d8e2888cb119476882071e9d120671882071c3111962408f5f09ba1192240c207124e3b52232c8c71cb62c040988c5285c3061c9fd427d830a06ba06dc0db1d86087c76c40db840a083477f40b5830a06c2051c21b1d91022e02c800f1b66022c6cf8075016a0f1c1ec80a3016a01640458d9f00ee01d403986151b5e36fc6d983d9079e080c6db81b31b9e0acc13f80db0c821f1433587211b86136c62e41b3803a007c31f87ca816b01640458d9f1b6602d46e340db9b4e36bc6df8585079e0f542c58dd706f6154c2a18349186502d603a82071b5d022e6d98059011636fc03e8daf016a081c6e340b5811611e46df40a384ea24a4a40408b9b66022c6d5949b014502be25188908147366c6d98dab047a0f1c1ec826f00b6370c26e8a68811709f46d980af0502373c13d92c300b201e46d384351b36023402d805501b6371c31881b31b46044c01a80a31b8613744a5808a814709f46d980af0502373c13d864b1b36016c23f8dbb014602d20d9d0f7043a36da06dc05900f2003c00f83d9078e24a406d8274815f526405740a39b761c5c05140af80b209f405781eb00f2369c02d81851b86137454b8a58815f016c24085cd00b209f403c8da71b36023402d8055030a06cc20e80af01be4f4c45682e11b9e18dc2328b7685c3016402a805b1b36023406f882910fe09f46d9864b05c24ef46d98d9b07b20f1c13a8dcb04822f32057c5cd030a06cc20e805904fa10d46cd808d1b66016c02a83d9078e13946e7864b1046368c43e871705c209d46e5887b048225f4057487d9b3636cc1ec83c7277a09d46e5824117a21c0ca4b4823801e3d8c9fe853b0a4a36ec6e980390c1e208c450882110fa0b849de8dcb048212ac77242e18dd21c5c17082411b95208ea398dba84fb031c6d9805b07b20f3c6d782b104fa208a057c81f006a203409480af016208ec120823d0942372c6d586212845208e0c281b10b9a12066e184dd14f5036e338864b079e0f5430a94b101aa4e2c3c88374816b4ef4051c8231b95016e051805b016a366ca4c9486816b028c02d8185020603fca498dc28147016c02c806b2932028c6ed81031c59028e07a80fd1bf9016e02c8ded00b6387407b94991df5016e03593731b650166a4c844d00b602d4051805912823d7a02cc05900b6) (ReplayFast.packedGroup 6 0x912590c5a528e92c062d2884528e92bfe2cf813107ea064a55bc7910f261a7a557c5a1289525f62d2897c952f01ac15a4a69a6aa067a52cc1a11fa2043251cc5bd029e067a4f4c2d71241277e3b587e8939b0acc15b8091249126be2d38194935b1694054810b105620b442788b7240606824d5c6bb10b925f60548194898712dc261859086a718744c0435186a60edc1a846d58cde1b524a5c11b22fd11863028460928325044a5821f041a43ea4a5d10d040a44024a0cfaf1f62081c7dc49139f5e07ec7d648c7a1d243ec0ff8fb0912f053c0a98b948367061c0c481b2905319c4a4647cfa6064da225ec4bd0d791f1620f89cc8e431acc05e468189ca3d2a336c075273d184600f93988b0b1af405c86be879f04d40988a38836706f4024802a831702c441480a380fe06cc1e7862104da016400780a303ba0cb406d80790316087ca5a8e5a831701fc0d980db079e09b402c807903150f3e1e78eff04323a621e7c21f292106ce03f80df011636cc6e3826d27d1062e03f8e731dfe086474c862104da0164007931b02da3922051c0a30442087c77740a3a9663bfa03fc68100fe18540c5826d00b2003c0ee805501be022c02d81b308fa1f1433688970dd21c8413e839f0f3e11a44a08485014608146f68ef71df643d477940a39bd23b5476890f51d9901fe03f80df031609b4045805900f201ec03980a30366225c02c805500b60f3c1028ded1c3a0a2404694591ded0f3ea578ec280ff062c136805901be0f641e781850b0a190c322863f129601fa051c61101463b0a308c20504123bba2c2c18b04da016400789290c2a077400f80df0116016c1ec83c7079e0f542c283750c221f3c33580d509161ba4159889708f210c44a088c718b91f3e2c283c707aa1f2419d856313d1184600f861507b20f3c1ea858b00ea07cc15b867101aa4e2c3e487448b0b06f430a83d50b160cbc3e78745261e19aa136c04904d9062e30a80df0b0a162c4c48645031636cc6d5820f1b6e1e146d386110cd603543908dcf0cda370c6eb84791b7e154c489461181be083c3e78db68317037c4c486111d3252ac3e786450f0a185433580d50e4219b423c8ec100163af4735858f0b0a15fc2c585530316244e2a1897c8c2308541088eef13561844336c3d9079e503c95f941e8c2316144d58f070f0a39cc0dc8645037e18541ea858b1e1e11e448986351dee154c7858745086a150c39b86110f5219b24d5c7cf01a919b65ef8a110cda1802489c7850c8a1854a5287210e2a11e47838f0f1ce616142c58ef70aa6244c2a18d509313520476189891d3126a602681f692fb136c6a8491b80a207da414c0f101611c6e13384c10181120638d848112f91c6e6db871b1b8d18663798d7081e3037c2c783c70afe0f54a4c812d123618840fb8261009a012402881d9099a0cec30c881f01e220a230cc72308ca1f2430c481f903e371c6d7820b1b6d20a62c794990afe246c0fb805100921334007804d04c2071409680df125a26a44d589ad10523c6c1108f5e935b3c9c1108f76905326b42708828935b38c41108e20905320a478f81731cb520a63e5858f0afe133411088291be126ae3e5802d1b8651e46cf8d9b1b9e129c2708dc70dea47f24d4c2610c421c8ca5186c2923704b4a4c80df078e0f544a380f11236370c6d58d9f1b6e1c6c6e386150e46191423c866b1b7e1f2426e83391ba60c3c64d491ba932037c096894701e226a44be8e211e361c8c23c8f17123613744c68f269353526406f812d128e03c42c785850afe162c10a848100161c8c23c818b12362ce475e898d8df235724a3c98d1b5636bc0fe8db685c3139447188ad11961be4282404f809e0b82412c947104a371a408c8112801246e325829b2779207e40f891a931b263410a82091d29263676481ff1d3925f678f82191d3912061108480928f251c76c81ff1d69251e10682191d29246e78f820d1d9120966d782011b55207e11082091db11c6e10b82211b5512066e382151d6909b6310826d03b5037e06f806d030e06140b2855b0361037e06f871b00821244240471b8922037c38d8043103e209478f8eb503fa3b62412c825042e082c74a48259d3a0804764481f801e00fc02c80450b1e15fc754881f104a3c4c6f88f27293225f42668f1b1c42138425380f7155d209602182171cd605bc721481f9d06396c0b78f1e8e37037c240c71b1e3e12042398eb503fa029476c448181be3c7c2408eff04063b6238dc0df0e36120440f8ec304163bba40fc21d040e3b22240c06f09011c6e06f84730e36085c10080a51d911c6e74e820b014a3a5234ac52b18a51206a20805888fb1f14a244473808607da232c7230c2a1b0206fc0df007e003c13e842f00b111360c381890bf217ec01540df825a037c044806f092251ec6258efe81bf123431081dd03ee076c243826d00b201ac03883cf07b201bc158805b065a4d2c2bf858b0a7a037c22681b3131a28dc53e8a7b10fe1c6a226c0df00b201ac03883cf07b201bc158805500b60614240844d0361037e2c7857f099a0164035807100b63bec70e8ded1de63bdc26e80de889b171423241f784c24f820efc0410279051e312913e825b06149ec40b18162525206ec3d9078e062405e80c1009209c2058c12d0162037475c84891ee6077c0fb806f028d))))) (q (q (q (ReplayFast.packedGroup 6 0x46161ab82e327f50d268148fd506923fe236cca19142a1b621abd08906ae50048c28d0d073e38d40f88079289231b466d8bbb058e021c0a68fd2a89307c403c93f71c6a06ac2e18c6d19b635fc163808702a63f4aa0cc83d02f546168448d0d28020d5c1cf9419230a336c6368087058e078ca11806b1cae43ea8c2c39f19b631b46a5c087058e078ca11806d00d646140d590fb02a6170c0698d4aa83336441ab9401283206c2a21c087006d50661cf941919b608ec185885b810e31b401bc2c703c6508c8dc94410112423c01680452436184c0e6885b267200dc246921ea877021c73a92bea8470b1c0f18ff6a83724cc3f05419830a0ff40e7832f06360224a0c82c718d93f060a98fc0a833021c6da9413282b09641ef5413a02e1f7480947218e4209baa00c1b706ae4fee1fe8430a7d34f846dc821d1b914ef61ce93bca7c7021c1c4814d1fa94f866da8ef104423c029e9cfb11f3603dc80753bd810e40229d0cfb103ce088488653999fee43ec079908ea7030bd44035373873a335a7abc3d304dd0d5e1ab8f56a63b3eb47d982171f713d5e7ab81b0907f0434418883e9eaf4c747ab93731d93061417e83fd06ea193c0fa801b001e01d40d585830b860f7c1288ec9066e1ce409e876f0f354dce98e8f57036e3644174815d02c20dbc9a293530fa21d1c3b78d7f16b235bc9b1c5a715fe04c496953558c9e01d40fa531d9eae4fdc71a930f26374924636530f99b6021c1c48fb29eaf3d5c0d852f980d6022400880e6a30f054c8c352db8a46164295fc9af1802041a7abc1b705d236440c28f57257e4d4a969c8d3286d4afe17e837307fa3cd47988a151432376a7abcf5718d947de1fa91f70dc93d5e7ab8cda86430c841ef4f579eae480a904c2ff07bd480e04391d09eaf06dc6c88cdb240648247ab806d05fe157c0b4520983c6480c17492092493034c6ab52098712461c87e815300d60224a2281cf067a1f242af848d245e35f4385922ca4070ba49a951fd9f56437c11090e29eaf0ff40368089039e3d5a8e8c1e307123fe289fc06d00d606aa897c06f058543de15b82b10c96436603794088db3372c36c86db1b4e432e3eb8ea0a11310740db4f89911220e27c1c41b11e9372e3568dca8f2b1e540b083749eff003c0f84f7385fa3cc453887d71ee53d5e02083369c3b38747ab4f419e8233627bbc32f04e135561ff8f4e8d37034c6aa46998d62277a2e8c69b0ba21a627b9c2fd14e2105c3ec8de29bbf0ff46ef83368adb20ac41688c1106613a42b681949edf13dc7b74d5389e2354a696c4fd1a593dbe71680d11e453daea0b897c9ec7071419c4ccd98be078c6664f5f8ffe362a7abcd8d0ffe36227a9c4f702153d3e357885c9e971acc1384f4787ce25f27a0c1e318d53a9e0e18ea69e7b12ac93e4f3987960cda79ac7d904660f7a798c3fd03a21db419c4df19be23072793cc171bca2d4a791d2db10a93c7e0858f1b903221c278bcbcf1bca2c0a783cf0717c93b0e20781a09a13061c17f88f49a0f039476142fb9a0e1fc468442f98d5618a20f3d10527ee4862047c8a9035500c6069840b04520b041f987d302fe169c05389211bca210c424887310be20c4437828b051e0be417d81070496091431c81e70da2135c3478031011e4c72702c0cf081e3812789c86f10913c3e2868f0b8d661ca2783cde516393c0e39b87ab10213bfe92987dd24ad3bde03c81f49de71dd419d48db91b61a5a777c8bb1c213ba62d983369c2b168c3488e149dc308bc74a4edd8ce209c276cc5e527693b5604f89ae9da30f4c1e283d91cfd3b3627b810c9d930f4c1e283389d87038c0154ec1846e3a52408c81106393af619c833b1d7701340ed4eb989a611fc2684eb58b46169c59a4ea785fe00aa750c3fd11ea4b9c18086009d3b0bac3974a9780de2a5a74cc23500553a561598e6b056d3a2e24d849d04713a1e11a82ba9cff4b9c75d83de9cfb01244944e7980924eea73accc701a630d2739c8311b7539be03a941e9cd701d4a044e638cd21cc272fc30107bd34965a3897d1a49396e2f485e50f4138961fe8e249caf395c62a80d116f1395e06780d31749394e1fe831b2195393602584549c8700840b4473f8e7e180271ac06f03e138c611783fd03164b4c1374e2d81a216fc0d04e29839e09ca712c2711c430c6c1ef4e1d8fea1fe46c34e19863609da70ac0ab1c2313c49b14dd78d22375a704c233084538162de81a09c0320cc4be4df981a6325a6fac41907bd37c66f28b589bdb1fd46c74529809214a26f4c587099537962d3944a8c53113c3144de38c02376c0f683729bbf0f4c13b474b8e9623da6edc7910f2618026ebc0ab0495225644a8870800b0bf40024dcb87fa372a6e7c4f11b55372e17281d11b7f08bc1384dbb810e04326d5c0ab28bd369e36c86db0c01249e07e89269acb0fc4a384c4b8b2a14c2230c62d08c121fe276887e98671914a524c0380ba4e525efc4ef28cd06762de819c83070fb4904412b80e6300a01bc0370255023e0c1808e96430fc459049df87fe277a4d7c3f5135d2f3603a912e979700f48444ba38c4a51da18ec03b063902162a8808496ef186c0ee4269809209a2472c64511c90de603383788daf13943788637050219bc36b494b864a252a2d9c0510b652ce61fd9414914f01444534b37a7c6) (ReplayFast.packedGroup 6 0x147c2c854c990a6531641e81788f2b10643ca4787a9621e1c19b4f638e8e3d8aa58c3370c4a0cea6f6cded1a1924be1f9824b125e1f826fac2fd1be950ee19c86211d793f4633487289a4b3f44083428f851e2d62633c41503610a3e0db803718ce50ec1ff828f11361fa43f5867f0b62349460e4c67806e2f3ca628c6705ae029ca1d83ff051e226c3f48c5f0cfe2abc424886f0492071419c83cb29615316a1d83ff051e226c3f48f4f0cfe5314a568d2587e2029c16082291a4a531e789824aa98b0a3ca1d83ff0fd6164c3f4867f1e9e226c01b8bcf189a029c69288491176384462a41e183c20dcaa1dcb59036e364463683f7051e0fd4a5680a7058208a46f2884910de09140e2833905fa50eaa61c39d010e05f2a60c0a704520912a1dc17f0fa60fd4a5680a704523794421884910de09140e2833905ea217c205943aa97f012c9dd54bd8b8606aaa5cc57d0b1a132a7afcf5f1a190a3e14781b6a7534ea4a57c00f277531a61ce9054851f2d6498d8773006e0a3c9248c1d295e029c16094b88a6b168429a4c63894a2f2a29ac1310a690a3e98d828f082a1dcc3b583f70e8e00dc5e78c6918be029c2d08131155e21244238831107a234463185c3297a06ac0638431057a52daa5ec14502c205e41c68c34a977029c55794b9909220c4a5bc087020d52d6423883d02ed52ce1ce817aa9630bbc218531b96b231b4a56931b1b22029c1608087257d527e2e181610355395e04380cf020d2eee2058cda851f52b4636877307ee527c72b8bbb16b2033c11482c107e2029c6c58d6f0b422abc4908843109221cc437828f0dde092aa57caaf1add395e5ac8f4f293e08a416083f1014e3494421884910e620c443782451cae0a2c0ff81069a4b0fc45578d24a95b00dc60e45478f0614540aa8546a957193c3ce54a99e260912a52c2172441506e426941aa947029c95f535585fa4fec9aa8374a9433ec4882821521d1527e2078bbaa93b306c0538b56a9372d640538c1ca9333fe47f182171ffd525e6358b03179e3c5ca4ac0a7292721244378248a9232124053948f845221bc122548d858e0b445e74f5f9ebe363aa43c4f101a6042a01bc037036d520e32787d0a9031e0c534c5150b7a29a2a3bcc01021d51364529443a3d605f27bbc5a11eed4f4e39b8810a55f4f4c8e992af20214f4ea21820d043246e29d9d207288201bc1bd52058cbe1cb2865c5a107ce3dde09881929ceb01ac03782b09b0f0f4c1918270988303cc804485b85b20b1c620469b9b0e35a45a9838d0b4205f48f5819086af4814218403786ae1a6c01b82e3045e104c3ea83fd13563ddc33f86b11c6206c41718413073e39d442d864b2195216e11782b101ca216a73ac2e3045e104c159935900ea216ea208513010e362c16e93b1201d00de34d842f10b603bc34d83fd06ae26ac42d839f006e4fdc0f88e350032003c36c80bd0a26352e04393d2806f1a6ca3b83fd016a0d5c4d5885b073e1f5411d830b1cea50540d88c6d010e4ecc6a5800f006e336a9d9d42319b5352e044806b1a9633546638513276550561fe831b282939d61ab83fd0d3626ac42d839f04760c2c3f48f7718da0cbc1188273274a00fc0078e74a8873f941008ff69ceb1b6407588c7288639d242dc69b073e0d5c1fe830b0d623d3ca2687e91eee1d8c19781c1046208cc13993a5007e005c007860103e208eca40863f01d6250442d8e74a903197c8fa4c6398be2c0c6319479826250daa3bc4250d3551d622a90ed009609ba7bbc3fd1eee1fa234dc3fd0d3650062098ec985c610c23dec5f30bf21b7234dc1b1082a0614a3a82e906ae1f541fe889b13565134a3b82fd28024fd41ef948104a251ec636869b0f7a3b240d18513123f021c7d98f9d01ee407a3dec2fd06e64fec0d18161123e021c7fc902505123eca34dc2fd07fa0ce43de8ec92892068c34d47bd85fa0dcc9fd81a302c21ef434dc087073a1a6c98e547786ae226ca3b8c6d26e6520ca3c93f72492021c7d95483a6e638d4a3d8cdb03c6452c248922f29061964a42cd6b02622d52a41cb53026235a2a40c3fd07be094419b547ba88a010400d813ca6e70e249b9547786ae0ff44d5889b0ed6277ca00826104ce0bfc19e813d001e01040f8947728f3480c66d5477986a31345818087071202a47ce547587fa51c60d884150861519e0439014a8b3192c36f544d87fa1dc435b87e8a8931914335540187fa1dac4ef826106714f8e0f992c31c6a191480a9255044249ba9d0c01903e147d6358872a935b13f44d648a58152064236cc2c705ba319a1abc3570db2104c452518587ea25f2844c21b043e08149174b91a832214a372c3f50dc91b660db8357084a0d5c208908903c21b640f993f703e238d43228079082210548fa8c351722033c8c251f5a3ea395c8c251f5a7c62de28c2c2c7274142261ab8411082a336c36c9089177631b40f180cf058e43ea844c357082a03b236cc42706af0d5c8448d0c86af06c41ab82e30db246141cf83a51b22432c325864526a61cac398867f0d6613b475a8d5716b234dc24b83f5015247d44be50cb830a08bc4058e6b28123a540d5801f2802432c2c186711c49432e865938a8db31b640d85401801e00641fe81d104e209bc35c80bc8db30d5c171818525e236448c283a50db24d4a9fdc2fd06e1)) (q (ReplayFast.packedGroup 6 0x30b458183ef06fe0bdc2d3812f0306207697d83168fbf364401b8c6d1776336c3ef8e3527ee492498747df8fa6078c65783ef06fe0bdc7639231103a217c3ef86ed1086060c5a94d69830a00dc793803718da35a466d4f27830a4fdc0f880790356006c2c191809ad3078c657837f1d960f7c8bf92031aa7004c00d80889a6700dc6574c418b4e0fd4a0d89ae982f09d41388a1380924212497c023002a02f23b8c049008e0cda34dccdb1b1e1e0c6bf44c1a152407c079911686930f94123428fa12a310488241a98ce2522201bc037036d032e807870b202100de01b892f0352032c44d94d3085e0ffc14787eb0b6203048be8f26851f00dc49781a90196226ca69842f051e021c509428f8352032c1ff8771069200dc497839f0182317c025885d09820a3ca2a8c3309250a3e0d4842f074a032c01b892f29a6317c1478771065e42bc15a80c71a650d2601b892f03520e7c06594d3085e0a3c20983ff28d61a6c1a487ea8d3700dc14781a9085e104c1cf946b125e0e94065889b0d36534c3b88331182e19646a98c332936426a6a9cd69006e06a4217892f29a60e940658771065e354c857d375255d35a601b892f03520e7c065889b085e534c147841328d60204509d49b1425305e98d948520c51a6e60b8cd516a6029c34d4d53851e24bc0d4842f056a031c01b94d31a67032c44d8037183a35bca5d8b588f274e7c3c6c07700d6124a3c3c00f027906a60d480cb006e0a3c20980b507fe1f5417e83df0f1a4b9c0d88d3326620a4c44d93fb06e6527c6a987870f26159a6a9c0c529c534ce1ff93248f0f0ffc00b94630ec30cec0268338869316c48be83488e371bbc92a43498a261c6c84c41a9925e0a3c20980cb07fe00dc44d843103521fac3f485b122fa0304289871b069242a238dd3b11aa634ca1a4c5130ec24ec41a4833d28f60c921a4c473064b021c7d042958032003c05f41a9806e526c497828f0826032c1ff8431052a0c043b58771064a1e1c44d80370692030438d8c5f098e06a43f1c0d51052124a1a4d373299a41920d4c0cb125e0a3c20983ff08620a54180876b0ee20c943c387e303624dcc17f83d311361f5405a92e7006e030438d8c5f295e131c25d86a328c635a415d81a90346164429184670926190466d8087069135a6a2a88e509251e1e9b980cb11360ffc01b885d1ad203048be937525d6419485590b30f5e521214ac0cb07fe00dc14a943b0fd10a56147841301960ffc218876b016a1f541ef8295113624bc01b8d690cfe1e1ca4d937319b642bc34d86f90de642a4855848f010e3e726b4d3730196226c1ff803710ba03048be90af215a336c376869b96a6021c6b481310d3552be0128017017552b61ff87730b5e1fbaa26d4af273d1e1e3c3942d03160f7a497c28f0826032c1ff82e708620df47a7889b006e03048be892f1e4f021c509cf9b28f65334831492f806e021c1688c0b17fe2bcc09885a12899203e2d684d30b0e14f23b2c04502851d861c48cd48a2f538c021833683ab0e641c48cba8197032c6c841398dfe3732065c1b703620a3c28b80cb006e0b9c9a982fd07ee0e7c1738417030a1e343b294f1010e1d8475e8339067617ac0ea94450eda4cc409c80c527f51db66ea87dd1b991d96a76943a8ec3105c50a8a190ec1145e0db8d91010e032c0d88037057a0a3c17384130a2e3074a4d8df11aae212427b868f9062517a28bc037182e33545a98517014e05140a992bf1afa031ca5e4517806e335479383892832211a26fc61b0c2e0cf226cd3531b21032e3b680cb073e0e8466640cb819606da0f2c2b3056a08d496741c98bee17bc3d040cb9b221db421280cb07a652b414780372936021c5ac8df1257e21240638831275e0ac4087800f00de13b4a358d4a819736443b6842b074a109405a94ad06fa00dc60e83f32936021ca7092e707be089c6f8884910de092c33f87dd0392286406541c9a826317c85040cba6a600dca4d83f30fa60a3c3a38a13142e336c5ac8df102fe169c95f8843109224bc418886710de355c33f86850d1e043c12280cd019613b426c84df03921cbc39988910caa185c1118da703ca1cd43b288df1ade145c40754e1a9c236d2a79c2d1183552b616894aca9e3057498f54ef85b20b445f754ed8c3a1afaa75c64f0f41520e32e9482a9d301e415a54e7838206fc15954e5a4a6472c12190948cdb0adc33682b2a9c70cdca5881daa9af01ac9cf4de38c421afa3b6d4d7036d1d8617e876d0ec2378a3c6c7d90f19538662f8deea9bf317c80454dd8bde1afaa6dc15d02b200aaa6cd3af00f20ac2a6bc28f1d330fdc992413988260fdc973833b07be04e474c54d5881a38b272fc7d71cbd534e16882dd182d4ebe9d782b6a8d74eec05d8019046a51ac9d7c2b12733192ca04531b9832029c5aa4e1d87fe4d7a17dce1d05f6342a8bed3af15e602a45ff4e6d812e45f26f6c5750a0133366f68d9098bf510401f801901750a3e0db8037051e0df498d889b18be021c60e889b291a02d42178425073e0ffc3ea8ccd0b6221743f586a3063e0f7c11c8e6d0022006404b81f101124e640f18cda999b52340608ccd275f029c9d74ccd9f3638d4a3d908f20c6078c66681311639317e5818bcf18be5346043813128862abaa67c749101153365ac81311add0c363c1830ca997) (q (ReplayFast.packedGroup 6 0x201c43b82f503c20a2a7b5cf6b1c594c6e20083dea623188c3bd530f8c421af240ec3ed103a26e297dc023003a039a96cc099093d4a76010801b01d549263a99436a2ff1d4c6b6517da5f6060a88ec3df038a0bd4857c3ed025e1f7e3ef8182a12305b48044f41808e04ea0f3c3ed13724bec0f34f2b8d62305c3f44f27860a0dca290c5210e893c5e010801301793c1e01080bc9dff0e041894eef826a2d1a4d5c40113553bb613a82330dcd3b3620a83a908613b261d1843097b316bc5ec4ec7892e13c4274481d826e2072736c30306e937e635787e69be33bbc4244d898046005405d47678b621d9a6b4c5a51c2134ce33f93f89a174bec0c74cd987f61faa3b3c6b50ece1f9a66ac6430c011da63b487e69777003c0754af3818e252e20c949e910f03440ce4841a98a211a1c7c2a71cd90c56420888684731d1c3e84031806e08e4018894b057a0b9c18a8cad16ae021c60d949d1b120fb41ca812f038e063c424883110ce21bca2f82250e02092218ac23912960b9c15e8031071e0e545ac83851092211c4378883183a0fbc18a494b806200dc4a58031006e34cc66a808715e60e5416881c7177533560188d33070a211c441884910de0fbc1ca8c1d05a20c560e380a7062a0ef41224031847200c420883f91d912d563108b54997708bc9728ca984e2321e0248b7698db21944174c67843249425aac04303b91b6616894a2847308e46c88b59006e32bc2d3818318da362c36c88491062021c6ab80d31d9926de0438405825e47da201c6170cd617c43bb4239806e100c15e82e9047232b46358b57183652741f6840510e2212c097818e8473100c1748b5907ea0af44db8385109221bc5aa8395047126de15e89b696a708548794403806e100c5a9894b995a0e544a54b538806523401b8b5316222bcc0e38087072a2eee80484d523952d4e201948d16a6526c04394df21292d562028c1c84730e14423888307ea2f3c11c812f038e1f7418c4b53872a26de01b8c2d17ba021c6fc94a2880b071ca604403806210449884031806206da0f3c13727fd00c6018803707f210b44db8031085a0fe401b81e716222c74579837f05a2071c8e591f127d63bfa0f3c031085a0fe40f383c507c20f0401b8b53080a2f9478382d1038e029c424886f048a0ef46338402880b00c41e083c503ce0fe42168b53006e0dfc5aa8087201204bc202914c870b169c0c14315838e0e143ee831496ab00c41fc82d118392d4e01b8bdd05a2029c6439095278e51ac8e5800f007e4ebc804821903fe494490c8b378c8a39aa0f3c1b7006200dc1fc842d03ce26de6568cd906fe252a0f3c03107f25234216803703ce2c445818b1d15e6102c1bf82291dda37c20f3c03107f25234643817f085a0f8485781e7186a2f947938f0683cf52344db840b03cd26e61f685a1026e064a4a5ccad29e6306ca4e81c7212a4f1c8e54285808204ea018c1b7006200dc209843105c60a146568b5719b2306ca4e82f706fe0fb40e3812f0fbe063a142c031082610c417182bd110a0a14643838f05ee30740e38b5908070fbc4a58de4871f00dc5888bdd1952029c6f288491062517c27b8c96870b029ca498de4850b00dc63e8b1d19aa2f94783868b038e5252018c031036d08e601b8385185907ce02884ce8063364401b81f3291a00c463e8be5186a3c1c58e83ef1e4d00c60f982390806321c14280310ea21d5ca4687dd071e3074a4d8b55025e4f7a1c7c9b705de0e3c0f1840b1d8e37c41148563181526de01b8c2d179e2c0c78b82f707de071c4a5c12f0fbf211c4418312850b00dc795894b215e2d4c91a840b27ee4b0c6f8911d050a4a72201d48d0862100c3ef8d3324ae3bb43ee838503cf078c6f881e724320a149f14385979e071ca4b41f399b608e401b8c87070a34cca3882e9084e06c40c28c6d0fba4d4c0f981e31d96480c918826104aa46ec1ef8311229601049c24405a88a010400d813a83e750440f986450fa10e3ea4181f2870b08e4643803716a60b1c0f19257246a0ba4a0881f30c8a1f449a9423984720e3c3a38037080a31f45f28cd91e0e2c741f781c705a2029c4248847188221bc441868b166e33541c2888585ce4c92202c037071e47c411c8747110a53bc1c289b7195a306c68582f7038e0fac202842125b20c524dbc037070a1d1c6998b5907de0bdc4dc48858e8e104c21882bd05ce26dc17b837f1776306ca4e8d89038e0fac18a888510de092438286ff0016122c8f04bbb8e8e104c21882e7136e0fbc1bf82f716b226e660e81c7197637924dbc037195a2c446548bdd014e1a2c6204239847206da4a5c03703c630b417b8d68806300dc65689b7137200c45884239871e5234a388427190e00dc0d88185215e08e45dd83ef12962f9461a8f07163a3c9e0e394909777306ca4e8f41038e42449e391ba92971d1c01b8b531776078c4a58ec715e608a46f8423983e607c479385ef003208e24a5c17f03c62eec7658df1044e0f7c4a5812f229542be01b8cad136e26e45888c7d006300c46164df187de1f4c17b83bf109637c26b4c3ef179e3c5c0e38cbba7e6211a643c03718cd00c65ee8031192d319e1c4839518f91f7e01b837f195d0e3e3ef81b6870b0e1463e838f19750e161bf8385190d1f7ea008c6708620af417481b11ad2089c12a87de96a7) (ReplayFast.packedGroup 6 0x55e6ab48edaaaef16342be891b2a661342aaec7a70fae55d4aae8f48aaeb1e9c3d987ab1e2a55547a255739f1a1eac7c555718cde1bac34b556f9e7e552477a556d9b62081c6da556b915e07a266ac1bd0c363352ab4c2051e01551eaa38f20aacf00cc900550b8fb21f5c21e950a8e9724143a5869286df15441b746838d06001c47b55658e1e1bd4784436f8fae193c1b787a4aac71f5cab0c64f0f3545ce0269172aabf1f5c3e3955caaab1f5c3ea9554897b1f643ea86e90e1e1c0c6e284bd1b995576326854d0f35556e304941caab33d6c3d58f5ca63b1f5c3ea832f0f9a4c72aabcf110e6e3c32aaac32f2639554e9a0812aaaa315443cd4cd58fb21f5c21e8cd4aa9f012412f87a2aa931c94aa4554d82e63982017c02f0c0a522aaa5c5370ee955263ec87d504c2378aaa3c1711d0955163dd87af1e5d550e3ec87d7037a10ec3138600aa8318c43198ed2aa7f18243038f44aa7b142c8764ded894a18344cb850898c7318c2528decaa770e944424ab5aa762b543488ab4aa771a343458ab8aa7304c44208f76aa6f1acc397535f87fe16ac9af4ef78092097c0ed85e51ded284e1978a12aa6b126c268553384be16ca9c8c25f1cf9242631e939091cf12ac01c890911cd073601e81ccaa6307f47fe552f881e033c2dc8a58aa5b32cc3ab8d74aa5754ac7f7902303fa4002a95d52b042a08248e2552ba3c607fc9185529843608548ea552780de07d23c3c01b0f0d0d5e1fc8356a9fb064446185c6a82f0fec3f4540d8b2a16d4a0694369c330ff41e98e18833f1b94a0b819ea93b1abc3b44a3f87f63d3a51ec59b0b2a290ca7e8a3f148e527452493df100628f2a4ec59b147e1ff45234a3f8b3653f42ca8a43147e1abc3b48a490b264fe44008a3c83270fb40c950eb80ea4d125a9cb5321d5151e2de8546a3eb0ba48fa48a58b4a2292493c063124d51be1f3949c9d6b166475a4c338c2e30ca290c3ed28dd0c1e1838520aa4b0f640c5867f078e09d24e6d4e713992c061f88b00aa47084c0fd923ca9eb10f40df94f4aa43008409e551f87e20652a8ec21d0436083c7f6551b87820dd2a4ec3f12939546680781ff243d545e31184548813102451c551580f24eda761c0cf1d85544e614918515f554466a580f901ea03f47d0550f820a040c7c8550d8032003c05d550b8ca2180230fc4c70c3d542610c81ff2479541e08e813caa0b07ec1088ffca9f706f4a7d5503892610ec2278600aa034abc7108f011b6a4fa61068ec4a7c34fa49f054f380ea53caa7fc771277553f62cc859b149552761fa8bf4947f166c2cb8a3e9beb06146fa49218b3624829f4d3e90436087c7905089a1125272a7dc1c104e153e631086c4a9ef19fc0c554f58ca21a7aa79d3f705860ca2a78d00f0412487a9edc61d27b61b12a77c6170c360ce2a71cb2d19de02a455654e18b36165c2ca8b30a9bf3e748048103203d361e1fe8d86a9a73e8481d84ab205953361ff94630fdd422684494cd040e08747fc54cda1123ffc1019020a99304f4a714adf85fe2b7a96dc6a90d5e115256fc3d706024b6a4bfc0a915bd0b2e16a82cb12fd53162f685fb0d895306310908c967716642cd859716753cf62cc859b0b2a2d32726cf3d251d262e4198b208163262c058461f8c3e393215cc3fd05712be61e583c1067d0106020833e87d30f9c1f283e915f152ee1e08336a96302ac0538ae29c430c9c7105499a9625304a5d820104325262a60d4b10442082ca4c54bb9fce08348dd54b1a96252ec0fe8215293152ee91781ff204152c68f091c304123fb2a51c6230ee9527e1e983c5067d52765e49219244208847fb4bc997924044105900897930834104925094cb01cc03a93fa94c7298c5328bc905a229da531c2d914c5526e2f885e50ee93bcea588ef294c70b141678a629c8700647214a65858e0afc53245fd8bfa17ac3bd47698b5e1da2a4bc40f14715256217913ca9270afc114828ca92316cc9f593c7028534ce2bf8d3303154ed69ba863f276952360a794c9147120763a9881ca90b02b4832548387be0d54158436986d24cc25c8c14f17214fce30a92f2a63b18943bb517fa63a45fc656531d8ea24fca97dd2fb263a1802a35d0270f6a40820abc06b02ad516e84281dd0c421fa2a0dc03f27452eee0088bbaa823004400780e88e7f4b5c39f8590935b103c06789aca63b184401280e696a74c741108b52a1d743ac88c821926394d468a5915b040244f28ffd0fd21d6080488c4d6fa3e24fac3f3468f8d1e21224dbc5af260913661f684d889fb0a8c1bd44d98b4247fa018c037195e00c468683e32822362c16e8b5909b24d42018d4111b160b7401b8caf16b20fb401884d9935613f469b4031806213641be8b591b2200dc65783a319b626dc17b815303ce35fc2ac8d6ea82300dc6578c1d1b16526c112c1c705ba021c1ca8224a7ff0d0c0f44eef840240e227ec0a909fa25f4424883128b5229e0978eee901f47c49f593c7114e46f440753f38e9e327a636d1f127d61fa2436d4450082006c0a04865872a3f9a112cc6d049221b4438886510320894385945e98db1bfc382822518da517a9f1c3fb1d93104476453df87f62f629d8c3e3062d4e1628e8590a6ef19349bb5373826a50da992c5f10a950c5618a831690ef3c6c125480787020c5a0f0c85110aa)))) (q (q (ReplayFast.packedGroup 6 0x9ecab5490b9d9e391c738831d00ce41b230cc48b0f8e01942be8589263a14f43ac864f0c8e242c7678e471dc614ac3da86189217191c98e848b0f8e01942be85890a7a1d64a9f86310f660d0c3cf853f121222c44818a1a8f674c7472580692a7e18c43d98207238222c448187b51216196a725d53f0c621b8c47f8a1b8f6a196c103890b8dfe1bcc7c095491e111ece034931d2a7e18c40f4820d0f6615061a289012606242c18e8540921712346d247b38d9e12346e847599e76397418e852b113a1b8c9b781390c56193c3238edb1ef201a448488630a7e1d643cf41398fae1e6c3ce853f06c6242476d40658f8e122c3eb90c7065a46f430185e50c420ea43cd836506c614fc24680651e7637247ba8edb0066242410288ab1e024c0c12f93710956380a032c6310fae1e6c29f845700ca118c4588903068a04e410686ff1dbd1d661a181e90d9e35d236ac31d260624041a2c7b50cb501861a280610dd218ec2458435263a123436a87591b92375430487ab0cb6240447f930326de0c741bc8da51b52431c8b985250f651d6603083450daa18ec2458759218e0cb4301890b1436390672089009217431c301832d12163a141bc88ab1c834c0c99a941c9217431c2f2832d237a45cc40585631db60eb417495688eb301841a286d5263a144431d848b0afa162429e890b1ef639743078737063a14ac44e88a326de24641bc93d11d0a14fc2b387a710221d6418587dd1eea1884a9681dd1db6004c007836102d1242e98e863b0c12286c48088ff26064dbc1bc820d043e390418e8e911dce3c34405836100f2192caa485e503e23e2c4858f849c83087c1068e411c8e392c405836100f2192caa485e503e23994730890b8a520a64471802f1bb91b56246931d0dd218ec2458f3b2aea36f4a9f865b11fe4dbc48583791cf6083410f8ecf1dea202c1b080790c9655240f88f431e7e09ec36a4a1f843e3bd250dc6e91436196a3d9c5e50c42202c341958d1ba91a0e30487370f56196c4809303122e556ca3984450eb21a0c6e64345943e01843d986e90916516438f8f7909163c8431d8345091a37249f082091cce3b6a1a2cf210efe115c2c183d107ae1624742855306ea150c1a28cd29ccf122caa48f750c1a00cc73388ab115a4c0c48693710daa12ac13d8ef71c05399e471933b1c651ece50f80610dd218ec24586090f66286c32d890111fe4c0c9b7890b06f239dc2468db927c200cc10695490e3e4da47658f251e5212ac36a8df304f63bda3d9c6e90c76122c3d98221043a196c47f936f12160de424693e11b52399c38f8dd111c61b548a28da0a8b312349f04a1f89163cec78a82210a8312346de40618a82122c0308f3b1ef2287c7ba94591e024f4c76d848d1b9252243ee8f7b263a08247905489891a37243ea808715b9516624587d928b2522476d545989165162aa6c7dd1ef5287e3ec87d504da1884aa486bd1bc6380c78084a1047600e450f9371114254b44108edb1dca04447194a1f8c1e287c7bd552daa923c04a2cc205179312346e440618a8218ec3ec87d50f5e2f247a1860928b23e0413686212a921af47058f09094200e4386806126e1516630487af0c761bfc32d8901260612346e88033005e087c9b88e0b1e12128412f80c0924b38dc79f80630c1224929e9c7d9053651625e4c7d925da1b743258bc89ccf3734aa48db49b171824302956e9793122c6c586090c0a54fc7678f3f263a081c24695491791362e3d7863b1b16081c105820d091a16342be87d51b7a36d46dc95490a524c746e684d31b3a1db42558d429b173b3c2468db1043e3b14aa485291dbe37ac37f8061005d286e3bf9591263a55122a0d3d30de64f4c2a08a1b263a55346ca4a1b891656446ca45418916286c2f2877f0afa1f542c485410fa2431c29e8d971aea15946c587fb1a260e94659952d026a399a863c04d218d150624593d3263a1e9c27687d51b2e12342af85630aca4f846c08d751b160af4aa485410b3e561c23088ff26de171c56b88e31ce739cc47755879e4a08846e653d38916287c7bd93d31eea09b4aa48e031e021bec2468dc901fe2b5a9e9c6ed2b1d287e8a0931d1cba3c8424681731b91286e24587d90fae06f450f860114364c749e995871eea1234aca53d3ab124f4aaa6c77f2a894f4e98e9141091612349f095972a9255347924a1b837a1f5c3ec8601002e07742458a1b2b12564c9e9848d2b2f56546e653d3ab120c2c1968a25091656449e9559389165644ac4830b2b2e0cb451293d3ab261bdcaa48e4b1dea4f4c7865597891602049f0954904423c9250dd591002e0774185877f1e763dec39b88111cba0cb42468a1b1eea5656aa493e094371bb43e88a1a943f188450f86ed2b27122c3798f74943f122c31295910c42180c31d8a1f1eea3cfc7c2865b120223fc981936f063a0de44718e611d1238dc08c8073025606d429f93d11b99287e2458625143e56463d787a91ef5287e31286030916287c7bd958f8faa1f746cb4a1f8cde18ec21a865b11fe4dbc485837911c6287c40487371d2238f403986d5091a09ec6ea81f52b1b0834773558b891a3752ac4c6eb1449561e3768a24ab0b08147715583ab0216342be95492722134aac0c58d0afa133413684caaaff0f6c1e481d703ba188413a557d99aa06f4313957baa16) (q (ReplayFast.packedGroup 6 0x129c081800909ba38ec36a8dd10f8e3de431886092106087410393031e523b8c480934b121e55cc32d47c78fae27b432f93148dab115c3eb85830b12087c10d82051ef23ca477187850c8a39bc2a98e8d262a3e342a189dc888f05ac017836f2b02111c6e886d50f8e3c2410d82051e523b8c8ef87851cca05b474647c78c3612942948e0b02022aea36ac4570925111e1b784a50c1a19fc059816b005e56042c685830afa16242238f790e5a0a0c71c829511564c0c03280851c15111e37487d90fae06f430d875909ba111a059c16b005e0dbcac085d11f02129436a8f7901663c243848d3c8167186c2e88f81094a18343ea85291c1600e403288a110421f1c6e88101016638ec2f08ee304123ca48ef8e6502da3a340d193d8816713740468d1d1a421a2c05947c78c3614a4705858d0b0615f42c491b304760a0c71c80f7011a02ca36ac36f02d600bcac085d11f02129422b86550e02347426e8493088f0a0c71d416b805e0dbcac084db088e05ac3e385d11eea1bd468e802f2b020dbc22b844709b605ac3e385d10926129c70380850bae1b522e8c7d90faa4c3a0b5c02f2b020dbc22b844709b61f643eb857d0faa16240de86e90ba209b431086c50f3a08ec481816b262a276424984a71bde08746f990c7269614f40308e0d0a5627ba0b5c36f09b609b401795810f3a1f643ea86210d8a08ec48185f302d6129c6f7821d043e081c6f98d9d1bd6431c9a580430c9e018470681dd1c1e22c61858f0282d70dbc26d826d005e56043ce87d90faa1884362823b1206182422b849302d64dc498188b09207380c7808103001105ae3ce862104da00ec01c8de102d637bc863821d1be522c626d863711564e5402a81b48ba300bcac0836f0e52111e26d87d90fae06f430d85d10c36136c3ec87d70faa191432f86bd0f8e3b7c43188ab0daa4c0c2948e070072129c22393710cc2149430787751f091b561ed83d105661b523e3c4a50dde347236acedf1e0a1bf413f8c5686df00bcac087d90fae1f540de8f3706de3cec30d86d51e7e1af438a8f4309b627fc36b46d586de3cec0178f370fb21b5437486ef294e3d0a36ac02f1e6e1b547a184db0daa3d0c31b87c7122222c49ca805500ba240a36ac6d50cfe0dbc79d861b005e3cdcac087d907b61f5c1e481bd0c7e180400b81db120a37dc13a84a90e3a278a482c36f1e76186c3eb87d90c7e044476786110a523bd41028903836a36f23e3c36f1e76186c0178f372b021f643eb81bd0eb212a46fb85291dea1f1c315863f0c8a3d0c767866f28411f1e3ec87d70ba11d6668e89d90daf197c30046d586de3cec30d802f1e6e06f471384dd0dae22b446586d50f663bd42948df68daf018c3ec87d7272a117c471862b0c7614fc7a18f490dba19a43cd46d589ba1f643eb890d0dae3d0c31f85d193fe18021b7c02f1e6e5604318836f0ba2389c14a88ad1162232c48186d51dea1e7479f8701277e1e9caba8f490f6637dc29486251e8a1ee478a87590dbe36f43dfc20d1d9d1ece25480f70a091e763ec87d50c420984362475988e64d2c79f8f450f6a4efa36ac21d043e081c3878f151b7a3b3c9a5806f283e54fc7a495750cb5174632a802f08ae1546141849286df00bc79b84db09ba3d0c71381111d9e08341418dbc852b018c26e91c082d71f643eb87d5037a09b43108e030c02197c35e408584be05aa032c0392915018625284a71cc209b46f0404d9b9a087c782402f809a123404280610c0e18c4032848b0faa4f843da95492b0e1f7437f865b1b26240447f850d26064dbc69f802f1b7236f410582951b610136246808500c2181c318806509161e9c9f095492b0e1f7437f865b120223fc4829303122e4dbc0178db91b7a082c18e8db11b4a013414a86930ba2177411d875b0616075a14ac4a10956367412f8bcd052a368449688e31ba100be04280610c0e0194110820d1e2a3b2c019802f26e237cc250825f179a0a54711892d11c63ca2030c06500c2122c7908f7d091a372436a836f0aa11b5624695471b911b4638f93d28aa3082476d408580ca018424580851e423dec8a08e5d0aa23b6c1048bc88aa305cc368408580ca02143048d8b043a3c52042c0650aa24504312863100ca01843eb87d50daa3cbc78a8e4f0f7e00ec3ba852528e622749b78759010a558c73b853f00ce118a3accecb041a12346dc46d58442082c368848d1b611b468a0848d1bb23694042816f1b51154679682212b150196030848b263a01947bd8f8f0f8e1b7c773820d2b15019698e8061091601947be8f490c6254fc2468dd90f6a1b4432d890126060c74a0e8e690a4a45cc2a846d18dfe1c3408a95491e2115462458f7d0c623a4c2468dd90aa205b47344551891a376498e953f218e0cb431081150dfe3d243da8e410cb5150637f865a80cb4c7424587c70aa2150409c80651cb904e679d860f0dbe3b6c034863d037610d42be87d50b12049c295831d0a7a2274371936f0272242443186470a7e3de43cf834303d21b446bc94cf1af515063e386df0dd24c74318953f0a823b3c03286d51c8d1b7e3eb864f06c61e722a0c6e9263a54fc3188065041a150230cd53f0c6222c448183448aa31f1c98e848b0fb21f5c2be858900ca14f43ac86310c321e6c3ce853f0aa20d0c1b1890b00d21ecc48486df1166) (ReplayFast.packedGroup 6 0x18047b88e590c921cdc18e92cb1ed102ce0048f4d19aa3d840de86252a1602ca1a2c0091e9a33547b09581068a37fc20f8f6506de1a547b6436f86de150478e4685843a08841058efd1b8a3aa476b4541844211ec6e2441f8fb21f54a7c436f805e3cdc304806526062404aaf8f710c5e15021a2c0091e9a33547b08f3704da01249e38f6503b60c2c3128f6d005e0d141968e590dfe01321a2c0091e9a33547b095810f890136304831d10224c0c2ed8eae805f1eac3dc8f712abe3c72004c02f2b020dbc004804d1ec218c4304841f1eda1e8c7b287810d0a37fc02493c703b61f141968e59063a2274981936f12020d1477e821f040e1c0c6e28ed70cb6243c9bd43458c62553c71788e31ed24bb437483448f8b3c74110821d1b8a021477e4685805e56041b78009009a3d8420f8f6d0f461e047b286090c6210d43ec80652606240434291bd065a3c74105821d0f723b5c77e8461120a3da2342c60900ca4c0c480933909563db42be87d50b12396429e852b17f6276c694868511be1a2c3a4865a8f4709b4310879d1dfa087c10e82071b8a3c7476b8043121e431cabf8f71116239623c0c23b06de00bc004804d1ec218247b287811ed219bc37587a31bfe12ac46d80648f470024017804d1ec2012412f8efd043e081c6e280a51dad1e06004802f1eca56041b7804d1ec2107c7b686090c621e046ff825f1dfa087c10e82070e06371478e8ed7121e192c7b8880b0f563a0432d93dd06f11e06004802f009a3d843ec83db0792160c1e8809f04ea241476b820d0416371478e80430506481c0d593d8883f18243ec8625083e3bf43ce85291eca37fc25580651142241c34a823b2ae23da448280b39dae083410580b28d2b18940ed8ba300863c7430cc2211b89107e10f821d016737149a58f1c809b00240179581009a1e7477e80b3263a3c7410d84911b8902ce01780092b02186c02680b31ed21e7477e826d1bfe420471787d90faa1af422b87d70b0616240de8f6d0c32191403a94090c02005c0ee841f1cde1e141d08f711d02154c3d48a0a883f3bf41e483d11e3a10c420f87b70f451866004802f1eda560430d804d01663da43ce8efd06de0f6c1e8857d0b123b5c159827f04063c748ef8e590a7a14ac630404d8c3600241b7802f2b021f641ed87d707a215f42c481bd1eca01347b486370cde186430086410c8a3dc476b87811bfe39f412f8efd056609fc10282031b8a3c74141934b23be38bc7b68e590a7a139434a47818376183421a84ab00ca22749b7880912121cdc3c08f6d0f92350230cc009005e3d941b7861b2b0218642948dff095627b230cc009005e3d940268f691dfa1bc400b892907b60f2413a83d10c321cbc78e84310f890136004802f1eca186c3ec83db0fae0f241e881bd0c7e180400b8929009a1c7477e82750c323c74218841f13a91e8e33489ce8c3300241b7802f0afa1f542c491df1426396429e8f6d0a5618463ee8a04809b1f64a53400986de00bcac087d90fae06f4004804d0c3618fc3088601002e24a405986dd07b60f2438e82750c3212944f646198e3a3c1430c81111dbe0814a208dcc8c331e8c71b40b38fb21f5438a86bc809b0dbc05984a5094e01347ba826d1c05013630c800906de02cc25387d90fae2434026826d0c42242c6ee938b0f4713744ff404d801218641b780b3094e243431884a50f461ba4782804d1222087410384dd1e4a3b7c492890f269604543d58f848c3300241b780b3094a129c3d186e9005e56043ce8f751c0e14a4aa786251c6e3e1430c82948f4700bcac085d11eea381c3d192ed0a5102ce004836f005e560422b87d5016617443e38f751246154478081110e123b6c69d820309263c849a5954c924717447ba8923054203ba491d3d31db6183471992ed124614a44558e03260601923e3c02f08ae124c02188f1005e02ccac0870b001227749768d1d0a5213743e38ddc93bb02cc00487a3921a15463ec83db07a21b74077864b056102ce004802f2b0202cc2a8826d0f3a380c3d1890d1bb924463188e3702d6387c325821f043a3684711890f2696202c71f8e3d1c261eac9e48378921b04444868ec5043e0a0c6d8490d841a081c1418db4921737bc1038dea8aa302cc004802f2b021f6439989050aa21e8c485954f1bd608341418d9c9217386c6ee820d010a36823d1c4dd1a4515463ea8f751c06012412f85290f4618947198f7b09ba1f7469040b38dd20dbc0178457088e02cc39987c70aa238ca3e3c7d9001224141b7844721061b5444e930326de24043e349058536240e32586e68f8f1e9c3eb87bb121214fc3e392152a891f1e3dd820d0f4e0dbc30486312aaa1f1c14183451ba91f1e3da8e3c81670dbc3748447001200bcac086210f3a02cc36a8f010f8e38cc0888eda8f8f0dbc01795810afa162410282031b923c849a590c71ef614f472e852b1a551b5631881398c122642059c02f2b021e74310800901661eec09c820d2ad104e63dd86d5040e04e46e447bb8f4e3b6c3da87bb1dce555476541398f4e081c1018f212696431c7bd95911cba04e47be46d59e023b146da820b0f6a3bc49a58f0c888f018c26e80f721e905ae7198e1f040e386a059c7d713da2602004c36f005e56043ec87d5037a05ac05986e9088e3e0413686210d8a1e74705823b1e12))) (q (ReplayFast.packedGroup 6 0x557c775404d8012335400381d31eea01341068ede809b074c004804d1f0201f44968060809b01840e98f3f005e002466a8f750dea06f41418edf2a1618947c2807d28aa194443e8065094e381c024825f03ae11b4185854f0a9a045475287ab065a0132141c1d3001233547ba820d000d074e032800919aa00bc2769581037a09b4310879d2a16074c253890b1c05074e0de80090c42542c01784ed2b021e7466a81d31e75019601784ed2b02019479f879d00c101960048cd5000e00bc2769581037a01947ba86210f3a55ea0b5c2051db5019600380330c124da498189010012001c01784ed2b020184110820d0f3a3c9476f931d2abe01f44968f85022a3e0431787ab0dea196a030c0610012335400381bd1e023c1410686212a163b12030c00919aa10f4003802f09da56043eb81bd043e08147ba8edb0ba2107c32893148013002401784ed000e02042494009800e00247998033005e13b4ac081bd0c3601947aa860d094a4dc4450890700c208ec141816b1eb10a0e377942a80c30024799802f00ca3d542528007006618349b8889d0c3610cc3ec87d7037a462449480170c02191436f8ed31eb608241978f18800f00bc276958100121f643eb81bd000e186c66a8f331b8201840328f55094a05ac7ac875905060a020b5c7d90fae18fc4f6860080cb002466a8f330c3600bc27695810fb21f5c0de826d0ba237ec25389ed0dad0186004800719aa018477c802f09da560437487090ba23d52030c007001233546e091b304763ccc30d802f09da56043ec81bd0f3a14a47aa8dfb0c1a129403288a1120e018437486ef068901863ec87d728563d6431f871d13c61802003c009000e37047a8804300c237ec044800902d63d540378ed32a820dba030c06106390dbe01780091e66420c981820b12023c649df931d0f6a3d6a18ec0091ea23be483f858285031384715416b80123ccc304802f09da5604136879d0ba2107c6fd8ef90dd208ec01c84a721062284981882112023b94715858302223d64316865b043a3c6498e890f2ab1001e01784ed2b0206f4003816b08f63734310879d2a1655b2042c2071b61018601784ed2b020212026c04d00c1074e77a82071d9d05ae003843d005e13b4ac087d907b61f5c1e881bd1eea3cec13686210f3a380ca8586011e02129c76d864902063de4159827f14f1001e140816b087a00bc3ec87d7037a37246e88dbd0c0a1c043248433094a18043128dd503a60dbc6ce8527277e240447f93030fda480418e8445000e36943a585dd0a8236c41038db504be4f1c196820b1b711506324945500fa0d0c236853f0a9a1e2c6ec45279b9218cc3178db11bb201f4496941f27c10dbe25287010c0a420c4509303120e240432d85d90c661a5c6d8824100fa24b46da41d38f561ee46ec955f1b7105ae017866f0dde0a046e48dbd0c0a18b4252816b1b6a0dbc6ce9083113a228498189071196240434993bf03a636842938db1053221f2293cdbd086606ec10588091b721d2498e8dd483a71bbc0e9436f805e36f425286c909da56041ed83d10a52553c2f286251b423754270836f08da01f46d882bb15dd0dbe2a6855f1bb21eac68f416b805e0a046de84a50866372431686050dde1b2433f843d09da56041ed83d10faa0f5c2c482bd0bae239c3968c4f1b3a34ec0b582b300924f8403b9301283e273498e81251bb2375419686830eae324a140c0430a4d05ae15e86c907b60f4415b887d189e0a040b541d389c21eca017c009005e15041b7861103a63d42308ccd5091e37021b7c541005e0dbc00487d90fae15f43ea8589037a1a547998f510866183430d86d123be4c7472a853d1eb60c74295889d0dbe184430046df8c5618fc32086451eb23d74769866f0e6e06ec40446d180123c6436880091e320dbc0de87d70fb2186c30080091e66086c1048ef91da6560c2f085291c5637ec25580f312911b4632282091da51506017854108ea00242468dc08a83150401780090d2a3d6410f820d1df21b44769469588ea00ba342c21f27d11506017854108ea1234316836f0dd618140048f331df23704342869526062404106865b1da61e9c36f95552ab11a560328dfb04be284c9e38f5b065a0c7472a468584423c622a0c02f08ea15022ebc27b04fe21f46d8454180120dbc3028f3311ce37ec103821f1da6175c6e0436f801211d47998f550c42552477c836f1ea215046e0804303ba0c2c3428f590dee08741038f191da6243c9a5832d1eba3d6c72a87ab00991a162a08dc1298208ec1368dfb00720dbc7a895491df21c5c2e884a126d222844108ee51c5604442c1c2071da515061b78f512a9211de10f8ef886df552477c826d1bf618843ec87d7037a123c6e080ff040a3b4c32289590c010d16a538f5883a711dc6e4402f801206f4ac08f4d19aa3d840178f650c421e74a8580b39dfa081c76b402f868a3cdc0048f4d19aa3d8430480b31eda00bc0e98f1d06de3da42308901260601946ff825f043a3bf21b7c1d31e3a00247a68cd50d0a3d820e9c0091e9a33547b080b31eda074c76b945500fa0d0c1b18f7106de3da44968efd08f6087c6e2436f8dd623f20e9c0091e9a02cc7b683451e6e0dbc0e98cd51ec208342938dc486df33547b0863303761824219843d0fb216343eb83dd0b0615f40de9377218e) (q (ReplayFast.packedGroup 6 0x1d663468d6486df0b8c1b7474b8b621afa3a4c0a908c11a4e2cd869489e70fdc349447788ee13cc27f894c8e2719fc38947379eee04c4a2146ff931623aa2fec4010c321ac44db85fc8dd7100498246df883a2af236bc5c711863dda368c9b5130a2c844af4697902e23bc2e346958b8e230c2904693874a10c2343c1532a711a0e34189d909ea2522342c389038e0bdc857468389f613bc4a646758b36165c4b24655909e3b0a31acf39086118ce33483a88c4f1684924461988021ac43f446118802485a220c5b10881182e4dc88d30a6118162178fe48bbb16bc2ecc6b127f1175e3588dbe8ba300a400b813a8b130e7c898453787ee14da2c1c5b11c3915368ec91c7040a3fca2a0c4a5022914de17e839f0675149e17e839f08220dc2292c6690e65141676388c1108512f63488d6488ef254c27a89f688c304c4a7e444b818e0422222ca2d0fea28ca220c43f087650c21adc5ab0faa10fc220835a883f107c27284db21fd107e91f84dd22050f7617192fc86b706141ad436f88264de21adc5c10b210d1650c831d944a1fdc519427f8c6241b49b441d78b5251a20e9c2e51d4505ae1fb953a816716dc4ff4085908e2344297407d86b61f92032c6710cea0ada030c5e50bde1b02026c5ab19b100be3da86ff284d001e003847f00ca00bc7b0804d005e3c7400384870c310136017800703e60cbc03e8f6d00c2550c026864f1ee21eac30387370fb210ec3eb862727163da4315830b0de6196c48089170eba149487684872aee371410f8efc80fb11fc0034061800e550c0268645005e11fc7b0404d805e001c23f804d090a3d82026c02f000e013423f80b2809b001c032806108fe0132032c485000d018601790f91ec10136003802f1dae121c1068dc4805f001c243802f000e0134030806500fa3354abe891b1ee901f600395431eaa3d4448d864500f901960308007009a00bc0328f55123611da032c46f000d0186003804d005e189c0de8dcd1b82246c66a8084809b00bc0039543009a246c6e680611e4a561c1048f750c8a3b7a030c007123600bc276957721da12147ba85630c4e431c730820d02da3b7c744842f28d9013603084ed0fb2001c21d87d70c4e01349c595430c8a1cc4032821f1ef21bf418e406589da1cc47808f092aca0c72030c4ed0fb2001c21d87d70c4e01349c595430c8a37246e8956509b61cc46ae404d800e550c313804d00c236d425e86fd1b9218fc6e84061809a018438786fd00ca001c0b5954280c30134003954303e6074c0308f0083a718fc37c8f08809b001c02681d3090a3c020e9c0072a8601340eb81d282d718fc0b541d7800e08142428eda83a70f6c1e88db51b62372431f82b31ba2136c13f865f18ad013632a800703e60184ab6402f800e189c0de802f03a601340eb8085068a3702042cdb51b92542c042434583a600bc02681d71b9236d4042804d005e075c6e48701000e19fc0e984ed0c4e10ec3ec87d727161cb46e8831d89b635720ebc487000d013600381d3005e550c315865519aa18fc322804d0912075a141c4dd09b638ea0ebcdc11b6a37446d8866f09b609fc343886283a700bc27680072a86189c3ec87d7037a54ccabb81d30912335431f8dc11b3a374425486ef09b61d620e9c1d3000e54cc276957721da00bc33f87d5090e14dc6ce8dc909521c043b68d3a83a7001c276957721da16cc1748561036d01f677c82051da50196ac28f08809b1c243778f010c7e3c22017c4ed000e550c3ea8485005e192c02680652a6655dc87685630a6e1c1403e820d1dce1eeca13407d8e0a1f547018f7b09521f7469d4065800e00bcaa1864b090a07ccabc806181020f6c1ee83d127c2087ca80404d800e121433f84ed009a158487695770e65013600384850cfe13b42d9804d2a661cca026c3db079209d417481b6805f001c242867f09da00bcabb90ed0ac6158403087290099018638086ef1ef101363ea8d9726a61fcc69c402f800e11bc2768485010219fcaa1862b0b660f6c1e482750e5a00bc384821f040a3b6c32793e114263d447bd8f791efa10d402e860b09b619bc39b939513ea4ae2017c007090a13b433f872d0b660f6c1e4827508de0204aa1862b03e60f741e88ef91e123c0421a805d09b619bc3778605272a27d49f095011156284c327955711ed00262ab90ec800f06f401784ed2b02001c0048cd5009a018443e865128aa01f4a8583430c061894032892d053211b429f854d0abe074c0eb8f431c4e557407d84e1157d075e38084a52ace227445093030fda232c48081d705063e2c2708e3c85070a0c2708f8d0c5e112a141ce3b1c7e1eac23041d7810e14120e9cf3b1ef63de47198f7d086600cc25293710cde18d427087372672275c46f406580120184a2a807d0ca2335400383d107ae0194236854f0a9a155c742837502da412c72e4065837a0024030950b0c4a180ca2a804d19aa001c040802f0e020194ab393031202087c78693e106c63c4431787ab0cb5019650f800680c3001c0048cd500c21a14abc4061809a002466a8007005e13b4ac080611e763b6c252806504123c8498e8f7b0faa1f7455c406580123354003802f09da560407d81011c66553c7014061800e1efc017804d0012001cab39303120208341108ecb263a3b9c03293bf0f560182032c62f00c3) (ReplayFast.packedGroup 6 0x4dc3054939829e29a249ac8d110a524961b08e3484d7096413583de924700c44a749118a024df48e0490d8b6653040a1490b8c8e4c1433887bc921319c43248600920b041c6008194802f005ca664903802e3a9a47fc01729b523f600b8d0691ef005c75048e7802e39fa471c0171da1237e00b8f7291b7005c55b41b3802e06ca458c01713010d4e00b8352914b005c98a487f802e369a410c0171bb50cd600b8334902f005ca32469f802e1a7a3f6c01728c51f1600b939a8f7b005c9a64601802e1802015c017005518d61fb86348f77450c14a47b98a724e4a3cec04727751d2e3ec89028e930b0c1ba81f08e3f001c3a4871f1d3d1d26003821704163a5a38fc21704023b2a35ec7d90faa185435e46d1800e084c1038e968d8b001c109821f1b591b06003820d04323a5a311c7d70faa188caa54695842607ec76d468383f608446d84675800e3b1474d81ff1b6917f66a88c650d9e36022fcc7d707a20f5c1b983710c8255422f9c5e50f35064609881908bd734cc1ef44cf87a60f1419b405180a216cc75184ce88ef071c1244445802e18844c0443b802e06cc02c435b80264f3a18eccef10023502012c7391e4d005e0128017036d0096012835b002e06ba012c5650049075e30487af13210096222801788ee005c01281d714320c7421d93df13561d2223bc01703ae11dc50c446585ba36ea0fcc41108c900a61cf933c803f104c17192f0802f005c2f585f90bfa0e940ee801f011217cc01283f905d23b2401481f90cd21f1495745fd804a0ba41fc81d728e100a601283f91d9200a42f984131dc117e60eb8a190f72009417481d7002e1ac451f94170bfa0fe49d2832f28e1009601289728167517c12785c6804b075c50c802509da17e43418a3f0cea02cc4ac85c711d620cca25947f0d2a1184368889b131d02ce0598a188d07075c50c843b03ae28644b9802509da1a0c2cd88168d0717e44ef874b1c3917e601284ed03ae28644ac85f912da2674266c59b099917e60eb8a1912b20094276859912e6268c266d44b0947029c347448387e23dda232c39f065110fe21f91d523c6086c7f7443f887e408c1089252887f54a41079012887b24d421e820f042607ec917443d8f7607f4a52443b945a1ff4512402583ae286421d8025087a52bc2328143087e13342d8801f002e128c3918482894700a473187b888cb10fc21d84cd0e96050a1a2c20f001500962fc85eb004a1b0425181d70d8a0d12012c43d003e005c21d8483002e009406184a30bf21a0c23289a312b21c7c410468389461a0c362d3f90b5e075c3a48a188d07075c50c85f90bd61b140148fd10f711a06151807c8947075c3418a1885070f6c3ce41d78b96075a140c2810e161bcc95d4281a56a1be496041d78b9a00a40d6801f004a172407481d725ae27fc14082831ed213947174281805210f47ac82811e99075e012801f01d227fc014843d10fe128c3408f668163002ca829518805300a450c87bd087e10ec058850f0b52075c26686b3295d111622289d48ba310bca4c40b1916202c44f64441842207ec1098ffe8163236c3f685d1005228643de85f90bd6005c21d80250b96172405e88a50d8a02c496b8441015a51f2220c43b0882381c2528df691b71fb42e8802914321ef400b80251162172c2e480bd1272236c452c2e91149236e4b685f90bd610ec362895d01621a440558e0725ad22c60148a190a221ef22e8c017004a17444e48961017a251405480291432272c2788440914b007c02c92d707920f6c431c00704dd1fb60148a190b92172c3de801f002e00943ea92c525ae030c1e380590e324c123f2d1bb239608147f347bba432080492847b3894e430a2e8c0291432005c01280bd0ba2110438fc9ed12e602a44ac45d192b21ecc3fa85d10e3d1ece4f68029143213c42b289f88e3f279c27889fa8ba300a450c835b035d11062e68dfd1bfe172c2e492d6817f0fe41d29470805311044f68017004a25644b980a9017a1ef4220871f0ba21c6405f89ed12b213ec2fc85eb0052007c3dd87b30d8a28b41fc8ec90abe271c0b48a1102a641c23ddc7bd0882174433f89ed0d6225cc4d18d6513fd02fe4f6895909f6005c01287bb13aa1ac44d180bf05aa02ac84c45d1888227b44ac84fb0e3e005c01287e50f761fb44ef876912e602f44df85d1141202a409b90668fcb1ef422089ed12b213ec38f8017004a25cc05e80a90fca268c17492fd0f8a42623f2c71f088227b427d87e510430b4484c47e58f7a10f400f801708761c74241458987ee162238fc7bd0e2e110438f87bb0fda1da43f2481793fe25cc4df88118b6e1a52404c2d120c51fb64ea880114591c7e38f87bd0e2e4fe42d784410fcb13b43a4c67513da25644ff8973141216dc3a4471f8f7a1c7c38b84410bf217cc3738a3313da17ac00b80250fca0fe41fb80c303b6268c4b989bf0d2202b40e390868fcb25643d98a2d0052007c00b8ec92a76271c4df8089010e158c2af8a09028228440b481351f811f1e16881c720f51f164ac82c7136511063de850d0f7a10f400f8017087611043d98a2d0cd2120a3dfc0cf058243723ddca330ff627523dcca2d0f671fcc519474b8bf217ac3a586c08f4716dc2e3479d800e09c23c5c13111491e0600383db07920b8c138476d87f610c20d0cf230341)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x159411f89b1058e0b243908950803b06fc00a857d037a0074a2087bf004e0fe421884110712270a0dfc0150afa06fc4ec8675084a175a0e0c203041e3f8a0dec015038206f4a28802682c70ffc3bd4023a3ca40940ff9232802b0a3c011801505ce069c3688162851f008c00a82e713a100561478923034e24ec2fa85ed002a007439340238bea17b400a801d004617fc38f89230e4f02242b2866b0e991c7e011828f834e0a3a2ffc02305e117ee14789228047008c17481a70afb058c36889d082c7058c50a428f851e28ba011c1a7145e008c4aa85ff00620a3e3fb8a2080470054175842d084e10bc0df801d037a008c9738089128d008e1758015004602ec213842d0afa10bc4d889550bf617d40df801d0b1a03ac373871f0e461c9c268828f1bd626dc0fe8df28e3f1c7c4e68edb051238ca2bec57d0afe4b9a2ffc015004602ec175842f136225542fd85f50bda17fc0d692fb0aca28a44cf897912de033c0538c68939b273479481fd1dc5069e0d389548fcb106c4ad416382c627423dfc1bf037a1f943df89da92071cc4338873286f3073c481436b86d60d9c1ef405f894e2f2c9f88378801b044c02f800c8f231e44182837493df0b9497249ed8026003c0b449e784e607cc0a1492f882e0f4c182896c8f7f0af4497448f89ea1efa135c00704d51036206848e832316840c84627826e189a4f2c1851f05278e063951093c31c549f949d787f25002014c4110051073630981cc87b70f341ed428387920a0a4eac6a71c11273e0038e96939b001c75f49c9800e36b24e0c0071d6d26ee0038e9a936f001c6f349b5807e4eca4d9c4172905266e1ea8ade861b0e341864993800e50524c3c3f31bad260e0038e5291bf0e8446f46cdaa861b32471c0071c410f6e1ed88e292c70c143a2495b8faa4c6a49dc96313a124be0df81bd11c31f940fd82111ff1175e4e78026859710042eb41a7834e0b2a3dfc2c101a624820d3c1a7130e06c22f5c3ed12f90b2e0d381b683870eaca4c41a7834e274449787d50382070c1fd8993084e17aa147c7bf12b5069e2b281a707fe23840d383ff13064b1420e892f0aca06f44b7899f1376029c0e383ad20f9069e4c192c5083a24bc2b287d504fa4b9c4cd841d002a00740d78089083610640d382cb12760eac147499b8faa10744c192c504fa4b9ca03841b05d5260e2b28982933304bc8324995882e0dea4c9c1c1037a0fec1378026930f06143ea89cc930728843ff8a2892bf3fec10090348eab04bc4af423f87f206fc00f82e3082653ec4e780d5047d1d360df81bd0ba1178e3aa874d0bc524ee1cd8387138109de13b872504dd1efe05380a9130d1eee26e87ba8eef145430546d18aca28bc3fa8a288d2b08046d8448f82aa5202121c5b11bf1058e3fd8a2e81cf029c0c740c389ea1e8a013c1630186104c2088415003a009c4cf80e712f1090638a91d682c7030c20889c281cf058c0a689b1003a008c07387bf12a9030e06181bf002a00744cf808912aa0b4433a423f837e06f411f8f011d360804762423f837e06f436886951d6d030e00a81c1003a070c011823f07f60f7c0c580590cfe2174061423f847e070400e81c30856090211fc9d5047e123c4ca899b048626642b287f71325090e1fb85ed0bfe1e9c4da87770485123e24783f70bda17fc3348777133226dc121448f837e06f421e424387ee260c4e489b3072e458211fc9d713aa24ec0df81bd087a0fdc33f8d89047e122424786690286090c50e868d13c9090e348868b13c109061ef8d8900b108fe2f685ff037a1ddc4f18241048608fc4f3907c848719fc0de89e729c909060de82430482472c4f3c7dd0f6e289a4f1c9e3048609048ec49e3a11608fc85049d792762754215899f002a008c4f180bb13ad278e0df81bd048609044f149d7837e06f44eb823f0fca080c83c49d7837e06f48478f9b03fe41ea4eac1c1038627541ef493b83164b9c4eb893a9397081c7f6454d8a9a272c91381ff202d250e22092ae927f071c8a3493b93b20fdc2158943037a06fc21e85fb0bda0704a9586bf0e2a0acc49d893f038e0afc4f1cfe50fca08248dc49dd8fca276e80481ff2431275e0c592e707ee275c4ec8027002a04ec0df81bd05a226cc0438fc303f63f124ebc5fb0bda275c35f94c50a1a005401180bb037e06f44ec842b13b641ec84781fd2129276e0df81bd016204048048fe503fa3fda4ecc015003a02224ebc1bf037a4754911842b03fa494a4eac015003a008c05d8058939f07040e183f929f653dc1ef49cd882a0fec97349cb842207ec802472187f200540e081bd00460ba439094fa92c7258c51749c9802a009c09d49c781a23d4a4dfc2f703cd258e3fc8a2092b7256c0558962925f005401180bb135624ba2ebc2e50bad26de4cc89b593061d444cd49b3930604bc4ad49a387820dc24cec64328c126466a595112a1e3edc07f9056931f02ac0548afa930b2ad45338a6f0d1229ca4c0c2dd021d25ce4b98fd9233205cc89a497392e63f2c0b8915892e705bc0b6901e92db0adc45882b092cb00649d74961856e539c47e40198032003c05e495f90821b924aec2fd263d25663e9859f111d1416282897c92a7093c086494f8ea614c24a6c0a7298e0eca49ad437126a28e24a4c22f05624b94222826e928b0ffc3f5460b8b42) (ReplayFast.packedGroup 6 0x8ae0a48acf1a0a2d441fa85df045606b4287852d05ce18bc2b28bb9182a37944218847109e220c6c185050b12354465385f51c5a04bc1cb93868c5f0b9c1fc86b3045e1ef43998271013e02e44d78b771772210c2c4884f0a0917d63a88ca685db0bb40b242398e6619fc2fa82388a5b177c0a4822b035a2b3c5a883f50b4e18bc5dc8c1518ca029c296462f8a1e06b41fc82e90d661cbc399863f17721b9c33c862f04ea237442844b385d212ca115c1490aca08aa317cc65104e35422f1c14d19a5177e698814916a22b3c8c280a9109220c40d68bb91aa203442788087021115ee33f818b0c2a0fe44eb822f26b2007c35086451cd600ac3eb807c8a5b033c04382c71209141666994d51aa10eee1fc83ba894716fc0688504886704bc0988c9c869b05ac17383f90d6608bc3de8ca90e6508b61608229130d074e20d81850d660ff411782e51b96074c72f82830172175c6848960845736043f88d82829335fc6c285df1afe36140a4857a84470b8c2194149829236142968acf0d2e2d440b58ca70b3220446a841499b0a06c40a481cb8a5a36120a4c1490af5054627f84fb1a5d05263ad83f9159e128c20a82e908623b241be82870b321f4c5068c6516a2329c669817f07ea14840978087058e102c0f182f71086212442391f7215e217c4448867110605440a481cb045608b41a68223062e204c31785e28eb72b3c6328b51182a123c6a844a389461a5e27a8d50894710545a884a30bde15ea251cc15094637922f7c2e909e5177e3fd8d048bab36142bdc7f71b0114b63f98d8289671acc9ae44ad819e103c04382c714b10d2e0f1834a88730534668443783f2545401444358bda229211cc2390fc10d9e009852282d3377c19b86b927a9047e1b3811f00f205a2219c3a51d310eee1748ec8850f0eec14386c90baa12b44b8859b0af628fc4f5843513f90a1e2bd8287145612b42ea8a3f0a5a27ac219941727f21d1c2d78a07087225a48fa89bd0cbe06fa219c9710776166c21984370cfe1ac4259452d8a5a15ee1438959077514b62f785f70baa12b451f828f282e4fe43a3857b0b5e19f4119843992e20eec2cd8433087227ac50389a10a5a234c59045d594620a1c1dd87f31455139e3328732895f1aa4a0b44ad850e0eec4e9880114550a1e4b883bb0b3625bc14383a5137a060c0978847107a244c4ab428792de12b41dd84af140e28c43fb8a23050e105427389a107f20ba421842878fa625c41dd859b12f616e44aa8287024e04bc4de85338ede14da273c957095a28c41dd87d312e2166c0bf8439086e379442184e7112112be256897110fe28c2256c96f12e20eec2cd83fb27be12b442488471176234450385d5095e27ac2d88e1d0fd626f43a38532895f25c41dd84f9095e255a2eac96f27be12b4503884711a21f6c49187a712e20eec2cd85df086610e42ea8805126e245c34b875b0a591a5e4b58a06895b25bc9ef8a0712e20eec2cd8433086e26e44de89df1c3a19fc2d889eb164226843588a2309f212b445c88d112e20eec098869692df274c491c3bb10061fec491496b877625c44dc8137108e234434b44b3934202b42598b209247248c4b883bb0b3610cc21b8a31144616bc3b4889b293a184433f89bd13d6268429080ad096712cc4244923940e248c4b8495592e205fc21c843712a90eee1dd8a1692d325c421c893a87070bdc1c1881c8a6725c42198439026e14ca4b3c5c3066a06aa143c439086e25ec4e28181050e4d8234bc4330872165429744358b6e13bc21a44e78b6e27f221ac435086e1a5c273495994461ff4515435183c60d42257c433086e02a42d284ae92ab1b942d3934e92a30f9c1c8884503050eee2b083bb12e124ee3a9860a87770eec5038923886610e42d08131010a432a210d387084123764198ed491af0bf43ca44b3917612ca43fc5a7086610e4098808515fd14d64698f7687770eec4e981ad12f510260389440877715842ad88d7119e24ec2de892311ba216420483bb10fe10cc4e9804d0e8e14d44b8487f8ac2281a1ddc55b0ac2235c467893b0b7a0eec43f8a030b4e259a43fc181087210dc4ac85a112d50eee2de892311ba21640c0887f077628e249dca01127616844b448d78ab6235c2df85bd13e5235e46b8923141d24ee21984390a5e04c44b44923887210d40a785449227021c1ca817c92170fdc9c749099212034c0678ba69213315c0688b7a91b7333446d87fb1002366246dcccd11b6346247fc94b0f3523f612b88e291bf17fc0d548db8fe6345a452c22f07860c0c13889ef0092009a44ac22f05ca305a447c40b03c60b1c145487f886e10e444748218d4600aa40bc381070e32223f6d17f195635ac3ab8d8c8f7f011c783813c8f7b1acc1ee475d815608a41608f1f130d1d3616082291c2a22544c3473f840a08448e4409d846a0272393c22f05751c861e592e88ce71874339802a8c0f181c3ae4015802a242238fc0151215005e00a80168da30054a81469f802a1cfa300c01511fd17fe00a88fc8bf7005446f45f5802a236a2f6c0151149175e00a887e8afb00544104335802a0cd2147c015102d08fe00a869e837f00543f641a7802a1ef2015c0150c01009e00a802a803b500c3f54015834e15f400a8027003a1c842fd41bd9226081410890e6803b00542be8027003a)) (q (ReplayFast.packedGroup 6 0x1fcc6a04b25815204bc833432386461fa213ccb250c7e09e4577805b157a0fe4373823304e209d46438bb1157a10549eb4bb185060fe47128430964b171450e8aef00b6157c55e83f90b8a03bc9928bb128e2035c1d4848d07f251c439986ad0d6206c421285c30356264c0a5826f07a62c9419f4bb18b8a06c42af85c515de2af41fc94710752016c96184151762264c4e54bb1957a10542e181ab02be28cc2af85c515de0fe4a3883a900b64b0c1418e250f8a073c4e5454ba5d6191c2a54bafa1d2443410090fa9753487c1009264974f08cc76e4b81882217d25bdc4930aae51d256acad512ad2cce3f987fd18e12c962ab877495e32bc43fb8ce3240631d2578cc6f24063372577cabd05d203ba55ccab90fe61ff46b94ad58b722b542568adf98ea1fdc6374ad58b721ff43f984ad18e12b4e98287e90b5e23ca55ccd770fee35c221ac1eb086a10ec1ef4013802626f24f3c2e3045e0fe44f3405b8316016c06ec67f01b910d618281ed08692ade6958ca50bd62d3a501c75317610d661ac8a02956b23cc3354aaf8b6e11862cd846094f315dc9f24a6fa88a06d419e496792963dfc4b34a69843a08848074a67a22e493c07c901e94b3499481c80f92245258e6a185eb196d147628e879712c5295658c8c950152064458c4a3983561b6c40549e787ba279c1384a17819e285a502ca39019e281251ccbad01a62e02519c02100264a744b34a11995209d24e8c9d129e2086c5084a3189ea28be27f8d5c945b1f5c4cf82829457002c515901f03fe48b2515c2152a6128a60229516944f002c512ca25042e07f491e4a25a51a0804916432386460f7a507ca0f1ae9288e171822f07f24aac1ee4a21836a09ba50fc51908a928764a581b09437068c0d84a19a74e1c0c95886f7256d1c0e37887032565285e0688c5a830f061c99949cb810e272a50ac73112061b9a362c6c51b91272e957844113963f8a508c2031ff9283e3fb8d7a94170fe45054a0da01e3ff41039038941708bc17189d704de281c8634a099cea5102503c2750c4209ba502c0d118b9280e79a802a9403034c0678ba887df0fbc1f68b2a93ff19a4395480785ee04bc4034987930e36ea36bc59b0dad27f64018ad693f727ec40088030ff6364a4fcc9f910061fec6cb462f826a18bc2e349fb93f61ff43fb8d1493f7343c3f98d1093f3344c3fb8d1893ef344c3fe8d1693eb2cb468c94e3135d15e62bc8de889df2aec2778ac293e704c469540178b62005a4f7c4530172050a3f2c22f0fc927ae67580a91651279e02493a2936f4dfc4db49db8d621da24ecc0b913cd26de4db8ac493a7061ca65497192e202dc01343cf879e290c0978a8a93a3407c9168205249d273606780d118a503ce860904101e644a24e2c67725b1205e4e68817138a32f24b0c961175d273640b839b072231fa4e2c39718f5270e4e18c891a2a1d5c67f49c3a786322c3a78c82937b0c242f8940891af0e8446b49b795b21d5c54749b194aa29743fa8a5e902f0e3440b49a185fa0dea4cfc6b90d4e00aa4b8c971004d2656242848b0285261e16c82c71891199e27f84f509f63472190c007064119863308667005525ee27a84fb1a45237e20d88de92f30a64a2949718f8a06324b7c0210a3e47b24b5c22f05ca09ba4b4c5ed0f0125863ab874f170d25664ac8ad90ffa2b524acc7f70fe62b4a4abc95717861ff45df49578fee1fcc5de495595b61fcc56e493795ba1fdc56b4923955a1fec56e4151844a05442ef85d90b5e3aac48bc5df02a208942e281b10c320ba41fd84150f9a10c246ec3ed1ed5054640682250bbe4f7c56785c51356054448b93e3057a2d4446e8d67010e51dc0c849178bbe08949ef8acf13562d4446e8d6719a604c404381910712510a46ecb51015234c243dc07d0bea175c159480d9b061ff46c0462fa692244a0a8c62f02a235f23b3c5d70e5d08962ef81b7044a4b14567880d0bbe06dc112887b0ece4b147a783ff07c22b3c48b856111b91d9e28785ab258a1abc3f387670ebe1f2439987290bae0baa48bcf4f07fe0f849628bed164a3214053812f120f063c449c847107a244a43dc5df036e0894567887b258a203243dc1b7159e177c11292c510f62b3c2ef92c50d2e16ac2b085651a62224c33f930507c20ffc46ecc1516a2360c65383931acd224e5a88d511e8e16946f8487b99d22fb45928cf1164213c444a8848903b07b44ca481385d61cc2112c2251b010e4e1c98aaf103a20cc1db887a9023029c7b74225959e177c0db88111a0a204c9af89ab16a230540538225194d20466c088111a0a204e3ff8d82902336042ef81b71a0a2b3c698935f10260b7c44983b9076e2d446538f47025e0e44424884710de220c40893b1182a1d1c96f489385be2d444498ca6917310045ec4895906236aa449c5a512a1224620086b1112a186243fc5d30596100435789ef0092074c842486786064fd2409c3e707c62c3a408c0ab0d1a092a352c6b70d4a00aa406c2d905a22fb2402c2dd05a2304a3a0c36d0e8253aa0cac3ed03291d6e00c939e850f0a1ca1546a184a209741ef46978d2e02ac0548af08d2f2ff40538b328cf31fdc018462f89fe34b22efc5df1b0917d63eb933e8bbf08ac0a487f50aca360a143c9070bbd0036143800c8bbf0a1c449452d850e2032282c2310c01) (q (ReplayFast.packedGroup 6 0x4c40f18fc52292084489c40bf957a09fc17485c5017d09de2e281b10012171455e827f07f20e0c4aa89ab0d622b4c30c917905d20fe420a8431016a0ea40b08a1d0dce09da1c1cabd082a2af41fc827f05d23b24218837d07061f3430c438380120e0a05ed3f701790e0e56e8a9f15922a4c4df8a4c86b344fc53743239506036455f427f8012157c025416993260cbc3f4410d9752002a05ec94b2742259a03ec83b107a233c47693470b8d012e56b87fd15b5002655e85c50abe0024025807d021a06c435987810f7a02dc20982e3045e0fe40c281d301ca0f7c4528ecc80fb4f5c55e800905c6016c02589d7082608bc2af83f90b8601f406389e70cfe1ac43568b3b017a17b42eb865f003e1cc40f684ed0752264c4b5809f010e04244168831116e23bc2e385710b6e12c469140bd8bea397c1d4407d88264d6451c836e809717140d885c5157a157c004804b021a0fe4171841313ae00d44d5837d030a068c05e858900fa007c976835926ea0dec2ab89cb05ea3cf4191407d845e07b4516807c817b068c2e181851356275c20982e3045e0fe41d48bb11326397c35386b904de267c2c280bd0bfe147c2338552821b275c209935906de192c40594bd036102f697594ab003d012e2e281b1157a0fe400482e30826275c01a810d0cce1714289805b045e157c4f3804b017a007c03e86bd1b8a3bf410f8f60817b0354976882916f5012e55e800907f20b8c20989d7006a04344f380e30b8a144c02d822f0abe0ea44c9826f017a012c3f1801f1d2a5154099c645092500d61178e750069043655e80090826275c1b793590c96202ca5e93d680cf1b146da4035845e28245104009957a00240868169006a1acc28687330e5e197c1fc80ed1776061420a86e704662e9c5d88b76806b05a43c4855f001226ac01a82c702d20434250853f0b8a2eec94e84eb1436155c0438fd3157204f48078fc708ea122c23f8133201a4044805806704fd05a608680090abe2af42e281690a960204004810d1356157c55e83f9006a13ac1c182c70b8610540d58431028a0df422a8d5f02f6034c41f454b801204344d5855f157a17142a581698d6605a40d8454b806a0b1c0438fb101a6152a1c1c03512ae13ac163952e82d30fe42e18415129606ac5198ecd02be25c405c8e28821b00244d5855f157a0af4174803509d6043404081692a5e255a0b4c10d0abe00244d58abd05d20fe42e184150f12252c0d5842f02be22a40a5855702d20e0a086c55f001226ac55e82e909d6043456a44c18d9e3652086c55f001226ac55e82e909d60af426080c7010e043441888ef09d6155c79e85c70b6e152e22a8d5e89d713d427f8d5b0fe63562260c087082a170c01a894b035610bc0af81f115e247443fe84c082d306d40b48a6e89831fcc66f44558ffa1fcc6cb438389820e0a12dc451092504ee6a08d99230a2d8a004c5c5001206c201acb3315bd0026004805b157a00d42af83f9082a10c409d825b034609dc2c493f70f1213ac27d84550916272c4c9872a89d7021c661942318a111563978993016109de1fc841508623b3422a8a3317764e8c13b872b16ee4e9213bc6ad25360d6413b83d30f8a01d41bd44558e621cbc87586150cbe0d645e485ec8647071422a87f3196e42bc5b2425b8276002401a825b09221234398425b957a10542e181ab02be252c0f883f90012157c766814508620df402d803504b6155c27694e1010e2f640bd85b7107a23b42e3425b8e621cbc4c8825b1cbe197c2f6413b957a0fe400484150862016c2af85c50cce144c51984eb17764cdc3c493a3027616249fb80b1065e264c3f48087201e40ec81f82dd058e1f74638413b82760c8a275c55f157a1714289866707f2002420a84310b86016c4a581ab1d9a057c0f884eb036a002c2488ba889d7264447e80b08647199c191900f231e05b48a743238cce13ac3fe832289d72d7c69e8b25196513063fe84998fee36621acc7970f320d6222accb5215e2d8a1c1cb5f1b2a35d4670838319650c8e1668c7684f301bc9a24275940231640688b7c801317140d88abd084e10bc004878905d2199c2e285130b86252c0d58e3500da06d400584911449002655e82e90cce171428983f9084e10bc05a8009253a2eec99b827504f217845154279944e01d443e81f5092617942ab845484eb09444b98321027500262e281b100122af421385c5016a10bc17486670a26157c1fc85c31466252c0d5815f03e228ac003825104be186c1ef84c10cd617c4320830901e6073c3d8827480132af421385c5085e0ba428981b10b86252c0d5815f03e252642a78009092509d657887d504c20944191945a806b157c55e83f904f22eec57793a3006a18fc06a8eec806b2af413c80ed17762bbc07785c507f2286c9d187890b8600d42c484990e2e09d49d2823303ba1794373449981de28543238a1e806b171455e83f90abe09e40768aef17764e8c20a8a1b01de10c41be87890222170c94e80c70d9214fc766854b143e13b438b8275274a08cc3e2832f0dce015430c862b1676021c5ec85b70b8e23a447788ed118220c441e8bcd09d213ac086810902fa05ec24c8463058e00d408989a511552f6662e942319952f362db9278943f03bc3998a150d5a19242a98a1f09252ea6a918ba897930c141bd4bbd9a86) (ReplayFast.packedGroup 6 0x16e61638c72876313ec2cb808707622d7c58c87f70c5e2d949ef8b4e8ab32d8c6ca80a913010ec605485eb021e0b74659430d92fa46141d783b1061a339a1dad18512c502be29783b5015d146609a940c897b32849ef8cb086530e843b58f310ec215f4300832889331e0c5cb424f82a6053c5cb424d957a1264127824d27ae002425e8abb180a201c9ef87a31a56330c3d88b3c8a27021c1c4817a897b12641278d410ffa34f224cc435049a093c24c816b192a0b9c2ac8b3d097a2e8450e800919861a1460244bd8b721a4a24cc24f001230146a087f31a864f5c28c8b3d1a560fc436b85b71a45093e21a8abd049a4f5c00484bd0b8a144c24c870327be03043ac879901561e8c12782d7213210bc854894d07122c7a127c59716be093c6ba47a3929605849f183a312f11e662cb896e8eb329d456b8a4d0eb22b0a381c4bd0b8a144c49b80090e9a02ac36180c1217a1e643814499897a002424c8891107e19e4590884911761e8c33f8bdf1aba1ff46af47a3a7f216bc4a644998932256405586c30b8a144c2cb80c1217a1c0c34686911642356c41987a2897b12f455e4a2197ee1fec61444bd80124f5c1268a210cf212f428c8597129a2d0c52685b7112925362cb8b21049e20cc6a487a391d61e8a25ec0090cf228b40b584bd149a2d944a68b18897b2c8442488311b562b0c25e8adc945b165c3e28b21109220cc45d88eb0b8e165c2b885b709621a446b048958b8e22544774a21a7ae093417380090b2e29d46048afb0cf216dc2308c110a3230a49939513143a05ac424884717d22f8445d88831c221f741994a1f95ea4cbc2308c0c938b06144a581610a9e0a8c293496f8cf22bec1278c10846f271411b849e8a331f542e181850b5e14649fc869d12dd28761d18ec90f2b0f0c3ca4a1b85a211da504cb2d0ff62d923a6c5c50e992536348894c940f2db43488bbe9403105c9c74517a88a145a4fdca35015a293a4fbca3b01562bb2353c6db0d4d08de11b82b284ef001c13b49bf93ee20044018d94934b0e5484f497b83062c845f0487b845e25aca928a07000e21ea4b3c40b03c6524a126c24d18a22af44b3897b27be165c1268c61150e15bc583497f98f21fdc639497b849a31e4583824d00122f543488d6518b9259e1268c510b2e093455e890b00122a1c5ea8b07015613ec1fd8b210ade21244198c61117623ac2d785c7260a15c490842cb859636aa4abc4fb129b02ac1688dab1e3611da48bcc770ffa31ca485cc770fe631e2126c24d0b2e23062cd8b3c8adf13ec054824f826211840c885710ade212442388bb11a2093a381c68d16b9093e25887030a610936004824f180a2aec1268abd12f608a41608b3d289611fc42388330cfe234447593f9282e171c2d787470ade34ac4f98530871b0e34a9c489198461ff4613424f957a0934485889111822d0c27d85b7049d224644888c0921710d455e824d118229340568b211092211c41988bb11a223ac2e385710ade12c433f93f9282e16bc3a38ac90262312a460c00914ea13ec57d867911820b1ca438c08918320b416588330cfe06449fc85af182109361268b3d049a2aec00488a5980a123c691475d8d22365a3a6cc290a3e308a126c24d0eba29345b2874d16851d760048afa849b2af49f688a5086a1d74004867910be212443788c1049a123c1168d60849b0fc4114817f15ba298454f8691082a102c3f4824d057a13cc54948c1801219e442f883311d610d42e385b718111d7600488c116ca2bec5268aeb15e61d72460c0090cf2217c424883110de23041f88dab001219e456e88c78d2250ca460c3a314ea2dcc4a58795018e0f0c08582bd1d9122960048955264e1f14448c0ab09f61a3c590485f935e2c84614483f96be1ff45b1482999661ff465a47038cfe1c0a403cd3d0fee350a3f4cb21015a531a126c3f30d221f4c59080ad10862124620885f10de093224cc49918421ff461244998fee1fcc60f445588aa12646ca47e399ce1fcc67247cd996a1fcc65b47c596c61fcc5b247b1810e0e241f887368f3336ac4c5882c8f2f071c830451987f61f542e18415030a146444d85af260a1fac2c8869d093e026404d894b230115662ac94e08e071d1ca0b46c5815625fa35ec7f31ac117862f0849e8d131a243468b708d4f197c3984679931e29340568a748ccf0b041668c228bc319ec1ef4169940a05a2009c00f002506f60de88c68b0b1c24381433387da201a190c3330641154e004891684571f6c115454f8822242a17dc9fb05f50fbe1f183ee8a971a64448451f8dd219e20a8c00902a113be1718e9889d70a0c712447f87e2253223ac59b0b8d101e2038a86886b25ec27743e98ff635821c1c8d719950a3614684e1051506fe1ff81bf0fd5093e2e3824f01560b04a4343318262320a165c597105a20c445b88ef096215c42e3427f98461a2461440bf87d20fbc5eb4009957a02fc17183f9045e002413f82cb077616247958954859702fc13f8abd0b8a02d417183f9082610c411780090abe0cc447182ca86632af405f82e307f2104c218855f07510b2e165895484ef08bc21a40dd83160374a924169950e298406c8ac2817f155c2e281b1001209dc05f8abd04fe0ba42c485c5016a0fe420a80bd086225544d586b10c3205a4198827301ae2a1c5648a4d153e)))) (q (q (ReplayFast.packedGroup 6 0xe7c17e85370ec2031409e852703f2006c16144bd8b5e12f230bc1310b424b4a308c3c31345182e1f887e88bab0e7c17e94ef0cd651243208028871b05341c6459d8036003ca64445382861344229849d004d165e43c93c08a8f0f7c152837a802f1ad400b438ba88e0dea1a8c3cb07a60c044b641558f060e2c0aa854711160d4226cc4d911a6189a2bec8f3268515de28a893a8ae316eca17456f85d20374117841307f221ec5c0875b0cda26cc36d896888ef0b4478984768ab3198c35687328aa71d5c30545198e9e1f82289c763051d1416117841305d20fe42ec86b10c3215fc5d88c1689f702b4a548b2089f30bf419f401d809a2ce430e83fb0b561f5420982e3045e275c06e895b003a06b418f896d0eb6504451144bd88021fbca568c16886b361c60b439188021adc30b87ee86730eb450083aa8643492c92784a721290b3e1ca82ce863b0e04167c5530305043e0878b0b026a2cc2087c12f0262323a057c0af021e34f4167880319dd0b3e057810f049a34c418e8cc31a7a054c2da8b3d157613fc23a82cf11d90c76057810f100e34f43fe8d4127be34ac1268d310b6a171459e89f303622aec27f84610d2650340538c950e8e0c8460242cf907a144a09dcf890a25043e05788c102761074057824d0ff60c746988b3d1a860f9c1678c950d32226c19c8d2b021e330a167c3910a42211c4688435180a071c16790af076e254221ac61913b61d1c9b98d2a87631a6419c413ba7ae02bc09d83b119dd02ce0598842876302bc1d88b3d082a17bc0b58abb114a31421d8c0af049a171428c8bbc827704ec0578b3d0b6a325421a8692870f2a540538be2865308d4013413b815e093469840af8dbe02ba087c3870d0d02be0578abc8167235496a40af849a04ec0878597015e0ca49ef80b309f20ec433c85b50b8e1e64475868d106622dc5ef8b21168502ce9ef8597076216d425e8a4715ea13ec99780b2897b16d42cb8ad709f6171c37f8a1e8763165c5a88acf0ade359a194c597101a224441f85b5164220cc47585c709f6012a057c24d0276043c9eb8415030a165c0a885b5097a13e43fe85c711d223ac4778833119e20c428293df07620ca41d28e1d0ed6277c279857704aa09844ad833d023604f44f681ab018e119452680af15910ec61d887b08a0b012c0438558897b05442da8415030a165c28287a727be12f41118329074a38743b589df09e615dc12a8261057a256c19e811b027a003c4f681f10356031c2b884fb1ce6171a2b8ca8115360e240f19186897b16d42cb8ad709f612f4589862f169112f627d85970ade1a4c25e450582a216d42cb804b09f6171c47488eb1066233c41f8183015e20a444d8d74821f04ec2cb824d08aa17542da85050b8e23ac47788331062043c3fb83a10d262c8465b8c290e0624da087c13b0a0a09342ea85b516be043c2cb85c711d624dc4198b210e99043e09d8b5f049a17542da84550b2e0fe449b84fb0b8e02a447588ef11da021c4198831107a043c8c28759057a3b2466f4553825e2102282c4fb126d0e865af87f716c90d666ae87f71ac10bfe1fa869104521fa2165c153029e2e320e5c2bf291d04ee09d81cb27ae2af416583fb05fe31b406093df0b2e0e842da867906b213ec2e388eb106625ec55b862f16310d6609f83cf14ea1e5c54942ff882a0fec9ef876b074a277c70e84f328761c8c392857705fe0c043e88359051e193424990ed271a0cf21d0c0c1082a4f7c1268acf09f61a5c04383a10ed60e944ef8e1d09e615dc39283591f410e8609f843320ce12347c942cb849a177c2da8679074205ac282885f16ca293457d869109f60b2a282c597109220cc43788eb0b8e13ec56e8a75150e0fcc46343a187422d945268afb16321a444ab43a18b2e25ec41988eb0b8e13ec56e8a75152616742b18ac886730ffc3b589df07420bf4a1d41cb849a04ec0e58505049a072c2e283390a33226c2b343398b6a165c28c8afb0672293228cc5b50b2e25ec41988eb086a171a282c5971a0a30545a880ad16422b3c424883309f615bc45d88eb1ace171c2d7857124224fe20e5d327039616d42cb8955067313ec44a430d878a10c209dc13b067218643a3869911720c342a943b58eae4dca19cc24d27ae04ec1da9457165a27d4491883309f623ac23a432187fa061420c83a105fa4c343b083391e6a3cc4190857d0a090ed62cb83bb082a177c2f785b5076a29345278b1e876b0ed427d8add153e2a4c0a98754876b16d42cb85c7076a1a4c47583f51c022a4a1dac5b50b8e1a4c4768a911472320209dc24d0b8a04ec30885af0acd0c362cb830d09f62a4c564877714990c362da85c711d620cc3d88ab70a32295209dc597049a171446d82e90bbe25542da84fb0b8e23a4475888910661f1409d83b50b120c32527c4fb0b8e23b451cc83d0eb11d561c0875494670ff46fa4a2d873e3aca50ec087296526061d7897c92f3290c5908a6a92df054c0a78a52886710cc587813516890d2e205834a92c709442674959a45a083494640af82fe14547bb8191026202ba4a6c2351401218e1fe822f10c62792405c64b10150ca617e8419030a256c11883fd1e6a0ca23d8ca930a422932282c50500090c4e1de83128f474eac736814086970e241a5475982a6144a381c2230152021c08786d785ba) (q (ReplayFast.packedGroup 6 0x208e89490e10a8644823d8c06d02c91a4e512842f175116d68918217222d04ee17b815302750d2e2da8692827704ec1a54387870e1ec22b8c2e525e1138e3a3819f87d6071c1ca831882ff0fd43e9814f02fe14540988f77033e210c42788d50ae2138c0ce47f799661fdc65b431d8b360c72406c3c32a350cc64008330900f345c3c18cbe8cdf19bc6464801825e04d4591431d82a60c722a9c5150aa51ff61c18c8c8ff72d8c3c18b1e8ecf1d9c57d4383870626fa229c5ad08a51fce20b94288bab0fdc2ea443587a610d23a0d5630e811fa62d09478874b1aac1d246a1800e1a821dac59f0769004e0e780128af71c542bd47e5937e3d7a3f1c3fb1109171e0c287e48613171c616412382460c220c6c0b7031918be2ca862e87270f9c1c9407d8b2a01f23a0c3d30e811f4605389048f6327dc58d43138426084481c4245862609123d2c68b1a851e6695892a3095642ea3b5c2b703da0f6a3b3c1c716311d9657b88228eb719e455d4759949a13d45a1474d8cfe062c261427f84fe3012271c19b09c61512362c6c529622d9a3a4c1ed0c9a00a23a1c07329d11b760c4894c8d471c7415d468f92f22ac22f3ca6924ca086c81c4583a44e405c1069270870f02a41c3451f9a061fec6bd44c1882e07ac4d0400980124f5a23fc3f1298e547a1acc087201d005e2f285e7002d0ca696386dc82d74934806822124c1002618585c702d600240e980ae801305ac004830b0b8e02bc111838282d70ca444d80090616171c1ac816b08eb248c51083e90b6e13d4504851f08e90d66194889b126e1d341d083590766029c27a868e865302bc2e281b70012160c18585c702d60ca42db835887d30fa467c43298012160c1d08a0f126e1d340538a3108c1061e0c3813c818721843b2404180860102004c30b0b8e171400480c30652226c46d82e7015e25542c487c503a61f8c99387990eb10ca6057830b0b8e030c2e281d31aaa1d0c46d42fb8a1a1a9c11f83a50ecd093619493ae8187093400485b50616171c17d82e30096224441f859b076620cc4758475018628ba17dc5c505f61304057424d957a115405787d507ee0c2c2e3841b086206142d8885d13561fac33f831f07be089c025889105a211fa004cabd0d461d242ab8abd0d46093451f830b0b8e00243a1c3f7110a0df44aa93270f8a53443a146a3815e203422a8abd02a21dac35180c70f62012c41f889105a22482351c5b10faa4fe435181bf08ce19fc18585c7030a106ca5e815f028a27142a484b70eb60af43d288e506be0aec113847f809620fc23f88908f4b124c04087a50f6328c402547a5809620fc44883b3014e51da3adc30b0b8e0fdc2e294710eb60df42498081009620fc448817b0f3347ac1d9476b82a213b4025883f099a22423adc35f28160ad23aac5e90bca1e923a4c48f0bbd1af635e8d5e8e8735ec3f98d788847108c01546df847e4b1a333c0d9019e2b022f7d56127f5171e06293d688171d24293425984b2095c0a140c5818a30c420580c5015e245c2c1897e8a3f230c1d9440b818a102c61880af147e242c51f85ef0a3e2a145828bd30b360ecc41988eb0186316a28fc5ef0b322c1c5438bd5076620cc47580c318b9102e06286df18910c263a18308818b102c06288290816031436f87cd091e3232273c74f1619102e06285c509ce102c28f8533935602ba297c4ff0ed5147e49b8cb30a3e32da273c6df018a323420584d7896602ba247ca3f015d102e0628c9b15262f842478b18816702cc7bb43a58a1a139a1c1c9f90b621d6a146c783153d0316062828d07ee02bc1c185b11e9e387441f4383882a29345b287c50b3213cc15e833b810e2d0c27a80d312a6030a146c6df018a2cb20a4c78319cd03161c180af0a5e03141ff85b11e9e387402540c592aa248c20a84f3057a171449b85ef0b6e166c56e8a750fa608a419d887511d6171c2b18ac915fe210c42388d1018a052446b8a9f0816078c14640c58262248c1fb859b02fe15c4a1b84d70e8e259c0628a9e86772b741fa87d312aa248c1d283f702fe20cc3728aff024e2b24299876f153e0cec20593808a5f123c29783ff1356160c7a788908a5f034c27a848f0b6e166c297866708ea23bc4188987082a13cc15e8dba8ccf034c0c285c511b64c9c20a82e90d6616245d880c30fc6089c4748873111d14be27a859b0b8a11544fc83a507ee51c406182bd1ce50e0e36f80af07060ffc2d889ab10ba3d3c70e867f009622443338754870712842cd85c506b22b0c67c8d610dd210541fa87f31abe17bc2798c09057a08a41d980a708fe210c42488470cfe21cc418886f11a2517c12284ed0cd2158c3948d490d9214bc4b38383029114be0988515286e14bc3ee88d9179517be20a85ee8f2f200c659475b9c3a27e2260c3ff0eb508c62608d5e831b08c40c64777900232d23b5c4f519311d8601f93ba8eb73d3c4df4755845211fa337c7fb196d13ee70e85b1015d0a1e3378286877b0fac2d284fb077a42ba392ca2b0e0a54aa381c20d21cd1bfe37f8ff3242608348e346ff8dfe080410c90048dff491c0ff90468d331a6437f821703fa490a37fd20f0416471234cd29523c6080491846978d2e1a64105822120011a66921820920851a5e94a9023041a48c2343cb6b038e2e12313c11927190b0e323802a818b) (ReplayFast.packedGroup 6 0x218421d807300ea23ac111832d005e391472482051b4500be509818b0cfe036c25f84850e66062c33f857f078e1fbc1c3816d1d1e00bc74143878cfe15fc1e387ef1b8e00bc6e940db831619fc2c7857f0996122c06d408b8312061407480b5001e01d4035950d0116269c4c440b585c60b9c3c792f705320b8c17383d7082602d41c383c707aa01cc2ce895d0eaa1e7c3b78ebc870f23bc2c783c70afe0f5499e818b0cfe23a40078517128e16cc69984d3130a021c6db8d9b07120e1a474c8f111d123be1e383d529fd02d61eb82e3078e0f5497b859d0aaa02d21ebc2e705320b8c0c48185259e1e3c1eb48eb931223ac007843a91db01d4074405980b210ec094c3d9078e062c33f812891d726245bb80db81b6371c6d782071b6523a64a38929103d0f5e4a39189103d0cde1eb8007066d23667e3852b2015235e1fc82e91e95234e17b812f1dfd233e26e85028b0b161450c86fd0e1e4af2463d1c3040a3fb2453c3c31ead002600488a68fdb00243f648c3801224423ddc0090f7523060048dec917b002463141d58012075242dc00910b522e60048926916f002454c48a5801229fa44ac009179d22460048b78911f002463545038012140a445c0091a6922260048b5690f7002468d487980122aca284c0090a11141e004850690e7002461a486380122c7242fc00918f921760048cc0908b002466b48438012336a41fc00919f520a60048d6c900700245ee47fd801232423fdc00915191fde0048c9e8fcb002465547d9801232b23e6c009195d1f160048a6c8f2f00245f247958012306a3c8c009180d1e060048bfe8eef00246054767801230623acc00916b11d060048b348d7b0024588469b80122d1a343c0091489140600485008cdf002459f46678012331a317c009189917b60048b028b8b002462a45b780122e922d8c009192d16b60048d0c8b37002469b45998012363a2cac0091839039e1f880e68ae3085c10591c68a97491c90981fd25310fa603d806d09250ece1d98213043236d21d9cdc904223c020b0c3b302c2554a1d9c0e30c0105860b081ae87430fa41d983a08a7b2d94299c7f516c5036633f86ad03160362297c939126a1eb4a4645218b4a02a448244498c2a112228fc7d70fb200aa27fd2232026082492944fd87ce211486542c585920b1455344fb8c3619aa27ac0091b21138e2718b830e9e2e22271c7511405135e804924f02024252266c0fb2209123e004868688ef00245f782d1154911d653380fd020a3eca230c715142111564b08bc287070e0c65b43e99b32345c3fc8d9487671fd43f88d12874334643ff8d9687071fd465a4037801200da1bfc7f51af10de6004869a869700245684031801200c453f431d801200c20a8c0091aad04de11783fd10c60de4137412389fa17d206cc22f082e17d42eb80c585ca08bc20b85f50ae207b413b85ed04e1012e52f804b16fd02be50b866680fb03640678a408097034c0678baa8013012c00481230b8a1f944fc807d100627f43cb8b5f0706277c2cd83e71a7a19fc4be80a9109222ec7088d5c80fb012c00481230ffa02ba004c00906fe02bc03e804b02460d2c18e8137018a152c1d080a7293a054465284f5155d04de9f6813680fb0c7409185c512ee13ec03e43a180962f821bfc04b16310d2e3bb8c8c863b048c02580090cdd08e63a087208247002409185330471048e03e8123009614bc03e831d109220c40258b1917c2029ca2f431d80962c641d98be08473048c02587f68247123c004804b0f9a01f405793ed026e06140628b1902a213d42db823917c2275c3de8123013e118465242398096054403e84f5099a2c620a8c04b193504de0258b8a80fb2a4c025c5c5036e08e4025815127be0fec09b831d015e0b3c4d585b118221fac3a389130b2a20ec03e883309fe064c57a431d82a2012c9ef82cf04720c2c09f83fb061608ec63681c7072a0b44a4a913a859f04bc09a8b4e8473012c0a893df07f60c2c52683cf015e14844d585b1108e29d43f5888309c5054609b83a10a42211c41e812f026e244c49b404b826e20fc09b845507f602bc025813710ba26ac33f8891014e11dc1d94137957a123c09b83e902a204dc28f892309ea16dc317413b87463b243ca81b0826f21cc26b80af06161434a4881370ece1d640054137826e054479e884310f504de0a88f3d10e604ec1738413149a0fb405782cf028a12cc17d813707461e420f3c0a70f8d04de79e8a4d15922a7c09b82f706fe079c3ef81c714e5054611c8151063a1664491431d82a204ec18585c513ae02d418e80af02470eec1fc841305ca08bc3de86b30b5a0d3405c84bf0f02305c1ef8123117a14f218ec31d12a908e623a82390aae177a11cc0af027608e42b1831d8f8a0d2c27a86bc84730b9c4aa8a4d147a2b741f6852106960c7442684ed153e24cc1d1866904711666504834b09ea0fa209dc13b1579072e0e58848827704ec057433b8ff62d4209dca3f0276177c2af88788277217c583887910be20a419d83bb02762c7a19dc85f10522bec1608a3f16ca166419d485f90be20a243dd44b1372304243cca3f10e720a43e2885f8a42210e423883d025e244a414c829015d0a361468ada905320a42e28841947e06da414c955149a20a42af85de905325542b18ac90aa62b72333c6671509))) (q (ReplayFast.packedGroup 6 0x1434183c34b006e1f941d4834b0f3e0de4949925918be21e2126c1d310fe0b9411783a90bbe1e7c0af824d0fca0de418e91a302a62112126c2e5045e057c05c887f03a6170446f856105f61b1c183415f883623e4a6c415b89721ba40ad80470aae156c1a5810b006e1f6c1d486c70fda1f94004916082b7197c374841b098a23e40af815b066a502412682350d4513164a6855b0aae0d2c08580370fb60ea409f86c70fda1f94813916102da468225cc94d0b86143437481850926096c2ad8557097213141a5810b0fb600dc1d486c70fda1f94796854913a6237a4a6c5c3083600fc90388610355250e28f93849257390c4f680ba91bb060c46dc12f288522de85981032525224656e8adb0fea2ab207fc10501fe42a2447d29310f3041481448738dd21772028c05104e5218e07e810320a9210647790a5094a42a2091c73d02451f26983813e859b0b344d647a9815235a23b4cf171e811b1658083b90c15022e359808a8d631ac43d487b522d51ac68b487af22e1198e09894b51eed197636289fb14ad0ec63ed86e907621594085442383da0baa1d8c56508461ac435783b1036e4f7c9f183a30e464fac1a583090182198a211c423258a21ca211c8410cba28fc21187290a1e06da32ec65d0f924c142d587688f93210432e872907f61d7e28881b68cc704fc004887920d1197632e8863036d19763e4941688471974331884104863d3c3af83c50845218e3e493ca90831f6c37485650216210438e886290831f6c374856502162104439c3bb036d21062b2887310821da63ed86e902160ec43b48009027e0d2c060830920d206dca0b83a323e221e6832821720c121ce3ed86e90aca042c38c8862801300244a686bc90d706ac0d74863a7c606da42fd417279606da3fed0df232e466c45c91988ff70b4457d458594321614385870524d91fde39889848f8b0b8c1fc8cbb01aa18544bd440b85fa1044205431d869600dc18e87cd0eb2210c374810b0b4e1d44199468587ee28b217ac2f50b4e20cc43586e5135e19fc093809f1dd2050a30cc077272d17b665a8d790eae36621f5ccb312c2364c3ab8d70877b41f48f883eb0fba42c215fc88f0f2a222444582bf038e0ef22eec10b0fb6236a0f1c86303c617b22dbc2c70bd916c646e87908af724ac44880d30b6d0376117841307f20ba40e2827112d6235c2bd8f17003203749d7941b07660f7c4de89428a0b44140d1918c8217042c0db447781360f7a18bc2d908ed0c264c780ab0f01042e27a8245130a1a143e283170eb217642c986190e8e14142ee8a3f06661ff43fb8309015206442d8884909e2034c41882c702150cce8be83328f8b26143428a3f0a0a0c5c42e885f10c621cc2f580a9109220c433382c7290d1a1634287588d0f19fc50d4685930a28fc18b868510ba217c3cb85eb109220c46e786668d0b261418b8a3f0d0a200c3c085eb131e169442488471176220c1998747282e19fc70887908d0b261451f83170d0a1ff459088491062373c2d8468587e2261451f80ab038e134a18bca3f116e21e43fd868705ee0e0409783ed0b4a064c4238883062e1d1c30c86850f8924ae06780d10b8921ae495886b07e61f847b182468e4310641bb837303461c824c2c31d15ad25fe172931892f7512400f4979822a1a3634686f10dde49aa4bbc14f02a62e3a4b4cbc70fe22f123a9cb610ea62d322f9c5e90be5259e54491d292c31d443a98d7291cf147c47347e5872a1f924aec9cf137608144e4495b9966071c5b647e5873a1f92050c2a501410e2e20b838a8eb704d448940ab815621e40568686815702ac0538740878f08ec1e3875a92b3129c84185750a1120064ac8ada86630cc44008b08912732cc097889292b32b5c3ff8aac92af1bec386916692ab1b1c09f83cf136e45824a9c093004d253609887f690431ad4410494787320e7468749239246400a49cc6b912711c0e3818fb9220207fc87947038e063ebc1008fac8e0708643814945928a48ec0ff91fa928b086410691be927726ac1d046778cee134249cc44f2789015e02b893789ba385c4674935801654247778ffc92534a5c1009232924f4dbc14a492384023fc227cc3fd09f1248619f82fd0755245e4ac901e922348d4100854a872316ac1c8490b87320e741c48cbc91df49fc94784a7215923ae62886cf1a4523a61b593ee91a712a425290b4914b0e5ca464893996604d45a4487788220bf41fb87d50b564fe42c48d3326ce0bba3d2c5ab12891dbe40f854e8ebb1b3c6654755900e3412346d27b0e124aea344c7f11ac117fe09788930dc916763a8874f17b5165e61387f1185100c62cb8030832f0fc40cb824a8b2f0b9c2bfc31d0695145e0c28293241217fa122c037069500c6018824511290fae7eb93eb2312135434b403185d200c2122c2bd114a00dc18483eb038e17b4053812f072a063c424884710de220c12244d3825e342c46944cb877221da25fc5e529b9115620780cf0b2e381221dd1ab251a05bc8b143d987b244dc8ce81731fb90f661ec915d02da408a1ecc17102de3f321ebc4e308a90ca69908328878f19e40538b3c84ff09fc1e3868d0f490f1e3ae8d3c865b1a245b3868b173d036e5038b9a816b053c0a98b928117143c399402f816a0f1c2098431016a062c33f83d9078e022c06e952504e2) (q (ReplayFast.packedGroup 6 0x11a4185803105d20b9c0e59491010e082c6a98285072a525400485570f12000a105c469057a181443241cb8a1a00c617482e7039603044c78031085a10bc1228469045a082c1d88c6d0fca41f40e3827104f304bc57d422d931e11a40438395077a3e740e38d53050a266457d420b8fb20e5415f4031835a08b417481cb131e030404380310b6609e4173842f1f3a14447cf8fa1094a3e943918fa30926082c43e8f9884f30ba401885b3045a072c4c780c105ce135423991b3008606d4052851107d210bc39485270aca1b242e5855b10820e241ce8879186e2e541608be68063021c01882e90396263c0608f9704f20b9c97c427980620ba40e5898f018208b40438f970a22156c001422d85d2072c018898f01820b9c076857b20a215ec07680c1048a3f5c26a842f20a63e4410490548063072c17382e90182263c01880870a2209e4278822d05170b9c62e42799f424be45029056845b0b9c0e582e90182263c0188087085e0af413c8f9d042e3e8c3918b39045909e64c792f90516415410b81fd20b209e4829428b931e033c0698ae5057a16945b4822908fe19fc3488b39175500c617481cb057a00c401b848f081e033c1bc81ff05162bec2d88802851708a40e3828b0d7a262c43a437980620ba401b848f019e072c4c782bd020e20b44198759164216520e5c1cb05d20f1a0e5c1cb06f20b9c076808705d203042b480d3057a041c415842f109e4154413839d15c62e7495f83b1173d072e1748569035a072a1bcc56905d20af443d8bf9010e2cbc1f880a706f206b45cc41cb8f020c243a083f108d204bc0e381cb01cd15a61738c5086f3033c0838905105615a432a422d86f22bac57d8b65019e08b404388711032041a1bcc92b18520de45e3492b935e2124418886f045a395c5b942ff957629d45268a8705fe2b72494c2e905ce4ea2483c87d23f238d424948f787ea0fcc57d48df91c607ca467c0ad0d2212c2161c7390585232605480d109e20424415882d109e20cc460c9811c590b162a482c514ed22f661f82c7154509fe361827f078e42721ead23724b607ec8f7423987aa08e23efc3ed0fbd09de1728276878f19e41e344c5a652131222ad0f112cd102e1cf840a85830b0422a44d387da134a322c0fb119d13ee01988c0858b0b1c1624435878610d2224c7150891132632284fa837f13240df433787920cda3d2c7a50489151e20b854684ef105c13b4237813208da1c9c2d507251a7e28f869e911f147c47b488b9a821fd46a1487f98ee1fd463c40af9abe1fd46b0404b815e012a34dc59f0b4e1a6a3f3d24f24a61c049284163a60a058c3f34879844a4fe42ef4873845e0fe420983de86470c8c56b45e18bc21642196cfb31f5a07f47d740db865a036a422c72d0b0a2b5a3f5c07b035d1f3e80790110dea4052266d10d202203ec932447588ea299c266900889af03f47d540ff89ae03fca6f43c7878e30123cecfc71f9603f47d44761849e3f522a4c2d90a911bde80e90290a863f522eec00b203e0844927432395861b3c543427584ea0c8c52e45c3925247922a4c2dd058e310a27ac4f50a9108c61188c768267194409945afa04a467c0b6915e89eb16bc27a924e8b5f1c3c37b92908b274fec4854549a51a1be494b453ba02a07fc91245218ffe2d8a28dcd7102622d6a282c4a91c9913d637a9254899316ac12244c5a89e518415844b9842641f2202c8ad11961be428040018a02230c46480010f9d09ce234812f06120fb4483427187f610bc832813f0b5e14ec3f5423385a21e520c9c17d006e0eec3f281b105d21acc23483ed025e09c428683a513b208cc043819284e328fc27a42338b4e05f41dd80370d66061417483f9082211a43f28271046600ac286865f0e65064e2f481dd04e6027ca21818e82fb11a409784050326211c41e8087097205f2202c5930b4e1694262417588d204bc2028175107620cc0c985eb0b2613162ec888a89730ba41fc837d28e109c6141911d04e1036611786ad01b2038c4b64469806e1f321bcc0cf07e2021c290433595f6200c2ff8794860f04bc0988bda849b0a3456741c3859e0e0a0adc8b724b101ee374815b00f617042ee407b849a056c03d84c70976132435986ab0d5e14340c281c3047e147c2c8851b08365434495846d0356031c3ce87611cf2124c39189e10756242c74a84cf06f213144aa41c38836197ca86892b0d4e06ac29494410532070a126c07b097613240c285c3049a197c23384b8849b1aac4a1823e82b701ec25d84c90d661aac2868185035a0b9c0ad85c30a1a1a9c4a182fa82b70b9c183407b8a1a056c19a944f00f60b9c126807706de543203dc15b066a143420d88730b8201ec0d58619133a1ca203dc41b125601ec47c939712fd0cd60ad846928aa510419a855b069621cc17380370752422219ac47902b509369cb920508d9056e19a82e702b6093428686e90f3e242c1d582250836317c49581b70b8206ac3ce94bf1cf20a8428283d912e61a8c2a1854922ee22f48ca46a3a03a465c0b691568a93150c26d919e8a0b0454945929323d24a7c94084db11790cd60ad824d0a1a1ba420d83350b8206b43cf82250756242c62f892b0356031c3ce93bb297e00b41bc84c5051a045494988c1250113163cf888f05b21d521bcc5052122453219ac15b049a) (ReplayFast.packedGroup 6 0x27bc2298601012225c2074c8bb0f5101ce0db85cd036e01cc2ad80e9288215940af40e9839201cc03585650ab6089448580e880e7156c03981c98aca0eaa039c0730aca089448581c881d31e7c074911f01fa4a4a0e4c79f01d24a4a0afc90b075608943cf88b701d30b644034073836e158403982bd09da075407f407383aa0724276815f020a06dc2b2855b044a03a403980771faa40742a1879f205103a60db84ed040e057c0488027253a13b40af856501d224ec17f420781720c5c53182ff0aca1faa0e4c1c903ab07542b2890a839307240818491040e218c855806b036a12e2103c49101fa218401f9119014a081c87e41c9820a072424290ed2042084c7f341c989da0af40e4849328aa42220e4c105057a13b407f815f00b606dc23c901d012215942ad85c90b96089447c8fd50a8640a43208e5b0392127c34f40e9812201ec074408f88361704047415f8556057c15e83a70e660af407e8a59132209b449e43a782be0af4334848285570af4241808702be0af41558475043a19a47dc42ab82be0af473180871b3e057c15e866912823ee4a2a92c30426124c15282ab11be3eb20afc54905fe08bc0d782bd0836057c0d590f70b8209141d344ab89ae3f621d3c1d5074e11d2247c0c1045e2592241c3ab121611d223fc2d9058e3112239c2dd19e5118e16382d11129117e28987a488bb0b1c57e440f85a20b6417692c517d50efe01f8043114d0ef611a822f01750de616c88bc865b0b7416382d117a108a61148ce085ff0b6416e82d117e10bd616c8c8285db0b6416e8cfc82db05b49ca41bb80c61374174845e82db4df4283403b807612347f28087007617341a5403b85ea474c005870b03763f9401d855b00160bd48e9816d21d203ec3dd91cf289e0bd4957416d82da0bfc8e7416d85ea474c0dd92af022205b4737932b23ae3f94005805d09b60bb49ca42ff83760bd4957803b0ab6513a173c1ad01d906ee17a91d308f6473c318803b0ab6000c24391cd02da1594005886120f6129c841889d0dc606ec08891b900d201ac0448789282209ec0d6940503d105b601d855b00160bd48e9816d090e11ec00191cd239e10f4430811120f62a248eb84a7022505b68e582f523a608847f240c989b6230a01dc03b239e11ec7f2800b05ea474c95782e70016044454487f6807705b48e6800b05ea115c249803b00060324430907a81930bd48e984a7019204440ddca8923ae044e26d800081930bd48e99083113a1b8c01c8631237210f403480c90daa1e9c3c4824504f64ffc1d440c985ea46e48e986091f0e0d2a01dc55f0aae14fc0b682f508ae124c8e98631239a002c17f90e900c60a5490588ab116641ec457803f014a46e40dd834b0112354c01b806d02821f948ba913b239600ec08983a90a5a0d0c06481e885ff14fc17a91d30c62218483d908324162274034936f2372117408884db23ad05b62438fe502da472c0b8817322ea44ec12287b882db121c7f282f5001605b42b1857f0e66187c83d8101069505b6243816d05fe0cb417a8111255d0cb67f2800b05cf0b9c87442ff890e3f9423791cf00ba0bd48e986310a7e118c45688cb0aae002c54491d7130a136c39685070c3e040483d416d890e3f9417a85670a7244ec0b691750afe1cc440592ae85eb09042488fe484830904245800a85d34df42814241848211e48e78485239a0ba42b282f50c2a4754382808709f50bd69ba866b23ae18ac26d86f918060bb645688cb010e141a174c57f048311e48e78485239a021c37484fb05d2475431b824085d31ba427d91d50e2a475c26d850726fa300a173c0fb06950b061ae943485171ffc677420b8cb2082a138ca270df21c2c94b81fd248908a63c18d94841746bc37c91aa83c3055c87b4187894e12ac81d4181894a3e7a0aad03909523e8a03ec923208900c6018834b05d20b9c15e856100fa06b40aa8b390cfe156c5678a75150e08a40c08a570c1628d20c0d49710a220cc34784831499055603e82e705d200c415e82fe80fb00c41a585610a220ba417382bd147e06b42ad8565085a10bc2138acf02fe01f452e8a5f146a296c3a7936280fb525c428883300fa29cc5638483149501f6a4b8853102a215c428814f081e16f40c087d311ee061c5248afb1486055496a822914761dfc03e81e0830f1f4c419840f03020e1457f8a8b14d608a417a83be82ff29f451b8a5114f62a142cf85bd02fd00c6138803101a2033c14540318396156c0188a3f0bbe09c40e581ad057a053c0ce885510620b040b3842d085e109c105809f1252041c70990df02e615848648047285a061a105c2e70062072c0d68271147e177c0a782c102ce143c174820b21c2413c0808fab121a000c71a849121b6080487142c1806228fc2ef8271033a215441882bd0582027ca5b42c1858200c451f85df04e2053c0e5850f035a0ba4173842f01da438482790df02023eac48680030922085c87142c18062072c28781ad05d20b9c1ad82bf085a10bc47d92070f960b042c68e8b0a9e23a4a48808706590b0601881cb0a1e10bc2d482e9045a13443918b52857f0d6ca8682ec84e309c40e581ad05ce05a2138c2e9006228fc0e581ad178e2dcc57580870db108b62d9932304da4c2a105c1cb035a0b9c07641cb839611a41858031147e0ba40e383348397))))) (q (q (q (ReplayFast.packedGroup 6 0x45320c7c46903261d5c168877682fb0d2c0db8759031e05f40c9879482fb06dc3ac8a3f02fa09ca0c7c1b7039600dc3ac823b031e0fec51f80c118da079c234418f8eb220a405380370fb20fc4004818f108e20f43ad43e387c620ec41e88811132108223fc91123cd0c7618e85e088ef425492780f7220911ce6e48695139111762ca81c70f990b1616282db15ad037606e875888a7006478b816488974f9c9ca4435a54a1ecc958440f8a8646321f2cad715b21ffc55543a78e621864249437992420eb21a3c7470f490cce3a98b16863b11dc2c840618be217940308162862f0cc409f89c322c108a61148d80860f23bc282884085db0f9c1f28afa855704c409a8ae0850b2d340978283994604c458b4279860e2bea0aac155208503760978468815700c405580c101b908ce2d28b2123e6233a0f1c95d0d0619d20eac2e3082608bc1fc93590cda00bca0892e504de238c94d41c983161c1c3828efa836311ec23c9498834b0f04a1f4195a2561c2c892417589b6137488d40dd8362105427985630392002483140d9836e004e1a586e90062004c08581d501b210d2062c6e9021622240c9823280270d2c018805b017a031433487310e6609140ba83f928e2021c00980dd0cde1d04278900f1dfa06945aa8693007503761a585ff08d1004e05e8031018a05d41fc947106fa15641dd82450cd21ccc33f834b00b6021c0ca866f0e8216dc27884130d4e037428f8035001621cc5068013253506561dd82451d6a0d2c2348385074e212405488bb1c220de4225866682eb00c4122834b04f21fec2ff82ec818b03140ba82ab01b30fe4208834b00b6103c141822f03622e0406c4175818a09141a583a928e20fe40ca82ec818b09140ba40bd8a221434062875f0062091405e817584f20fe40ba83a928e105d60ba834a83ab09143ac834b02fa07520bac1930eb102f63af8669076214342888245006203141a5827907760fe4a388285013e021c0d8848d202202f45058316817b0d2c2348415010e0df40ba8ff710fa27c4a07900d1fa602f480c85430bbd05d604386e902163ad40f18201015205d4857834710b90a163af85110a1a03140188279077609141a58469050a035c3b48087062f3f1c2b18008850b0fe4a388245069610940438f9b1aa60a1401a90631c6a04bc0f1908e84f309141a581d581820c240a8c34b08d2021c7cd8d53050a135483187c704f10316288834b086a05440ea850d0a220d2c15e805b069606dc0d881930ff616dc1fc935901c603120a8c511036e1434288834b062e091423481d5082a0af4276815107f210c4229867f063a027c15e83f908620df4122834b00b60e9c054833325e225ac511801304d50e9e12286e902163ad442e83a70e820bdc06e90ae863b091418e885d074e112c3a044538c661caa18ec34b048a1ba40858eb5063a22fc708866706f219bc225c0dd09a50c76374810b069620d442689af0666021c225897e82a31434288834b063a1ba40858eb50612166c0a88453117e21344d787fa88a7125c0ea82bd0a220d2c27684b11c2a19fc4ff876683ab075418bc51103610bb6168880283ab0754286851106960bb418b840f086b0b442ca440f832616da18bc34b0dd2042c75a846906f20c5c1d3c34b058e18ba18bc34b062e0cca1bcc34b058e1712199c5b706950c5e09786e5109222ec3d487dd0666210a17ac31d0b310bb628685110696075420a82bd08d21ba4176810b0e2e06541ee89e7091d065675a83090ff6065442488bb05a21e5c3c0879106661f743d442ed83aa1434288834b057a016c38b82ab05070fe414189d7045e279c4d942ab8696081e13987fa83ab14442d682d906950726122813e82db041438484fa82bf18dc26d86fd02d905760ae901901fa41020aec0f901f649aa0acc417045e39d2074c1af00a30b641688bf705b22cb404382dd05b206dc0288109030a01cc15e815f01d20a0c53881591a2216ac2e3840102b905669628c8b072a0fb439b40e982be06dc08482d9030a01cc15e80e9258a056467b8a7103920fbc64540e98cfe057c16e82d9021206140398d110faa1aec5388d3d196617ac42480e908e5057e084818500e60af43ed815f0bf629c40ac83a082bf014416c8c8d15fe211c41e81311225057621a87ee80a306dc16c810900e6061415e805102ba15841768b2302b229c42ff82f482b310641e487d702b1057616882d902b9014616882d900a205762b08bea80a30b7416c810900e610640c282bd045e057c688815d19ee021c5958c8b072a0fbc09781c903aa25f40c78ced013e143c028814283ab2cac46d8c8a839319fc3598ced12fa47cc3d4415f821208bc0398419030a0af43ea840f258a171c20092e1097a0c1419c86b70d4a24bc0f681a325e21554070837682bb29c41fe8e5f02b30364141410985b2216c0398a6308ba152496285c1058e021c6238159187602a48c2884910620424112815d0ac20de20aec3f50832198c0a2815f035504264a580c7021213c461e415990b6298c22e8549258a0b1c62383f5010e0564112855d08fe0e742aa873706f10566531854910b601cc22e92c5058e311c1fa80870b8210640ac81ab02be05741bc415f87ea1cdc2a9837d26aa30aa0aec56110b5056653185490d66216c2878073028a05740ac866306f2) (ReplayFast.packedGroup 6 0x155c88845c189c244522dbc4db09ca445a2d8d46f0e6d10e644b8439176d16b604382448b57354c3d845a9a192434c3d788968b4b205c18b45a385d628522cfc5a70b462cf22cdd435027d0c2623181ae839b184c18481cc8b3303ec07b8f948b2b14cc5b04575928a15d22bfc9d1033e02bc2bdc4f1112112a607980f702023efa0c0c4a90301117e22f84d48aeb257c7f4457188c606aa189c313201e086493240858a2a04c40c885a1010905365a08d451ab60fd439b40b5816a333c0a68bb489d7148c48e4415879e0b4413c4285912604d43458278850710540b3413585060c2c09a828487bb03b4111c3dd07f2104c01782e3045e19b431f8223197611849904223845e0b8c209822309de035427543dd81da5044511826f87f20b8c117826f000e0f7433f84131c6213ba201c16712de093419191b4819f2f2c97f81cc81230bd424287c5276a26ac201845d019e04fc24880ed01220ea4217899106da26dc191916e812303b409f93b508060242067c45d07f215c42ba841108621244067457588ba15c464387c523f2124406781c08ae30ea42ea87c5276a26ac22e8403027e15c41b68ad7136e459437c916e8ae31f1436b808705ce12442178a051f61033e4d587c504720af42b8814305ce0bd404f847f085e177c0b98087019e28147d940cf810e0e541ce80cf185d15c63e293b51356100c13382f501da04fc2178091812205ce4aa839515250246502891f02e602443db82308adf20dc47689908ad30bcc39382f08acf00c49ad4565835a068c2b1c8910756242c48f4561959a0bc22afca3f0bb203022aec39d07322aa22adc0310e610e2e51981ae81c303bc070838a829305246cc45598d8e0fac7e74557829e0f5a2aac44f091d1436253850c815f02bc67c4553875a26841d5454b883a069a29cc41d260914b620e87c88a4b1bd4387925e8a27496c37e92a68a230a34957873f08823fd2287c90915ad0a2631c828909c207a446685008a1b03dc55d40958176030404a84d08a172ecc6938ac5169623246a3450997e2029c5934507a44607fc80945058a1213ce2ba8bca83130efc0c492e289b31ea445a88bf109e213446044d7926a1c0c07b80fb1f463e5c1008f988123416c89381011f790026048800881c7038c00443918722002226ad3090011023e0478008845b08b400442e785ce0022269d30b001113469918008897b4b24004408b8116002225cc939001112ce43b8008803b0074004404d809a0022258d53d001112be59c800889574b14004448fa78a0022241d313001111fe2ad800888d3159400444638b8200220d6c1ad0011117628580088843172c004441d8b5600221dfc5a9001106fe0df86be877726941d684f4876b172400443a38012192c2d488b10cee00aa1c6c05d070b136c31b822a870340347fb837180d218f40f44329801216a431f8328858346a48d691931172439208cc1190582011c4a9436d873e0f3a1a5c307021d0b2e11282cb06310cd68d292a90a864a82038c071272d0b2e3cf8167066a468c92c82cb05be02d219ac1670eaa08a412782df231904ee09d800886330a344b791a2861f17340044309a5fe51ca17ac561001107ee1fb833e839718e426d8069045505ce88d90d502e63eea0e0c1c10076072c4ee41c191c2086c0e041cb83fa08547fb41b7887a2d5484441838b664aba085c4db09ba4954088910481b338d435390d881573fd40fd9006806f129425490b68027486c0ff900a80130d2c00980370012042c3ac82f5015603643cb40ab8eb211a408585a70306212443782f505a21d64053857f036e11a400981cb01561a1c9ae42f580120bd2085c57f0dd2002408542f7a5362ddc399401380120bd42bf81b703960bdc0db857f0d66004a17fc731002a124a17bc0bd0a490ba67f080fd02064394a6b907681b311a409785a705ee0e043ef845d0afe03640db84b30afd09ce1df8872847325a45e0414181c208e2067c0cf1a4a381208ec39d07122e5203bc077265903e608e80f901f6453a08ed0d1020a433208dc04702821e8c9d5811d02360dc4ab1836d0b224cc49fa867b0cad09162558fd283534d640d4836e84570ba49ca4091813202449894207a31e1c2c8c84153907e17040a281530356106465c41e788fe15c42a5419f911633ba0c9c2ff14ea0b4c56b418f936e0f5c3a789cc82fb0d2c0d6817d031e0fd45308a9f071a2b220c7c561069505f656d8565069505461fc89d7086200c4077413b8b9a124a073c56f13ad038e96283b10ec9037606e813b1b31037606e8c8b1a2a2fd4595812f014e039c424883101c6252c06394b681c7002405380e30bbd04ee1c1800918522d941c985611af5038e26c85611a0103760d68008818b038c74340098afe06dc3ac834b0326091400481b7006204ec3f28759069611a406e83ed02a228fc22e803b018a0e14423888306321d44168876682a309140db834b00620c24060820702a100260db8031069600249e381d9237a47c440784af06120cd406e88088277158c004c57f02fa1f6c3ac869b07ea0914004813f036e00c4372834b1092211c426886f11062344499813b0d8e1fb42b391530fc2147405e81930cfe1ccc39786650bae118a09dc34b006210741d183bb027608ac23483b50eee067c053846900621f740c78249061e)) (q (ReplayFast.packedGroup 6 0x7b41ff8259847e0e820adc58d067a187433990ef0eea193c4858d5509ea2b5c114815a84930bd423483ad134a0eec17d8ad7112601448a6423586e24882113c22707a9087e06792368363175c19440f381e612a482e80fb1f4d046600492ce80a73f848d480fb05c1012615a841705660f4c11a92dd103900562378119002a014c024845d09064db42c682490ca21174234847b0362087c1d583ad1fd606fa124c119091e0054029804908ba267c0ee847b0362087c12441dd88fe513a074c2f307aa077456b80e90076089e100921a83bb149428940538c8611c4241848f09361984a12401588f211bc0ee811900921174241936d091e163424e86ab002a08fc35794f50c9a11ec234949907560bd40d784190aa61804029859b0e620a0436584d68233102408c41c58a0a0f541008213243504660e2822704d20bac12c846908f2012422e82f508de11fca278825293204941d583ad082e0bf46aa82d305f2175c394845d08d211bc23f841705fa355416982f90bae513c1df84bb047e1934235881d111a04642c8949f08c61e4c15d42d3a89e1dd4a4d85f308da0fa41bd42839af61cdc5b2428188d22242134c25908d2089c23c80490bb20eb46aa847f289e1734957425988ba01240e28479044e11ec179847f289e06fa124c2f30a924aba113c40908f20774024845d08fe513ca4c821f885e06fa0eec45d0ab600c432482fb1429075e16e82d314e907461df802b0dbe19aa0e2c479081211bc024845d077e11a417a847f289e071496381d109563c3c324802b0dce18a46e586c683a30494a4c882508d206fc217825304c60ce417841c584ce1acc0dfc441043d049623986c1138207fc76d4077877e00ac4cf9534809311bc0eb807703a21794233846b0092431c328864d0c9211740df8007038a115c234847b024a2e8ca48831b064e077402685eb1bc5077623482f50cfe062c22e83ab039e02bc6aa8731057a0bac2ef8339103a16ec11381451122077457d946f048f3044043866283bb07741248349048e029c1f98b2a83bb21a443888d5109615142b5851528962d3a0e7c7a5097d04961368483093a161c33f818b0bfa04941d683ab039e264c1ae920d004d049600f80eb128206b40b44049a18e117424784d10af201240d9849d03ba076c2348027063623f4092835d05060eaa0e8c45d037e075c03b80070056188424784d104d2163c234847f08da51840e8944f050209641b7833885031884a86848e83a311740eb8077037e00ac310848f08fe5184236847b10fa543422e862108d206fc2fe81d1075a022c0d689410dc2161428741bf877e06fa0ebc45d077e190c238861b005606fe24d92c704da134a03bc47b08de11fca2790890bfa17ec22e846f08f611fca2790890bfa524403b82f31aaa1ba4175846904da1c6411f862b0c9a06bc4488721010e242c48b90211f3a40a40eb901a80ef1174234847b08de11fca279089006217f4177822d2922126c0d680770bf609b40fb89a90c4206fc1ad80150c9a1d244b98281123e16641ce84388b3316648fe428195ae093414045fb88ba17ec24745fd84c2097c24745fb809202522f5c0bd0ab5178620d81ae8a9303a42208ad6858b15241624441926a4abc220870f118d0ece26a83a0843f272c56b40678766019c01d821f138117662ec951d0076085410b90108bb317647f3803b043e47822ecc5d92042084c80445d98422319a2b9c08709e2407a188c5bd01a2221c9ab88550ae64bba09ac13f009a15341f589b7010e0b7401d8fc7062204d43f88cb48ba7032c273c0b508190f769cf83dd2a1909fe234827e832b2aec2248491032909fe22984e6832b174c13f83f9089206b40ca8413006906562298d3d061e03b4077816911d6065213fc0c108a634f460282d704fd112655d84531a7a0c3c2ec80870bc2403c37c8705202a112480945e18e221c1c37d903b089240f22ecc4531a7a0c3c2ec40cb81961c4438690388bb30b7404380ca88a7174c0d68abb08d2114c063847f0bbe35045d0859f829e0674429883d143914669a094110279114e2e9830f0a3200c44c8847f08a6177c5d0814f0b5903e607c879c8a33124417a85d3061e176401887330cfe350c59e8d2b0b3e0fd457f89310a3117662348d408ba711a40cf4207840e1c4438691aa89cf34f46a087f11a8510363cf82291fc10b0e30e82c287c70f8c37c870b24dd0f8e93286f324d10ede61380a716c506f63f88adc831f19042f9866a809706f42a68275031e012a1cdc6c7136e484c9388211208d0cce199877909ce2c5218ac2310bfa1e0c114875d187105e60bc83b7062902be23f8d51015e00c41cd8c9b0b12332c17a8d490ba606b42068bac87370e6c23f8d5087370c2c17a85d90ba5090e4bb8cc4815f33e42f085d30f4e2b0c5a180af0ba60e6c2558d550486302464d874705aa04bc1f194c28bc32b0c17a85d30f4e02bc2e984ab08fe33e46918b43181235441cd82d50bb21b142edc67f09a917665a18d490aee326a2e9c4691abd0f360d68166861b0f3418645cd81d222422e5cd7b1aea1fe4681439187222ad42e9453d870604bc29e45c9a4564934102901c89f7017408090f509f6136c08a80d52369171e3da870b0c0e176c32d45c5a5b627b48d8918304323f821e4c4690792188c19f4557a1ba) (q (ReplayFast.packedGroup 6 0x3bc1f1894715ae11dc1d089252872194c410403f88fe00fc000878900be1ba422e84a1090e023444f81af0062022c1d2908d18be000c08681c5140a2ebc109810320b102362f58f0f102501ae1128a3f0bbd017e22e8489001901061fa8d10807f1244000845d002a12842438789007e017c0358ad70a1e0cb488680ef008101ae0eb80ef07c5017e01f800108fe124417a845d1356177c03580ef00bd01ae0008491090e00fc3c4845d002a2b5c28784a101de16e4020910c80bf0f8c16e82c902fd00fe000847f0922121c6a987b10f120bd4234845d002a0bc4177842f0bfa26aca3d80030bbe00fc25c80ef0eea0cf4035912f023205a402f882280d709c41f581e6807f0bbc2fe823b0f121174250803f04ce029434c8a270e0a143c8ff8395042e07f410f4041a21e441c885811322110036234865f0cca0742000c47f0082000415e845d01020034231841b00d606b404781ab028a01b42149207029606d422882f502861244234808d05ca08fc35781ed2936079c19e889113860ccc06e80bf0cc60dfa046c93b05e501ae248845d10c20004478845109a61634035944505ea030c0da829305420a6400680411aa604ac234841b030a00540d6808d0bca194c3cf86111d6643bc4d284bd01e34d4405ac1c3062d02364108258801b055c0008d530f62010422e84a108d20bd4248848701be06bc01882e301e201bc052829b052206d4a209445005a000c0dc9561016a16d421d821722b242a48cc927d011a003444e8bca816b134c2c6814308260054250812d159e177c02686b521de02d427b82430416353a096c11900be03dc56b8a75038e04b410b865906323a94547412d866a2f2c45088cb0a06137427092ac80bf017c10b90d302de438a02fd11f2226437c02f9114823303d410b906f214e150c85940f5a18a41cc2a190b881e306bc00082e30062117424884691aa61ec4020801518be24340018a2701e20ddc9dc8611028103c63cf80f523fe03c456780b501ee1c2c85540f181e20c6407b84dd048641ba07ac39d03fa085c21c918a81e3093c8cb40b58452353405a8bb501a24392020c001085e010206fc58f01e21342020c4690756000409680df03da010206fc469075a0eac17e841708fe121c22e80df05e608fc3cd89b50285037e47a899f2971010606f846907561794000812d076a0eb417e8417090e124417a837d08ba020400a803f0286134c0d7858d13ca4b4438c8d550ca61dd41b2804103560f8406380e985ea03a414180f50fea2cb207ac2bd0e6e169c56487d1182103a623480e195b62d8c6cc86d9184d037e23483ab076a105c478920710d5022615a84170ed5019600381f31a1216ca008d3ad0d7e12fc7604001890e000400881ad0231004600082fb08ba124423f8011011201941098003298217ea044c413045e4d641fc8e7528822522032cd53035a1ec40eb8ad705a200244028b6d029e438a01ac41307f200d2004c41301fa03d400490ba8023005422e849108fe354c00081ad0f620bec17a801100ca496c9309265221a464426e82430b122d54436800322a200f43098433079e05bc449854324a23e1c939890f2441019600084130922117423482f508fe00440328d53035a1ec40448a97056a0adc9ac81b5288a000c10b80df0bbe53b4a4f855701020f8c56b814d01a2256a06fc04d10420f8c186834103da08a405a919281130054248845d08fe0004008841301120fec02689ab08622e8c1a98003021a2ebc1138c5f04021c2c90e8447211d0226000801103524bd2008c41308ba050c004c03f28820ef473a4001802a1174248847f08d212840048143007e2184a20808f014a0ad41f482fb01c20eac485801124a2492c9269105249e1f9c26e800080230894039896f0ff9002600a845d092211a413d801101420c2c044886100d6002408c81b5288a106c09b843d021a0eac1a180df078a0ffc19582b305f6128497981930c0600ec1138bcb113a228c98186e3123224040748201244e452429585c681d308d493040df802a117424884690022022403581b5087a0eac1a1810d10c2134c2c680090142046409b944501be0bd413d84a106f20ce430e86730eea0e3c3158d55032603a401d83e31796227445086e311961404093820103d201a49304127a43a136c9124089802a124422e84690022028423f84a1034a0ad40ac83ab082e0bf4158822f29820434001812701125104020861d0bae064c1138baf10022f2c07b889d212e249c84d412788ba0054248847f002211a40ac83ab082e0ac411794c1000604341be82b50ce206940508225077e12841f484c10c8e0b0c38f823f11fe0de40c9950d024e089c5d78bcb113a4dbc0ad80f7212e0a5484d415b95ae26c4103819b2919056600882b5034a1174248847f08d210f4a60826d036a0564359894907d2242c3cf841b059502861d681b68023037c22e82f508d201bca2084d30b0200440ad83ad134a178405083c5056e25b41a986ab0d721ad40c9925708ee26da050c45d092201bc2f08469075a11fca2084d30b1a1604a2281af03560924214829701420daa0adc06f288a06d40ad833d099e18744b683512975056e1d5841706c221aa008c45d00de5104269858d014a0044a2281b501be124423f82f508d223b408882a3055209240ad83ab0672) (ReplayFast.packedGroup 6 0x2fc01e84690316005425086e900d2015401f9263244649b402e845d090a186c9ba92670286497493a8a1300660e1493b860f1f0d01562348001002a128402f845d13a2021c0418055041248741c29224807f18842348001002a015c0ec85b3174600fc0e7942480af0bd423486bb00ae03541d0801f010e0b9c19181ad02d2443a02bc99f0c5609b40008015094200fc9c49261213612c40f99265132604041c2805724de250415780ee80d300f4106845d0e16487a01ec2f508d2000400a84a1201a3fdc80980690c4200f425885b3090a1acc35d899f211240443ba90c70b063f1c03b864720321eac065851a80ef404480790150f9e032201ec0150002403401f803d017a003201fc45d092500f603b845d202a403c26d898c80271ba4276849300ee11a401d803f0026184c5e5803d113a4dbc28394250c5601fc8068ff71f0e072a03fc1ff243a049c601407788d203549ba90132446186c0ff824080e7003c1d983ac80b3163c03f84d0809311740118001001e0eb41d5841703c60bf447a8015092601240a18e7d016209ec1a184a1032600ec0098bcb113a1b8c1c080bf03fe1c149114049801e0eb41d584170002008c17e845d002a124c30a80d5284a022423e837b0346012201fc53b0075008e00783ab075a0bf422e800105e20bcc20b805904fa4b44011858d09a6099c268402385e2105c17e92d1090a0492007c0010046003c17882f300b200fc228844f00ee207c039407785e2105c565866b0ad219040b0837680e752640928a7103e500fe011800f05e20bcc02c803f0002005417a845d0926037c2fc8a71134a0e44043895480b3105c22e829b053207b40f589d5031a267c0158555089e02e406f84d1004e1634433400f807e008c22e8001002a1284007807701ba01cc0f681eb00b2023ca2484c9284a113c21f81130076085404180c281bb117400080150942017c32581eb00b2023c02f811101aa1324242843f01ba044e108821b001605b48ed40dd8076528410a924f249a492c279864480ef117400080bf05ba01dc02f811108ea0854110803b0992133203bc0bf05ba000400a807303da07ac02c8077011f124c36685d880ef1324a12843f0076085438d924e80e7105c84481c10fe60acc30d864107b5003e01f80870002117400789d101de00fc00a84a1058a01540398209024d01562e4805d0185003e0778001002a0bd422e84a100ee51249a290eb0036003c02a808f134a11d416280c3a49a493c1c29254811f04f426f407781de00fc0118001002a1174250849327c2176403b82c502d6017405f84f50efa08842f38101070a49ba03bc5b303e6095c1c5403f8046000400a845d007e26944a3807300ee11fc04780c31db24dd406540c3807e269422e8001002a008c039807708fe023c02f81110aa2105c15282fd03d601641ef83ff0741023e17e82f105360a7c90a837280ef251c4d2807705e20bcc04780c304fa29c2061cdc109b63742047cdc51b8629c203bc077011e27442f3900f09920d12047c4db0dfa403203bd015041e08741018ff1208a1324801407387320e7467a403f80460d0c000801508ba128480f901d007e409403984db20121bf467982d915ad00fe80e901f007e402402f811108ea3ecc26e80631172408406a84850992408c80d8fe70e1200f408b405fa11245ec0e0403f85e20a8414d827b00be3ecc7fc84dd0c7a112c0f4402388ba000400a84a1121600fc17882f300460a8414d808f00ee407c02f8fb31ff2137431e822b272a247c456825f04ce232c392850080ef000414d807706be526203bc01500020a6c047845d08fe0a84250825f0bfa098425c8077123e1214975862b15ae245c34b824d00ae1c04896408fa03a48ac106835f2509008e01f82f3121611740008015004640749419289011e02fe0438ad6811f1bd43779285250e098447291dd03fe48aa011c03f12160004011807385e21174250901f204a136c31b805f080a4e5202fc06900c63fe414c8fb28047242c22e84a100ba021c02f9291004605d488d822b037618ac31d853f0f424a7a011c90b1e5200fc17982f100020a6414e802304ba17f422881f30a2e06ba02fc03f010e2b5c02e82f305e2242c000845d09420e1402f85b70532245c51584850bf9017e55f87ff154100fe485805f007e064c0398ad705b62aa456b89ab0fe20f9201fc45d000200542509009249a493c02e808f007e4952047c45d249e005492680012012128423f808f090a06c492586030c36396c01993710382496444e810b0c764dbc601408fa012017492785d921124944222810b0fce230a02fc90b08ba000400a82c520124934927805f24aa3b6496193752111017e02e84a1007f136c31b80870455000600a8001007e118c3c481ad00be06ac20c846908fe242c1d582250f3e023c17882c5249a103c92c408f807e118c0c280010f12017c0d583d1077e0bd46a9847f0a46164424d845d28f606b420c84690756242c24384911c6a0f041e5808d1e9e1b9c77985e529361694047804305ee14a42fe890c811f070c9a8405f88fe1174000878900da06d4001803f240e1144454848f035a0054234849100be02bc35986af011a0bac531889f17522ebc44884dd01ee425a02fc49108ba00fc000878908d2481c22888a9091e06b400a82f1058a)))) (q (q (ReplayFast.packedGroup 6 0x4400780310002004c00a825b05de03bc4ea86d103de1f0c173803105de1044009800112e20c0c35081ad085e05a45a94011800e003c018847f08d200043cf801105c626ac07785df035a100c043842f007d0046008800708d211fc3cf800f0062000400a84a105de0a6414d81ad02ce006c567896f051a46d487280532359006e0038011001e00c417781ad0b6611a423f801305ea00041df8087076a10bc2168481007e1f54257804d266212dc4cd93108023001c234847f0f3e003c01880010026005400882e30b661e3ca4c401185de03bc4ea86530da1003e003844f08fe004c17a84690002003c03581ad05f6156c51f808b01da48542b387750b66131c4588991009600a4288400f8002004c02b8007002a096c00781ad00220bd400d804f077e0ed4a8393fd098624749cc856f1089006e2c4813e802300040098007001e113c01085d9002210441aa801b0746192c07781290856239a00dc00708d20bd401080110d0a4c440268001002617640248057001e06b400d80230066161444985588067000405184c7132203b42158680804701341b689b71f9d006e05f808708aa08641cd40118002004c010804908d20bd423f8007001e06b400d844f0f3e004425788b10ba6021c0194011800211a423f80070f3e0bd4009800f035a006c01085d90752113c1df85df0eea008c57c949f007a07541a7866d002220dc476403d91620e8c9cc92cd2a190086003800108d20bd4009847f001e015c0d6801b089e16cc0f989ab0bbe1dd429b879f00420c6c011841311ea062c0e480bf070d008e23480ef0806021c2e9402188d211fc3cf89ab0bbe000401f84ef010e03bc201401b82ce01e408f841106c205949db85d900ca16cc0f984b307f23bca007c001002611fc00381bf211216cc0f989ab073e06b42ef846902ce093c10380bf0819001e0d7847f044a113c00984690002005400780210036001c2d981f30a5209442558f0f1466485448583ab1122159404386f68037004c007802108c60614227847f05ea008c01e829b125a0e8c3a5801b09d500f623f800f0046004c01084690002023439482990d5e131c01e8562804702bc009846900020054a4c8575126a0eac1d684db09ba10646aa87031122068c0438553242a01f2010c44f00020bec398808b0e66298c4588182801f118c0c280010026005412d847f08d20efc007802307560eb420c80550356008402c893b0b65016602b8469037e01d407583a107fe1a0202bc00700cd0086231818505ea008404c80970a461644471806680ab118c17a8001111a0d8430081e303110126189800a807b00c43598423047d004e02b8012803f26dc06883d6802f136c7f84013802611a401e80871001004e234835f007a003c1d6845d090a008c02c801f000200541d08017289202c402482c5202a403426d82c508ba008c00080b1002a1284039867f0026357201ec46908fe1174242801f000200541df84a100aa17543cf835f007a0174099890728162cdca128743035a21e4127805f0b5a093202fc979017e3f8202ec46901620174114824d05ba021c80a86ef0025017602e873f0155017601d922903fe406202ac05d00aa11a423f82f50afa01342ef803d08ba121400f8001035a04fc09a8785026650944ca83dd00be021c122814f0471017e17a846915ae26dc1e781d722a5017623481ad0121015601e846908ba121400f8001038204cca12835708d211742428001007a007c0e08133284a134424e843f05ea15f402682f508d206b409f88ed02e60a1407c403d88d211fc0c7842f08d211fc17a803d0afa013422e848501be00041df8055082206b402e8377101a23944ca8a79023625cc1ec805f050a05cc04387050ab1017e234809080bb00f40d6846905ea15f4026805d284a024425f405d807a06b4234847f132a024415f405588d20bd401e857d08fe00040d6804d05ea11a40b38055010e00fa02ac5df049a26dc4b791b6807b11a41af847f08ba000400a84a10baa00f4567824d035a059c4b791a9236a3f841c691ac807b10bc234847f010e17541af845d003e00040d68167007e00f4273403f82ce11a42ef876107120e74672403d810e12bc0d688e502ce28ac37c84f704863f7a00fc4690002186c02b84850cd64dd422e847f0c82007c9c885fd004626540ec81db1d7612fc02681ad0baa0d6c5d1941112e600cc079891f04520e241ce84f7199100ce56b8acf049a25bc37c91b4803f186c234805726ea132401f8001006600f44ca805509fe003c73e82c905ba007c54340338c3611a402b93750992121401f826d00ba1aec22e818b08d20004019805f00920b1202fc469003e0b9c4c88ad705922a0c3f88a8480bb186c234805708fe132401f800103b2076c019819303ae17540d680bf13da139a01fc67f007e4e444ca403f8cfe186c234800100ae121433584c926ea0154247845d08fe190401f8c871cfa1a3403985d5003e093418a946680af02f4242800c80ab186c2348001090a19ac2649375091e117423f864100e6321c73e85d5003e08a417380bf15ae05747df403f8c361ba4378870909924dd422e903d040a48fa01ec61b000e11a40c5845d08fe12140068143099211f49c88c871cfa045412b8033007e0b7401e824c807f11fc2348229007b153c0394033807a) (q (ReplayFast.packedGroup 6 0x121c01b872904ca098412a86ad007a44bc483952729361ac427c8052807b00f41d5808d26a20cf4029403d830a10642fa877509f20de40784037801e01cc243803d017a019417a8d5303be01e400887a7095611fc1ce81851d521c64247845300960c1c3d783ab075a386420c83fd0d420de4024811500c600dc005403d80f202f406b803d0ac101ce03c80110f4e12ac4488087001e11fc05e806505ea0614035841900ea0bf4039856127ea1d2c092407380ca061403c801108fe003c3d384ab1122021c0358419017a0bd403a82fd0d420ff4112839d00e6124c03e807f0f5e1ed40478eb3123e189ca79408f88320d84a078571209a4f34a51407fa04240d41b0940f1fb6150c824407d80ca061403c801108fe003c3d384ab1122021c0358419017a0bd403a82fd0d42049451982550e5201f40aa803d04fd01f603c80110f4e224400780bd09ae526423f80650f6a1bfc02481a300f901ce03c806505ea004400784ab0f4e2244043807508fe01ac43e807280eb0e743d383ad0d8e51aa039c1250832061405e82fd14661a8412a84d70c321ca2035c39d0f4e0eac3cf90210f5e40a2007c65f0cca1244242851f001e01ac03980ae80d7197c008839d0f4e01e405e8a6305d60304035808711222aec22f83ad064101ae060807905d6298c05e807500d6114a039c011073a1e9c03c8065030a02f4255889108a601dc08480870ae6403c1d583ad0e46106417e93f500e5003e2488479090a00443d380bd00ca0bd403c8001015e4c9403f88910212021c04182eb001e21fc6244083a01e403426d901480ff01e405e84ab0d5e3a7203ec3ab0832154a008c01100f201f4255828080fb01e4531801100f211a417a8aa914922b14203855d09f900460438079002212ac1758065021202f403a873312061cc435780e301823e6c84d86e70bca192c847908d040200ea03ac07909560bac1d8865f0922005422f83ad201100460328079021201f423482f50022021c00080af0be24c9406980750922121423c80e1001f02bc06980010e6a021c25080bd04761acca9b81430bfa027c083882f107a01fc0418089019e003a044d03109b640aa041c2cf122501fe05e86e9207a40b481d800b0da618340dc828680eb01e405e807480fb11a403280790212021c03f807d01ae0bd43df80831f8d01f603f806500f2114c03e808702123e6c17a8d5303be418c041c083011204c41bf8cfe811314cc594408396c204c46bb407f80ca01e4229807d017a0bac03f82f50112354c0ef80830122023c3638a2907fa0cdc4b188411bea242a047c45300f202f404783fd1bbe4c34876890b1081024603c82eb0d5a0984046833d011f269405a9064811b0ae4363408380ca0bd46a981df00f20bac0c283ab075a106417e83fd13060cfca4d8a292a4e020c35682550a3e37d2041c453017a020c849800b04021244025408988a601e403e80bd010e01fc7d0808380ee02ba03fc07905d6021c22980bd01ae0064131825f04a6099c041807f075a26942b980ae810700441d581f123a2339203fc06501ae02f417e8df51b8a373425282f51b7a1efc1e4407d815216544f54079835a019603281ae80ef15ec0cf40759e16168a032c47f006211a417a806500ea281403b839d1af2177c1ce8079033a214c41e814f0a2a4d5c043839502ee04c419d8589162901e65748bc30bfe04742c48b8680ef00c423482f500ca177c03a80770b12059c07680bd049e16b403c808100522eca03cc4690f3e0bd407685ad21ca1244a3d833b026216a203bc0ed027e1b1c0438a0500520f5c86b9111059e0b1c5ba407581da01d42c4813f0d8e26dc1e7816921ad01d62ef80ed0f3e059c146896f02d24392032c42108d200c407680bd07f6157c0328991159e01d421884110f3e059c146896f063243941ce827480eb12bc33f818b0d520fec0268a3f0956108417a83b508d210945d1807707521dec9b280750be901de56784af0d5201342348031017a117c2c487630cbe1e7c146896f0b8a0bfa032c031095e19fc0c586a9009a28fc25587d508420bd41da8469017a354c248947b211a28542f888f30a4618d42c8806500eb026ca1e406980d246b2039d4d303023e940c3902e80d73e6c80784a7201501a67f091a9234e13ec83b406785ea11a436389a524ae402404389b680cb10741d881630cfe1f5402683fb084a062c9b5877a80c708043d792410a8248e202fcbb302622baa02ec5df049e44d4899810320bd008e0118ad680b316f40a781310b4214bc1d780172a721eb4059405786fe35ea02acc8711fa39f2029c1c30661013e057804f250616dc948404f82ea1704944404187ce0102025c79911a610d201cc0f5066a00e411e8afb0e6e0732023c4dd008e140c2e789968093191c3e0945c808f018c49b403f808e548405d403da64a0002019cd751a26432c5af402997220672013cd5d0ffe33e2011cc2305aa344a010c521002e35e200dca3b02fa2a7200bc5350fd1005632f845f1349004e20c85ef0009004643f8c44801f005c7f440078b161d12000c001002a004c09d830f00260004003800f0022006c2e881250b6607cc128839f0edd006e00380110822003c22780010026005412d801b05320a440f681eb05361b4424d867d089a131c04e8027060610b4473401b800e) (ReplayFast.packedGroup 6 0xc7c39784f1054e37fc1ef4009800a00c405780bd009a002422484f1064900260098005009a002c01880af001e02f40ab819509e2426485f90570f6a12440044013835a0012005c005035a0014018805b001e11a420980bd00161f5420e84af009a0fec3538011851e003639e873b076a0c72005c0050062065402d800b16c6021c0078005015e13c424b82f5082600c405e813111922f0c1198b6f006a08bc4eb8dc50b363f2a005c2f5010e142a002c2f5001a003c23480050756105c1d6837d001606bc0c2801508fe08940088087004a16c402b801317d50096596853305da0a0a009cd011646021c36c8de5018e211c0a99418802311a4448800d801e11a400283ab082e0eb405e87d51136117c26a8d550f4a0ffc34e86a70dba09f424f833905260c2423f841d0faa04842b881ae800b11a400781af030a118c20d82f5001a001448582fd00221f5420e847f08be35541ff85f1063a22340094011801e11a40d7841b05ea002c0c2800d002a00141ce88910732021c68a8b2917e633fc47b86d91eee04c406388470ae220f40a28176800b11a40028011000a020400681af08c60bd4007841b030a002c05e87d5083a11fc22f84d51aaa1a742f886db0d4e00940629499093e07dc1b38590804b02f4a278299009d0016007800b035e061420d800d002a11a405e8005004a00dc353845f1121009623488911aaa030455d86791f390016007800b035e061420d800d002a02bc05e86e9004a00dc810901f00761c64812802d09c218b47d980e50532526473c891b1f3a406c23f813903464c5c002806a807700dc007800b001a11a405780bd0e521354150829b00ee247c01d9498806f003c00581af030a106c006801508d202bc05e8c5f006e1ca426a82a11d5215c49038043008a289c2478076806f06bc007800b030a106c0068015015e02f4a608719006e289c2e184db08f647749428201245500de00780bd053207740274025835e0144007800b030a106c0068015017a1cc439990092982317c21e82ad08ed005605e82e51b961a9c481888e801b0bd40058469134a00542558281010e003200ac01508d226940d782f5001602bc00780bd004a0f3c0288573010e00340879009083a35bc357949905361ca2012c469134a0bd409f800b22b600547e4808704320a0489e841d1add005600a82f5027e11a44d2800b017a1ba414083cf095645648ad8c5f090e41944ac9154802b02040d782f5027e11a44d2800b015e003c05e8051001a10742558d6f18be121c0128015229a45648ad913d20ca03dc10090cf0532452a00ac0bd002a1abc087402589e2263c8544015891e0d2a006c6c7062e04fc29e838322b645841f783330f6a1cdc6bc400b88f206bc0058665001e003438e82ad0e2a175c00a800f0836118c0c28469017a12442428037083a217c9b28025007a08da01bc469001e02f4448805100ce07042bf81d30bf50056332800f001a1c5400582a7055a1c7417a841b030a197c28f8469075a166c471833908be0cac2e68891010e1244242854d2826236402b8d00801b02f401b872f0016068c23f822505ea197c23480af0922011c255801508be1abc09f80c1075a25cc35185af01fe003422d815f0215011e23480af017a22440288087010500362108491017a00dc397800b0346003c20d8463030a199432f8469015e0034159802d078a0f6c00886af097a08dc9b240378016068c23182f5030a199432f8469001e02f414c8723006e10740b1845f10be4c1424285f7075a4d9430892d9007b01ec0a1403788d2003c20d800b03460a64006829305ca02f406381850cca197c28f80af1122021c248802d06720f84074402da03e407426d9024801b0df42c989a48017003c20d81850cca197c28f8469015e09ec05e86e90ae2051417a847f09221214112802d05ca1c8c38e803d068600dc4488087009201dc278800d0bf6002c18287852662013c1f08399073a2ca43318cfe806f197c23480bd002a117c1d6804e805b121424882f50cbe11a405e80370942012c25580150d5e35542fd81430a5a0eb404a8475005a0f3c2ee9157219e011c8aa404b88d202bc05e889100a2021c807804b201900de23480af017a00dc448807700a20d6201bc4ab08be00da025c4dd1f6100f605e83ab1216013a005c479090a002c01e8bcb113a1b8c024804b1f6a3fec81b80cd0511012e20f845b08b207a2024cfb72066139481e403d811240b2005ceb1001500ee29485e9000100de06082f508d202f41d689a5027e247c53a8abb149a0f3ca424011810e2242007c0bd00f2003c00882eb12061cc437380790022298c175803d017a003c39994c1007611ec2438c5f006e17c405787890002089c0868baf0a1a137484b403d806e02f4007807900220bac3998a63007a17c42f2818305fd00f605e800f00f200442d14037817a003c03c801105d61cc432585a28023003c23f80110f4e02f403282f500f2061425588910212021c01b8733007a01ac03a9011277a106417e87af04d640641b189ca807b003c01b808b095602f4399827f0e62019403c80110f4e2244084847f073a0bd40c28d5303be121c44f80d701420c841fe83ab08320bf4135833f007604340248227094e426c3d790a2806f00443d380790956003c1ce80bd00ca0bd40398d5303be))) (q (ReplayFast.packedGroup 6 0xbc23f82f5182a016460840158062003401c85bf135600540408c50802b26ac00a8022806b01cc03d86ed103500c6017800d00c6025c376870700fe0ebc03a402f80920034032803901420034046847f16a100b6006847f013a177a006c00d1685008e008828b006d003617a800d1a92008c0338c08804706440088847107a00860988078803f008c01d804317ed00660178974801b0044010800d0022006433f802d003e348c00a803518b900b600889ab00431a24006401188d2357c00881ad08d22f142348045011a21544188065005a00e4045401188d20024234802d05ea029c2348045007600441f38d79004204c42d0874710be12f43d2867f080232d40188c2712a20ee40cb40a788d2345a022c4690089028e23f822481432154418808a808b11fc6c1400780860fc40338007099601ea008c5210089002e3c58010800f002c00840018002001a011c00100450276188801080670004019409b8002172a020c0010081026600085090021025e26c8010812b000411c40278002009a048c8c90021023e00080da811b221c008408b88ca0042044c91f0021021e0d0801081070e4c0084081895a004203fc4a3002101f6000916c80f7271c0084079a986004203bcf47002101d67b7801080e727a400840718f960042035c001186501a61da936480cf029c008406581a20042031c0a9002101860008d7480bf0004361405d810e004202dc0fb0021015e080801080ab000467e40538002358a028c0011825013e0008cb280970004611404980022d7a023c00115cd01160008b5a80870b5c008403d85ba004201dc2df002100e627b8010806f000469e4035859a0042018c3b7002100b60008d94802300040088469100100462348adb08fe000456b8acf035a298452681bd00b22b24026889b0e8e2a4c0978010804f10740304013882e004a012c00112b500162348004803f02bc013401d877e3ae200dc4690f3d006620e86ea802b26ac00e40138e72048a008c397114a053c1d78178801f07544eb400d815e3572005c2d71021002600083a0800f253c29883471965001600280070bc62ee2003c24f000b00140b3879f085e468c1ce800b0012117400391ac801710bc8d1839d084e00c41718151046246d2003c167000a1e7c21791a3073a00c40038d94801303043b29076800f1c1437c870b022a46d472891b0800b1e7c0b38005235a464c003810505d1001e3cf8167000a464c8d6800115ae1c3c37e8709236246d47568114800b059c3cf9193017a122c8d880050e1a2b5a002c1670f3e021c2468fe0800302f400780050062104c00481ad00020fe404587bd045e275c1a69537044602dc15888d708c20bec23f8277065e0c6c02a879f000d000623f800500620004007841308d2002451f81ad017a177c1e6879f001602040ab8c5f03c203640f28071121a0c34001837d07520c2c0068a75049a25bc52683f123260b0424884870071003600280090062003c00582f50002104ca3d81ad03c202f462f830d06fa02041e68a3f0bbe02bc02e824f02f620e4427888700bd002e00280310002003c0d682f5017a002c09f803f07ee221482580130a322642005c00108d2002c1d480050062003c3cf80bd00120ed435383a505f6147c0068ba30e76004c00884850e9a159a009c4690f3e001401883cd001228fc2ef81ad049a25bc8c98fe10422460a008c001000a00c41e68009147e177c0d680bd002254349cf824f0b5900460078005006202f4353800108d21e7c1e68009147e177c0d682f513c62644a3083a7049e00440a4833b010e23dc36c8246802302f43748068801b0c040048005017a07ec3a285870459002e0008469001e1e7c00280310826002451f82f5017a221418683c307ee1314a4886c70d4e0bec3a28e950b0e002c26880d50925002e0028031090a1762000c469000a00c42c481ad05ea02bc005800d000203441558bb28003001401885890016000400682f5001228fc36381ad010e09e4168911102ae405a000c0050062162417a8009147e1b1c0d680af0bda0f5c00f80010a3a167c2ef400d800a00c42c4800b05ea002451f86c7027e06b4057800d0bda0f5c199801f0002147400885df0b3a01646074011814e0b44831944d2199003600281ad006202f48a9916501fa041486b81571f9d002e17a8005001228fc36380bd292204fc53a83cf136e24fc5494009800a06b400880091576001417a84690062002c53a80130b1204fc1e7800d0d8e26dc83580ad1499003617a800f000a00c4009858908d2104c3ea841d095e01341fd86a90cfe1dec0c5800c8027002c0088009001e001405780130fc600140078469006202f41d486a708bd004e53a8abb14c2006c2df936110a220cc5908a4c80170044007800508d2002a008c00f000a104c01880c1003208bc4eb81ad01ce07549cc939f0561002600281ad001e001423480090017275c073826f07510026004800b131e114a005c4ab078d002600281ad0012003c0028031017a0bd4234800b006a00449ed84910e6500460078005001200c405e86a700b6104c3ea841d095e0fec008400b8012003c0028031017a1a9c005805b05ea11a420980af13220e74a0880ff0856051c4b58013083a12bc34e847f08be0a3c0d3955302460ea2009c0bd1322016c36393db0892) (q (ReplayFast.packedGroup 5 0x5400e837d00310076234800700222ecc00a800b00021db400486c709c6458200dc5890001003e000800f0b12001c00780091766005400cc0190b42017400580031f8e2374187804f0e223f2a00cc0070016000c023805d007a3f1a007c0090002003c21780071766005400580031f920c3c8ac805700b641949cf90ce802f001c5754015800e0aaa007c00708d2002404a8001001614dc3428625073e0cdc17e83f7000612bc3b18261001e00542a780130ee2024c05d4015800606cc009c30f0111003e23484110d960064877400b80160bd409f400d800e2ee2005c47f001600041cf81ad0009002e23f8001035a0bd43c393b70016003c01f400b88d211fc005845d00020fdc0d682f50f0e4edc00180050a4e10dc2c4840b2ac60da414c8070801700040d6847f05ea1e1c9db800f08d211fc17a87bf000206b43c393b700160034026400f89de102c002400d804e0014a2e84368017001c001865d011e017c83a8fa502e242b2001c469000e002c000800d08fe0bd423480010006006c39c800f0026558429340138002000c007801b001601b49ce81b50d09003e23488f3001d000e005847f0b5611a400382f50002002c23f8005082207e48bc86c711e610743ea84af07f604fc33f861d00560c141ba837b085e4d2c052806f00d607d40c582730026151c034807d096a000c01283e3082a255a007c4690d8e45e41fd854a801b013404a4005800a001c00884991771002e0d6800080130e740084001801200045964009802200043ff804880030044005847f044a002400087ff05ea340c2bb8017068e3232005c47f044a00241f083ed07ce0fc429c84bd191a2fdc3a387730d76340c01186170015000617a8001001a026c0108010801b000402082f5107620cc7bb809a80030bd4000800d00aa003c41d8833001626ac01b400f8022003417a802100a9003600882f5001a013c03085770145003600082f513561e9401b874700ee211c46880610fd2028a000c01105ea003402a80990b4204c40c8884711a2000428a80a2801b00441ce82f507ce0184019801f009613f4424806701060ee4437804f0bb6092a004c4690011001e02e8011073a001c017800d012200dc17a847f00ca00a402985df0e6e26ac1f88050800f004400681990fe200549c180070076007436486cf001e31e200ec03d002200342df806500720054018827f008623142748495122a00d404f802d003a1ebc3894043801a2164046847f0bbd00d60068039005e01942df808700f60ebc2b64007801a00e401780650b7e019c0038043006900ee2348597002b0054017800d270612bc33f80070022) (ReplayFast.packedGroup 2 0x40d6800308fe0012001c2f5000206b400880010822002c001800f0032001c1cf868514ca00241ce80128013097ca864007800e003c5d980010016000c00480150036005c7e4847f061e4564006805700b6419404290cf08860f743c6401b803210bc0004019800e2ecc00084110036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39525 : (runProg 6 (evenMask 217) (s39525,get4 s39525 0) p39525).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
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
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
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
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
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
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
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
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h63 h64 h72 h76 h78 h80 h84 h100 h103 h108 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39525 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u64 Z3283 64),Z6813,(R u1 Z3 1)⟩,⟨(R u20 Z993 20),Z4651,Z7536,(R u20 Z993 20)⟩,⟨(R u93 Z1535 93),Z5478,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2521 113),Z6078,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z141,Z3564,Z6950,Z141⟩,⟨Z1158,(R Z4822 u72 72),Z7695,Z1158⟩,⟨(R u100 Z1856 100),Z5596,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2737,Z6264,Z2737,Z2737⟩⟩,⟨⟨Z366,Z3794,Z7101,Z366⟩,⟨(R u93 Z1287 93),(R (R Z5107 u78 78) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2051 u36 36),Z5736,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2852,Z6472,Z2852,Z2852⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4316,Z7315,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u12 Z1416 12),(R (R Z5234 u63 63) u127 127),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2319 109),(R (R Z5859 u63 63) u127 127),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3002,Z6676,Z3002,Z3002⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3375,Z6833,(R u65 Z28 65)⟩,⟨(R u20 Z1009 20),(R (R Z4718 u63 63) u127 127),Z7572,(R u20 Z1009 20)⟩,⟨(R Z1627 u16 16),Z5504,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2555 113),Z6126,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z251,Z3635,Z6979,Z251⟩,⟨Z1184,(R (R Z4851 u72 72) u103 103),Z7735,Z1184⟩,⟨Z1924,Z5634,Z1924,Z1924⟩,⟨Z2764,Z6362,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z447 65),Z3854,Z7137,(R u65 Z447 65)⟩,⟨Z1341,(R Z5139 u78 78),Z1341,Z1341⟩,⟨(R u109 Z2128 109),(R Z5794 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2878,Z6512,Z2878,Z2878⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4367 u63 63) u127 127),Z7350,(R Z748 u16 16)⟩,⟨Z1443,(R (R Z5284 u63 63) u127 127),Z1443,Z1443⟩,⟨(R u45 Z2336 45),Z5960,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3049,Z6723,Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3437,Z6861,(R u65 Z63 65)⟩,⟨Z1111,(R (R (R Z4760 u72 72) u78 78) u103 103),Z7610,Z1111⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5537,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2603 113),Z6172,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3680,Z7014,(R (R Z297 u72 72) u78 78)⟩,⟨Z1204,(R (R Z4881 u72 72) u103 103),Z7838,Z1204⟩,⟨Z1966,Z5675,Z1966,Z1966⟩,⟨Z2783,Z6394,Z2783,Z2783⟩⟩,⟨⟨(R Z509 u76 76),(R Z3996 u72 72),Z7206,(R Z509 u76 76)⟩,⟨Z1359,(R (R Z5168 u78 78) u103 103),Z1359,Z1359⟩,⟨Z2206,(R (R Z5815 u63 63) u127 127),Z2206,Z2206⟩,⟨(R u113 Z2934 113),Z6554,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4502,Z7493,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1484 93),(R (R Z5309 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2412 109),Z5996,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3082,Z6748,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3505,Z6903,(R u1 Z100 1)⟩,⟨Z1134,(R (R (R Z4783 u63 63) u72 72) u127 127),Z7654,Z1134⟩,⟨(R Z1788 u36 36),(R (R Z5571 u63 63) u127 127),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2662 100),Z6216,(R u100 Z2662 100),(R u100 Z2662 100)⟩⟩,⟨⟨Z325,Z3735,Z7060,Z325⟩,⟨Z1225,(R Z5060 u78 78),Z1225,Z1225⟩,⟨Z1987,(R (R Z5704 u63 63) u127 127),Z1987,Z1987⟩,⟨(R Z2836 u103 103),Z6434,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z557,(R Z4148 u78 78),Z7245,Z557⟩,⟨Z1394,(R Z5190 u78 78),Z1394,Z1394⟩,⟨(R u108 (R u100 Z2279 100) 108),(R (R (R Z5837 u63 63) u103 103) u127 127),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨Z2976,Z6608,Z2976,Z2976⟩⟩,⟨⟨Z936,Z4606,Z7516,Z936⟩,⟨Z1500,(R (R Z5442 u63 63) u127 127),Z1500,Z1500⟩,⟨(R u49 Z2503 49),Z6036,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3183,Z6777,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3318,Z6818,(R u1 Z8 1)⟩,⟨(R u20 Z997 20),(R (R Z4672 u63 63) u127 127),Z7542,(R u20 Z997 20)⟩,⟨(R u29 Z1556 29),(R (R (R Z5487 u63 63) u103 103) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2525 49),Z6086,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3572,Z6955,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1167,(R (R Z4830 u72 72) u103 103),Z7701,Z1167⟩,⟨(R u100 Z1860 100),Z5605,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2748,Z6276,Z2748,Z2748⟩⟩,⟨⟨(R Z375 u16 16),Z3816,Z7109,(R Z375 u16 16)⟩,⟨Z1304,(R Z5116 u78 78),Z1304,Z1304⟩,⟨(R Z2056 u36 36),Z5744,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2856,Z6480,Z2856,Z2856⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4336,Z7323,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u20 (R u12 Z1421 12) 20),Z5245,(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨(R u109 Z2323 109),Z5864,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3022 u63 63),Z6684,(R Z3022 u63 63),(R Z3022 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3388,Z6837,(R u65 Z32 65)⟩,⟨(R u29 Z1044 29),(R (R Z4726 u63 63) u127 127),Z7576,(R u29 Z1044 29)⟩,⟨Z1643,(R (R Z5508 u63 63) u127 127),Z1643,Z1643⟩,⟨Z2574,Z6134,Z2574,Z2574⟩⟩,⟨⟨Z262,Z3642,Z6984,Z262⟩,⟨Z1191,(R Z4856 u72 72),Z7757,Z1191⟩,⟨Z1940,Z5643,Z1940,Z1940⟩,⟨Z2771,Z6367,Z2771,Z2771⟩⟩,⟨⟨(R u12 Z460 12),Z3868,Z7150,(R u12 Z460 12)⟩,⟨Z1345,(R Z5145 u78 78),Z1345,Z1345⟩,⟨Z2154,Z5800,Z2154,Z2154⟩,⟨(R Z2887 u128 128),Z6520,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u80 Z759 80),Z4388,Z7368,(R u80 Z759 80)⟩,⟨(R (R Z1463 u76 76) u84 84),(R Z5289 u103 103),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u109 Z2357 109),Z5968,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 Z3053 64),Z6731,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3455,Z6872,(R u65 Z67 65)⟩,⟨Z1118,(R (R Z4765 u72 72) u78 78),Z7625,Z1118⟩,⟨(R Z1735 u36 36),(R (R Z5541 u63 63) u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2613 113),Z6186,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z303,Z3690,Z7037,Z303⟩,⟨(R u20 Z1208 20),(R (R (R Z4888 u63 63) u72 72) u127 127),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1970,(R Z5684 u103 103),Z1970,Z1970⟩,⟨Z2787,Z6406,Z2787,Z2787⟩⟩,⟨⟨(R u12 Z515 12),(R Z4016 u72 72),Z7215,(R u12 Z515 12)⟩,⟨Z1380,(R Z5174 u78 78),Z1380,Z1380⟩,⟨(R u108 Z2219 108),(R (R (R Z5822 u63 63) u103 103) u127 127),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2947,Z6564,Z2947,Z2947⟩⟩,⟨⟨(R u20 Z895 20),Z4520,Z7499,(R u20 Z895 20)⟩,⟨(R u93 Z1488 93),Z5420,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z6008,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨(R u108 Z3092 108),Z6753,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3527,Z6911,(R u1 Z104 1)⟩,⟨Z1138,(R (R Z4805 u72 72) u103 103),Z7663,Z1138⟩,⟨(R u100 Z1800 100),Z5578,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u100 Z2671 100),Z6228,(R u100 Z2671 100),(R u100 Z2671 100)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3758,Z7083,(R (R Z348 u72 72) u103 103)⟩,⟨Z1242,(R Z5070 u78 78),Z1242,Z1242⟩,⟨Z2001,Z5719,Z2001,Z2001⟩,⟨Z2840,Z6442,Z2840,Z2840⟩⟩,⟨⟨(R Z562 u76 76),(R Z4167 u78 78),Z7280,(R Z562 u76 76)⟩,⟨Z1401,(R Z5214 u103 103),Z1401,Z1401⟩,⟨(R u45 Z2297 45),Z5843,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2984,Z6616,Z2984,Z2984⟩⟩,⟨⟨Z962,(R (R Z4618 u63 63) u127 127),Z7520,Z962⟩,⟨(R u29 Z1504 29),(R (R Z5453 u63 63) u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2508 113),Z6050,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3206 u128 128),Z6797,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3326,Z6823,(R u65 Z20 65)⟩,⟨(R u20 Z1001 20),(R (R Z4692 u63 63) u127 127),Z7553,(R u20 Z1001 20)⟩,⟨(R u93 Z1580 93),(R (R Z5493 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2531 49),Z6102,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3594,Z6960,(R u65 Z221 65)⟩,⟨Z1175,(R Z4836 u72 72),Z7708,Z1175⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5620,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2754,Z6284,Z2754,Z2754⟩⟩,⟨⟨Z406,Z3824,Z7115,Z406⟩,⟨Z1327,(R Z5122 u78 78),Z1327,Z1327⟩,⟨(R u100 Z2073 100),Z5748,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u64 Z2860 64),Z6488,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R Z693 u16 16),Z4348,Z7337,(R Z693 u16 16)⟩,⟨(R u12 Z1425 12),Z5253,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2328 109),(R (R Z5868 u63 63) u127 127),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3029,Z6713,Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3395,Z6844,(R u1 Z38 1)⟩,⟨(R u93 Z1076 93),(R (R Z4731 u63 63) u127 127),Z7583,(R u93 Z1076 93)⟩,⟨(R Z1654 u128 128),(R (R Z5520 u63 63) u127 127),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2578 49),Z6146,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z269,Z3649,Z6989,Z269⟩,⟨Z1195,(R Z4869 u72 72),Z7803,Z1195⟩,⟨Z1948,Z5647,Z1948,Z1948⟩,⟨Z2775,Z6371,Z2775,Z2775⟩⟩,⟨⟨(R u12 Z472 12),Z3878,Z7174,(R u12 Z472 12)⟩,⟨Z1349,(R Z5158 u78 78),Z1349,Z1349⟩,⟨(R Z2159 u44 44),(R (R Z5806 u63 63) u127 127),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2891 u128 128),Z6534,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R (R Z4418 u63 63) u127 127),Z7386,(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1469 29),Z5296,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2363 109),Z5980,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3059 64),Z6736,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3462,Z6887,(R u65 Z71 65)⟩,⟨Z1122,(R Z4770 u72 72),Z7637,Z1122⟩,⟨(R u100 Z1751 100),(R (R Z5558 u63 63) u127 127),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2617 113),Z6194,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z309,Z3710,Z7045,Z309⟩,⟨(R u20 Z1213 20),(R (R (R Z4897 u63 63) u72 72) u127 127),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1974,Z5695,Z1974,Z1974⟩,⟨Z2803,Z6414,Z2803,Z2803⟩⟩,⟨⟨(R u12 Z520 12),(R Z4034 u72 72),Z7232,(R u12 Z520 12)⟩,⟨Z1384,(R (R (R Z5182 u63 63) u78 78) u127 127),Z1384,Z1384⟩,⟨(R u108 Z2225 108),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z2959,Z6580,Z2959,Z2959⟩⟩,⟨⟨Z927,(R (R Z4550 u63 63) u127 127),Z7504,Z927⟩,⟨(R u93 Z1492 93),Z5427,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2491 49),Z6016,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3100 u128 128),Z6766,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3533,Z6924,(R u65 Z118 65)⟩,⟨Z1143,(R Z4810 u72 72),Z7675,Z1143⟩,⟨(R u100 Z1847 100),Z5582,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2708 113),Z6244,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3763,Z7087,(R Z352 u103 103)⟩,⟨(R (R Z1252 u72 72) u84 84),(R Z5096 u78 78),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2034,(R Z5726 u103 103),Z2034,Z2034⟩,⟨Z2844,Z6452,Z2844,Z2844⟩⟩,⟨⟨(R u12 Z573 12),(R (R (R Z4187 u63 63) u78 78) u127 127),Z7290,(R u12 Z573 12)⟩,⟨Z1407,Z5220,Z1407,Z1407⟩,⟨(R u45 Z2303 45),Z5847,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2990,Z6624,Z2990,Z2990⟩⟩,⟨⟨(R Z983 u84 84),(R Z4625 u103 103),Z7526,(R Z983 u84 84)⟩,⟨(R u29 Z1508 29),Z5460,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2512 113),Z6058,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u64 Z3275 64),Z6802,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3337,Z6827,(R u65 Z24 65)⟩,⟨(R u20 Z1005 20),(R (R Z4708 u63 63) u127 127),Z7567,(R u20 Z1005 20)⟩,⟨(R u93 Z1591 93),Z5500,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2551 113),Z6118,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3616,Z6974,(R u65 Z233 65)⟩,⟨Z1180,(R Z4844 u72 72),Z7720,Z1180⟩,⟨(R u45 Z1886 45),(R Z5628 u103 103),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2758,Z6354,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z434 65),Z3847,Z7122,(R u65 Z434 65)⟩,⟨Z1333,(R (R (R Z5126 u63 63) u78 78) u127 127),Z1333,Z1333⟩,⟨(R u109 Z2110 109),(R (R Z5752 u63 63) u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2870,Z6500,Z2870,Z2870⟩⟩,⟨⟨Z724,Z4358,Z7345,Z724⟩,⟨(R u20 (R u12 Z1430 12) 20),(R Z5277 u103 103),(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨(R u45 Z2332 45),(R (R Z5872 u63 63) u127 127),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3045,Z6718,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3432,Z6857,(R u1 Z42 1)⟩,⟨Z1091,(R (R Z4755 u72 72) u78 78),Z7595,Z1091⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5531 u63 63) u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2588 49),Z6154,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z292,Z3674,Z7003,Z292⟩,⟨Z1199,(R Z4874 u72 72),Z7810,Z1199⟩,⟨Z1957,Z5656,Z1957,Z1957⟩,⟨Z2779,Z6382,Z2779,Z2779⟩⟩,⟨⟨Z495,(R (R Z3980 u72 72) u78 78),Z7202,Z495⟩,⟨Z1355,(R Z5162 u78 78),Z1355,Z1355⟩,⟨(R u108 Z2177 108),Z5811,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u113 Z2921 113),Z6546,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4451,Z7489,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1474 29),(R (R Z5302 u63 63) u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2386 45),Z5988,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3067,Z6742,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3467,Z6895,(R u1 Z90 1)⟩,⟨Z1128,(R (R Z4776 u72 72) u103 103),Z7641,Z1128⟩,⟨Z1782,(R Z5563 u103 103),Z1782,Z1782⟩,⟨(R u20 Z2646 20),Z6204,(R u20 Z2646 20),(R u20 Z2646 20)⟩⟩,⟨⟨Z320,Z3719,Z7054,Z320⟩,⟨(R u20 Z1218 20),(R Z4901 u72 72),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1981,Z5700,Z1981,Z1981⟩,⟨Z2817,Z6426,Z2817,Z2817⟩⟩,⟨⟨Z550,(R (R (R Z4048 u63 63) u72 72) u127 127),Z7240,Z550⟩,⟨Z1390,(R (R (R Z5186 u63 63) u78 78) u127 127),Z1390,Z1390⟩,⟨(R u108 Z2271 108),(R Z5832 u103 103),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2967,Z6588,Z2967,Z2967⟩⟩,⟨⟨(R Z931 u84 84),(R Z4592 u103 103),Z7509,(R Z931 u84 84)⟩,⟨(R u93 Z1496 93),Z5434,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2495 49),Z6024,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6771,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3542,Z6946,(R u65 Z128 65)⟩,⟨Z1147,(R Z4817 u72 72),Z7680,Z1147⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z5586 u63 63) u127 127),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u113 Z2720 113),Z6254,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z359,Z3769,Z7093,Z359⟩,⟨(R u29 Z1266 29),(R Z5100 u78 78),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2044,(R (R (R Z5731 u63 63) u103 103) u127 127),Z2044,Z2044⟩,⟨(R u64 Z2848 64),Z6460,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R (R Z4250 u63 63) u127 127),Z7310,(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨Z1411,Z5230,Z1411,Z1411⟩,⟨(R u109 Z2314 109),(R (R Z5851 u63 63) u127 127),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2995,Z6660,Z2995,Z2995⟩⟩,⟨⟨Z988,(R Z4640 u103 103),Z7531,Z988⟩,⟨(R u93 Z1528 93),(R Z5473 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2516 113),Z6066,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u64 Z3279 64),Z6807,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u64 Z3284 64),Z6814,(R u1 Z4 1)⟩,⟨(R u20 Z994 20),Z4667,Z7537,(R u20 Z994 20)⟩,⟨Z1553,Z5479,Z1553,Z1553⟩,⟨Z2522,Z6080,Z2522,Z2522⟩⟩,⟨⟨(R u20 (R u12 Z149 12) 20),Z3566,Z6951,(R u20 (R u12 Z149 12) 20)⟩,⟨Z1160,(R Z4823 u72 72),Z7697,Z1160⟩,⟨(R u100 Z1857 100),Z5601,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2742,Z6270,Z2742,Z2742⟩⟩,⟨⟨Z369,Z3799,Z7103,Z369⟩,⟨(R u93 Z1292 93),(R Z5110 u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2052 u36 36),(R (R Z5737 u63 63) u127 127),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2853,Z6474,Z2853,Z2853⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4318,Z7318,(R u45 (R u29 Z638 29) 45)⟩,⟨Z1417,Z5240,Z1417,Z1417⟩,⟨(R u109 Z2320 109),(R (R Z5861 u63 63) u127 127),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3009,Z6678,Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3382,Z6834,(R u65 Z29 65)⟩,⟨(R u20 Z1014 20),(R (R Z4719 u63 63) u127 127),Z7573,(R u20 Z1014 20)⟩,⟨Z1637,(R (R Z5505 u63 63) u127 127),Z1637,Z1637⟩,⟨(R u113 Z2556 113),Z6128,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z255,Z3637,Z6980,Z255⟩,⟨Z1186,(R Z4852 u72 72),Z7742,Z1186⟩,⟨Z1931,Z5636,Z1931,Z1931⟩,⟨Z2768,Z6364,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z452 65),Z3856,Z7146,(R u65 Z452 65)⟩,⟨Z1342,(R Z5141 u78 78),Z1342,Z1342⟩,⟨Z2133,(R (R (R Z5795 u63 63) u103 103) u127 127),Z2133,Z2133⟩,⟨Z2879,Z6514,Z2879,Z2879⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4368 u63 63) u127 127),Z7351,(R u80 Z755 80)⟩,⟨Z1446,(R Z5286 u103 103),Z1446,Z1446⟩,⟨(R u45 Z2337 45),Z5962,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3050 u127 127),Z6725,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3451,Z6869,(R u65 Z64 65)⟩,⟨Z1114,(R (R Z4761 u72 72) u78 78),Z7618,Z1114⟩,⟨Z1712,Z5538,Z1712,Z1712⟩,⟨(R u113 Z2604 113),Z6178,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3684,Z7022,(R Z298 u78 78)⟩,⟨Z1205,(R (R (R (R Z4882 u63 63) u72 72) u103 103) u127 127),Z7844,Z1205⟩,⟨Z1967,(R (R Z5679 u63 63) u127 127),Z1967,Z1967⟩,⟨Z2784,Z6402,Z2784,Z2784⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z3998 u72 72),Z7207,(R (R Z511 u76 76) u78 78)⟩,⟨Z1360,(R (R (R (R Z5171 u63 63) u78 78) u103 103) u127 127),Z1360,Z1360⟩,⟨Z2209,(R (R Z5816 u63 63) u127 127),Z2209,Z2209⟩,⟨(R u113 Z2939 113),Z6556,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4510 u63 63) u127 127),Z7495,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1485 93),Z5310,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2421 109),Z5998,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u108 Z3086 108),Z6750,(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3506,Z6905,(R u1 Z101 1)⟩,⟨Z1135,(R Z4799 u72 72),Z7655,Z1135⟩,⟨(R Z1789 u36 36),Z5572,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2665,Z6218,Z2665,Z2665⟩⟩,⟨⟨Z340,Z3739,Z7062,Z340⟩,⟨Z1229,(R Z5064 u78 78),Z1229,Z1229⟩,⟨Z1990,Z5705,Z1990,Z1990⟩,⟨(R (R Z2837 u103 103) u127 127),Z6436,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4154 u78 78),Z7266,(R Z559 u76 76)⟩,⟨Z1395,(R (R (R Z5191 u63 63) u78 78) u127 127),Z1395,Z1395⟩,⟨(R u108 (R u100 Z2282 100) 108),Z5839,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨Z2979,Z6610,Z2979,Z2979⟩⟩,⟨⟨(R u20 Z941 20),Z4608,Z7517,(R u20 Z941 20)⟩,⟨(R u29 Z1501 29),Z5445,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2505 49),Z6038,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3201,Z6793,Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3319,Z6819,(R u1 Z12 1)⟩,⟨(R u20 Z998 20),Z4684,Z7543,(R u20 Z998 20)⟩,⟨(R u29 Z1564 29),Z5489,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2527 49),Z6088,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z194,Z3578,Z6956,Z194⟩,⟨Z1169,(R Z4831 u72 72),Z7703,Z1169⟩,⟨(R u108 (R u100 Z1861 100) 108),Z5606,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨Z2749,Z6278,Z2749,Z2749⟩⟩,⟨⟨(R Z377 u16 16),Z3818,Z7110,(R Z377 u16 16)⟩,⟨Z1307,(R Z5118 u78 78),Z1307,Z1307⟩,⟨(R u100 Z2067 100),Z5745,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u64 Z2857 64),Z6482,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z688,(R Z4338 u103 103),Z7326,Z688⟩,⟨(R u20 Z1422 20),(R (R Z5246 u63 63) u127 127),(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨(R u109 Z2324 109),(R (R Z5865 u63 63) u127 127),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3023,Z6692,Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3392,Z6839,(R u65 Z34 65)⟩,⟨(R u29 Z1056 29),(R (R Z4727 u63 63) u127 127),Z7579,(R u29 Z1056 29)⟩,⟨(R u80 Z1644 80),Z5510,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2575,Z6136,Z2575,Z2575⟩⟩,⟨⟨Z263,Z3644,Z6986,Z263⟩,⟨Z1192,(R Z4857 u72 72),Z7761,Z1192⟩,⟨Z1943,Z5644,Z1943,Z1943⟩,⟨Z2772,Z6368,Z2772,Z2772⟩⟩,⟨⟨(R u12 Z463 12),Z3874,Z7159,(R u12 Z463 12)⟩,⟨Z1346,(R Z5146 u78 78),Z1346,Z1346⟩,⟨Z2156,(R (R Z5801 u63 63) u127 127),Z2156,Z2156⟩,⟨(R Z2888 u128 128),Z6521,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z776,(R Z4391 u103 103),Z7371,Z776⟩,⟨(R (R Z1464 u76 76) u84 84),(R Z5290 u103 103),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u109 Z2358 109),Z5974,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3054,Z6732,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3456,Z6876,(R u65 Z68 65)⟩,⟨Z1119,(R (R Z4766 u72 72) u78 78),Z7633,Z1119⟩,⟨(R Z1736 u36 36),(R Z5551 u103 103),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2614 113),Z6188,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z304,Z3691,Z7039,Z304⟩,⟨Z1209,(R Z4889 u72 72),Z1209,Z1209⟩,⟨Z1971,(R (R (R Z5686 u63 63) u103 103) u127 127),Z1971,Z1971⟩,⟨Z2790,Z6408,Z2790,Z2790⟩⟩,⟨⟨(R u12 Z516 12),(R (R Z4017 u72 72) u103 103),Z7216,(R u12 Z516 12)⟩,⟨Z1381,(R Z5175 u78 78),Z1381,Z1381⟩,⟨(R u108 Z2222 108),(R Z5823 u103 103),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z2952,Z6570,Z2952,Z2952⟩⟩,⟨⟨(R u20 Z897 20),(R Z4524 u103 103),Z7501,(R u20 Z897 20)⟩,⟨(R u93 Z1489 93),Z5422,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z6010,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3093,Z6756,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3528,Z6914,(R u65 Z115 65)⟩,⟨Z1139,(R Z4806 u72 72),Z7665,Z1139⟩,⟨(R u100 Z1801 100),Z5579,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R Z2676 u84 84),Z6238,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3759,Z7084,(R (R Z349 u72 72) u103 103)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R (R Z5072 u63 63) u78 78) u127 127),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2002,Z5722,Z2002,Z2002⟩,⟨Z2841,Z6444,Z2841,Z2841⟩⟩,⟨⟨(R Z563 u76 76),(R Z4183 u78 78),Z7281,(R Z563 u76 76)⟩,⟨Z1403,Z5217,Z1403,Z1403⟩,⟨(R u45 Z2298 45),Z5844,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2985,Z6618,Z2985,Z2985⟩⟩,⟨⟨Z979,(R (R Z4619 u63 63) u127 127),Z7522,Z979⟩,⟨(R u29 Z1505 29),Z5457,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2509 113),Z6052,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3207 u128 128),Z6798,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3327,Z6824,(R u65 Z21 65)⟩,⟨(R u20 Z1002 20),(R (R Z4705 u63 63) u127 127),Z7554,(R u20 Z1002 20)⟩,⟨(R u93 Z1581 93),Z5495,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2532 49),Z6108,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3595,Z6963,(R u65 Z226 65)⟩,⟨Z1177,(R (R (R Z4837 u63 63) u72 72) u127 127),Z7710,Z1177⟩,⟨(R u100 Z1867 100),Z5621,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2755,Z6288,Z2755,Z2755⟩⟩,⟨⟨(R u1 Z408 1),Z3830,Z7118,(R u1 Z408 1)⟩,⟨Z1328,(R Z5123 u78 78),Z1328,Z1328⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z5749 u63 63) u127 127),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2863,Z6494,Z2863,Z2863⟩⟩,⟨⟨(R Z694 u16 16),Z4350,Z7341,(R Z694 u16 16)⟩,⟨Z1426,Z5254,Z1426,Z1426⟩,⟨Z2329,Z5869,Z2329,Z2329⟩,⟨Z3034,Z6714,Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3397,Z6848,(R u1 Z39 1)⟩,⟨(R u93 Z1077 93),(R (R Z4732 u63 63) u127 127),Z7584,(R u93 Z1077 93)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5526,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2579 49),Z6148,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z270,Z3651,Z6990,Z270⟩,⟨Z1196,(R Z4871 u72 72),Z7804,Z1196⟩,⟨Z1949,(R (R Z5649 u63 63) u127 127),Z1949,Z1949⟩,⟨Z2776,Z6372,Z2776,Z2776⟩⟩,⟨⟨(R u12 Z474 12),Z3879,Z7176,(R u12 Z474 12)⟩,⟨Z1350,(R Z5159 u78 78),Z1350,Z1350⟩,⟨Z2161,Z5807,Z2161,Z2161⟩,⟨(R Z2892 u128 128),Z6536,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R (R Z4420 u63 63) u127 127),Z7390,(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u29 Z1470 29),(R (R Z5297 u63 63) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2381 u78 78),Z5982,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3061,Z6737,Z3061,Z3061⟩⟩⟩,⟨⟨⟨Z87,Z3463,Z6888,Z87⟩,⟨Z1124,(R Z4772 u72 72),Z7638,Z1124⟩,⟨Z1756,(R Z5559 u103 103),Z1756,Z1756⟩,⟨Z2626,Z6198,Z2626,Z2626⟩⟩,⟨⟨Z310,Z3715,Z7047,Z310⟩,⟨(R u20 Z1214 20),(R Z4898 u72 72),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z1975,(R (R Z5697 u63 63) u127 127),Z1975,Z1975⟩,⟨Z2806,Z6416,Z2806,Z2806⟩⟩,⟨⟨(R u12 Z522 12),(R Z4036 u72 72),Z7235,(R u12 Z522 12)⟩,⟨Z1385,(R Z5183 u78 78),Z1385,Z1385⟩,⟨Z2241,(R Z5828 u103 103),Z2241,Z2241⟩,⟨Z2962,Z6582,Z2962,Z2962⟩⟩,⟨⟨Z928,(R (R Z4551 u63 63) u127 127),Z7506,Z928⟩,⟨(R u93 Z1493 93),Z5429,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2492 49),Z6018,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6767,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3536,Z6926,(R u65 Z125 65)⟩,⟨Z1144,(R Z4811 u72 72),Z7676,Z1144⟩,⟨(R u100 Z1848 100),(R (R Z5583 u63 63) u127 127),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2713 113),Z6246,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z354,Z3764,Z7089,Z354⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z5097 u78 78),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2038,(R Z5728 u103 103),Z2038,Z2038⟩,⟨(R u64 Z2845 64),Z6454,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u12 Z579 12),(R (R (R Z4188 u63 63) u78 78) u127 127),Z7307,(R u12 Z579 12)⟩,⟨Z1408,(R (R Z5221 u63 63) u127 127),Z1408,Z1408⟩,⟨(R u45 Z2306 45),Z5848,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2991,Z6654,Z2991,Z2991⟩⟩,⟨⟨(R Z984 u84 84),(R Z4627 u103 103),Z7527,(R Z984 u84 84)⟩,⟨(R u29 Z1509 29),Z5461,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2513 113),Z6060,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u64 Z3276 64),Z6803,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3339,Z6829,(R u65 Z25 65)⟩,⟨(R u20 Z1006 20),Z4712,Z7568,(R u20 Z1006 20)⟩,⟨(R u93 Z1593 93),Z5501,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2552 113),Z6120,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3620,Z6976,(R u65 Z239 65)⟩,⟨Z1181,(R Z4845 u72 72),Z7725,Z1181⟩,⟨(R u109 Z1905 109),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2760,Z6356,Z2760,Z2760⟩⟩,⟨⟨(R u65 Z440 65),Z3848,Z7124,(R u65 Z440 65)⟩,⟨Z1335,(R Z5129 u78 78),Z1335,Z1335⟩,⟨(R u109 Z2115 109),(R Z5791 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2872,Z6502,Z2872,Z2872⟩⟩,⟨⟨Z741,Z4362,Z7347,Z741⟩,⟨(R u12 Z1432 12),Z5281,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u45 Z2333 45),Z5954,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3046 u127 127),Z6719,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3433,Z6858,(R u1 Z44 1)⟩,⟨Z1095,(R (R Z4756 u72 72) u78 78),Z7599,Z1095⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5533,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2589 49),Z6156,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3675,Z7010,(R (R Z294 u72 72) u78 78)⟩,⟨Z1200,(R (R (R Z4875 u63 63) u72 72) u127 127),Z7813,Z1200⟩,⟨Z1960,Z5658,Z1960,Z1960⟩,⟨Z2780,Z6384,Z2780,Z2780⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z3990 u72 72),Z7203,(R (R Z506 u76 76) u78 78)⟩,⟨Z1356,(R Z5163 u78 78),Z1356,Z1356⟩,⟨(R u108 Z2178 108),Z5812,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u113 Z2927 113),Z6548,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4466 u63 63) u127 127),Z7490,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1476 29),(R (R Z5306 u63 63) u127 127),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2393 45),Z5990,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u64 Z3070 64),Z6744,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3495,Z6898,(R u1 Z91 1)⟩,⟨Z1131,(R Z4777 u72 72),Z7646,Z1131⟩,⟨Z1783,(R Z5564 u103 103),Z1783,Z1783⟩,⟨(R Z2649 u36 36),Z6210,(R Z2649 u36 36),(R Z2649 u36 36)⟩⟩,⟨⟨Z321,Z3722,Z7055,Z321⟩,⟨(R u20 Z1219 20),(R (R (R Z4902 u63 63) u72 72) u127 127),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z1983,(R (R Z5701 u63 63) u127 127),Z1983,Z1983⟩,⟨Z2820,Z6428,Z2820,Z2820⟩⟩,⟨⟨Z551,(R Z4130 u78 78),Z7242,Z551⟩,⟨Z1391,(R Z5187 u78 78),Z1391,Z1391⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z5833 u103 103),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z2968,Z6592,Z2968,Z2968⟩⟩,⟨⟨(R Z932 u84 84),Z4593,Z7512,(R Z932 u84 84)⟩,⟨(R u93 Z1497 93),Z5436,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2496 49),Z6030,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3158,Z6773,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3546,Z6947,(R u65 Z129 65)⟩,⟨Z1148,(R (R Z4818 u72 72) u103 103),Z7683,Z1148⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5587,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u113 Z2726 113),Z6256,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z360,Z3773,Z7095,Z360⟩,⟨(R u29 Z1267 29),(R (R (R Z5101 u63 63) u78 78) u127 127),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2045,Z5733,Z2045,Z2045⟩,⟨(R u64 Z2849 64),Z6462,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R (R Z4251 u63 63) u127 127),Z7311,(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨Z1412,Z5231,Z1412,Z1412⟩,⟨(R u109 Z2315 109),(R (R Z5852 u63 63) u127 127),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2996,Z6664,Z2996,Z2996⟩⟩,⟨⟨(R u20 Z990 20),(R Z4644 u103 103),Z7533,(R u20 Z990 20)⟩,⟨(R u93 Z1530 93),Z5474,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2517 113),Z6068,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u64 Z3280 64),Z6809,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 (R Z3286 u63 63) 64),Z6815,(R u1 Z5 1)⟩,⟨(R u20 Z995 20),Z4668,Z7540,(R u20 Z995 20)⟩,⟨(R u29 Z1554 29),(R (R Z5480 u63 63) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2523 49),Z6082,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u20 (R u12 Z155 12) 20),Z3568,Z6953,(R u20 (R u12 Z155 12) 20)⟩,⟨Z1164,(R Z4824 u72 72),Z7699,Z1164⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5602,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2743,Z6272,Z2743,Z2743⟩⟩,⟨⟨Z372,Z3811,Z7107,Z372⟩,⟨(R u93 Z1293 93),(R Z5113 u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2053 u36 36),(R (R Z5742 u63 63) u127 127),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u64 Z2854 64),Z6476,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4320,Z7320,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u20 Z1418 20),Z5242,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2321 109),(R (R Z5862 u63 63) u127 127),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3020 u63 63),Z6680,(R Z3020 u63 63),(R Z3020 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3384,Z6835,(R u65 Z30 65)⟩,⟨(R u20 Z1015 20),(R (R Z4720 u63 63) u127 127),Z7574,(R u20 Z1015 20)⟩,⟨(R u80 Z1638 80),Z5506,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2557 113),Z6130,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z257,Z3639,Z6982,Z257⟩,⟨Z1187,(R Z4854 u72 72),Z7754,Z1187⟩,⟨Z1936,(R (R Z5637 u63 63) u127 127),Z1936,Z1936⟩,⟨Z2769,Z6365,Z2769,Z2769⟩⟩,⟨⟨Z455,Z3861,Z7148,Z455⟩,⟨Z1343,(R Z5142 u78 78),Z1343,Z1343⟩,⟨Z2136,Z5797,Z2136,Z2136⟩,⟨Z2882,Z6516,Z2882,Z2882⟩⟩,⟨⟨(R u80 Z757 80),Z4385,Z7356,(R u80 Z757 80)⟩,⟨Z1452,(R Z5287 u103 103),Z1452,Z1452⟩,⟨(R u45 Z2338 45),Z5964,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3051 u127 127),Z6726,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3452,Z6870,(R u65 Z65 65)⟩,⟨Z1116,(R (R Z4763 u72 72) u78 78),Z7619,Z1116⟩,⟨(R Z1733 u36 36),Z5539,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2605 113),Z6182,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3688,Z7025,(R (R Z299 u72 72) u78 78)⟩,⟨(R u20 Z1206 20),(R Z4886 u72 72),Z7846,(R u20 Z1206 20)⟩,⟨Z1968,(R Z5681 u103 103),Z1968,Z1968⟩,⟨Z2785,Z6404,Z2785,Z2785⟩⟩,⟨⟨Z512,(R Z4008 u72 72),Z7209,Z512⟩,⟨Z1370,(R Z5172 u78 78),Z1370,Z1370⟩,⟨(R Z2211 u44 44),(R Z5819 u103 103),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2942,Z6560,Z2942,Z2942⟩⟩,⟨⟨Z883,(R (R Z4511 u63 63) u127 127),Z7496,Z883⟩,⟨(R u93 Z1486 93),(R (R Z5311 u63 63) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2435,Z6000,Z2435,Z2435⟩,⟨Z3087,Z6751,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3510,Z6906,(R u1 Z102 1)⟩,⟨Z1136,(R Z4802 u72 72),Z7661,Z1136⟩,⟨Z1791,(R (R Z5576 u63 63) u127 127),Z1791,Z1791⟩,⟨(R u100 Z2666 100),Z6220,(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨Z343,Z3741,Z7066,Z343⟩,⟨Z1231,(R (R Z5065 u78 78) u103 103),Z1231,Z1231⟩,⟨Z1996,(R (R Z5706 u63 63) u127 127),Z1996,Z1996⟩,⟨(R (R Z2838 u103 103) u127 127),Z6438,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4156 u78 78),Z7269,(R Z560 u76 76)⟩,⟨Z1396,(R (R (R Z5192 u63 63) u78 78) u127 127),Z1396,Z1396⟩,⟨(R u108 (R u100 Z2285 100) 108),Z5840,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z2982,Z6612,Z2982,Z2982⟩⟩,⟨⟨(R u20 Z945 20),Z4614,Z7518,(R u20 Z945 20)⟩,⟨(R u29 Z1502 29),Z5449,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2506 113),Z6046,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3202,Z6794,Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3320,Z6820,(R u1 Z18 1)⟩,⟨(R u20 Z999 20),(R (R Z4689 u63 63) u127 127),Z7544,(R u20 Z999 20)⟩,⟨(R u29 Z1565 29),Z5490,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2528 49),Z6092,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3589,Z6957,(R u1 Z195 1)⟩,⟨Z1170,(R Z4833 u72 72),Z7706,Z1170⟩,⟨(R u108 (R u100 Z1862 100) 108),(R (R Z5607 u63 63) u127 127),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2750,Z6280,Z2750,Z2750⟩⟩,⟨⟨(R Z378 u16 16),Z3821,Z7112,(R Z378 u16 16)⟩,⟨Z1316,(R Z5120 u78 78),Z1316,Z1316⟩,⟨(R u100 Z2068 100),(R (R Z5746 u63 63) u127 127),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u64 Z2858 64),Z6484,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z689,(R Z4340 u103 103),Z7332,Z689⟩,⟨(R u12 Z1423 12),Z5247,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u109 Z2325 109),Z5866,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3024 u63 63),Z6696,(R Z3024 u63 63),(R Z3024 u63 63)⟩⟩⟩,⟨⟨⟨Z35,Z3393,Z6840,Z35⟩,⟨(R u29 Z1057 29),(R (R Z4728 u63 63) u127 127),Z7580,(R u29 Z1057 29)⟩,⟨(R u80 Z1646 80),Z5516,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2576 49),Z6138,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z267,Z3645,Z6987,Z267⟩,⟨Z1193,(R (R (R Z4858 u63 63) u72 72) u127 127),Z7783,Z1193⟩,⟨Z1945,Z5645,Z1945,Z1945⟩,⟨Z2773,Z6369,Z2773,Z2773⟩⟩,⟨⟨Z466,Z3875,Z7161,Z466⟩,⟨Z1347,(R (R (R Z5147 u63 63) u78 78) u127 127),Z1347,Z1347⟩,⟨(R Z2157 u44 44),Z5802,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2889,Z6524,Z2889,Z2889⟩⟩,⟨⟨(R u80 Z813 80),(R Z4392 u103 103),Z7375,(R u80 Z813 80)⟩,⟨(R (R Z1465 u76 76) u84 84),(R (R (R Z5291 u63 63) u103 103) u127 127),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u109 Z2360 109),Z5976,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3056,Z6734,Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3458,Z6881,(R u65 Z69 65)⟩,⟨Z1120,(R (R (R (R Z4767 u63 63) u72 72) u78 78) u127 127),Z7634,Z1120⟩,⟨Z1737,Z5554,Z1737,Z1737⟩,⟨(R u113 Z2615 113),Z6190,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z307,Z3696,Z7041,Z307⟩,⟨Z1211,(R Z4891 u72 72),Z1211,Z1211⟩,⟨Z1972,Z5688,Z1972,Z1972⟩,⟨Z2791,Z6410,Z2791,Z2791⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4020 u72 72) u103 103),Z7227,(R u12 Z518 12)⟩,⟨Z1382,(R Z5176 u78 78),Z1382,Z1382⟩,⟨(R u108 Z2223 108),(R Z5824 u103 103),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2953,Z6572,Z2953,Z2953⟩⟩,⟨⟨Z908,Z4540,Z7502,Z908⟩,⟨(R u93 Z1490 93),(R Z5423 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z6012,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨(R u108 Z3094 108),Z6759,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3530,Z6918,(R u65 Z116 65)⟩,⟨Z1140,(R Z4808 u72 72),Z7673,Z1140⟩,⟨(R Z1817 u103 103),(R (R Z5580 u63 63) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2681,Z6240,Z2681,Z2681⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3760,Z7085,(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1249 u84 84),(R Z5090 u78 78),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z2030,Z5723,Z2030,Z2030⟩,⟨(R u64 Z2842 64),Z6449,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4184 u78 78),Z7285,(R u12 Z567 12)⟩,⟨Z1404,Z5218,Z1404,Z1404⟩,⟨(R u45 Z2299 45),Z5845,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2987,Z6620,Z2987,Z2987⟩⟩,⟨⟨Z980,(R (R Z4620 u63 63) u127 127),Z7523,Z980⟩,⟨(R u29 Z1506 29),Z5458,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2510 113),Z6054,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3208 u128 128),Z6800,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3333,Z6825,(R u65 Z22 65)⟩,⟨(R u20 Z1003 20),(R (R Z4706 u63 63) u127 127),Z7555,(R u20 Z1003 20)⟩,⟨(R u93 Z1582 93),(R (R Z5498 u63 63) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2549 113),Z6114,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3613,Z6971,(R u65 Z227 65)⟩,⟨Z1178,(R Z4840 u72 72),Z7718,Z1178⟩,⟨Z1871,(R (R Z5624 u63 63) u127 127),Z1871,Z1871⟩,⟨Z2756,Z6350,Z2756,Z2756⟩⟩,⟨⟨(R u1 Z414 1),Z3832,Z7119,(R u1 Z414 1)⟩,⟨Z1329,(R Z5124 u78 78),Z1329,Z1329⟩,⟨(R u45 Z2084 45),Z5750,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2867,Z6496,Z2867,Z2867⟩⟩,⟨⟨(R Z695 u16 16),Z4354,Z7343,(R Z695 u16 16)⟩,⟨(R u20 (R u12 Z1427 12) 20),Z5255,(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨(R u45 Z2330 45),(R (R Z5870 u63 63) u127 127),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3035,Z6715,Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3399,Z6850,(R u1 Z40 1)⟩,⟨(R u93 Z1082 93),(R (R Z4751 u72 72) u78 78),Z7585,(R u93 Z1082 93)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5527,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2586 49),Z6150,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z273,Z3671,Z6995,Z273⟩,⟨Z1197,(R Z4872 u72 72),Z7806,Z1197⟩,⟨Z1953,(R (R Z5651 u63 63) u127 127),Z1953,Z1953⟩,⟨Z2777,Z6378,Z2777,Z2777⟩⟩,⟨⟨(R u12 Z475 12),Z3881,Z7180,(R u12 Z475 12)⟩,⟨Z1353,(R Z5160 u78 78),Z1353,Z1353⟩,⟨(R Z2162 u44 44),Z5809,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2893,Z6538,Z2893,Z2893⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4436,Z7393,(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1472 29),Z5299,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2383 45),Z5984,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 Z3063 64),Z6739,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨Z88,Z3464,Z6890,Z88⟩,⟨Z1125,(R Z4773 u72 72),Z7639,Z1125⟩,⟨Z1763,(R Z5561 u103 103),Z1763,Z1763⟩,⟨Z2628,Z6200,Z2628,Z2628⟩⟩,⟨⟨Z314,Z3716,Z7049,Z314⟩,⟨Z1215,(R Z4899 u72 72),Z1215,Z1215⟩,⟨Z1976,Z5698,Z1976,Z1976⟩,⟨(R Z2809 u63 63),Z6418,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z531,(R (R (R Z4046 u63 63) u72 72) u127 127),Z7238,Z531⟩,⟨Z1388,(R Z5184 u78 78),Z1388,Z1388⟩,⟨(R u108 Z2269 108),(R Z5829 u103 103),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2964,Z6584,Z2964,Z2964⟩⟩,⟨⟨Z929,(R (R Z4552 u63 63) u127 127),Z7507,Z929⟩,⟨(R u93 Z1494 93),(R (R Z5430 u63 63) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2493 49),Z6020,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6768,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3538,Z6927,(R u65 Z126 65)⟩,⟨Z1145,(R (R (R Z4812 u63 63) u72 72) u127 127),Z7678,Z1145⟩,⟨(R u108 (R u100 Z1849 100) 108),Z5584,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u113 Z2714 113),Z6250,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z356,Z3765,Z7090,Z356⟩,⟨Z1254,(R Z5098 u78 78),Z1254,Z1254⟩,⟨Z2039,(R Z5729 u103 103),Z2039,Z2039⟩,⟨Z2846,Z6456,Z2846,Z2846⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4194,Z7308,(R (R u12 Z586 12) u16 16)⟩,⟨Z1409,Z5222,Z1409,Z1409⟩,⟨(R u45 Z2312 45),(R (R Z5849 u63 63) u127 127),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2993,Z6656,Z2993,Z2993⟩⟩,⟨⟨(R Z985 u84 84),(R Z4633 u103 103),Z7528,(R Z985 u84 84)⟩,⟨(R u29 Z1510 29),Z5462,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2514 113),Z6062,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u64 Z3277 64),Z6804,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3361,Z6830,(R u65 Z26 65)⟩,⟨(R u20 Z1007 20),Z4714,Z7569,(R u20 Z1007 20)⟩,⟨Z1606,(R (R Z5502 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u113 Z2553 113),Z6122,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z244,Z3632,Z6977,Z244⟩,⟨Z1182,(R Z4847 u72 72),Z7727,Z1182⟩,⟨(R u109 Z1906 109),Z5632,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2762,Z6358,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z441 65),Z3850,Z7125,(R u65 Z441 65)⟩,⟨Z1336,(R Z5133 u78 78),Z1336,Z1336⟩,⟨(R u109 Z2121 109),(R Z5792 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2873,Z6504,Z2873,Z2873⟩⟩,⟨⟨(R Z746 u16 16),Z4364,Z7348,(R Z746 u16 16)⟩,⟨(R u20 (R u12 Z1433 12) 20),Z5282,(R u20 (R u12 Z1433 12) 20),(R u20 (R u12 Z1433 12) 20)⟩,⟨(R u45 Z2334 45),Z5956,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3047 u127 127),Z6720,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3434,Z6859,(R u1 Z45 1)⟩,⟨Z1107,(R (R Z4757 u72 72) u78 78),Z7606,Z1107⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5534 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2591 49),Z6160,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3677,Z7011,(R (R Z295 u72 72) u78 78)⟩,⟨Z1201,(R (R Z4877 u72 72) u103 103),Z7833,Z1201⟩,⟨Z1962,Z5660,Z1962,Z1962⟩,⟨Z2781,Z6386,Z2781,Z2781⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z3992 u72 72),Z7204,(R (R Z507 u76 76) u78 78)⟩,⟨Z1357,(R (R (R Z5164 u63 63) u78 78) u127 127),Z1357,Z1357⟩,⟨Z2187,(R (R Z5813 u63 63) u127 127),Z2187,Z2187⟩,⟨(R u113 Z2928 113),Z6550,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4467 u63 63) u127 127),Z7491,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1477 29),Z5307,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2395 45),Z5992,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3080,Z6745,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3498,Z6899,(R u1 Z92 1)⟩,⟨Z1132,(R Z4781 u72 72),Z7647,Z1132⟩,⟨(R Z1786 u36 36),(R (R (R Z5565 u63 63) u103 103) u127 127),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2659,Z6212,Z2659,Z2659⟩⟩,⟨⟨Z322,Z3724,Z7056,Z322⟩,⟨(R u20 Z1220 20),(R (R (R Z4903 u63 63) u72 72) u127 127),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z1984,Z5702,Z1984,Z1984⟩,⟨(R (R Z2834 u103 103) u127 127),Z6430,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z555,(R Z4132 u78 78),Z7243,Z555⟩,⟨Z1392,(R Z5188 u78 78),Z1392,Z1392⟩,⟨(R u108 Z2274 108),(R (R (R Z5834 u63 63) u103 103) u127 127),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2970,Z6596,Z2970,Z2970⟩⟩,⟨⟨(R Z933 u84 84),Z4600,Z7513,(R Z933 u84 84)⟩,⟨(R u93 Z1498 93),Z5438,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2499 49),Z6032,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u64 Z3169 64),Z6774,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3547,Z6948,(R u65 Z130 65)⟩,⟨Z1154,(R Z4819 u72 72),Z7689,Z1154⟩,⟨(R u100 Z1854 100),Z5593,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2731,Z6258,Z2731,Z2731⟩⟩,⟨⟨Z363,Z3774,Z7096,Z363⟩,⟨(R u93 Z1281 93),(R Z5104 u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2046,Z5734,Z2046,Z2046⟩,⟨Z2850,Z6464,Z2850,Z2850⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z4313,Z7312,(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨Z1413,Z5232,Z1413,Z1413⟩,⟨(R u109 Z2316 109),Z5853,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2998,Z6668,Z2998,Z2998⟩⟩,⟨⟨(R u20 Z991 20),(R (R (R Z4647 u63 63) u103 103) u127 127),Z7534,(R u20 Z991 20)⟩,⟨(R u93 Z1531 93),Z5475,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2518 113),Z6070,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u64 Z3281 64),Z6810,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3317,Z6816,(R u1 Z6 1)⟩,⟨(R u20 Z996 20),(R (R Z4671 u63 63) u127 127),Z7541,(R u20 Z996 20)⟩,⟨(R u29 Z1555 29),(R Z5483 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2524 49),Z6084,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u20 (R u12 Z158 12) 20),Z3569,Z6954,(R u20 (R u12 Z158 12) 20)⟩,⟨Z1165,(R (R (R Z4825 u63 63) u72 72) u127 127),Z7700,Z1165⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5603,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2744,Z6274,Z2744,Z2744⟩⟩,⟨⟨(R Z374 u16 16),Z3813,Z7108,(R Z374 u16 16)⟩,⟨(R u93 Z1299 93),(R (R (R Z5114 u63 63) u78 78) u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2055 u36 36),Z5743,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u64 Z2855 64),Z6478,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4334,Z7321,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u12 Z1419 12),Z5244,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2322 109),Z5863,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3021 u63 63),Z6682,(R Z3021 u63 63),(R Z3021 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3385,Z6836,(R u65 Z31 65)⟩,⟨Z1042,Z4722,Z7575,Z1042⟩,⟨(R u80 Z1640 80),(R (R Z5507 u63 63) u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2558 113),Z6132,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z261,Z3641,Z6983,Z261⟩,⟨Z1190,(R Z4855 u72 72),Z7755,Z1190⟩,⟨Z1937,(R (R Z5642 u63 63) u127 127),Z1937,Z1937⟩,⟨Z2770,Z6366,Z2770,Z2770⟩⟩,⟨⟨Z459,Z3866,Z7149,Z459⟩,⟨Z1344,(R Z5144 u78 78),Z1344,Z1344⟩,⟨Z2145,Z5799,Z2145,Z2145⟩,⟨Z2885,Z6518,Z2885,Z2885⟩⟩,⟨⟨(R u80 Z758 80),Z4387,Z7360,(R u80 Z758 80)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5288 u103 103),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 Z2339 45),Z5966,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3052,Z6729,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3454,Z6871,(R u65 Z66 65)⟩,⟨Z1117,(R (R Z4764 u72 72) u78 78),Z7620,Z1117⟩,⟨(R Z1734 u36 36),Z5540,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2612 113),Z6184,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z300,Z3689,Z7029,Z300⟩,⟨(R u20 Z1207 20),(R Z4887 u72 72),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1969,(R Z5682 u103 103),Z1969,Z1969⟩,⟨Z2786,Z6405,Z2786,Z2786⟩⟩,⟨⟨(R u12 Z513 12),(R Z4014 u72 72),Z7212,(R u12 Z513 12)⟩,⟨Z1374,(R Z5173 u78 78),Z1374,Z1374⟩,⟨(R Z2212 u44 44),(R Z5820 u103 103),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2946,Z6562,Z2946,Z2946⟩⟩,⟨⟨(R u20 Z894 20),(R (R Z4512 u63 63) u127 127),Z7498,(R u20 Z894 20)⟩,⟨(R u93 Z1487 93),(R (R Z5312 u63 63) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6006,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R u108 Z3088 108),Z6752,(R u108 Z3088 108),(R u108 Z3088 108)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3512,Z6909,(R u1 Z103 1)⟩,⟨Z1137,(R Z4804 u72 72),Z7662,Z1137⟩,⟨(R u100 Z1799 100),Z5577,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u100 Z2668 100),Z6224,(R u100 Z2668 100),(R u100 Z2668 100)⟩⟩,⟨⟨(R Z347 u72 72),Z3756,Z7082,(R Z347 u72 72)⟩,⟨Z1236,(R Z5069 u78 78),Z1236,Z1236⟩,⟨Z1998,(R (R Z5707 u63 63) u127 127),Z1998,Z1998⟩,⟨(R (R Z2839 u103 103) u127 127),Z6440,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4163 u78 78),Z7279,(R Z561 u76 76)⟩,⟨Z1400,Z5213,Z1400,Z1400⟩,⟨(R u108 (R Z2291 u76 76) 108),(R (R Z5842 u63 63) u127 127),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z2983,Z6614,Z2983,Z2983⟩⟩,⟨⟨Z953,Z4616,Z7519,Z953⟩,⟨(R u29 Z1503 29),Z5451,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2507 113),Z6048,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3205 u128 128),Z6795,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3325,Z6821,(R u65 Z19 65)⟩,⟨(R u20 Z1000 20),(R (R Z4691 u63 63) u127 127),Z7552,(R u20 Z1000 20)⟩,⟨(R u29 Z1567 29),Z5492,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2530 49),Z6096,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z218,Z3591,Z6959,Z218⟩,⟨Z1172,(R Z4835 u72 72),Z7707,Z1172⟩,⟨(R u100 Z1863 100),Z5618,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2752,Z6282,Z2752,Z2752⟩⟩,⟨⟨(R Z379 u16 16),Z3823,Z7114,(R Z379 u16 16)⟩,⟨Z1322,(R Z5121 u78 78),Z1322,Z1322⟩,⟨Z2070,Z5747,Z2070,Z2070⟩,⟨Z2859,Z6486,Z2859,Z2859⟩⟩,⟨⟨(R Z692 u16 16),Z4344,Z7335,(R Z692 u16 16)⟩,⟨(R u20 Z1424 20),(R Z5250 u103 103),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2326 109),(R (R Z5867 u63 63) u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3025 u63 63),Z6704,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3394,Z6843,(R u1 Z36 1)⟩,⟨(R u93 Z1070 93),(R (R Z4730 u63 63) u127 127),Z7582,(R u93 Z1070 93)⟩,⟨(R u80 Z1649 80),Z5518,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2577 49),Z6140,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z268,Z3647,Z6988,Z268⟩,⟨Z1194,(R (R Z4868 u72 72) u103 103),Z7789,Z1194⟩,⟨Z1946,(R (R Z5646 u63 63) u127 127),Z1946,Z1946⟩,⟨Z2774,Z6370,Z2774,Z2774⟩⟩,⟨⟨(R u12 Z471 12),Z3877,Z7165,(R u12 Z471 12)⟩,⟨Z1348,(R (R Z5157 u78 78) u103 103),Z1348,Z1348⟩,⟨(R Z2158 u44 44),Z5803,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z2890 u128 128),Z6528,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),Z4416,Z7384,(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1468 29),Z5295,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2361 109),Z5978,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3057 64),Z6735,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3460,Z6885,(R u65 Z70 65)⟩,⟨Z1121,(R Z4769 u72 72),Z7635,Z1121⟩,⟨(R u100 Z1750 100),Z5555,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2616 113),Z6192,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z308,Z3708,Z7042,Z308⟩,⟨(R u20 Z1212 20),(R (R (R Z4893 u63 63) u72 72) u127 127),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1973,Z5694,Z1973,Z1973⟩,⟨Z2797,Z6412,Z2797,Z2797⟩⟩,⟨⟨(R u12 Z519 12),(R Z4030 u72 72),Z7230,(R u12 Z519 12)⟩,⟨Z1383,(R (R (R Z5177 u63 63) u78 78) u127 127),Z1383,Z1383⟩,⟨(R u108 Z2224 108),(R Z5825 u103 103),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2958,Z6578,Z2958,Z2958⟩⟩,⟨⟨Z926,Z4544,Z7503,Z926⟩,⟨(R u93 Z1491 93),Z5426,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2490 49),Z6014,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u108 Z3098 108),Z6761,(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3531,Z6921,(R u65 Z117 65)⟩,⟨Z1142,(R Z4809 u72 72),Z7674,Z1142⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5581,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u49 Z2682 49),Z6242,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3761,Z7086,(R (R Z351 u72 72) u103 103)⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z5093 u78 78),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2032,(R (R Z5724 u63 63) u127 127),Z2032,Z2032⟩,⟨Z2843,Z6450,Z2843,Z2843⟩⟩,⟨⟨(R u12 Z568 12),(R (R (R Z4186 u63 63) u78 78) u127 127),Z7287,(R u12 Z568 12)⟩,⟨Z1406,Z5219,Z1406,Z1406⟩,⟨(R u45 Z2302 45),(R (R Z5846 u63 63) u127 127),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2988,Z6622,Z2988,Z2988⟩⟩,⟨⟨Z982,(R Z4624 u103 103),Z7525,Z982⟩,⟨(R u29 Z1507 29),Z5459,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2511 113),Z6056,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3209,Z6801,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3335,Z6826,(R u65 Z23 65)⟩,⟨(R u20 Z1004 20),(R (R Z4707 u63 63) u127 127),Z7559,(R u20 Z1004 20)⟩,⟨(R u93 Z1590 93),Z5499,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2550 113),Z6116,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3615,Z6973,(R u65 Z232 65)⟩,⟨Z1179,(R (R Z4841 u72 72) u103 103),Z7719,Z1179⟩,⟨(R u45 Z1873 45),(R Z5627 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2757,Z6352,Z2757,Z2757⟩⟩,⟨⟨(R u1 Z415 1),Z3843,Z7120,(R u1 Z415 1)⟩,⟨Z1330,(R Z5125 u78 78),Z1330,Z1330⟩,⟨(R u45 Z2090 45),(R (R Z5751 u63 63) u127 127),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2869,Z6498,Z2869,Z2869⟩⟩,⟨⟨Z696,Z4356,Z7344,Z696⟩,⟨(R u12 Z1429 12),(R (R Z5257 u63 63) u127 127),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u45 Z2331 45),(R (R Z5871 u63 63) u127 127),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3041,Z6717,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3427,Z6852,(R u1 Z41 1)⟩,⟨(R u93 Z1083 93),(R (R Z4754 u72 72) u78 78),Z7591,(R u93 Z1083 93)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5529,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2587 49),Z6152,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z283,Z3672,Z6999,Z283⟩,⟨Z1198,(R Z4873 u72 72),Z7808,Z1198⟩,⟨Z1956,(R (R Z5652 u63 63) u127 127),Z1956,Z1956⟩,⟨Z2778,Z6380,Z2778,Z2778⟩⟩,⟨⟨Z478,Z3888,Z7183,Z478⟩,⟨Z1354,(R Z5161 u78 78),Z1354,Z1354⟩,⟨(R u108 Z2176 108),(R (R Z5810 u63 63) u127 127),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u49 Z2895 49),Z6540,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),Z4449,Z7395,(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1473 29),Z5300,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2384 45),Z5986,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u64 Z3065 64),Z6740,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3465,Z6893,(R u1 Z89 1)⟩,⟨Z1127,(R Z4775 u72 72),Z7640,Z1127⟩,⟨Z1765,(R Z5562 u103 103),Z1765,Z1765⟩,⟨(R u20 Z2643 20),Z6202,(R u20 Z2643 20),(R u20 Z2643 20)⟩⟩,⟨⟨Z316,Z3718,Z7050,Z316⟩,⟨Z1217,(R (R (R Z4900 u63 63) u72 72) u127 127),Z1217,Z1217⟩,⟨Z1980,Z5699,Z1980,Z1980⟩,⟨Z2810,Z6420,Z2810,Z2810⟩⟩,⟨⟨Z538,(R (R (R Z4047 u63 63) u72 72) u127 127),Z7239,Z538⟩,⟨Z1389,(R Z5185 u78 78),Z1389,Z1389⟩,⟨(R u108 (R u100 Z2270 100) 108),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨Z2965,Z6586,Z2965,Z2965⟩⟩,⟨⟨(R Z930 u84 84),(R Z4589 u103 103),Z7508,(R Z930 u84 84)⟩,⟨(R u93 Z1495 93),Z5432,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2494 49),Z6022,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6770,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3540,Z6930,(R u65 Z127 65)⟩,⟨Z1146,(R Z4815 u72 72),Z7679,Z1146⟩,⟨(R u100 Z1851 100),(R (R Z5585 u63 63) u127 127),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2719 113),Z6252,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z357,Z3767,Z7091,Z357⟩,⟨(R u29 Z1255 29),(R Z5099 u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2040,(R Z5730 u103 103),Z2040,Z2040⟩,⟨Z2847,Z6458,Z2847,Z2847⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4196,Z7309,(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨Z1410,(R Z5227 u103 103),Z1410,Z1410⟩,⟨(R u109 Z2313 109),Z5850,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2994,Z6658,Z2994,Z2994⟩⟩,⟨⟨(R Z986 u84 84),(R Z4636 u103 103),Z7529,(R Z986 u84 84)⟩,⟨(R u93 Z1527 93),(R (R Z5463 u63 63) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2515 113),Z6064,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u64 Z3278 64),Z6806,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3373,Z6831,(R u65 Z27 65)⟩,⟨(R u20 Z1008 20),(R (R Z4717 u63 63) u127 127),Z7570,(R u20 Z1008 20)⟩,⟨(R u64 Z1624 64),Z5503,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2554 113),Z6124,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z247,Z3633,Z6978,Z247⟩,⟨Z1183,(R (R (R Z4848 u63 63) u72 72) u127 127),Z7728,Z1183⟩,⟨(R Z1920 u103 103),Z5633,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2763,Z6360,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z446 65),Z3852,Z7126,(R u65 Z446 65)⟩,⟨Z1337,(R (R (R Z5137 u63 63) u78 78) u127 127),Z1337,Z1337⟩,⟨(R u109 Z2122 109),(R Z5793 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2876,Z6510,Z2876,Z2876⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4366 u63 63) u127 127),Z7349,(R Z747 u16 16)⟩,⟨Z1440,Z5283,Z1440,Z1440⟩,⟨(R u45 Z2335 45),Z5958,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3048 u127 127),Z6721,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3436,Z6860,(R u65 Z62 65)⟩,⟨Z1108,(R (R Z4759 u72 72) u78 78),Z7608,Z1108⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5535,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2602 113),Z6164,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3679,Z7013,(R Z296 u72 72)⟩,⟨(R u20 Z1202 20),(R (R Z4880 u72 72) u103 103),Z7835,(R u20 Z1202 20)⟩,⟨Z1963,(R (R Z5662 u63 63) u127 127),Z1963,Z1963⟩,⟨Z2782,Z6388,Z2782,Z2782⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z3994 u72 72),Z7205,(R (R Z508 u76 76) u78 78)⟩,⟨Z1358,(R (R Z5167 u78 78) u103 103),Z1358,Z1358⟩,⟨Z2189,Z5814,Z2189,Z2189⟩,⟨(R u113 Z2933 113),Z6552,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4468 u63 63) u127 127),Z7492,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1483 29),Z5308,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2397 45),Z5994,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u108 Z3081 108),Z6746,(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3500,Z6901,(R u1 Z99 1)⟩,⟨Z1133,(R Z4782 u72 72),Z7648,Z1133⟩,⟨(R Z1787 u36 36),Z5567,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 Z2660 100),Z6214,(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨Z323,Z3733,Z7057,Z323⟩,⟨Z1221,(R Z5058 u78 78),Z1221,Z1221⟩,⟨Z1986,Z5703,Z1986,Z1986⟩,⟨(R Z2835 u127 127),Z6432,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z556,(R Z4140 u78 78),Z7244,Z556⟩,⟨Z1393,(R (R (R Z5189 u63 63) u78 78) u127 127),Z1393,Z1393⟩,⟨(R u108 (R u100 Z2276 100) 108),(R (R (R Z5836 u63 63) u103 103) u127 127),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z2973,Z6606,Z2973,Z2973⟩⟩,⟨⟨Z934,Z4605,Z7514,Z934⟩,⟨(R u93 Z1499 93),Z5441,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2502 49),Z6034,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u64 Z3172 64),Z6775,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩⟩,⟨⟨⟨Z139,Z3550,Z6949,Z139⟩,⟨Z1155,(R Z4821 u72 72),Z7692,Z1155⟩,⟨(R u108 (R u100 Z1855 100) 108),Z5595,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2734,Z6262,Z2734,Z2734⟩⟩,⟨⟨Z365,Z3793,Z7099,Z365⟩,⟨(R u93 Z1286 93),(R Z5106 u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2050,Z5735,Z2050,Z2050⟩,⟨(R u64 Z2851 64),Z6470,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4314,Z7314,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u20 Z1415 20),Z5233,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2317 109),(R (R Z5856 u63 63) u127 127),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2999,Z6674,Z2999,Z2999⟩⟩,⟨⟨(R u20 Z992 20),(R (R (R Z4648 u63 63) u103 103) u127 127),Z7535,(R u20 Z992 20)⟩,⟨(R u93 Z1533 93),Z5476,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2519 113),Z6072,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u64 Z3282 64),Z6812,(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39525 ok39525)
