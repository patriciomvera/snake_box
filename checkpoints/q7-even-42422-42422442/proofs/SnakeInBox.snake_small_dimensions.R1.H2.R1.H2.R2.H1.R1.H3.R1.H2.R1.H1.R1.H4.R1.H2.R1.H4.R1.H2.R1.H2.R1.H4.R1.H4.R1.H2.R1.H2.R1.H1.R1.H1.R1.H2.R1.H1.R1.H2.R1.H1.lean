import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s33349 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326247) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 131951999451166) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 891803996086911014) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274535) (lf 1153003976569258006) (lf 7047274535) (lf 7047274535))) (node (node (lf 110510650499207) (lf 3309929) (lf 110510650499207) (lf 110510650499207)) (node (lf 91277957943850287122169870) (lf 8265096213702441074752) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 990904631520952460) (lf 1130538759554515012) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9298240007368016167084) (lf 8781532975879558823974) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1187857) (lf 7822194185559232315408) (lf 1187857) (lf 1187857)) (node (lf 65424767508519) (lf 698136016963354636) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426781003799) (lf 9445408580458776805384) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664576181) (lf 9076843028238220197958) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118209782210711) (lf 139649654702126) (lf 118209782210711) (lf 118209782210711)) (node (lf 12684992669) (lf 828747553519894548) (lf 12684992669) (lf 12684992669)) (node (lf 16980353181) (lf 9445408583757311688718) (lf 16980353181) (lf 16980353181)) (lf 70926889525345))) (node (node (node (lf 4630585349) (lf 3277113) (lf 4630585349) (lf 4630585349)) (node (lf 15637880999) (lf 7822320301741961707564) (lf 15637880999) (lf 15637880999)) (node (lf 57729259986953) (lf 101165472088112) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 9445804904922567524374) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155085) (lf 3342711) (lf 1155085) (lf 1155085)) (node (lf 62126769446959) (lf 8855446073854818779212) (lf 62126769446959) (lf 62126769446959)) (node (lf 925773) (lf 1153059506604736582) (lf 925773) (lf 925773)) (node (lf 132507192058031) (lf 1044943972181000240) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3288473613) (lf 7527172381168909221904) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651826838) (lf 972862741059141644) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 8781478916191355863048) (lf 1777753) (lf 1777753)) (node (lf 140204310421687) (lf 9445795942803289505896) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1946329101) (lf 131954281152576) (lf 1946329101) (lf 1946329101)) (node (lf 17114341567) (lf 747682760361295894) (lf 17114341567) (lf 17114341567)) (node (lf 794713) (lf 7305739393590442262542) (lf 794713) (lf 794713)) (lf 3162371))) (node (node (node (lf 7231862348606289805445) (lf 3293509) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1053937981860438154) (lf 7379562416274619760686) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 128106595147913) (lf 135250333057072) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175145161) (lf 1153011673150652452) (lf 16175145161) (lf 16175145161))) (node (node (lf 95118293082253) (lf 3539327) (lf 95118293082253) (lf 95118293082253)) (node (lf 1482805) (lf 1130480481410842632) (lf 1482805) (lf 1482805)) (node (lf 16309182611) (lf 1130538761970434152) (lf 16309182611) (lf 16309182611)) (node (lf 70926084202545) (lf 9445615772429915291704) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 14161191059) (lf 98966515908636) (lf 14161191059) (lf 14161191059)) (node (lf 1548467) (lf 738668406630473742) (lf 1548467) (lf 1548467)) (node (lf 104576584825608356753915930) (lf 8707908112678497615880) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2072701)) (node (node (lf 122606218043535) (lf 1753174) (lf 122606218043535) (lf 122606218043535)) (node (lf 96718788228421268288241712) (lf 1130537656955863062) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1925349) (lf 9445804900524521013262) (lf 1925349) (lf 1925349)) (lf 3440907))) (node (node (node (lf 13355786375) (lf 3391835) (lf 13355786375) (lf 13355786375)) (node (lf 1062944631225090188) (lf 109963242962996) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13758980235) (lf 1130538758749208632) (lf 13758980235) (lf 13758980235)) (node (lf 68726792233005) (lf 9445624768634053771300) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 25840603750411) (lf 6715317483540607893520) (lf 25840603750411) (lf 25840603750411)) (node (lf 134702591025317) (lf 891797947497889800) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510599237781) (lf 1153052356893474926) (lf 121510599237781) (lf 121510599237781)) (node (lf 140753663541480) (lf 8781695121958818873412) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 954862087519248530) (lf 131951999451166) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4362575917) (lf 1130531059349127182) (lf 4362575917) (lf 4362575917)) (node (lf 1810525) (lf 7231862344203410636812) (lf 1810525) (lf 1810525)) (lf 115457138711704186634616894)) (node (node (lf 1297071879068286992) (lf 7527172387765978988572) (lf 1297071879068286992) (lf 1297071879068286992)) (node (lf 112713432342661) (lf 1130531060825522212) (lf 112713432342661) (lf 112713432342661)) (node (lf 6778560549) (lf 9076861015148939018260) (lf 6778560549) (lf 6778560549)) (lf 3490079)))) (node (node (node (node (lf 1161938600137375748) (lf 3457327) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1324114368627269638) (lf 7379481350381815316524) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1035945575462789254) (lf 1044926383417786406) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7986798663) (lf 8707745990788493377558) (lf 7986798663) (lf 7986798663))) (node (node (lf 13490004101) (lf 3195245) (lf 13490004101) (lf 13490004101)) (node (lf 105015105872015) (lf 131954281152576) (lf 105015105872015) (lf 105015105872015)) (node (lf 1062970472097415308) (lf 1130522267014070342) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9298240007367613317292) (lf 9445624769733565399078) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1140973581) (lf 7527055287578597376016) (lf 1140973581) (lf 1140973581)) (node (lf 65424633159703) (lf 1130485979237498892) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215052822) (lf 8781388844198808289288) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104664330421) (lf 9445795924111591833670) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 963870386419851410) (lf 1474612) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362592311) (lf 891797948303196180) (lf 4362592311) (lf 4362592311)) (node (lf 6376054815) (lf 7231862345302922264590) (lf 6376054815) (lf 6376054815)) (lf 141304359002305))) (node (node (node (lf 4630683653) (lf 3440955) (lf 4630683653) (lf 4630683653)) (node (lf 15637717129) (lf 8855355984270085161004) (lf 15637717129) (lf 15637717129)) (node (lf 57730333745221) (lf 108862053597232) (lf 57730333745221) (lf 57730333745221)) (node (lf 13282160193960349040712) (lf 7305658340891777351716) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 42334217805837) (lf 3375485) (lf 42334217805837) (lf 42334217805837)) (node (lf 11215908654132681342992) (lf 8855446078252865290324) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 598033) (lf 1130533263338471512) (lf 598033) (lf 598033)) (node (lf 1144046262788374758) (lf 1062977062656868400) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 401425) (lf 8855355968876922372112) (lf 401425) (lf 401425)) (node (lf 1405158271937331252) (lf 1062934733606715404) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1549287205854937160) (lf 8707745983091911983112) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 1144050111280365750) (lf 9445840978799563292776) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 85837127663780156267462668) (lf 112163608428616) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819226783) (lf 1130504671606538262) (lf 12819226783) (lf 12819226783)) (node (lf 1153045214564942040) (lf 8781532962685419290638) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3227907))) (node (node (node (lf 2617319431) (lf 3293511) (lf 2617319431) (lf 2617319431)) (node (lf 33538393350181) (lf 8855337970971087274030) (lf 33538393350181) (lf 33538393350181)) (node (lf 128107668906121) (lf 882806692436803640) (lf 128107668906121) (lf 128107668906121)) (node (lf 109412288176133265261412394) (lf 7305793448880598712356) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 112710479093893) (lf 94567664025616) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339638464533) (lf 698140414741495816) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135158293) (lf 1130534364192292972) (lf 64327135158293) (lf 64327135158293)) (node (lf 8657969261) (lf 9076861034940148318264) (lf 8657969261) (lf 8657969261))) (node (node (lf 46731190509587) (lf 123155772080156) (lf 46731190509587) (lf 46731190509587)) (node (lf 1564851) (lf 747682759824424974) (lf 1564851) (lf 1564851)) (node (lf 2056413) (lf 9003074032256896827400) (lf 2056413) (lf 2056413)) (lf 114852675792889672658288700)) (node (node (lf 999903581552459918) (lf 2064508) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1153027620231151800) (lf 747687708499165220) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990891) (lf 7305649324896429572116) (lf 1990891) (lf 1990891)) (lf 3195149))) (node (node (node (lf 11208417415) (lf 3539291) (lf 11208417415) (lf 11208417415)) (node (lf 1433647) (lf 139650057355316) (lf 1433647) (lf 1433647)) (node (lf 6241755205) (lf 1130512371275055172) (lf 6241755205) (lf 6241755205)) (node (lf 139104396091627) (lf 8781695104366632828964) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 96216999387275) (lf 8855139796094808195088) (lf 96216999387275) (lf 96216999387275)) (node (lf 6936804533563976614036) (lf 1044920334828765192) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510330671253) (lf 1153055655428358260) (lf 121510330671253) (lf 121510330671253)) (node (lf 111830139851395719213236274) (lf 8781713136357328388164) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1237015) (lf 105564659515436) (lf 1237015) (lf 1237015)) (node (lf 8389107765) (lf 1130534357884059662) (lf 8389107765) (lf 8389107765)) (node (lf 8389369941) (lf 7305739392490930634764) (lf 8389369941) (lf 8389369941)) (lf 140204310388959)) (node (node (lf 1351717) (lf 117658213859356) (lf 1351717) (lf 1351717)) (node (lf 125908377247941) (lf 1130534359360454692) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241445) (lf 7231862349700968775702) (lf 15638241445) (lf 15638241445)) (lf 3277089)))) (node (node (node (node (lf 1138823) (lf 3211569) (lf 1138823) (lf 1138823)) (node (lf 15503581351) (lf 7084360466799689891884) (lf 15503581351) (lf 15503581351)) (node (lf 48933166964805) (lf 1071947981182058534) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040927463) (lf 9445624760937472376854) (lf 16040927463) (lf 16040927463))) (node (node (lf 1006739467) (lf 3482023) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176664260774) (lf 112163608428616) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 909383) (lf 1130533262130511942) (lf 909383) (lf 909383)) (node (lf 7584210991) (lf 9445804913718660546598) (lf 7584210991) (lf 7584210991))) (node (node (lf 3288473615) (lf 7527082309176361648144) (lf 3288473615) (lf 3288473615)) (node (lf 101717107859607) (lf 1130494775330652172) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415303) (lf 8781397851398063046664) (lf 135804250415303) (lf 135804250415303)) (node (lf 1103514964915290292) (lf 9445840960107865620550) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1269787) (lf 117659958689846) (lf 1269787) (lf 1269787)) (node (lf 4228309023) (lf 1062934734143586324) (lf 4228309023) (lf 4228309023)) (node (lf 17114603743) (lf 8707601871202370748430) (lf 17114603743) (lf 17114603743)) (lf 141304224686305))) (node (node (node (lf 11074084997) (lf 3244349) (lf 11074084997) (lf 11074084997)) (node (lf 127554490237064) (lf 123156845821996) (lf 127554490237064) (lf 127554490237064)) (node (lf 5973286921) (lf 127553751547952) (lf 5973286921) (lf 5973286921)) (node (lf 1621357445551800392) (lf 882795691481890852) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 86321394720907) (lf 3473789) (lf 86321394720907) (lf 86321394720907)) (node (lf 11216124835161333661712) (lf 139654083887216) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 7583932433) (lf 1153059507812696152) (lf 7583932433) (lf 7583932433)) (node (lf 1144046262788341934) (lf 1071986461069115440) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 79724123619464) (lf 117657408552976) (lf 79724123619464) (lf 79724123619464)) (node (lf 106115288719541) (lf 1098963530625744908) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441764553) (lf 8560181037701221892104) (lf 119311441764553) (lf 119311441764553)) (lf 9372058511608756486326)) (node (node (lf 990878240020267148) (lf 1638472) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8657575999) (lf 1130512368188047382) (lf 8657575999) (lf 8657575999)) (node (lf 140752589668568) (lf 8707754993589701623822) (lf 140752589668568) (lf 140752589668568)) (lf 3547567))) (node (node (node (lf 4764852231) (lf 3244369) (lf 4764852231) (lf 4764852231)) (node (lf 59926672416781) (lf 8855392014166615818286) (lf 59926672416781) (lf 59926672416781)) (node (lf 8560262138234951729288) (lf 972878684984377400) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943787) (lf 8781532974780047196196) (lf 16040943787) (lf 16040943787))) (node (node (lf 7526974222789667537028) (lf 105562780467216) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 64324987297813) (lf 747682759421771784) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 1108015261108060268) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584161841) (lf 8781541999571487998020) (lf 7584161841) (lf 7584161841))) (node (node (lf 117108525670547) (lf 139648446742556) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466539) (lf 828747553117241358) (lf 1466539) (lf 1466539)) (node (lf 2056415) (lf 9445831918823750402056) (lf 2056415) (lf 2056415)) (lf 9445872513900345131228)) (node (node (lf 6509813789) (lf 86871887822876) (lf 6509813789) (lf 6509813789)) (node (lf 1613893) (lf 828752501791981604) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 8560172037099036901396) (lf 7852597349) (lf 7852597349)) (lf 3195157))) (node (node (node (lf 1122313) (lf 3195235) (lf 1122313) (lf 1122313)) (node (lf 26941189316623) (lf 109963377180726) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928551661581) (lf 1130531062973005892) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823949) (lf 9076861023945032040484) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 96217938911371) (lf 7084261372214724771856) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002857884217955877012) (lf 1071941932593037320) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406036) (lf 8707493781512778776584) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577880275) (lf 9445804930211334963268) (lf 16577880275) (lf 16577880275))) (node (node (lf 10256632915856606773254) (lf 1409068) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 95509714830349899516968988) (lf 1153059502846640142) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15101305037) (lf 8707754992490189996044) (lf 15101305037) (lf 15101305037)) (lf 9445881521099197104318)) (node (node (lf 1315106070263537668) (lf 6420241643651337650206) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 1026932878649892996) (lf 1153011674963247140) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16443547845) (lf 8707601875600417259542) (lf 16443547845) (lf 16443547845)) (lf 3260709)))) (node (node (node (node (lf 1089541) (lf 3408183) (lf 1089541) (lf 1089541)) (node (lf 12416508069) (lf 8264952087519248678956) (lf 12416508069) (lf 12416508069)) (node (lf 7047028807) (lf 1107976778201088038) (lf 7047028807) (lf 7047028807)) (node (lf 16577847527) (lf 8707908120375079010326) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624254603) (lf 3342709) (lf 13624254603) (lf 13624254603)) (node (lf 35737416622125) (lf 138551887888456) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449665551) (lf 1130537660177088582) (lf 7449665551) (lf 7449665551)) (node (lf 8523735087) (lf 1044942872669356080) (lf 8523735087) (lf 8523735087))) (node (node (lf 26939175837705) (lf 7379562399781945344016) (lf 26939175837705) (lf 26939175837705)) (node (lf 7010591510958326464662) (lf 882790748511567884) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571270) (lf 1062924286098276360) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69826975031351) (lf 9445831962804215513176) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1302683) (lf 139650191573046) (lf 1302683) (lf 1302683)) (node (lf 8523341855) (lf 1130538756333289492) (lf 8523341855) (lf 8523341855)) (node (lf 17114587295) (lf 9445471634152094990350) (lf 17114587295) (lf 17114587295)) (lf 1157564759124345056))) (node (node (node (lf 13221601413) (lf 3547567) (lf 13221601413) (lf 13221601413)) (node (lf 11745468587) (lf 7379517380278345973806) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147973) (lf 130852286480432) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257865) (lf 1062939679261065252) (lf 15638257865) (lf 15638257865))) (node (node (lf 112710479093899) (lf 3408255) (lf 112710479093899) (lf 112710479093899)) (node (lf 16308936883) (lf 127553751703656) (lf 16308936883) (lf 16308936883)) (node (lf 16309199059) (lf 1130534363923857512) (lf 16309199059) (lf 16309199059)) (node (lf 62129856946225) (lf 1153052355081388080) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1204243) (lf 139647641436176) (lf 1204243) (lf 1204243)) (node (lf 105565532897460) (lf 1153059502712422412) (lf 105565532897460) (lf 105565532897460)) (node (lf 123159866687700) (lf 9445624753240890982408) (lf 123159866687700) (lf 123159866687700)) (lf 2072827)) (node (node (lf 1302559) (lf 1671244) (lf 1302559) (lf 1302559)) (node (lf 4362543153) (lf 1062934734277804054) (lf 4362543153) (lf 4362543153)) (node (lf 876647) (lf 9445705821332718682126) (lf 876647) (lf 876647)) (lf 3227913))) (node (node (node (lf 79187223900077411688054791) (lf 3473751) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 95119232770189) (lf 8855256909476329340980) (lf 95119232770189) (lf 95119232770189)) (node (lf 630859) (lf 1062950677531951160) (lf 630859) (lf 630859)) (node (lf 68726792478765) (lf 8707755005684329529380) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7527046286980976582788) (lf 1179664) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 134702322573461) (lf 828747552714588168) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704738771155) (lf 1099009161364930670) (lf 134704738771155) (lf 134704738771155)) (node (lf 141303419363561) (lf 8560262135479863541828) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 117110136348821) (lf 105563719991326) (lf 117110136348821) (lf 117110136348821)) (node (lf 2056363) (lf 891797947900542990) (lf 2056363) (lf 2056363)) (node (lf 1728667) (lf 8707502790911056789516) (lf 1728667) (lf 1728667)) (lf 2089087)) (node (node (lf 4362313745) (lf 95667980976156) (lf 4362313745) (lf 4362313745)) (node (lf 11953940561512800755716) (lf 1130512369127571492) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7315693637) (lf 9445624759837960749076) (lf 7315693637) (lf 7315693637)) (lf 3326231))) (node (node (node (lf 1188989884648439812) (lf 3178857) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 25841409253391) (lf 131953610063926) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306960629957) (lf 1130534361507938372) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057627309) (lf 1153012772662280230) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 783705509597364358) (lf 86871082516496) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 31339772796951) (lf 1107970729612066824) (lf 31339772796951) (lf 31339772796951)) (node (lf 65426915254343) (lf 6124994647185017716744) (lf 65426915254343) (lf 65426915254343)) (node (lf 64329148440629) (lf 9445705852119044259910) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 118208171532435) (lf 109962840309806) (lf 118208171532435) (lf 118208171532435)) (node (lf 16980123837) (lf 747682760227078164) (lf 16980123837) (lf 16980123837)) (node (lf 16980353237) (lf 9076861010750892507148) (lf 16980353237) (lf 16980353237)) (lf 70927023841377)) (node (node (lf 12148056197) (lf 7084369466302363254814) (lf 12148056197) (lf 12148056197)) (node (lf 5839069255) (lf 828753601303609382) (lf 5839069255) (lf 5839069255)) (node (lf 1892455) (lf 9445480645749396258838) (lf 1892455) (lf 1892455)) (lf 3211559))))) (node (node (node (node (node (lf 90119) (lf 3375405) (lf 90119) (lf 90119)) (node (lf 30239724199943) (lf 138549069316126) (lf 30239724199943) (lf 30239724199943)) (node (lf 126458200129735) (lf 1130512369261789222) (lf 126458200129735) (lf 126458200129735)) (node (lf 7986864231) (lf 9445561710542689075222) (lf 7986864231) (lf 7986864231))) (node (node (lf 13490004103) (lf 3342697) (lf 13490004103) (lf 13490004103)) (node (lf 91277957943849737030778894) (lf 117660629778496) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1062962225558880396) (lf 1153029267149291588) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8855504637150434525356) (lf 9445615762534310641702) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9346855575561) (lf 94567664025616) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424767508503) (lf 698139315498287116) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426780905495) (lf 738665108900970504) (lf 65426780905495) (lf 65426780905495)) (node (lf 134706483601589) (lf 9445777909713082318918) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 118209782145159) (lf 105565196386356) (lf 118209782145159) (lf 118209782145159)) (node (lf 16980091053) (lf 1130504671472320532) (lf 16980091053) (lf 16980091053)) (node (lf 6510338135) (lf 6125057700878335901710) (lf 6510338135) (lf 6510338135)) (lf 70926889525313))) (node (node (node (lf 2483134469) (lf 3309881) (lf 2483134469) (lf 2483134469)) (node (lf 15637733513) (lf 8855337969871575646252) (lf 15637733513) (lf 15637733513)) (node (lf 5973286981) (lf 138001057775664) (lf 5973286981) (lf 5973286981)) (node (lf 15503777959) (lf 9445831926520331796502) (lf 15503777959) (lf 15503777959))) (node (node (lf 24740957888523) (lf 3449251) (lf 24740957888523) (lf 24740957888523)) (node (lf 35737416605713) (lf 131955086458956) (lf 35737416605713) (lf 35737416605713)) (node (lf 630801) (lf 1044953871208480856) (lf 630801) (lf 630801)) (node (lf 140203907735727) (lf 1062958370958917680) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3288473609) (lf 7896107262643771342864) (lf 3288473609) (lf 3288473609)) (node (lf 9076653868811560468630) (lf 1130522263121756172) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348821) (lf 7305793433487435923464) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310323415) (lf 9445804950002544263272) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 4093878293) (lf 1572928) (lf 4093878293) (lf 4093878293)) (node (lf 12819292335) (lf 1130494776001740822) (lf 12819292335) (lf 12819292335)) (node (lf 1056865) (lf 8781478919489890746382) (lf 1056865) (lf 1056865)) (lf 3187075))) (node (node (node (lf 1105927) (lf 3342661) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 105564793733166) (lf 1417261) (lf 1417261)) (node (lf 128107668906181) (lf 138005219033136) (lf 128107668906181) (lf 128107668906181)) (node (lf 1080992019110461640) (lf 7305739405685070168100) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 112710479126669) (lf 3244417) (lf 112710479126669) (lf 112710479126669)) (node (lf 31339638579237) (lf 698136016694919176) (lf 31339638579237) (lf 31339638579237)) (node (lf 1089988771796639890) (lf 1153049058358591592) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 7584210993) (lf 8560181064089500958776) (lf 7584210993) (lf 7584210993))) (node (node (lf 14161207443) (lf 100066027552796) (lf 14161207443) (lf 14161207443)) (node (lf 1548459) (lf 738675560569667598) (lf 1548459) (lf 1548459)) (node (lf 1827037) (lf 9076842994153359736840) (lf 1827037) (lf 1827037)) (lf 70926889558125)) (node (node (lf 855771350710796430) (lf 138552827412566) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 141300197728441) (lf 1107970730551590934) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990885) (lf 6051207677487115059220) (lf 1990885) (lf 1990885)) (lf 3457291))) (node (node (node (lf 10134610055) (lf 3440987) (lf 10134610055) (lf 10134610055)) (node (lf 1062952877763674252) (lf 112162266251316) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128656552321162) (lf 1153022670079524920) (lf 128656552321162) (lf 128656552321162)) (node (lf 110016824881924623630630988) (lf 8560262117887677497380) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 3154370575) (lf 7084252365015470014480) (lf 3154370575) (lf 3154370575)) (node (lf 134702591025301) (lf 1130512367248523272) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704738771141) (lf 1153059509289091182) (lf 134704738771141) (lf 134704738771141)) (node (lf 140753663525096) (lf 9003056050843736145988) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 954862087049461892) (lf 1294366) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362575901) (lf 1062934733740933134) (lf 4362575901) (lf 4362575901)) (node (lf 8389402717) (lf 7305649320498383061004) (lf 8389402717) (lf 8389402717)) (lf 115457138711704186097745982)) (node (node (lf 1297089471254331408) (lf 109961632350236) (lf 1297089471254331408) (lf 1297089471254331408)) (node (lf 125908377215173) (lf 1062939682415673380) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906709733) (lf 6125057705276382412822) (lf 15906709733) (lf 15906709733)) (lf 3178785)))) (node (node (node (node (lf 1106053) (lf 3506479) (lf 1106053) (lf 1106053)) (node (lf 1324114369164140550) (lf 7527055302971760164908) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 126458200121478) (lf 1130531060959739942) (lf 126458200121478) (lf 126458200121478)) (node (lf 7986798631) (lf 9445615753738217619478) (lf 7986798631) (lf 7986798631))) (node (node (lf 13490069641) (lf 3244397) (lf 13490069641) (lf 13490069641)) (node (lf 131403384938639) (lf 138551351017536) (lf 131403384938639) (lf 131403384938639)) (node (lf 614471) (lf 1044943975603830854) (lf 614471) (lf 614471)) (node (lf 1957999) (lf 8707908129171172032550) (lf 1957999) (lf 1957999))) (node (node (lf 1140973577) (lf 7895990169053459496976) (lf 1140973577) (lf 1140973577)) (node (lf 93696104730989123407855638) (lf 738675560435449868) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748167) (lf 9445471630853560107016) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135041812513980628) (lf 9445804931310846591046) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 963870385950048390) (lf 138550545711156) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362592303) (lf 1130512368053829652) (lf 4362592303) (lf 4362592303)) (node (lf 1040479) (lf 7305649321597894688782) (lf 1040479) (lf 1040479)) (lf 141304358904033))) (node (node (node (lf 4630814725) (lf 3473723) (lf 4630814725) (lf 4630814725)) (node (lf 15637880969) (lf 112161729380396) (lf 15637880969) (lf 15637880969)) (node (lf 48933166948361) (lf 138001997414448) (lf 48933166948361) (lf 48933166948361)) (node (lf 1621357445551800420) (lf 8560036937906308562980) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 81000833945388945089052676) (lf 3391869) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11216124835161333678124) (lf 138552693194836) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 925793) (lf 1071975468972752984) (lf 925793) (lf 925793)) (node (lf 9372026984762366017710) (lf 1071984262045827120) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 79724190736521) (lf 112159850332176) (lf 79724190736521) (lf 79724190736521)) (node (lf 171527639580724) (lf 1130533258238197772) (lf 171527639580724) (lf 171527639580724)) (node (lf 1549291054346977352) (lf 8781532959386884407304) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 1144050111280234678) (lf 9076870070726705397868) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 103914386137229) (lf 117661166649416) (lf 103914386137229) (lf 103914386137229)) (node (lf 17114325167) (lf 882790749182656534) (lf 17114325167) (lf 17114325167)) (node (lf 123709958095064) (lf 9445615749340171108366) (lf 123709958095064) (lf 123709958095064)) (lf 3350935))) (node (node (node (lf 4764803079) (lf 3342663) (lf 4764803079) (lf 4764803079)) (node (lf 26941055082509) (lf 109962840309806) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044953874296258756) (lf 1130511270958104632) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040960235) (lf 7969876235535350530084) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552835717) (lf 95667175669776) (lf 112711552835717) (lf 112711552835717)) (node (lf 64325255864357) (lf 1130485978969063432) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327403610181) (lf 1099008061853302892) (lf 64327403610181) (lf 64327403610181)) (node (lf 7584194609) (lf 7969885260326791331908) (lf 7584194609) (lf 7584194609))) (node (node (lf 46732801187861) (lf 131951865233436) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564843) (lf 1130494775464869902) (lf 1564843) (lf 1564843)) (node (lf 1810587) (lf 9076861008551869251592) (lf 1810587) (lf 1810587)) (lf 114852675792889672121417788)) (node (node (lf 8191210140077751713934) (lf 2080894) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140750441922748) (lf 1130494776941264932) (lf 140750441922748) (lf 140750441922748)) (node (lf 133056612319460) (lf 891794094777827348) (lf 133056612319460) (lf 133056612319460)) (lf 3244301))) (node (node (node (lf 13355901063) (lf 3318163) (lf 13355901063) (lf 13355901063)) (node (lf 26941189349415) (lf 7896071254737473241142) (lf 26941189349415) (lf 26941189349415)) (node (lf 7315497029) (lf 972885282054144068) (lf 7315497029) (lf 7315497029)) (node (lf 132507057873101) (lf 9076843009546522525732) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 87420906365063) (lf 85771570872336) (lf 87420906365063) (lf 87420906365063)) (node (lf 9002857885867424759972) (lf 1130531058946473992) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470204565) (lf 1153059509691744372) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577896691) (lf 9076861041537218084932) (lf 16577896691) (lf 16577896691))) (node (node (lf 30238650327059) (lf 109962706092076) (lf 30238650327059) (lf 30238650327059)) (node (lf 4094009373) (lf 1098963530759962638) (lf 4094009373) (lf 4094009373)) (node (lf 8389369933) (lf 7305793435686459179020) (lf 8389369933) (lf 8389369933)) (lf 140204310388927)) (node (node (lf 1315079681447600132) (lf 123155772080156) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 117111747289221) (lf 1098968479434702884) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443613413) (lf 7305649325995941199894) (lf 16443613413) (lf 16443613413)) (lf 3178789)))) (node (node (node (node (lf 1204359) (lf 3244337) (lf 1204359) (lf 1204359)) (node (lf 12282290311) (lf 7379508371979579588652) (lf 12282290311) (lf 12282290311)) (node (lf 57729259987013) (lf 1130534359494672422) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 8560262110191096102934) (lf 16577798375) (lf 16577798375))) (node (node (lf 80396297311661228071944203) (lf 3424627) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1071952929991475342) (lf 117661166649416) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 581647) (lf 1071965573368102982) (lf 581647) (lf 581647)) (node (lf 8523735147) (lf 891813885987192880) (lf 8523735147) (lf 8523735147))) (node (node (lf 139279) (lf 7822230214356251344912) (lf 139279) (lf 139279)) (node (lf 135802102669479) (lf 85221546786828) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441649815) (lf 9445480638052814864392) (lf 119311441649815) (lf 119311441649815)) (node (lf 9298262528114529304756) (lf 8707908156658962727000) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 237595) (lf 123157516910646) (lf 237595) (lf 237595)) (node (lf 8523341879) (lf 1071941933398343700) (lf 8523341879) (lf 8523341879)) (node (lf 15101321375) (lf 8781388847497343172622) (lf 15101321375) (lf 15101321375)) (lf 141304224686273))) (node (node (node (lf 13221568645) (lf 3350935) (lf 13221568645) (lf 13221568645)) (node (lf 127555698213000) (lf 138550008840236) (lf 127555698213000) (lf 127555698213000)) (node (lf 7047028745) (lf 138004279394352) (lf 7047028745) (lf 7047028745)) (node (lf 1621357445551784008) (lf 891802890870849572) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 95117487743115) (lf 3539325) (lf 95117487743115) (lf 95117487743115)) (node (lf 3691421747) (lf 85221278965768) (lf 3691421747) (lf 3691421747)) (node (lf 12396716473472743178256) (lf 1062977065811017832) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 1144045712696983726) (lf 1108015258624950320) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 9731948684) (lf 123154966773776) (lf 9731948684) (lf 9731948684)) (node (lf 12416639157) (lf 1130537656284774412) (lf 12416639157) (lf 12416639157)) (node (lf 123709622509769) (lf 8707754990291166740488) (lf 123709622509769) (lf 123709622509769)) (lf 2056315)) (node (node (lf 990895282651873428) (lf 139651399532616) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 35738222010417) (lf 1130522263792844822) (lf 35738222010417) (lf 35738222010417)) (node (lf 140752589652184) (lf 8781541969884674048014) (lf 140752589652184) (lf 140752589652184)) (lf 3424519))) (node (node (node (lf 2617434119) (lf 3424597) (lf 2617434119) (lf 2617434119)) (node (lf 59926403915789) (lf 117659421818926) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044953874296258696) (lf 1130522266074546232) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 9224444023324234301610) (lf 9445615761434799013924) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7527046280383705464964) (lf 109960827043856) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101716973740197) (lf 1130494775062216712) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632852) (lf 1108015258960576620) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8657969201) (lf 9002902928456405270596) (lf 8657969201) (lf 8657969201))) (node (node (lf 117110136283283) (lf 94568603549726) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466523) (lf 1130504671069667342) (lf 1466523) (lf 1466523)) (node (lf 1826971) (lf 9445840926023005159432) (lf 1826971) (lf 1826971)) (lf 9445872513900345000124)) (node (node (lf 4362330129) (lf 7379472334386467536924) (lf 4362330129) (lf 4362330129)) (node (lf 46734412161093) (lf 882795697320525860) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 8707745989688981749780) (lf 7047258181) (lf 7047258181)) (lf 3277077))) (node (node (node (lf 1188959098322862084) (lf 3309923) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 61026184060967) (lf 9371846809433940754486) (lf 61026184060967) (lf 61026184060967)) (node (lf 130305886871749) (lf 1062957274601717828) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057823917) (lf 9003083054849314373668) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 96217938911367) (lf 7379409277394614468624) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857885867424645268) (lf 1130534357481406472) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002017000365523092) (lf 9445363544462503018504) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9224480056519836713138) (lf 9445840959008353992772) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10256777031044682629126) (lf 138550008840236) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953559221) (lf 1130485979774369812) (lf 12953559221) (lf 12953559221)) (node (lf 16980386013) (lf 9445624755439914237964) (lf 16980386013) (lf 16980386013)) (lf 9408965512754617893054)) (node (node (lf 12148121765) (lf 8264916051025648255006) (lf 12148121765) (lf 12148121765)) (node (lf 1026937276696404100) (lf 1153059504323035172) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16443547813) (lf 9002749780780306956310) (lf 16443547813) (lf 16443547813)) (lf 3309861)))) (node (node (node (node (lf 872488965) (lf 3424567) (lf 872488965) (lf 872488965)) (node (lf 11208532105) (lf 9371756731943835041836) (lf 11208532105) (lf 11208532105)) (node (lf 4899528713) (lf 1130538757541249062) (lf 4899528713) (lf 4899528713)) (node (lf 16040911047) (lf 9445777883324803252246) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476787339) (lf 3162487) (lf 11476787339) (lf 11476787339)) (node (lf 26941189365777) (lf 139651399532616) (lf 26941189365777) (lf 26941189365777)) (node (lf 12322920488879004368910) (lf 1107994370387132486) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 140203907735787) (lf 1062957271447273520) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1140957193) (lf 7896071233846752313360) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651925158) (lf 1130511268005314572) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191327264458147414166) (lf 1071931485487235080) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13798732086116386390102) (lf 9445840970003470270552) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1269907) (lf 109964048269376) (lf 1269907) (lf 1269907)) (node (lf 12953575607) (lf 1153059503249293332) (lf 12953575607) (lf 12953575607)) (node (lf 1843297) (lf 9445480641351349747726) (lf 1843297) (lf 1843297)) (lf 1157564759124345024))) (node (node (node (lf 11074183301) (lf 3178821) (lf 11074183301) (lf 11074183301)) (node (lf 11611234443) (lf 7896026214343152943150) (lf 11611234443) (lf 11611234443)) (node (lf 110514274869385) (lf 138004682096688) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789388489) (lf 1071946878650023972) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 86321394720901) (lf 3441023) (lf 86321394720901) (lf 86321394720901)) (node (lf 12282388627) (lf 129752774959212) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 1099005862830047336) (lf 14295916691) (lf 14295916691)) (node (lf 7584211049) (lf 7305793459875714990136) (lf 7584211049) (lf 7584211049))) (node (node (lf 1543675923) (lf 86871887822876) (lf 1543675923) (lf 1543675923)) (node (lf 1007659) (lf 698139315632504846) (lf 1007659) (lf 1007659)) (node (lf 119311374647496) (lf 8560262102494514708488) (lf 119311374647496) (lf 119311374647496)) (lf 2089211)) (node (node (lf 2080563215) (lf 1736788) (lf 2080563215) (lf 2080563215)) (node (lf 70922862534705) (lf 1130533258909286422) (lf 70922862534705) (lf 70922862534705)) (node (lf 942183) (lf 8707908115977032499214) (lf 942183) (lf 942183)) (lf 3260681))) (node (node (node (lf 9597689991) (lf 3490135) (lf 9597689991) (lf 9597689991)) (node (lf 130303739076749) (lf 100067638165556) (lf 130303739076749) (lf 130303739076749)) (node (lf 5167996939) (lf 1071957876786708536) (lf 5167996939) (lf 5167996939)) (node (lf 68727060930661) (lf 8781541981979301953572) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1171471) (lf 138548129792016) (lf 1171471) (lf 1171471)) (node (lf 103916265447573) (lf 1130504670667014152) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311307530389) (lf 1130537662861443182) (lf 119311307530389) (lf 119311307530389)) (node (lf 141303419347177) (lf 8707836088069808390212) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 117110136283269) (lf 109961766567966) (lf 117110136283269) (lf 117110136283269)) (node (lf 2056347) (lf 1130512367651176462) (lf 2056347) (lf 2056347)) (node (lf 2056395) (lf 9076464693983683182604) (lf 2056395) (lf 2056395)) (lf 70927023792239)) (node (node (lf 6509797393) (lf 7822230220953321111580) (lf 6509797393) (lf 6509797393)) (node (lf 11953940565910847266820) (lf 972867689868099620) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 7315693605) (lf 9445705824631253565460) (lf 7315693605) (lf 7315693605)) (lf 3391773))) (node (node (node (lf 1188989885118226438) (lf 3211625) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 34637770711055) (lf 109964048269376) (lf 34637770711055) (lf 34637770711055)) (node (lf 121509793800333) (lf 1098986071620747332) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127590605) (lf 8781478932684030279718) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 783713206245908618) (lf 6420241635954756255760) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 65424767508531) (lf 1130538755527983112) (lf 65424767508531) (lf 65424767508531)) (node (lf 48934106488855) (lf 7305586267904576503816) (lf 48934106488855) (lf 48934106488855)) (node (lf 68727329169461) (lf 8707908146763358076998) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118209782145171) (lf 116559910174766) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685058221) (lf 1130494775867523092) (lf 12685058221) (lf 12685058221)) (node (lf 14832803997) (lf 6051198666989325418510) (lf 14832803997) (lf 14832803997)) (lf 70927023841345)) (node (node (lf 15369412773) (lf 100066161770526) (lf 15369412773) (lf 15369412773)) (node (lf 6912925767) (lf 1130504672680280102) (lf 6912925767) (lf 6912925767)) (node (lf 7449944167) (lf 1044917583901753366) (lf 7449944167) (lf 7449944167)) (lf 3227943))))) (node (node (node (node (node (lf 155655) (lf 3457325) (lf 155655) (lf 155655)) (node (lf 1324087980348203014) (lf 139648580960286) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 117661167575174) (lf 972868789379727398) (lf 117661167575174) (lf 117661167575174)) (node (lf 7449927751) (lf 7305793441184017317910) (lf 7449927751) (lf 7449927751))) (node (node (lf 9731907717) (lf 3506539) (lf 9731907717) (lf 9731907717)) (node (lf 96218744414351) (lf 9371909865326282195008) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062970472097464460) (lf 1153059506470518852) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9298240007368015970476) (lf 8560181054193896308774) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1140973581) (lf 6715398548333900709904) (lf 1140973581) (lf 1140973581)) (node (lf 30239992635415) (lf 1130484879725854732) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151126) (lf 7305649318299359805448) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664461525) (lf 8781713137456840015942) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 819742003734659206) (lf 123157382692916) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16980091037) (lf 882790749048438804) (lf 16980091037) (lf 16980091037)) (node (lf 778327) (lf 738668407435853838) (lf 778327) (lf 778327)) (lf 14167680482238421401696))) (node (node (node (lf 4630618117) (lf 3359035) (lf 4630618117) (lf 4630618117)) (node (lf 12416491657) (lf 109962706092076) (lf 12416491657) (lf 12416491657)) (node (lf 7047028805) (lf 107762541953072) (lf 7047028805) (lf 7047028805)) (node (lf 9076870068535266164902) (lf 9445840933719586553878) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 24740957921293) (lf 3187075) (lf 24740957921293) (lf 24740957921293)) (node (lf 62126769446957) (lf 138552156323916) (lf 62126769446957) (lf 62126769446957)) (node (lf 794697) (lf 1130531064315183192) (lf 794697) (lf 794697)) (node (lf 140203773485231) (lf 1071965570347876400) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 139273) (lf 8855337954478412857360) (lf 139273) (lf 139273)) (node (lf 1515577) (lf 1044920335097200652) (lf 1515577) (lf 1515577)) (node (lf 48934106603593) (lf 7969876220142187741192) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204310323383) (lf 9076897090125446414440) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 6241361941) (lf 138551351017536) (lf 6241361941) (lf 6241361941)) (node (lf 12819292319) (lf 85222217875478) (lf 12819292319) (lf 12819292319)) (node (lf 141302345490649) (lf 7305793436785970806798) (lf 141302345490649) (lf 141302345490649)) (lf 3195139))) (node (node (node (lf 1006706695) (lf 3162439) (lf 1006706695) (lf 1006706695)) (node (lf 26941055131685) (lf 9371810776238875213870) (lf 26941055131685) (lf 26941055131685)) (node (lf 119310502109321) (lf 140747891277872) (lf 119310502109321) (lf 119310502109321)) (node (lf 1925227) (lf 7969822192339821985828) (lf 1925227) (lf 1925227))) (node (node (lf 112711552868493) (lf 85771570872336) (lf 112711552868493) (lf 112711552868493)) (node (lf 29140480991253) (lf 1130481580922486792) (lf 29140480991253) (lf 29140480991253)) (node (lf 1744981) (lf 1153059508886437992) (lf 1744981) (lf 1744981)) (node (lf 7584194665) (lf 8781541992974418231352) (lf 7584194665) (lf 7584194665))) (node (node (lf 7748434236364146507923) (lf 105563585773596) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548443) (lf 738668412469018638) (lf 1548443) (lf 1548443)) (node (lf 1810643) (lf 9445777875628221857800) (lf 1810643) (lf 1810643)) (lf 70926889558109)) (node (node (lf 999886538786652302) (lf 1835104) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115624304824) (lf 1130538756467507222) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925351) (lf 9445408587055846572052) (lf 1925351) (lf 1925351)) (lf 3490059))) (node (node (node (lf 11208351879) (lf 3473755) (lf 11208351879) (lf 11208351879)) (node (lf 8707709974640019669132) (lf 123157382692916) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679437) (lf 1153059505665212472) (lf 1679437) (lf 1679437)) (node (lf 110016824881924623630630956) (lf 9445705833427346587684) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 81604190059559036492267526) (lf 7379400270195359711248) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 134702859460773) (lf 972862740790706184) (lf 134702859460773) (lf 134702859460773)) (node (lf 119311307415701) (lf 1108019659154571380) (lf 119311307415701) (lf 119311307415701)) (node (lf 1990771) (lf 9076843027138708570180) (lf 1990771) (lf 1990771))) (node (node (lf 7822230220957683957892) (lf 95669054717996) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8389140541) (lf 1130533258372415502) (lf 8389140541) (lf 8389140541)) (node (lf 6510321693) (lf 882782497342357516) (lf 6510321693) (lf 6510321693)) (lf 115457101795695841518534718)) (node (node (lf 1297089473536049168) (lf 112160655638556) (lf 1297089473536049168) (lf 1297089473536049168)) (node (lf 117111478853765) (lf 1130533259848810532) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443580645) (lf 738672805482364950) (lf 16443580645) (lf 16443580645)) (lf 3211553)))) (node (node (node (node (lf 1138821) (lf 3522863) (lf 1138821) (lf 1138821)) (node (lf 12282355879) (lf 8855220876281263800364) (lf 12282355879) (lf 12282355879)) (node (lf 1646665) (lf 1062940781927301158) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 7969885235038023893014) (lf 6912794663) (lf 6912794663))) (node (node (lf 900799099506311300) (lf 3309933) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 131404458745999) (lf 139650862661696) (lf 131404458745999) (lf 131404458745999)) (node (lf 909387) (lf 1130531063107223622) (lf 909387) (lf 909387)) (node (lf 8523751535) (lf 9445777892120896274470) (lf 8523751535) (lf 8523751535))) (node (node (lf 26939175854089) (lf 8264925050528321617936) (lf 26939175854089) (lf 26939175854089)) (node (lf 93696104730988573316399126) (lf 1130493675819008012) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441748119) (lf 7305658325498614562824) (lf 119311441748119) (lf 119311441748119)) (node (lf 1135041812513980596) (lf 9076897071433748742214) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 963870386419851398) (lf 105565330604086) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8523358271) (lf 1044920335634071572) (lf 8523358271) (lf 8523358271)) (node (lf 8523603999) (lf 7969732108252646506510) (lf 8523603999) (lf 8523603999)) (lf 141304358904001))) (node (node (node (lf 9463472261) (lf 3506491) (lf 9463472261) (lf 9463472261)) (node (lf 101166211170440) (lf 116559775957036) (lf 101166211170440) (lf 101166211170440)) (node (lf 57729259970569) (lf 118757658394672) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282160193960349040712) (lf 8781397866791225835556) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 81000834017446539126980612) (lf 3416479) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11216124826914795126800) (lf 123159664394326) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 925713) (lf 1130534362850115672) (lf 925713) (lf 925713)) (node (lf 1080995317913796782) (lf 1108013059601662000) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 79724123619464) (lf 116557896908816) (lf 79724123619464) (lf 79724123619464)) (node (lf 171528109367350) (lf 1071941932861472780) (lf 171528109367350) (lf 171528109367350)) (node (lf 1549291054346960968) (lf 9445615746041636225032) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 1112522164304265398) (lf 9076897092324469669996) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 121506572181645) (lf 123158724870216) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114325151) (lf 1130511268676403222) (lf 17114325151) (lf 17114325151)) (node (lf 1153045214564942040) (lf 7969885230639977381902) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3449251))) (node (node (node (lf 1543626759) (lf 3457359) (lf 1543626759) (lf 1543626759)) (node (lf 59926672416805) (lf 9371846805035894243374) (lf 59926672416805) (lf 59926672416805)) (node (lf 972888033719779464) (lf 891813891691561016) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15906726091) (lf 8560172045895129923620) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552966797) (lf 98965710602256) (lf 112711552966797) (lf 112711552966797)) (node (lf 64325255864341) (lf 738675560167014408) (lf 64325255864341) (lf 64325255864341)) (node (lf 48933972254741) (lf 1130537662727225452) (lf 48933972254741) (lf 48933972254741)) (node (lf 8657969257) (lf 8560181070686570725444) (lf 8657969257) (lf 8657969257))) (node (node (lf 10182981059645083369476) (lf 1277980) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564827) (lf 85221681004558) (lf 1564827) (lf 1564827)) (node (lf 1827027) (lf 9445795890026731372552) (lf 1827027) (lf 1827027)) (lf 114852565098911132447113276)) (node (node (lf 2080612369) (lf 139654889193596) (lf 2080612369) (lf 2080612369)) (node (lf 140750441922744) (lf 90170355744804) (lf 140750441922744) (lf 140750441922744)) (node (lf 1876069) (lf 1044916484390125588) (lf 1876069) (lf 1876069)) (lf 3162383))) (node (node (node (lf 13356032135) (lf 3514795) (lf 13356032135) (lf 13356032135)) (node (lf 61026184060971) (lf 9371810780636921724982) (lf 61026184060971) (lf 61026184060971)) (node (lf 5167947789) (lf 1130522266879852612) (lf 5167947789) (lf 5167947789)) (node (lf 139104127639757) (lf 9445777891021384646692) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 96216999387271) (lf 6420178585559972954128) (lf 96216999387271) (lf 96216999387271)) (node (lf 9002857885867424759956) (lf 1062934733338279944) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834406084) (lf 1153056754939986038) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443662547) (lf 9445795923012080205892) (lf 16443662547) (lf 16443662547))) (node (node (lf 47832446984211) (lf 112161729380396) (lf 47832446984211) (lf 47832446984211)) (node (lf 8389107757) (lf 1107970730014720014) (lf 8389107757) (lf 8389107757)) (node (lf 8389369885) (lf 8707745985290935238668) (lf 8389369885) (lf 8389369885)) (lf 9445881521099734106334)) (node (node (lf 1315106070263595045) (lf 138548935098396) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 1026937276964864197) (lf 1107975678689460260) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 15906676933) (lf 7969732112650693017622) (lf 15906676933) (lf 15906676933)) (lf 3195173)))) (node (node (node (node (lf 1204363) (lf 3260721) (lf 1204363) (lf 1204363)) (node (lf 15503515783) (lf 7527082324569524437036) (lf 15503515783) (lf 15503515783)) (node (lf 40136939708425) (lf 1098969578946330662) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 9076770944255903072278) (lf 15638257863) (lf 15638257863))) (node (node (lf 9597722763) (lf 3195253) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664260750) (lf 131954818023496) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 909407) (lf 1130534361642156102) (lf 909407) (lf 909407)) (node (lf 8523735143) (lf 1071957873766367280) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288473615) (lf 7527091316375616405520) (lf 3288473615) (lf 3288473615)) (node (lf 135802102669463) (lf 137998104920076) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415255) (lf 882780298319101960) (lf 135804250415255) (lf 135804250415255)) (node (lf 1135041811574325428) (lf 9445777919608686968920) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 253979) (lf 1490998) (lf 253979) (lf 253979)) (node (lf 4228243487) (lf 1130534358286712852) (lf 4228243487) (lf 4228243487)) (node (lf 17114587351) (lf 9002749776382260445198) (lf 17114587351) (lf 17114587351)) (lf 141304224555201))) (node (node (node (lf 10000375941) (lf 3375425) (lf 10000375941) (lf 10000375941)) (node (lf 127555698196616) (lf 98967723868206) (lf 127555698196616) (lf 127555698196616)) (node (lf 57730333745161) (lf 129752774836272) (lf 57730333745161) (lf 57730333745161)) (node (lf 132506789404873) (lf 972867685371478052) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 112709673787531) (lf 3359103) (lf 112709673787531) (lf 112709673787531)) (node (lf 7717969971) (lf 137999849668635) (lf 7717969971) (lf 7717969971)) (node (lf 5839167571) (lf 1130533264412213352) (lf 5839167571) (lf 5839167571)) (node (lf 1974385) (lf 1153051255569743920) (lf 1974385) (lf 1974385))) (node (node (lf 9731948680) (lf 131951059927056) (lf 9731948680) (lf 9731948680)) (node (lf 12953526455) (lf 1107970729880502284) (lf 12953526455) (lf 12953526455)) (node (lf 123709622493385) (lf 8781541966586139164680) (lf 123709622493385) (lf 123709622493385)) (lf 1024123)) (node (node (lf 990895282651873420) (lf 117661435084876) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362575921) (lf 1044920335768289302) (lf 4362575921) (lf 4362575921)) (node (lf 843877) (lf 9445624756539425865742) (lf 843877) (lf 843877)) (lf 3178761))) (node (node (node (lf 4764917767) (lf 3408215) (lf 4764917767) (lf 4764917767)) (node (lf 90673421238059478307651596) (lf 139649654702126) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1044953874296242312) (lf 1044936279022436408) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1941613) (lf 7969885242734605287460) (lf 1941613) (lf 1941613))) (node (node (lf 7527046286980976582794) (lf 123154966773776) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 101716973740181) (lf 85221278351368) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726248130400518164) (lf 1130538762238869612) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507192107241) (lf 9076689904751377694788) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 99516339626117) (lf 95668115193886) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056371) (lf 882790748645785614) (lf 2056371) (lf 2056371)) (node (lf 1728715) (lf 6051171644292049518604) (lf 1728715) (lf 1728715)) (lf 9445872513899808129212)) (node (node (lf 6509813777) (lf 7527046286976412385308) (lf 6509813777) (lf 6509813777)) (node (lf 11953940565911115726917) (lf 1130511269615927332) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 7047258149) (lf 9445615752638705991700) (lf 7047258149) (lf 7047258149)) (lf 3162391))) (node (node (node (lf 9740205138888510980100) (lf 3342691) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 34637904994319) (lf 8855401025763917086774) (lf 34637904994319) (lf 34637904994319)) (node (lf 112713566560397) (lf 1130533261996294212) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091597) (lf 9445804912619148918820) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 6420178585566483398790) (lf 7526983229984559317008) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1499191) (lf 1098963530357309448) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 8707502788712033533960) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 8560262136579375169606) (lf 2007157) (lf 2007157))) (node (node (lf 10256777044238822162438) (lf 100067235512366) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953559213) (lf 738675560972320788) (lf 12953559213) (lf 12953559213)) (node (lf 15101304989) (lf 8707908114877520871436) (lf 15101304989) (lf 15101304989)) (lf 2105473)) (node (node (lf 11611185285) (lf 94568603549726) (lf 11611185285) (lf 11611185285)) (node (lf 1026937276964839556) (lf 91269867372582) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15369543845) (lf 9445471638550141501462) (lf 15369543845) (lf 15369543845)) (lf 3326245)))) (node (node (node (node (lf 1409359877) (lf 3178809) (lf 1409359877) (lf 1409359877)) (node (lf 15637733541) (lf 7527136367765052981292) (lf 15637733541) (lf 15637733541)) (node (lf 57730333745223) (lf 1153012774474874918) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911015) (lf 9076861016248450646038) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624270987) (lf 3252619) (lf 13624270987) (lf 13624270987)) (node (lf 62125695688749) (lf 8855392030659290234956) (lf 62125695688749) (lf 62125695688749)) (node (lf 630857) (lf 1130538759688732742) (lf 630857) (lf 630857)) (node (lf 132507192090799) (lf 1071964470836232240) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3288473613) (lf 8265006115321614434320) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651925142) (lf 891797947766325260) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571222) (lf 7231952413996934955016) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13798700558169410289718) (lf 8781713156148537688168) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1269899) (lf 117660629778496) (lf 1269899) (lf 1269899)) (node (lf 12953575599) (lf 738675561106538518) (lf 12953575599) (lf 12953575599)) (node (lf 794717) (lf 891790796242944014) (lf 794717) (lf 794717)) (lf 1157564759124213952))) (node (node (node (lf 13221666949) (lf 3195205) (lf 13221666949) (lf 13221666949)) (node (lf 11745452171) (lf 8855256906177794457646) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906183) (lf 134150821412912) (lf 128107668906183) (lf 128107668906183)) (node (lf 16175145189) (lf 1098968476816900132) (lf 16175145189) (lf 16175145189))) (node (node (lf 95117487743109) (lf 3473791) (lf 95117487743109) (lf 95117487743109)) (node (lf 16308920467) (lf 130852286586990) (lf 16308920467) (lf 16308920467)) (node (lf 16309215443) (lf 1130537662458789992) (lf 16309215443) (lf 16309215443)) (node (lf 62129856913457) (lf 8560172056890246201400) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10134659219) (lf 94568469331996) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558540946620442) (lf 698140415144149006) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 123159866687688) (lf 8707836055084459556872) (lf 123159866687688) (lf 123159866687688)) (lf 2056435)) (node (node (lf 86441664369572064459407374) (lf 138552693194836) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8657575993) (lf 1071941933532561430) (lf 8657575993) (lf 8657575993)) (node (lf 1594336947366314084) (lf 9445777878926756741134) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3293449))) (node (node (node (lf 10134560903) (lf 3277145) (lf 10134560903) (lf 10134560903)) (node (lf 846771849111306380) (lf 105565196386356) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 614411) (lf 1130534360702631992) (lf 614411) (lf 614411)) (node (lf 68727060930637) (lf 9002902910864219226148) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 2080514063) (lf 139647641436176) (lf 2080514063) (lf 2080514063)) (node (lf 134702859493557) (lf 882790748243132424) (lf 134702859493557) (lf 134702859493557)) (node (lf 117112149942421) (lf 1108016360619688046) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507124990184) (lf 9445705851019532632132) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 810733704834072708) (lf 117658348077086) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9224227824150015983770) (lf 972862741193359374) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1663131) (lf 9445408582657800060940) (lf 1663131) (lf 1663131)) (lf 115457138711704186634747998)) (node (node (lf 6510092317) (lf 8855301932278463594524) (lf 6510092317) (lf 6510092317)) (node (lf 11953940565911115702276) (lf 1130522264732368932) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7852564549) (lf 8707908119275567382548) (lf 7852564549) (lf 7852564549)) (lf 3522845))) (node (node (node (lf 1188989885118226436) (lf 3228009) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 61026049777679) (lf 8855355995265201438784) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886822541) (lf 1130537660042870852) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127393965) (lf 7305793449980110340134) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 783713206245908614) (lf 7379472327789397770256) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 34638441930775) (lf 1153006725885853704) (lf 34638441930775) (lf 34638441930775)) (node (lf 65426915254295) (lf 8707538817509052563464) (lf 65426915254295) (lf 65426915254295)) (node (lf 13724904574675183108148) (lf 8781695123058330501190) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 100615985488007) (lf 1425454) (lf 100615985488007) (lf 100615985488007)) (node (lf 12685058205) (lf 85222083657748) (lf 12685058205) (lf 12685058205)) (node (lf 16980353229) (lf 6051207674188580175886) (lf 16980353229) (lf 16980353229)) (lf 70927023743073)) (node (node (lf 99517413499013) (lf 112160789856286) (lf 99517413499013) (lf 99517413499013)) (node (lf 5839052807) (lf 882796796832153638) (lf 5839052807) (lf 5839052807)) (node (lf 7986815079) (lf 1062931982679670806) (lf 7986815079) (lf 7986815079)) (lf 3260711))))) (node (node (node (node (node (lf 155659) (lf 3408175) (lf 155659) (lf 155659)) (node (lf 1324114369164197927) (lf 6641611587432091074604) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 126457260597382) (lf 1130522264866586662) (lf 126457260597382) (lf 126457260597382)) (node (lf 7449927719) (lf 8560172038198548529174) (lf 7449927719) (lf 7449927719))) (node (node (lf 110510650499205) (lf 3539307) (lf 110510650499205) (lf 110510650499205)) (node (lf 131403384971407) (lf 8855446067257749012544) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854107422429315212) (lf 972886381565771846) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298226494919463764140) (lf 8781541983078813581350) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 26939175854093) (lf 7379481334988652527632) (lf 26939175854093) (lf 26939175854093)) (node (lf 34638307581975) (lf 698140415009931276) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511405016791359471638) (lf 8707601867903835865096) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 139104664461493) (lf 9076861042636729712710) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 963857191810515078) (lf 131953475846196) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9298023808193998979228) (lf 1130511268542185492) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8523604055) (lf 6789140487533087719438) (lf 8523604055) (lf 8523604055)) (lf 141304359002337))) (node (node (node (lf 2483200005) (lf 3391803) (lf 2483200005) (lf 2483200005)) (node (lf 15637880997) (lf 9371846803936382615596) (lf 15637880997) (lf 15637880997)) (node (lf 4899512329) (lf 138001863180336) (lf 4899512329) (lf 4899512329)) (node (lf 1908841) (lf 747687701318516772) (lf 1908841) (lf 1908841))) (node (node (lf 42333143965709) (lf 3219847) (lf 42333143965709) (lf 42333143965709)) (node (lf 62126769446929) (lf 139651667968076) (lf 62126769446929) (lf 62126769446929)) (node (lf 925769) (lf 1062968269717995608) (lf 925769) (lf 925769)) (node (lf 140203773452463) (lf 1153030364848504880) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3288473609) (lf 109960827043856) (lf 3288473609) (lf 3288473609)) (node (lf 35737953558581) (lf 1130531059214909452) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348809) (lf 8560172030501967134728) (lf 53332287348809) (lf 53332287348809)) (node (lf 1144050111280365782) (lf 9445831971600308535400) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 33537050976269) (lf 139650862661696) (lf 33537050976269) (lf 33537050976269)) (node (lf 17114325175) (lf 137998776008726) (lf 17114325175) (lf 17114325175)) (node (lf 141302345474265) (lf 8707745986390446866446) (lf 141302345474265) (lf 141302345474265)) (lf 3219847))) (node (node (node (lf 1543577607) (lf 3211591) (lf 1543577607) (lf 1543577607)) (node (lf 26941055131661) (lf 7527172397661583638574) (lf 26941055131661) (lf 26941055131661)) (node (lf 128106595131529) (lf 140754333728816) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449976939) (lf 8560118002699601379364) (lf 7449976939) (lf 7449976939))) (node (node (lf 95118293049477) (lf 86871082516496) (lf 95118293049477) (lf 95118293049477)) (node (lf 64324987412501) (lf 698139315229851656) (lf 64324987412501) (lf 64324987412501)) (node (lf 46734814781461) (lf 1071986464089030764) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129722695729) (lf 9445624779629170049080) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1220629) (lf 117658213859356) (lf 1220629) (lf 1220629)) (node (lf 2056381) (lf 1130493675953225742) (lf 2056381) (lf 2056381)) (node (lf 1810635) (lf 8781713103371979554824) (lf 1810635) (lf 1810635)) (lf 70926889558077)) (node (node (lf 999903581552459926) (lf 1966192) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1153027620231151800) (lf 1153059503383511062) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990887) (lf 738671705970737172) (lf 1990887) (lf 1990887)) (lf 3522827))) (node (node (node (lf 13355835527) (lf 3490139) (lf 13355835527) (lf 13355835527)) (node (lf 1062952877763625100) (lf 138550545711156) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5167996997) (lf 891820488761327684) (lf 5167996997) (lf 5167996997)) (node (lf 110016382146554406048989228) (lf 8707908128071660404772) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 87420906365067) (lf 8264843985735028801552) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702322458773) (lf 1130522262853320712) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771093) (lf 1130538762775740532) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986913395) (lf 9445777908613570691140) (lf 7986913395) (lf 7986913395))) (node (node (lf 954862087519248516) (lf 100067101294636) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4094074925) (lf 1071941932995690510) (lf 4094074925) (lf 4094074925)) (node (lf 6241820749) (lf 891789696731316236) (lf 6241820749) (lf 6241820749)) (lf 141304358953199)) (node (node (lf 1297089473536032784) (lf 116558702215196) (lf 1297089473536032784) (lf 1297089473536032784)) (node (lf 125907571875973) (lf 1071946881670430756) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638241477) (lf 6789140491931134230550) (lf 15638241477) (lf 15638241477)) (lf 3244321)))) (node (node (node (node (lf 1204357) (lf 3178801) (lf 1204357) (lf 1204357)) (node (lf 11745419399) (lf 95669054717996) (lf 11745419399) (lf 11745419399)) (node (lf 4899528773) (lf 1130533259983028262) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563847118569510) (lf 8560181045397803286550) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1138699) (lf 3285391) (lf 1138699) (lf 1138699)) (node (lf 855780147877691534) (lf 8855355999663247949896) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 778311) (lf 1062958374113345606) (lf 778311) (lf 778311)) (node (lf 69826572574767) (lf 9076861025044543668262) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1140973577) (lf 7379508356586416799760) (lf 1140973577) (lf 1140973577)) (node (lf 105015777091751) (lf 747682759690207244) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610110881991) (lf 8707610875103090622472) (lf 122610110881991) (lf 122610110881991)) (node (lf 1135041812513849524) (lf 9445831952908610863174) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 7896026205551422750854) (lf 109963377180726) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228309039) (lf 1130531059751780372) (lf 4228309039) (lf 4228309039)) (node (lf 15101321431) (lf 8560027918612425900046) (lf 15101321431) (lf 15101321431)) (lf 141304358772929))) (node (node (node (lf 10000343173) (lf 3522875) (lf 10000343173) (lf 10000343173)) (node (lf 127555698213028) (lf 117659287601196) (lf 127555698213028) (lf 127555698213028)) (node (lf 7047159881) (lf 138003205521456) (lf 7047159881) (lf 7047159881)) (node (lf 1621353597059760200) (lf 828752495148138532) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 81000834017453136398098436) (lf 3441021) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11216124835161333678096) (lf 138552827412566) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6510190665) (lf 1130538760896692312) (lf 6510190665) (lf 6510190665)) (node (lf 1144046262788374702) (lf 1153049056546455600) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 79724123619464) (lf 8855401004873196158992) (lf 79724123619464) (lf 79724123619464)) (node (lf 171528109367348) (lf 1130534357749841932) (lf 171528109367348) (lf 171528109367348)) (node (lf 123709622509781) (lf 7969885227341442498568) (lf 123709622509781) (lf 123709622509781)) (node (lf 1144050110474928310) (lf 9445840980998586548332) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 846763051944411276) (lf 131954818023496) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1581121) (lf 891797948437413910) (lf 1581121) (lf 1581121)) (node (lf 140752589668572) (lf 8560181040999756775438) (lf 140752589668572) (lf 140752589668572)) (lf 3482023))) (node (node (node (lf 2617368583) (lf 3211601) (lf 2617368583) (lf 2617368583)) (node (lf 33538393350157) (lf 8855355985369596788782) (lf 33538393350157) (lf 33538393350157)) (node (lf 1044945627757707400) (lf 1130512370469748792) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943819) (lf 8707745998485074772004) (lf 16040943819) (lf 16040943819))) (node (node (lf 6346382602072256233604) (lf 100065222246416) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 64325524299797) (lf 1130493675550572552) (lf 64325524299797) (lf 64325524299797)) (node (lf 51132995510293) (lf 1108015258624950299) (lf 51132995510293) (lf 51132995510293)) (node (lf 70926084153393) (lf 8707755023276515573828) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 99516339626131) (lf 138548935098396) (lf 99516339626131) (lf 99516339626131)) (node (lf 2056383) (lf 137998239137806) (lf 2056383) (lf 2056383)) (node (lf 1827019) (lf 9445804897225986129928) (lf 1827019) (lf 1827019)) (lf 141304224719085)) (node (node (lf 4362330141) (lf 7084261378811794538524) (lf 4362330141) (lf 4362330141)) (node (lf 140750441906360) (lf 137999715532836) (lf 140750441906360) (lf 140750441906360)) (node (lf 7315726437) (lf 7305793440084505690132) (lf 7315726437) (lf 7315726437)) (lf 3244303))) (node (node (node (lf 7305658333200028598407) (lf 3162467) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 34637904994343) (lf 7896107283534492270646) (lf 34637904994343) (lf 34637904994343)) (node (lf 7315496973) (lf 1044942876092203076) (lf 7315496973) (lf 7315496973)) (node (lf 130307900154029) (lf 8781713118765142343716) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 96217938927759) (lf 6715326490739862650896) (lf 96217938927759) (lf 96217938927759)) (node (lf 9002839869819446395028) (lf 1130533257969762312) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8117540287063797563540) (lf 1153059509825962102) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443662515) (lf 9003083072441500418116) (lf 16443662515) (lf 16443662515))) (node (node (lf 47832447049751) (lf 131952938975276) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107741) (lf 1130538755930636302) (lf 8389107741) (lf 8389107741)) (node (lf 15101305045) (lf 8560181039900245147660) (lf 15101305045) (lf 15101305045)) (lf 9445881521099733975230)) (node (node (lf 1315106069726666756) (lf 139648446742556) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 954875284611965060) (lf 1130538757407031332) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 15906676901) (lf 8560027923010472411158) (lf 15906676901) (lf 15906676901)) (lf 3227941)))) (node (node (node (node (lf 80273610948740) (lf 3309873) (lf 80273610948740) (lf 80273610948740)) (node (lf 1035927981531652230) (lf 7822230229749414133804) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5973286983) (lf 1130537658029604902) (lf 5973286983) (lf 5973286983)) (node (lf 15638257831) (lf 9445705825730765193238) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476770955) (lf 3277173) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664227982) (lf 9372026963314640552008) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 909327) (lf 1098987171132375110) (lf 909327) (lf 909327)) (node (lf 69826438291503) (lf 891820483057057840) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1140957193) (lf 100065222246416) (lf 1140957193) (lf 1140957193)) (node (lf 135801968320663) (lf 828747552983023628) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 891787497708060680) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 9076861052532334362712) (lf 2023543) (lf 2023543))) (node (node (lf 1286299) (lf 138550679928886) (lf 1286299) (lf 1286299)) (node (lf 8523341871) (lf 1130537656821645332) (lf 8523341871) (lf 8523341871)) (node (lf 14967038111) (lf 9076536752677232869390) (lf 14967038111) (lf 14967038111)) (lf 141303419248833))) (node (node (node (lf 11074117765) (lf 3522881) (lf 11074117765) (lf 11074117765)) (node (lf 3154485291) (lf 7084369475098456277038) (lf 3154485291) (lf 3154485291)) (node (lf 119310502125765) (lf 138004547862576) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175145191) (lf 1044925280483147812) (lf 16175145191) (lf 16175145191))) (node (node (lf 95118293049483) (lf 3383707) (lf 95118293049483) (lf 95118293049483)) (node (lf 12282405043) (lf 10402881584) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 1071984265065775208) (lf 14430150867) (lf 14430150867)) (node (lf 7584211053) (lf 1108016358136594480) (lf 7584211053) (lf 7584211053))) (node (node (lf 9731932296) (lf 138548129792016) (lf 9731932296) (lf 9731932296)) (node (lf 12953526453) (lf 1153006726154289164) (lf 12953526453) (lf 12953526453)) (node (lf 1008925627905638600) (lf 9076689871766028861448) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 1040507)) (node (node (lf 8117414155484147122316) (lf 131955086458956) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 70922862567473) (lf 1130531059885998102) (lf 70922862567473) (lf 70922862567473)) (node (lf 942181) (lf 8560262105793049591822) (lf 942181) (lf 942181)) (lf 3211529))) (node (node (node (lf 4765048839) (lf 3424599) (lf 4765048839) (lf 4765048839)) (node (lf 90673421238057828838834188) (lf 7896026217641687826484) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1663051) (lf 1130531062167699512) (lf 1663051) (lf 1663051)) (node (lf 68726792478797) (lf 8560181053094384680996) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7527046286980775231620) (lf 131951059927056) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702591025331) (lf 137997836484616) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311307530437) (lf 1153059509154873452) (lf 119311307530437) (lf 119311307530437)) (node (lf 141303419363565) (lf 9445624786226239815748) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 117108525670533) (lf 98966650126366) (lf 117108525670533) (lf 117108525670533)) (node (lf 1400987) (lf 1130511268139532302) (lf 1400987) (lf 1400987)) (node (lf 2056403) (lf 639588116121894924) (lf 2056403) (lf 2056403)) (lf 9335178535360133824700)) (node (node (lf 6510092319) (lf 9297933718055750565916) (lf 6510092319) (lf 6510092319)) (node (lf 11953868503918762827780) (lf 891802896575283236) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 7852630117) (lf 8560181044298291658772) (lf 7852630117) (lf 7852630117)) (lf 3277079))) (node (node (node (lf 9740205138888510980100) (lf 3539303) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 61026184060943) (lf 9298122883533751631926) (lf 61026184060943) (lf 61026184060943)) (node (lf 130305886871693) (lf 1071964473856475204) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091565) (lf 1071947978161651750) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 711647915559436422) (lf 8264852992934283558928) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 31339772796967) (lf 1130537656016338952) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106587207) (lf 8707529810309797806088) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727329415221) (lf 8707836089169320017990) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 100615985488019) (lf 105564793733166) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953559197) (lf 1130493676355878932) (lf 12953559197) (lf 12953559197)) (node (lf 14832804045) (lf 9445777877827245113356) (lf 14832804045) (lf 14832804045)) (lf 70927023841393)) (node (node (lf 15369347237) (lf 95668115193886) (lf 15369347237) (lf 15369347237)) (node (lf 1630279) (lf 137999849750566) (lf 1630279) (lf 1630279)) (node (lf 9003074085041038983332) (lf 7305658333195195957270) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3162407)))) (node (node (node (node (lf 2483101701) (lf 3211577) (lf 2483101701) (lf 2483101701)) (node (lf 12416508041) (lf 7527172396562072010796) (lf 12416508041) (lf 12416508041)) (node (lf 48933166964745) (lf 1153059504457252902) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781959) (lf 9445795897723312766998) (lf 16577781959) (lf 16577781959))) (node (node (lf 7453250302387237781643) (lf 3277175) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35737416622097) (lf 116561923440716) (lf 35737416622097) (lf 35737416622097)) (node (lf 794701) (lf 1153030366660919366) (lf 794701) (lf 794701)) (node (lf 140203907735783) (lf 1153029265336860720) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 139277) (lf 105562780467216) (lf 139277) (lf 139277)) (node (lf 9076626847213796245654) (lf 1130512367516958732) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798001593970114710) (lf 7305739390291907379208) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310421719) (lf 9076861061328427384936) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1286173) (lf 123158187999296) (lf 1286173) (lf 1286173)) (node (lf 12953575583) (lf 1130493676490096662) (lf 12953575583) (lf 12953575583)) (node (lf 8657838169) (lf 1152999578522746894) (lf 8657838169) (lf 8657838169)) (lf 1157564758318907584))) (node (node (node (lf 13221798021) (lf 3227973) (lf 13221798021) (lf 13221798021)) (node (lf 15772016811) (lf 9371765740242601426990) (lf 15772016811) (lf 15772016811)) (node (lf 119310502125705) (lf 138005084799024) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638241481) (lf 1107975676205858852) (lf 15638241481) (lf 15638241481))) (node (node (lf 112709673787525) (lf 3506559) (lf 112709673787525) (lf 112709673787525)) (node (lf 1089971177462849682) (lf 698134917183275016) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 14430134419) (lf 1108013062084804712) (lf 14430134419) (lf 14430134419)) (node (lf 8657969263) (lf 8781532985775163473976) (lf 8657969263) (lf 8657969263))) (node (node (lf 12013707411) (lf 95667980976156) (lf 12013707411) (lf 12013707411)) (node (lf 1564861) (lf 1130485979371716622) (lf 1564861) (lf 1564861)) (node (lf 778323) (lf 9445705818034183798792) (lf 778323) (lf 778323)) (lf 2056427)) (node (node (lf 105014031999119) (lf 123159664394326) (lf 105014031999119) (lf 105014031999119)) (node (lf 8657575985) (lf 1130534358420930582) (lf 8657575985) (lf 8657575985)) (node (lf 1892581) (lf 9076861011850404134926) (lf 1892581) (lf 1892581)) (lf 3326217))) (node (node (node (lf 11208302727) (lf 3359067) (lf 11208302727) (lf 11208302727)) (node (lf 1062952877763674276) (lf 7527172400960118521908) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15772262603) (lf 1130537659237564472) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930605) (lf 9076689887159191650340) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3154255887) (lf 6346382602065745772560) (lf 3154255887) (lf 3154255887)) (node (lf 101716973625493) (lf 1130511267736879112) (lf 101716973625493) (lf 101716973625493)) (node (lf 134705007239381) (lf 1130538762373087342) (lf 134705007239381) (lf 134705007239381)) (node (lf 140753663541484) (lf 8707908145663846449220) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 954848892909928580) (lf 123155906297886) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362575925) (lf 1044920335231418382) (lf 4362575925) (lf 4362575925)) (node (lf 9224371956932425629850) (lf 738667307924226060) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 115457138711704186634747966)) (node (node (lf 6510092305) (lf 105563585773596) (lf 6510092305) (lf 6510092305)) (node (lf 117111747322053) (lf 1044925283906158628) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564517) (lf 9445777882225291624468) (lf 7852564517) (lf 7852564517)) (lf 3359007))) (node (node (node (lf 9731907719) (lf 3260777) (lf 9731907719) (lf 9731907719)) (node (lf 91277957943850287122169894) (lf 112163071557696) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1062970472097464516) (lf 1107993270875504708) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9298240007368016167116) (lf 8707745999584586399782) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 783713206178758790) (lf 7527046280379342618640) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339772698647) (lf 1153059502443986952) (lf 31339772698647) (lf 31339772698647)) (node (lf 47834326425623) (lf 9076473698983914684424) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664576213) (lf 9003056051943247773766) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118208171532423) (lf 138550143057966) (lf 118208171532423) (lf 118208171532423)) (node (lf 16980091061) (lf 137998641790996) (lf 16980091061) (lf 16980091061)) (node (lf 14832738461) (lf 9076473702282449567758) (lf 14832738461) (lf 14832738461)) (lf 70927023743041)) (node (node (lf 1026919682631049348) (lf 116558836432926) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12027736550504451858438) (lf 1130511269750145062) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7047274567) (lf 1071939182068629526) (lf 7047274567) (lf 7047274567)) (lf 3309863))))))
set_option maxRecDepth 524288 in
private def p33349 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x432630c8731218f172435950c5a00621e2861c2730411430634090bf8b921c2a85ec5dd09960f6a85dc43b201142e60368fa0a16f12dc28e50b58dd617c42e550b3899a0f6a858c5f109c6402a857c4e310dd42b60108078a1570c2484a48839066220c31550a989f626aa853c6090a060ffa852d0870096428e44090a180f20d2643587bc8643187c0308408863f0c7c1a48320a0c700b40959062a13f01340dd8172a13b09c410480e50f9f1fec44e87cea137144c2045099801e002c0c250978412143403c50958c02014c105509382760bfc10581750ffa424644787d685e7019c20342ef85e60d04177508f8ade42362c785aa831b14442014189831a004c0c44f51827a057238ac56f0a6a16aa387c7150b861c3a344c01501723d42342c6890b821a12845c5730f2216ba844c8b1100b224440250878bfe18ba842c2370501420e2fa81fea1030c5c18a822e915713742af4807850222ac4568806a0ff1bac83ec5f10e1941ee35986dc83930d1419f8593039141e625689c6a0ef0e941d48216a0eb0e8c18c5073827a061a838c5ed08fa1a22837c73b01f93d1e14087371e8d41b64198882a0d717b47ba50698046094c0f75067827a058a832c09501f1418e04a80d2a0c304f482fc095002d417639d87390f391cbe37587108e571cac2e3872e9eb306647ac855ea0a30544828505b8c42085a0e6c94d039a258a82cc1df134516ce4d181df138916c62d985430b61415e460882f867a20e441748bb8616206e45d88a31035415630c87670e51414e0ed894ca0a315ec0d9504f88c6157a826c96303aa27120dac1970369412e2c985aaa09341240e981d9127541264a281cd12b13f6e7ed81df03b6277a823cfdd138941160ce819701a1410e1848990a08312e43794895914e225281fc09501ed355e089811f0252355a81ec2d502b940ee3b386a8847708ec00b48d5918e23140e888d4a0730c041055037873a0f1281ac2690d59409e00f9026a067015c1ff48978fe2223c44b5031868a0d5c12e502f8c3a172a816c30900e6082c286c6af0f69130e0a1850d098540ae02d8132a053135c805502788360124812c1ef204701dc3f6c7ed2043229c3db501f90fa204e44e8812a03b18b480dc20920331abc43c5017914a203a80ac0772027211445287b4a02310cc20c8ae2a01f08e4147500d915e214e4518852a0171114804c03307e51bc62e5873d0de2157a803c4430c8540161c583c0a007229442250018a9615742404fff80ba02327fec8c7039e23427fdc28f0d593fe610786ac9fef18443214ff58ba610941ec4ff3859217547f8c02703e13fbe2e984290c5d3fb619587f7114a2072384c7090ea53fae09e815e81b316641d6877081ab035400680d89fd315dc1ef84809fcf1c1437f85ca9fcb0db4330874a838f06640e347558e760e842c8878f0ede18641bc85730eaa3f8e32581669fc3164439d878f1fbf0e843b84fdd83b6075449d4fdb929207644cf43cf8afa1d520b3c7390ea61d5437585eb0b9505860b0800f02cd0f361e7833f07991e9e01e83ee8f4b00243d387a49fb3193c2314f9980d6145c7cc4fd787561dca7eac5e707d93f4e35e8fd18bf618c27e7c5d503dd3f3628884089f971bac18a872c9f5700047d54fc98aee12127e3cfb7103d3f1600a81869f87229443c4fc1827a062a3b9c73b0ee5208644788209f7f00fc00b4fbd88723ec23e8c8a70fa13eee5b48b670abd3ee62fa803f07e1210643588409f6f229c3f64fb58dd61cb27d9c2c106713ec630a84069f5f04fc1ae4fad827a1fd601d82e702c51eae3d587f4813f067404f4fab8ba618bc7d4cf7b07b52176447885c9f4f186c31182909f4b3de45a64f4b83ea005a426cf4b10993e8e32586a89efb17f47be4fa18c46101a7cfc13d03093e760ab8151002d3e6e2e4870c9f33187c2054f978c46102a7c2c1971f093e5631182169f270ddc1e547cb913a1f2a7c8c37907953e0e0cb8f828fa7223c3e9488b913a222a7c7c6eb0e153e362b88480918722744614f8b8ae60dfc7c4c7390ea93e1e453883c8f5f1ebc426485b90da216a3d6c7ad10ad3dde0cb8f769f0b15fc7c1c37703693e06420886b0fe53dfe1ba8f629e6b15fc79a4f778b023dda7bec0010ba60f643178f7b907a229c43d4f798332067407b4f77870a06d27bac64b0d013dce2f2870d0b8e190a7b8c5bf0e513dbe2e385c90d513db62df85c10d513dae30c87289eab0dac7aa4f69916a22a23aec7370b161a343ae4f6786ea0f127b2c0c903693d8e11c82629ec31fdc452883a854f0a9c49282a314453d7e230855e9ebb1ce41c1867d0ead3d3e1c48f4e8fb722b43ed4f5b81e607227acc143038d3d5e32f82549eab15b432f874a9ea708e41bd835c854f0a9415388fc91e7038c4794f51836a06c41be81629e9f0acc1854f4d8bca190a437c5f107e51ac63f586af914a1fda07ec6af0b8a1ac207dc0fb002203f241bc8c107821ec63d88836901b1ec440647a38f4621bc2de4f479e8e1d8a7a5c89111793d261408f47917a202644888089e8b29c41938a609e8704f400b4f418332072279fc8ad11551f7e45b87de9e7b22fc3f0c86d0fc122d645b88b49e770cdc79cc37307893cde2de8879114a21ba79ac197019a0e040da41b3832e06ca799c45f08fd3cc632983570abd) (ReplayFast.packedGroup 6 0x229e20f90a8914b015c89448a38e7e3cc244fc36d1ead227603491b2912710748c14891808a4622447c6b922b5221e02490de910b014c88e487780ae4432439c057226521b609f903c90d71cd47f247098e721c223aac7551fc121a62f3900690cf15fc7b2474d8e6a1d320d4c193035121961938f4e837b06540de486387523d6a3afc7370ebd1d9639b87648ec31cdc3b048398e6a3d523a4c7350e911d2e39a874a8ec71cdc3b14833885246a23e1c8390f851f7641c87dc905321b441447b390da1eca3dfc8330f7d212643588488f5322443d446e991461ba202cc8a300b1209e45688268f8322b43e0482b916e20aa430c88f113d1fa644787e886e322741b84851913a21423f3c89d0fcd1f2645387c88f4322943d046e991261ba2324c8870c91217e44286488c1f21dc30745bd90e616f22a0c8690a8120c64318540905b21942a0482b90be1502414c8670a81209e430854086e320c41b8433d905a0cf23e3c82906791f16415833c8f83209c19e40938f82024a3e1c7c701251ece3e280928f531f0c04940598f660162004c7a900111e863d08008a1831d3c2f590c0a3a317243405127832e449a8e7c61b0805423e297908ea1c7015c8715105883e4412820c73d208141a62ed9068879f1ce41e74f67873a3d9a7efc73b1fbd05160cd81448de71cf4379476d8e761db23b7c73b0edd1dc639d8770835f065c0d741b1832e06c20dbc197036d194e39f86528ea71ce43a947518e721d420e2c1990389072e0cc81ca838706640e147578e721d5a8b4c61f22d1036639d80d89f2b01b47ca4f5d8afa3d728e6c05100ae360a475c1a111d5472e0c0820d01f5472635a86a8a357039c00b48a188522282133c6012356082a130c2610686099a8e3c061081546e62a0833d2372219a8e2c61f080d46a601491a8a38701848e0c61b080d46fe0308fa0a37b17f48d590aa9f8710fc28883208fef17fc3fb8fc3210d0b6e2f682daa377164c29e51b990da20b28d9c13d236546de1608162900320cc40048458ece1caa3fbc7f7108a46d610583ff05ea13d40c551b3862e062a8d8c3b9134546be2308484a0373f4c139901a8fb31b9c28183090fb1467630c919c8e3709cc35e901c8b6f16dc38d51ad8c96172a450c0291fde3dec8d447d982ea1c7445087d8907b00a443d8879114e229441e884507b20f6c1ff84cf098e215e2c284590a82215c28251aba03218ba877c5d3210d1a262bf8688831b187c0c6507f8be243bc3a784c520fe0b040a651a98ba642ca8d3c62106263ed2455c4e91155469613e8208a347174431751a18c0244228cfc37f06b946763b38726a337040c03b48238bd643ba3dec7bd10d6208c8795199808e46543eb9114a32f01b47cb5195803a01e28c9c61b0815464627d83fea31f186c204518d80d610128c5c4e50a75215e42b88a310c5462630090dea30f019c20551858ba617ec35e862ca307174484351818c9640ea8bfc513081545f60918076a2f73dec84351798a22102a8bbc64b0e9e19fa836c7bf20da18b28bad06d0f7d45ce363862ca2e301cc128916f8f7a0ab4435881690eb20042de883310e945b630a916b881a101a84dc06b2135136e26d855ea2d301ac28b8408a127014c84951678aee13c28b2c61522c70184203516180da101a8afc10d00e545763fb88a50f6a01ca444c8a711113fb61808fed00f91f3645287cca2b709442ec84712231456680b82aca2af03fc13482aca2ab005407f5153834225328a8c4e30a7543862f390e09133200437e88331131453e3c5914d8b2216ba8a5c25108e202b28a4c3b9055d438627290e0904b22dc412833c8faf1f5c44787baa1ff185487f5147821a09c403d91458a1a081289fc3a10f1a0f2a4bcc95b227e25e28a1c12300f545063758726a27f0ea40e1513d85820cba894c4fb225144ee2f191398c961b5434151378b921ab289ac5dd09a20f6a894c60d225244ce17f90e2a26300bc046512f8fee229440e90f2a227444c0b8512d8c2a1104203512b8e3a2284400511b80ae446a894d0cd07fd449e2bd81b0931f263c89083b9133523e60dd88f8a24b08241579017a02e1fda891c08b11b144861cd831906820f1288fc029099a04ec1ed817510761f5645287d4a23b16d4884c2ff04150b6e01c910885ab0b6c16a835ca2374364866807ca233191c333511789ea1caa88ac13b02e9444e0dc903ea22300d47a1509b8c2a10f484d510f84d203e2886c309214e438c866d0cd1091442e2f180390872442623e83f0a20f11ec23a855ea1ff179c87f4fcd8c2610f47e6510580964362196c21705ea0cb2881c6d521f5440627a840a914320cc4504871914e21c42de489b914a226a81cc7b700e91d6e3ad8ab080fb182c81c407b80f6000403e50ff8872190a87ec02107b543ee32586aca1f31b5430886aca1ef1b547d150f584861a0a879c3b9065943c636a86aca17f42fc33f50ef8dd61d3c38550ed847e0d72810d021107943ae01090bca1d3182c184820aa1cf1854872c43d080d438601e90e0a1c7183410550e188860fca86dc2ff0416436c3fb50df84e2082286ec26901fd436e45287b500f5436630484f907fd435e1d690d58b32071a869c8810c5d220e4418800a1a30bfc1668fed212942be00590aea19f13940af50cd90d61ffa865c54f08fd)) (q (ReplayFast.packedGroup 6 0x14f48a891e71b12256c8ef816f10f21abc10549ad89ca0fca089d1e3064214dc8f581130926395c71490971c6618040dd8d6301223d5a3f1c9ad23ce256a190cd550642360c02f900704464772190c5371aaa35f43f18321237646cc8708d7b1b1618341158d8707f2424a190d1dd1b1e475c0308321231e18048588d971b26365418486bb0ba2220c84a4d559b86088c6e1805f200e1f8c29b8e5d0066023410f900723b2391c6aa813303760ee48ed853d23ce25844c389589bd30cfc1914de78066378e2f383f09b8737b411591e30fc614dc0898dc30266378c02684a70926390c7148e3305fe09c41dc91a89bc7044c6f58de71bd2378c6f280510c1a0b6c13883b9214a37c26e1cdc31c97124c7144dc39b8608ac2498e431c660bfc1dc88cf224223426e1c22b1bd2379485890e1022a370c17788cc9c8b153c2d74deda3c637b43f185371aaa39148ec8271022a38ac0268e5d0266476c892849323ca0efc7ec8e610a7a14ec2d2856f09ae392a722d1d91cba00cc0468011009a09c471582090ff6204c3f3811503763d5c25384a5092602441568d630486033c0cf81e29c5718043068e569bdb38a420c8e2a8fc737b43f191d51b1a46ec20b8d8a9bdb017c80382231cc51f8e3f191e30456398a3f1c53723c639146f691f70fc6105c88e47e3877206ec089804d1caa38a40f282ff04e21f8c3578204a3fb0ddc0d951fb873e070a862d0c50c6147e636c8642a3ef38d420b8e32a283184c8a051f5857605128f9c57f036147c62da83d89bd337ac2078de8a3df15c424091ed8a9e16aa8f5c4931bd537ce428883e8a5716842954dc39b86379c1668df2a3d30fc41f785f109e118ce43c86318c6616d431851e78b26071272ac5a11ca9479624b84931cb521be275886ea3c7018420251bb80c23f9280dc5990395391672184171c8937b66f684171bd5392e6f7841917c22f7c2af4def97ae2f642af4d559bde10646f547cf88da0f6229bc05d0a6e003c0c582f5030e06e4725901b1fca00b404282230f9e124c6aa8d850242234a3e7cd8b1ac638cc71481150f9d392e02e901b1fca14dc019800f1c96061c0c583a523763d023e7c091009e09c43e751b39b16103c6c4501b8a6e00b4019801900ba406c8d991e31b1e362c6aa8d890bfe40f47c3887b23be1b446c251e3a366017429b8033005a406c04284931ac6042449351b380ba10128b9cf7b23bd420680c91dea037101472ed01b1cae1094724453780ba14dc2028e5d045645ca72ec05d0a6e101472e808d0266420410f91739b0e124c7215081880a425c24990a91b0a363c36885ff210214f429d84c522a245cc6c48fa92365454629d856f1b0a363c3688b4716860b6c26b8fd90abe16943718a949fb3026423a8fd89f53477c2e980291f5142066c685a11b0a363c36889ad135626bc2d8878b09f2365c840872aa12f395c6c58e291c66425c30091890d5e21e431691df0b9e392416d8e589cbb01742028537011a391c10f84050266476c20291d923ba398c2498e571c5210948c486011c921abc8a888791cba17443155189809e46228f0c6010411477e2e9862c9c8f391c20c8e42a3bb363c20c8d8aa3b7476484b86d1102a103c16d8e4ca3b338cc20c8e36a3af363c2128d88a3ab36342178d8ea3a71b443618e68a19b433487151a9855e405c102509d8bc6190a3e7c0e50f9e081281ec46d1fe9406e20c840f1c9926162f683f0902b1b443658e668fd342a46c584971cb514de02e83250fd2088c29b8985102a40f429e4815880a0c9471990970772205429e4985880a0c944c2901b207b124c6c28d8f07721b4440a501b892636342d089ac9b9302c400b4985864a38cc84b8e55077216844d688159336261c4d745378fd2088c29b84190926363a29bc05d080a398c80d83251c66395c1dc84251c9242c472e853722e6372417782cd207a261c4c145379cba0c9429b84e51b920bbc16684a513091fa6192805d045e1fa484e91a90a7a42a424986111b0a0ee440a899aa367124c6bd51a9864a08bc88e85a1135a26ac2d890a9092613e436c86111b2e1d9c894cf6f0e4d427620283251c66362c1dc91290a7a266c24b909d079944a671983b9064a39542d089ad133616c424b909d8f1e261c72d8f6d1fed40b67b7919c902b0f343c7898720591fa6192805d1ffe04cc3f48417223a14f48b98815130e124c6c283b907f226724c3c797079920562078325092635ec6c490b105de365425389868fd30c941178fed080a38cc7148d8b077209c40278815213a14f489486b50fd145ce09e90730316456e1d291338b263d02894c04f1c6609c42538497224a268472d85f9079a1e3c816cf6d0c8520561dc8e4b1caa0b6c2d08e590d961fa6157880f102a1abc3f48205205a079288ec4931b1944362ba81b0a153124c2488d929cc7406c72a84191cc5429636591249c97429472a840f1c95429621184171c9142762cd853ca12f38cc3688e56a07b0c9472a8e331cae372436884251c9242c41778e5d130f0b344c3502d8372267e17a81889293267c4af81cf1291406e21784171cad401e31184089fdb044c0948d849fcb185420440e181c21e927b2c04720593d6e02d84069eaf013c84e4f558092425a7a7c42121491c6e300871a9e63173c8b948b78c02406a456c0491fd9) (ReplayFast.packedGroup 6 0x3b2288ec05d1f0e4474816d02d1dd5447601583db098a13340b18de0a2270174816c44701193656738805d1d6617fc20e85d51b2a40b4764862f10f63e1c7db8ff31bc204f42448eeb002e444c16082cb02c613ac796511383da092c6bc8095168136567598019006600bc0168eeb1bc235e4266824b1b2940b610f902d1d1d42063a18f070a6e3c5c1148f1f205a086c747502d883a015c2ff805d1d661b4424986311b7e21e4493d003064213d41ff47438a6e017478b8eb30e8600640198031005e00b47758e711bc235e4266824b124e092c8168d95885241ca493c40d20e51d0e29b8f170e8636fc02e8eb31b2a3a3c493840d087611047758f1f0ba61804368862d168a21ec6bc8f87012a20cc7a18de0924f0174493902d9f623c7a493ceb3085e04a44934d9580ba188c203805d1d66103421d84411dd63c7c368863110f63e1c4198d551bc241846bc47438a6e3c5c75980db1ffe103421d84411dd63c7c2e98d950da23a3c318887b1f0e3edc4198de1027a086c3a149798d7a39a229bc9791b7e14dc7594d95881a36526cbd1bf1e0d2d062498dbe92f340b46bc8e1d1e2e42047389113081a4474747821f04463c7c2ea8b411e0e015427d85ff12f20ffa5a0c40d012a016c016843b1b2e3bac6cc85fb1e56361c1458b40a23b10348408e71223a3c1c21d84411dd63c7c6cb86011b314476029809500b613ec30683ff109620044995113a05a35e402d910f805a0232854c4071e0d429627d841707fd425e30891f8a103025402d8225043608a47648e8f1e3e014c30091a105fe1ff4357909110f23fbc7758fbf0272444a816ce1d1d6640b4112821b04523b247478f1f207b014c8d082ff225d40b681e80a1205a3aca839c5e103de3e041ed503d823a3aca816ce7104c2092c4644fed84563b227abc375078a0d2c131475fa0ae1d7a004c7cb0011365621d8d949c6b38d48d0805d1c3939a68e08f2a9cc710bc20b8f1f1cbb45947834e55a1c23baa725c1f1004635e2723cfb703e1390e030912c9c6b00cc04647d38fa61fc2716c4e702c5366601585d50c5a21ec7c38fb707b207bc232824320c5365e3688eb29b2b3bac6df830b1d651d0e738848980560f6c0f884c5236d0c2e3008742858b1edc3da8fb70d5e07c40f7820904160d9c1628237071e1f0440c830a8907120c2a384889b271d9c81643218d5e363c87180150641364630680570d5e400c6c790e307fe023c0b687a0905b00a44164d8f8c1a015c6c6c6af1267443c104492d926224cc291892c9b17174c8bd8d549b0f0a2c30e8216968b45cc6aa4b41802e03d415d83a50639138643d8f8709463fd226dc4e109b505c609d817082273fb4089432d80aa464215ac6d10c51044e5a08b451b160ad402f8113081a088c10f8d8f1b0e361436883b90c6221f443f881310420abc134832d2151362636886bb1c75360e11f85ca9afb3dec3184d7b89d60fd25a0c49316810cb630e832c812f194404b82409683044c5a0811522452d065a082b4968b0ad402f8f969683017c7cb8e3293570e7c1e548c38c3244a245bc4ed02c5217e2358ff4905b13341eb47858ae216a23b5c34303691da602e90728e8b014c8d042b58226103404582b508921104320863904561d147258d828e8b1d146c38d8b1b1a446c6cb8d8521521da47f689348ed31b2c3698d91230236623a2ce430a6f045446c42b582260ad46c784931cae020c29b8d8e856b044c15a8169081a1d147238d831b0a362c02986010da222dc43b86311b26365c43c86af2006425410483ff05ea09a40b790c90ed61da40e589628e8b020c206843f08761e146c18d851b1a36240298601116e174c7f78d93237a099c43f861b1b2e0bd442e8fb5108a36546cc84cb0e891e164d5804d0c0218cc71a8e310ba63fbc8de826710f221fc71f82f50d5e217430f82091f6a09f471e8e3b0996211472087458b3e14b215ac2b502251d0e8c486d121010ad61178083081a38b47238b45168235f46c18d851b16180436891cd0c6222dc43d887910fa3e1c35790031186438c10483ff05ea09a4135826f0916123c7e0818b1af604e415a8d8d088a36246aa80291f521e9426784b50f5220b215ac2f507fe364c5a08b4521b213dc6cb861921923ed43ac87671b2a36642e8859f0f0a1d0c3a3874510520cf442f82b510e1391e72586331c87124c7194e2d81060224206843f087638b46be8d831b1a362430085d3114235ec09e8fc105ea0ccc1338163098a3eaa716c9ab0c6638d47168e308c67462436886329c5b180402785d31fde2284133887905ea1abc8c48de51f82371a6f8c303132313f44c846338d5e18ca6f6c3ad0b323d026f5c57108fd370e42e852c9357125c205861b1c5925e68018879210d256e32590b48a6f125c205861b1cd10c8617a818a822714dc190811312b635f402f90071b16088c10f8d8f1b0a1b446c28d87077226ac4d7899b09f6261c29e8d8c92b714dc190811312f2017c803821f092638cc4ad8e429aab009481e498f8dd646724adc1bb0772256c8fd899a92f3017c80391ea82270c8429b811312f208ac6c18d7d1b0e0bfc4c78d8492f314dc1908113092646ec7148e3304e22f5c6f581bb12f1044e0898d830a6e0c848f18d8b215235f47f68d8f1b0a234c09986d10c02014c4d584fb1b1a))) (q (q (ReplayFast.packedGroup 6 0x19c06b846509663ec42d0843d1e2d46868d08dbea353079c6a5801f044e39c28a8c2cb22a1468624b8f2aa323079c0398d4aa2f701ac7d8517388ca45962f083d8a05b181c00d8103205945462ef81f0a26317843e7465388be194a894c61505e53f1e7e3832a8fa71f4c0a651099d1e181c10450658c0e0124087902d84fa3fc603b8e478a1a08226cac42b1e2d36467d8843d08da20b478b497988720fc222dc1e70836352a0f3cd91005a079c22d8f0700c210fc046812b205a36fa22dc45b1d9225e42ff8d9492f3116c7648d951d66391c4bc805f00b63a3c6df91890d5e21e485449799b2200b44bc9165011925e67238d9103ce3acc2228eeb215225e443c8e8f0d5e015c24982091b7e09a409590649b23116c76481e71d6635e47f88e1d044a08ac10f8e711e3e3a3c12580230c02014c7e787eb0d5e437c6df805b2212103421f808b1b223c1a884c45b1d92087c7478eb31fe23874029822b1e3e18041128e711af2008c1258fcf0fd61abc86f8dbf00b608241398f2b1f6e21ec72391c11e0e42a636884190c59421e5a08f069fe335e422d8ec903ce3acc112822b043e39c478f8e8f0baa092c3008e350fde3edc409887b0da2048431682ad081a10641398f071e56144c8e74e5d809e1ac486f49f9837627e2725c3d91ef618b26cbc05b025602546c74979884a3acc3688b451b2d1fde02d87f18256023222dc1e708b63a3c3fb8f1f08921fc43068e5c8fe325e43f84e358046092c0f7497983ce25e473885df0bc238d24bcc7f704523c7a3f8c45b064a1fc470e831f08b63a3c17f89948fe31fdc78f8eb308b63a3c0f3909b1e0e015c3f88dbf21be1fe47db89791dd608a47388d8d005637840f8802f027a0b04165816309ce3cb26c6c029059207c24bcc7f71e3e079c85890e11e5a378411482cd1fe239c23f8c7f71e3e079c84d8f0708923acc22d8e8f1b1a392c85890e112f20ee47968de10fe20b348944d8d80ae0174759808d001a0064018802d1ce235e412581ef1b1a1faa725ceeb03ce11240958d79090611b42078a9092f301740f387f71e3e112401990b121c202347968de1045204ac1668e4b1ce120f602991088fef3acc22d8e8f03ce18043fb8f0700c210fc4bc8e470c5621e4357883d00a63874734c51323c5391e0f385d30ba238d677590b11e5920f6300820904e639a23fbc41903ce20f477590b11e5a1744222845b1d1e015c3008eb30c5e099c43c887d05fe1abc3f38e1d1c6a4624104805d0fee04046df8269002a04f409580ff1bc235e40dc81a11b330ee40f0483d88b63a3c02b860103ce14846678cd30ba6104c843826705fe387441e805d0fee04f46f0445b83ce088c78f845b081a10fc2228f071dd6362c6cbcd791d661b442ff84931b7e3664898445b84463c7c72381e70a42333c669821b1ce2175485482cb05923cb46f090b1005e139c7758163005604e409e8e1d1b2e17fc2098055210e21ec43c8f870f4a400c1ec83db08b60ffc2b384b50b0a134c896c853106142a61118f1f043639c42ea805f215244b46f050a9843639c475982231e3e175402f8ff31f6e21ec8a886d10c5617fc85451518bf2187431586bd1e55391e72382231e3d391e0f3915121623bac1608e472263086c738511d87720cba723c5d300be44747239130a2a30b0402f83251e5a086c73882ef0bbe088c78f8e47225b44b4898cfa11e0d44b602f8e7104463c7c72391310832421c43d8fb703e2008c896511d8056104c88e81f09c8f079c206843f088a3c1c77590870056391c43d512da2ca35e280fc813229126be156901f0c61249e203861b0db914de062848283cf079c7388f1704523c7c2178eb3124e018429b808b03ce39c41148f1f12f2470436e89ae924f3c5c783892722a244b28b2c12b168145460f382291ce144b678f841d13613fb61ce8f3a924f022c29b41e78a6e3c5c75981e903ce3fb40958d7904c2008c125912d1e0e105c49384471e3e17543688fcf0bfe44be7db887b0c59249e78b85371fda04ac0f482611d6635e41258926a25b016c21d91c11f623acc79586c31e3e1b742178a22a23b3edc43d9086a0e722043184fed83ce36fc7f684931e0e0184816c4971cd13fb621d8e6389263c1a493ce6312d51f8e2a685aa83cf3bac78b842303ce387429b87e5025636fc0dd85a101161f8a3f2ceeb03d23acc6bc826109061d0e125846d12d9079e775853702023c5c759805d0e86249c6bc812b1b7e108c2d08fed1d920ee481687e5103e079c0f2819f0372444c8398de0a22700ac2f090b30592420642187ab03e141ce7a88f9f05820bd4194502d805617847c38fb721660f6c0f88de1098a0b048334fed9dd63c5c2118fed043e3a3a7f6ceb3061636561158f1e83cf0ee40f349279d6600ac2f0824b03de1fcc42087cf08463c5a3a1c0850a6f3c5c75987431e0e42047388537003200cc017802d1dd637846bc8411099a092c83945379e2e1d0c78384171e2e14dc3a18f072102365478f8e7100ba249c2f0902c924f365478f8e71124e444c88e8eeb027a00ac6f090b310861eac0f882c91fd9249e6ca8f1f1ce20b04493512990420cba891c0570c1a430a493c05d011a088c2238e8f1dd6015c3068493005636fc0f889270fd5447602e911d0ff2211c1118e8f00ae18348da51218592) (ReplayFast.packedGroup 6 0x43c2498f070872234a0f9c1e71a96378400e91b51d9236fc022810f00e61eec41087b71f6e48640f983af1fe639c401f913d2105486612181f3075e37840f38d4b04ea3a3c00e8dbf008a043c03987b910263acc13882a883e737840f38d4b04ea3a3c00e8dbf008a07cc2da9213821e01cc3da86af1233437c759490f859207aa0f9cde103ce352c8da8ec9003a36fc022810f00e61ed43dc86af102607cc75986b504ea3a3c6df8173231209c478f82af0db20a9e1dd8f2e83e7079c6a58de1003a09d474791b51d9236fc022810f00e61ed435787b71f0e484c78f8eb304e2437c102860d05fe3c1c70e909b1e2e10c48598eeb087224641168327054e07cc487521383ce352c6f0801d04ea3a3c6df8045021e01cc1a488810c0210cc31751b59bc246d478f92131d6548566cc8dbea3f317d48fc521384ea3a3c0f38d4b003a36fc022810d23121ffc1a4920b886601da8dac1e71a9600746df8045236a042c03951b584ea3a3c0f38d4b044e39c400e8dbf008a1edc3da87b91f0e3edc357881310a23acc086827121be36542da860d1e5a38d478385e51af2482c78b84312369482e0b98611087a190c84b86b524163cba8dac1e71a9600740b990b31dd610e487f8039212e1ad44bc8f2f08ca46462cf84b29b33079c0858d4a968342cc775427596823c7c13a91b49b2b177c168921284eb2d0478f827503ce352c6df8eb3021a05cc30e8045243e39c400f91910f6e1ee47c38fb70fce4544796921b1c3a485490c8eeb05820b242f08de11b2a36640b0521b80d22d0478f81e71a963acc90f8e71003e36fc022810d23221edc7db91511e5a17947c3827502e6187490c82c10592378409e8643081a486c6bc8261049604c4464521ba43600d4911ceeb0913178424452218b2e3d0290fcb41043a3c7a90ac5e724320b241658de11e5a13ac01e921507e536660cf81bb1b3136560f38d4b004213142738d9507b5487637782bea43700d4275801707ea02e40b2521983ce352c00f810d008a01cc3db8fb722a23cb42f281f10bc23bac90a8642a42f0eec19752158872398a7e8c1730c3a079c7e88d4aa42707c4906c7f3069201ca5a0cb411e0e079c6a58dbf1d660434906521180720fba907c6d10c6148360b9861d00da45ac368920c935b10dc4d6427583ce352c6df8eb3021a1ad413a920f1e0e1084906520f82e61874036916b0d6a4836839860f83ce01ec6a545bd8baa38d2161c5f5007e0fd213ac6b503ce352c0868201008a05cc3458ccf19a63c7c320863d0db208741108f2f1ce23b2400f83bb23221edc3dc87bb06923e1c7db88131042454415882af1e5a0914125824904ea35e49068eeb084e17841ed81f107b2131416082c308ce1c4441786e50c9216f4249860ea41b00e44378de105920cba905c3bf055d48263db92079f0e3552902d07300f547ae03b9073869241ca8e6c8130559466e2ff8421003e45862ea906c848319441204fd1881a10848b08f069f2f17542fd86bd225e38d2795cf970357006c022919a82e706ac78f8f2b239a05cc1a4888123d63cac0d58fd11e3d05ce8f581731af2079c6a59203822e01ea900c513086e401a8ffc11700ed47e601f83f2a3ef006c2fd811b0d7641b68368076a3d7079c6a581ab08663c7a8dfc50f0a16157a0b9c1ab1e3e079c6a5843302e51f4e3e981f082e73cac0d58f1f0bf6079c6a581731ce2175475986bd0c5a46ce44091a18692450a869c46507b13e5e1a490d284b3079c8de8d4a82e7468401b825923663c1c0d58f1f03ce352c04a8067002e04e48f5903f03723e5c03c87b50d5e1f548df84f502f205cc70e4f9783ce352c02380491c3a3a3c0bc8f96a3d73cac0d58f1f03ce352c0808eb323cb01ec1a488811fa546fe03380f9081609a431191bea3bb09f48f051db83ce04946a5425983ce352c12c91d5824a476a12cc1e71a9600746f080211dd6007c73891b31e0e17d479584971b7e02540338fbf027e475407c903f075206ac78f86bb003217ec66a8cd10c5a174479684eb05ce1c3c0ff838304b20d728edc1e723b2352a8eacf2b03563c7c0f38d4b00423bac00f8e710d7600746f080190bf604048ea8f2d0ba218b48ecc88123af0d2403d51d58bea13ac17383f5018a07fa8e6c6bd1d6546fe8f08e8e8f4f13943d351bd80ee46de0918eb2a367124479541ab83ce352c7598123035544462f090b2a18700f443741ab9e5606ac2488f06835746840f38d4b0356000402380491c3a3a3c84d8f17086201ec3db91b31f0e3edc77590c303ce352c84d8f170862019c89891b71af2378404a911083573cac75981e71a9606ac6f0801d00e61ed435782851d1e1edc7db91a123663bac86191b78bc236348dac2211d9146ce0338fbc8357468403381e71a9639540d5802122133ef47754e5583ce352c21884271caa3c5a0d5ceb31e56468403381e71a9601dc3db87b50f723e1c357881310a20a1474791091af2025401a81ab002e04f470e51099f6210e477591312187087473841ab82d23cac75982851d1e46840338615012a00d40d58217002e0aec110831d20ee03fa144d10102e90a1630390c2835700d47598f2b23421b0c66a8cd104d20ab41578243075e46cc1dc8ec903560a2488441ab835600d404a8067002e04fc0a7835d050a0c8c19c51b3812a)) (q (ReplayFast.packedGroup 6 0x62c17a819f21c600d47478de1044244820cfc1e71a9600842f0840d061e01dc3db8fb703de090c7c383db098a0f6423287b90fce001c04a80d7033e14e40c3859b0372078a234c1e71a9600842f0840d1f0e0f64233846907b60c3c00380db199e334c09c813d0f4a37843e184c7091e15020dfceeb0dda3c1c0f38d4b00420b0c320840d061e05cc308800719aa087411382591d1e3b243da87b90c1a1abc80187e7107a082410583ff1c3a09a417a84f50d5a395432781b9037e070409183b903ca07842cd87bd1af200dc04a80171eb2113429c84ab093e15dc4db47bd89ea0b0c10e8e8f044e3b24357830f0c1a082c17a883d1c3a06847e08de08ddb079c6a580210586103418781730c22001c033843d10de102c78b87b70f6a13d47c38fb70d5e1f5485e8f2d0dda39c43de8e1d0fca35e42368d9107ae3784262803b05ce04f43878f7702c91f96161821d1d1e079c6a58021061e001c01b8095002e04f40bc8de101fe42cc13485b504111ef616182271d92087474781e71a9600841878007110a0bfc88f83d902ea378423681390076417c6bc46ed83ce352c0108f17081a42f479682c30c8218fc00381730bc244c40f890b307b635e41608de1098a025438880350dda3dbc00b8595027a1472187c1730586184400381e71a96010c0238049009638747478f07043a09d421c8e710816246404a87e48587001c0b981e71a963c7c1878e710586010c0238049009638747478f07043218741458fd11f2a3b2475982f50816472c08087bd00f50b0e1618f071e3e05cc30d800700ce45ac0f38d4b23b63acc731c6d1240921be0f38d4b00ee21bc08c8d7885873c7c0f38d4b0bfe108473180190042007400d8eeb1bc235e41618f1f03ce352c21091d485870c3c73885f51e3e468c79682e709d60b0c0ff80cd02c11ece8db807a8b3b3cb42718eea876b01946c3433d88ba1f0c3d98541067a16741da81e49cc73c7c0f38d4b084209641a488811d66079c6a58421241d39560319155031d0c3e00381e703d20c3c0328230904b175400f87b70f6a3edc3578fcf03e247841b3823710050c3e78f830f1e0e20946bc81e71a96012c2108eb31b7f007c08c90230b7920960f38d4b061e3c1c02581e91e3e001c0b980951d6608c414580f902021b448cd430f83d2001c0b981e70c36019c20588251af2025411a82311b0e0a2c48c830f01fe36662cb81c690df001c04a806702e6186c20581e71a9621bc70e825900923a3c48ccd870516060407f486f83ce352c02391bc904b3c7c0b9861b000e019c8b581e71a96007c0f48eb3023216f411a82310fe6361c1a4831100ee011c70e48038c0201248f0820b05660e3c14088090f890ad630085d50569183e003809501fe06e40f2452b8b221dba26ec00702e6103413a845b1e0d09d603391c082e300dc09b40ab8c0218ba003c2751d1e079c6a58dbf008a001c0558eeb0042485403b87b50d5e246426e800703ce352c6df804501563bac010921500ee1edc7db8f8702e209d474785b50c020f6478f8465044e39c40f782431d6638d46bc80350912005409a80d289d318047f744dd9d92001c0f38d4b1b7e011413a8e8f09d2387417f84dc89d3001c0f38d4b1b7e01140558eeb0042485403b87b50d5e09d474784e91e0e183448c44e983ce352c2748171027a001c6df804501563bac010921500ee1eec42e806b031613d4289852b1e2d13a60f38d4b000e36fc02282751d1e0bd426ed1471d65040e1bb83c4800f36fc0f38d4b021605cc0f38d4b01563bac2168f1f0c221054783840d080613d42158f172136387413a8e8f1b7e011408187b50f9a1f540dd909f000e03941388eb283e705ac3d2410381563bac0f38d4b004236fc0228072815705c413a8e8f03ce352c6df8045199e334c05581031e2e438478f81f31ce2007c13d8d99241509ee2ea801f0c0201143db87b51f6e1abc7e781f11122478410582b306ce09e413d8825100609520f9c171007a040c78b8dbf0bea26b4731410382e236fc0f38d4b03e63c7c0878e55020507ce0f38d4b1b7e10d408581038c1e09d474781e71a9636fc3da86af02063c7c4488eb282071eec42e8171007a36fc0b986110bce39542498f0708720fcc262840309ea14a2055c171007a09d47478dbf03ce352c0f98f1f0c0213a44378f2d0ba202ac78b84351e5502ae0f98f1f02e200f4274886f1e5a174413a8e8f0c02079c6a58dbf0206024427283f307de17d42328e7101561fe426e40ab83ce352c00d87c91f6e02ac0f8819f22130b040b044e9881a13a2843c5c7226d13a613a8e8f03ce352c6df81f31e3e18040d587b50d5e13764438eb283e7421c2f3817121c205cc308803d08720fcc26e81f30a9e3ec4201806b0a3907ce0b885e7007a10e41f984e912f20284242417184ea3a3c0f38d4b1b7e01146f0801d236a3b240b8810100e61edc0708f871c3a07cc2da860d0c023c1c78f806b21363c5c8848b41803a10ac85941f39b7e079c6a5804504ea3a3c6f0801d242505c66f081e71a9609d4747801d1b7e011408780730f6a1abc48c8dbf03ce352c02282751d1e378400e91b51d92043c03980e11c3a1edc7c385b50c1a18047838f1f21363c5c21881f3168103863da87d50d5e1edc17f813b040a03840b841f383e63c7c0f38d4b1b7e) (ReplayFast.packedGroup 6 0x20a625d8144903303b414746778f2219da3f2c7910b6103062ba80c08f8b0dd427b47c3a3da12123dec065002d1ece02d80fe8cef19dc7c447a98cf20314131459d8e6e1c64159859c8df30de427b433187520cc2376c6190e4d1ba634c87628ca305640d9460f905222fa2ced0570ec913de1ce83ca89b313642af44dd8e321d82163c2c7035111762a684ec861f163c187445b86ce159c054814b03510cc6077913286531e3c1d08f92861f14bc2d643078c3e458a162cdb70376384a060c0c103690b0e2f5870d0b9219fa153c39b06623ce212cc4e70e1d095e106828e849315d47c142458aea06d20f3c1e7048a015c02a8cf8848b079c686805319f5079e0238049009637da0f2c049083e183403c901307fd07862f08e348383232c07188c6835b11048dd41a5a2a20b2c7e341a3808a457a0cfcd8d0fda01ea0b9c13d006a38b2049c03502ca065c0d6855e800f05cc00382c3012609d478381a30c1a3a3c1108eb3033e07020d1c25709ba068c22d8173000e024c13a8f07061e0b0c06d81e71a96333c66981a51c3a3acc23481c104423a3c03c87b70f6a3edc357900303de438c1ff8249048a0c1c182816d0f8a1e9422e87a88383001c0f38d4b061e137422d825703463acc2348d79012a07a416181731d9208b4032828b00f203fc07c87b9037204043f387c30772079436c85a31e5d0696759819f82e6001c04982751e0e067c3da86af0ca21edc7db8f8703c2378409e806304ae13740d1845b061e0b0c0f38d4b19aa33442348d79012a00d407f81c1244600d42f38fd90349095e0f08de10346024c2f085df1dd6430c796419f89ba067a0f0c25704b205cc003809304ea3c1c16181e11d920884747860d1d6613740d1845b061e036c0f38d4b199e334c35a812700ee44943db87b50f72122c135826f0d5e204c87182b104960924153813b060a1e943d487c4854f0a9c78b8173000e024c13a8f070586078476482211d1e183426e830f08b6079c6a58eb3024e01dc3da900307fe13d40d18ccf19a60b142f085df0b3a14ea153c007058607847648eb3034609640f38d4b02e6049c35a84dd061e116c03b87b910260ac41258d790fce1ed480182211d1e024c13a8f070c1a449413486d91e5e0cb42cf8e1d00c6183a12cc17305863acc12b86d9077e3cba12bc173000e024c13a8f070586137422d830f0c22079c6a580790f6a1abc32886ad0b82190a0f0c4dd034607a422d8173000e024c18782c30c22079c6a582c900f21edc3dd8fb71042454479681e11e9a0b0c0b986d9054e3aca0f0c32506520bd41da822c834705cc003809304ea3c1c0f38d4b08360b0c73882271d92079c6a584f71bc205cc003809304ea3c1c10e8e8f0c1a3acc22d830f199e334c12c8f550f6a1ee4134826b04de1abc80187e71026438c43983ff05ea0bdc70e84f51caa06e409183b903c207940d081a30f8a201412b84ab056113de0b98007012609d478382c3043a3a3c30682271d92116c18781e71a9613dc775841504b21ed4357900321c621cc1ff82f51c3a13d40318fc089ef00ec0b98007012609d478382c3043a3a3c30682271d9217a422d830f03ce352c66a8cd121c20fcc78b841f04b222947aa87b51c3a09a4357900300c604f487183ff1f7e0bd427a809d1caa0704455445b82e6001c04982751e0e0b0c0f38d4b0032007c010801d003646a47388eeb1bc235e4764821d21c2025422d8e8f1e2e229470e81e380c63d0a0d2c8ab07e5024e049840d033f079c3d98d4a81270b0c04984391e0e001c0f38d4b0f6a1abc0cf801f003a006c8d48e711bc235e4764821d012a3a3c4398e1d00c604f47df419f8586024c21c8f070f6a1abc32887b90fce400c3db8fb708863c5c206830f000e079c6a58ccf19a63acc093819f1d9208841138e8f1ce2183487190a504120ffc17a85850916387427a84f700c639547e081b91bc216840f281e3053206940f5882710322192328c30f000e05cc134828b1d1e119e3068208833f079c6a582c30126110c78b8eb3024e1ee43f387b520061abc21c8f070c82103418781730c22001c35680fd0b9219440cf8e71043a3a3c306887321c60ffc70e82f509ea39540dc83b90b4207920cfc1e70586024c19287bb10421edc7db863f000e05cc66a8cd103d245441168f2d076a0bd41d3819f09d637840dfc2c90655067e388870b056e467a049ceb303ce352c775802105861904206830f02e6184400380db199e334c3768f07033e01940318e8f1c3a18343de87b70f6a3e1c7db86af200621cc871820907fe3b240b6830504d209ac27f82270f4a1ab4738845d0c8a1784438913107b607c437c86e90125067e77586ed1e0e079c6a5802105861904206830f000e05cc6678cd3037e39c42f084691af202540cf8e1d0f7a1edc3da8f871f6e1abc80183d907b607bc0f8856706ce091423387c31d1e183487183ff060e0acc2c284b523711f0e14583b501fa03fc1d390d48f7b103418781e722fa352a0cfc00703ce352c187840d1dd600840df8e710bc211a46bc80950dda3c1c0b9819f123213d4747860d07fe211c4258fb710021efc0f78209053601da234ce350232408a0cfc1bf1ce23bac37681e7089a02842f086ed1e0e079c6a58021081a0c3c161812700ee1edc3da8fb70d5e07bc0f8824508d2)))) (q (q (q (ReplayFast.packedGroup 6 0x101c43d840d0c612a7600c819b033a3efc0938b19085a217c42187bf00f514c60fc91bd13aa2c7430d9013003215740cd854b033a1214365812724263efc01d8b19213e2c0c2ec842707b220fc42884b3080e102c21e85311642167c2668b370db22a72909d1bd024e1b2c80980191fb22c2c2ed920b0fde1fcc4098349055a09a489b81a3160127568de81f92026484c580841b0032043402580770f6e3e1c7db89d51616176c90549d58032066c0ce8fbf13a9484e00c841b23b5482e7ec81ef1615476e025819d033203fc1458b0f23ab183488f506d80961b1c2e784210bfe41b28e5cc6f23762ff28dec46f0aba152c242811904a201c41a2835704c646a28ddc0490c02447a8dbc40d086609d464551b58fe60d2490151a9826e23fa8b8c04b00e5452e20d8431190d3f461ec8a0ba04201da451c19d0332223e14580fe8d2f00cc01884871fb2427c4b641f986ae0d340fc829504d2404c1a28263033a066434b8a0b0032228c35c888f157e00cc0188b191fb22c2c2ec82ad03de286e7db8810911f1ae412882ad102222247db888f20d2286c01f80331599286e56e803117a5228e2ae854b165a2bc41288033090e31dc238808511fd1a5e1ab834d03f20a4414a8269202600644518fd90d2e176c0f787ef1026286c36582ac94370d5c1a68fd10529228e1ab834d03f20a4414a9013033a06644518a0b820203da451c19d03363efc13480191146452c35c8a1b22e2282a8cfcbab189245ae188909894172c6420a8a0a94371ae40ce819b1f7e01dc3db87b91f0e204c50d514b84d22cb463b8251043a32dc363842d135d228e0ce819b1f7e000c451807b0f6e1ee47c387c9102645ac596914b18ed45ae35c8a1b855a09444eacb190bb2427c1ec48a38096103450589d51146324a505c40d11462c724eac6b904a20ab44088889111e319c451c62305e51a5e00c855d0aa6152c2ac8fd916162f9c08c86b911460ab440b8349240601cc206804b13a907e60fc8697068a0d5c1318fd9140f15742a5848508de25b24eac2f31bdd228e2fc86230c2e2f5c5ef804b0b9e1084836488ba2ea01da34bca0b068a0d5c131901303f227547ec854b0aa615742ac88a300322c2c55f85db03de1fac3578697161e012414246978c8e1ae458585db003207bc3f7888b0cce3edc43d87eb0faa45ac59286170442085c84f8b1716160d141a9803d0bce2c0c17485cb05921b9450387a30c061a5c59a8721143545ae2fd862d081a10b4210843516322c74590803d2402401c7ca8b03160e13d417a9115808e4452505c34506ae098c80981f913aa3f645058b0b0bb600cc35c8647003245ac0f74a0b8a9615748098033090e0d141ab826303f2275435c86471fb2282c2ed906922d71fbc445909f0ccd457e13b81070559282e019819d03322f4c2388a0b04ee021407a8b4293ab3f645f38b2d003241a43f9834913aa00cc578855d0aa6152c2ac819d0332068c8aac0ff1f752756596855d0a96121c63b83dd88e225b20fcd013068a0d5c131855d0336065c2a5819d1f7e00ec24381f918ee2cb45c9847104a206844ea41f98a9615740ce819b1f7e121c809834506ae098c35c803b006206740cd8fbf003207e48aa825107ba2b7408c915f17fa09cc3038049055a405c104515f833a066c7df821d18de17ec2198f31111b45d490143dd84a2065c23885d9111e282c4ea8a15111a09cc42083d907ba052c5bc8ac7043a10b45c65155833a066407f849716013f668aa8fd916514556125825117c5451e8a3827704e230428a3c55d0aa6152c2ac8b49227b09cc7dd5137833a066407f512f81fe2d32890cbfd04e22d5288fc19d033203fc7bc826902023fc284fc46f08d62c6282fc20921ba2d8a82bd12f1f9d408e7db887b0c55404e0cd819d002d3f661268b0a9fa304047bc4fc791020d247bbc19d033201ec0d1810101ee2c02384c57906fe1c22335c66b0ce2172a7aac2110c493d3639f864f0abd05fe0bc817f002d14c625b853109dd3d2638087070b953ce611b80df1e7106061d285970302071a7a1c5c70b7e1c4279ec455089a185420547af8f5e216279cc29b139f0e5c34c8f4691e30e940be81c291c7273c47181d111e1273e0ed81d5139d347e20784271a3d3cbe10682929e5b13942404f2b80fe04d2775c3850ea538761cc8e1c9b6f16046db48198b023baa12ac3610532095214bc343067e083c40c4293852e0d2c1494255846e095278bc78b0d463c5a307c4590c1d3c7e2f481fe9e2f0eac3b84f0781863dda3c3c5730b221e1c2d74eeb870a06ca0d8c0c303613ace2b98eb28ecb1a647a487649d9312fc0a24e2d86f21e541e548b38b1a0e6438c8e2c915f08dc071828090a7214c4574763873216343b1474d8b2a3f7a1b5c36b08b61bec3ee88b30e993ace3ca8f889d1f15ac3a54e71862201a47cf4e2d82de1d9470ecf3d0379384e3f0880a9bef15c48a7430f8ade0c3a6f0c0c31f091d36330856b0e9936de1c28f8890d715ac4354d918b1e16ba6bcc5910ee5214e42984d29a970da437d87488cef0cd41e24383870619da686c5710b5502ce05e80b299f7185c3214cf98d1e1d8a059c0b3002d3356062867d0f85334e2a78484999f17b41f948ab8aaa121240dc81b0ec121be062813690cb1e2c2d846778ae619da060c3810181) (ReplayFast.packedGroup 6 0x2c4c2ae854b008200cc612848108da02244d4404182ea30c48098913014a00646168b1315aa063c8ff891100823082489c5d30baa309401f8bcc80831edc7db8f8700323df46208e7120be3094020803b16fa44d461e86eb05c21c42020c019032e2f344898040a0bf006401f803d179a2df40f882c105a21cbc61e4e719f6e3e1c00c84c507b6309401f8bcd1ce207c27bec3491102285e2fe862e93b71d3c1ab834521821c3c0fe825c92231edc7db8f8709a2355461244d1807e00f45e68ff316f9063e0cd8199009601240238c2917ea2e949008513031e0c5c6128c4108da3df2052d013003205d46188b13020e0d5c1a281990b9a17b42f785eb184a09745e68c3d014a2b54020842d09a213141ed88430f7e1eac8a88c21022e01dc0248047122113466188ad5085a2f340cb84d10fe6244e88481f089a3210489840a5987a2f346128345032e152c1a98559005e2df427982f109a20b444ed8a17010a02944894e7189ca138c5be82d1187905d60cd819d02ea005a3d1c04b00f1191632287a294bb417c6144697881e26c21f3c5c50d0d05d61f381070bc615741ab83450a961a5c36a864b02ea2b54018825d14cd05d634b81070bc6192c36a817507ce01c46168c25162640047388a5c8d2f05d461683e7184a2c4c34b8ad5085611b47388b7d14d220b2738c42b003200ec5e6913114d3210c3df920292232e947388bf48d2f0f9c612802f006224420bac3e7184a2c4c1ab834d02ea184430b861518722fd41488c2914d22b54018802f0d2d29a602b819d03321054816912e82eb0f9c6128019020e2c4c1ab834502ea00bc01d8ad504ba2f345348c390236109c24891311852210c84d87bf174a44e60238076a13f10f47ecc491185129a62f1855d0a961b543258a6789021a0a0bac3e7020e178c0ba86d50c9641a4224900114bb01040fa868282eb2df400c8b13187229740188ad502361244614843d02ea08745fa4a5d87ce0104612891196261a5e800846d179a2df41ab8345069a0d4c0ce8199010a088c115829118420ba407a82c9169a042448843e78032041c2f18b1306ae0d142a9834d06a600fc019803d04ba2f3456a8b7d07ce110c34b811b1fb22fd483486430db61dc41108c2105d20f1c1648a5d09c61c3c33a8fd494bb31141a2854b0ea62974533877b14d141a62f186d50c85417e2498b4c9fb301240ba8c290c1a106c249911f169905d6024909b1fca3f345d284f5188204ec54e83090fae05d234bc357069a06740cc86110c2e185461c82911852126489744f9833606640c343e78d2e0f9a0f2c4f903c91a5e2f183e1087230a4248913918710f9e0198ad5185a07e621889b0820f404c0838c3516260f9c61281f9007e2f34129803315aa006483487ef0fe61f2c1a48697186211bc08d8433015a000c03b4697807e00f42218b13186a2f341298b7d068a0d5c131855d0a960d4c2428fd508de138c61e82f105a228520fcc03315aa30b434b840d083e10d40fc469780662b5401f8bcd236a41a21f3c107162630d480985d908e20f9c1298bcd00622b5400c869707b2210c3df803113ab480c56a4697881a10b420a81f983f230c21f3c54b0aba0f442438107162630d4238834506ae098c51541f99f6230a2083d013068a0d5c131855d0a9607e459483e7090e31cc34b8aed00623f6408389d5010e23fe09088fe93ab323c236840f143d041e0fc834506ae098c80983e718e61a5c57680311fb2152c2ae84871652275482f8b63020e470404388ff88da23fa82fc19d033209d404380f693ab07e4809869715da00c45f1834506ae098c1f38c731652331c4ea905f084a32ca82fc1f920261a5c576803117c62ca4663916d13ab3e5c659844113611a5e0fc834506ae098c80983e718e62ca400c869717c600ec4ea8cb3085a417c8b8909f198d45c689b828b2376303284fc6bd0bf62d1282fc1f9068a0d5c131901307ce31cc00c8b290d2e2f8c01d89d5196610b45b192090355275663989d5081a10547d88c8e93ab31cc34b8be313aa1edc3da8f870d5e45c48de8c8f213e06740cc860d110e417a8ded1bd1f9a001c10e8227181a01f462c51bd972231cc653846d105945c6024909f843a30324eac11913aa2a7403b8ca71772012c84d8c8e8d2f04640f087f30692427c6598697191e012c20a8076a13f07843f98349023210b40d580771f2e2d8c0248cc7226e0a2c606469783c21fcc420916d22610f9e5948019007e00cc01e8fd917c62bb45c8811907ce1a5c4ea8ca7153a2ee484f8cb3240601cc2108049191e4804606509f80322a745dc909b22e2323a54ec04700e5275621892028d2f2ca408c87b70f6a1ee47db86af102607bc2de890f0b6a17342ef8cb318b2332c4ea8ca70d2e323c87f82210d6a3034156804921be09a489b8b6293ab15742a584e3090a0fb234bc41f12d50f9e0198aed023200fc5f1801907ce0f9429887b70f6a3edc80181ef03d616f42ef82c11966332c21c8443191e329c88287110dd63342298c40d00f50f760488107015907e61a2835704c6404c0fc853104a215742a583dd090a11bc09091a887bb14c41288197006600bc1ee8b85034224f21eec54b0aba00cc243825107b914c62ae854b0d2e2afa0fcc1f9202600648de89d5163a186c2988b250d8e173c54e920b1f6e)) (q (ReplayFast.packedGroup 6 0x3d2c12e503b8036066c0ce9015002e00ec81d804900ee1edc3da8f870d5e0a1463b8b9308da20b48738caaa07740540ce819b002e00ec30a8bfd16f211b403d87b71f0e20b48728c04a02b006c80a8bfd1792408e0f08f812261405600d804900ee1edc3da8fb70d5e0a145f381e118ed3f1e7de888e9f371b5487f488f814a01040cd819d164a2ba4604888f18de3efc118488f8092046400d846d084e01dc3db87b51f0e1abc1ec85b5110e08244478b5e9f2f066c0cb803b05be05727bed16b17693dde6088c0119db12645a44ce9852244da672c01b00422c625cec3b9077e318a5aecf9b0d0126de00f801b161526d6357888716bd26a602590152209229e30886a88dff2b842098adc814b041c453864b014a1034020835703360d141a98559033a24442f68fbf04ba26a455f8acd0496008c2de8419085e1fbc5708ae50f96186c13a918f158614441ee84650b960fb434386ff0de526a621980a4914f02940cd819d114e3efc488c433084a2b72453c0a5008206740cc8433157e2bc456686bd049616f409087ef1026457c1568ac304d204dc07a488ba04616f2423ccab230a31aa411c6af112105d623290f4814b01044238175020e049c0528b210da2222c4538b0b0baa007c4888349110218b42fc85fd22f2208a4c7c44f1361223e1349136814b010444786d1033a066c00b855d0a963efc24080a5032e24964db894b03ea02a44b7488f8082211c0938175111e2e744928b5d0da226a2492c041108e223c5ce817517b61b4467280410da205d45ed8847024e223c5ce80a5136a1edc7c38d5517a610dc49282750261223e00d819d033217fc0258dbf19d10296020884702ea041c0ce81990d6a049c4c7801b014a223c5ce85ff00962234674c49109262f9c5a1911f01fe0a2c5e44b9d8c4e15742a9854b0ab237bc6df8f97009201140238c9318022d645d78d87062208d2534cc67111a2f4a447c01b0c4e066c0ce81991f7e29a46338491092631dc5aa888f239502964238107008205d44c7819b033a02945ae8bdb1f7e31ac534ca691aa92d766df8f97009201146558c0511462d72052c107008205d4423898f024e1ad44d48b9d014a33965f385fb168a2f4c21b89b093ab028c3d040a5820e01044238175131e2e7435a81271352066c0ce8fbf19ca31dc7e9801b10f622047c38349153a02944ea4ce599ca481c43d4ce5a30a477c2fc85fd22f233725cec6b5024e41cc4da49d5833606745ce8fbf1aaa2eaa4dac01b035601dc0248047014a2e844518b3c9353092c2de8dbf0fde01140238813055a09a405291371679263e09386b51642222c4538b0b003e24441a488810d6a18c2488c077008e2442453c88b033606742f78fbf002e2c6400c803b1606229c54e8911814a2c1a453c7b706923e1c4409135230a477c5988b2d0bfa18043258b35161e1bac817488b8336067458e88a70bfe012c7df8b190042222c8ef48a796162c74446c04b2335211e4238add02ea2b9455f80410da22232449c6d70c324602446c5d31aaa3e1c43d86290bf217f42ff8af922f22b82423cabf0082066c0ce88468b6f14448d341758082066c0ce81750b6e2afc56e88479f7e2b342de8fb710f6483a2dbc041020e211c58c888d0c623f4c35a86cf18ee320c32592030f6a400c44d889318ce186c20591810d5213d463f87590bfa16dc50b48938bfe4414449818f18fe31ec27a898e908f01040cd819d1f7e211c585801f1f8e483a423d203069222049074823966a2fb46df8f970092011466e8c1911462db20bac04102ea041a397c72f0c3a186460c472f99ba1884608418f80960ffa0bac5d30336065c0ba862f114221ec4408f871f6e0d242688abf158e00940f083db217a2b342628af500760b9c0b241758bf217ec2fe81750f6e21ec0c784d10c62192c57c86b50d9e40ec57e4175833606747c38fb7106605d431888810692134455f8ac703c22b3401d801689a300849018f76831f2bc49018b2c82eb18042fe85fb0bf2174c35a86cf02ea2bc457c918115f905d601090eb07b20f6c23284c502ea3364672918119d105d62f5817519ba45dc67641758bd61bac4118ce1183a029e325902e8083041c5898175186201040538c21031e2b5400d843524061edc1a48f871f6e22042688c250ba642f47f78a17187a17e42fd8c410bd61bac8d68c3889a3066c0ce84d1002d063e0c7817518620104133c42f1361063e0cd819d0112005a053c04102ea30c40cd8199014e061417a8311062a2fd46209013108e244c1338a17009221ec56a8f87031d029e809804102ea30c45898107014e2fd43978847886a10a456a803318491cbe3008913162618bc43d88811f0e0d240c789d4814f087c0538c290c4630c44898019174a14842a9855915aa10d44238c250e5e1474205472f8432480c5e687b71f0e3edc85e83db03e230f426282c10bd61cba423c047086a244c00c8553069a00fc01e8bcd16fa04ec8ca87b706921f447db888103e20b4461e8a1718821bac189907f216a1ca43258770814f00645d285211862065c2a9855907ee17fc20e84fb065a015428d884710963e1c3df818f15aa229c4a3807508a20f8405389b4831f00cc0178c2510662df2020c1751862404c020818f08662b520c7c033084a3092052c19b0332144c0c34041a026) (ReplayFast.packedGroup 6 0x476c58041eb8096041c2f18357068a07a400f825d00ee1edc7c391651632124459686d505f244ea0adc041014a002405181070aba0d5c1a2854b00360f5c0f488df04ba056c2408c672276091a0adc15b07ae0d141ab81e904ba25b40cd819d002e0d141ab81e904ba010400d81270012065c01e83e107d623f44e98a2102620f745c4814b00f61fb40f543dd803606740cc804b092211a403b85b50f6e3edc0f580ff223e052c5bc8b93041a361a1ebc041014a002405181070aba0d5c1a285530a9615641ee825d1bde178c24883d687bb056c00d8041024e041c0528009014615740cd854b033a3efc2408495043a300402480770f6e1ed43e486af07ba0a142464495809615742a5819d03363efc240815b0036010409380a50012028c083807709221edc3e483dd091b08740cd819d05123d2c89d42898aba0d5c2a9834d0a9615640ce819905224552123c49118ed07f62488c5a82b7056c3da86af0f6e01041258243020e029400480a30bc607f4123849105120f5e5f382fd8daa44ec80082f98c22066c0ce801707c2190a144c4911f0e090c00d855d0336154c2a58559033a3efc240913b18ee0f642da84931f76447c10e8c10848f092c121855d0336152c0ce8bd71f7e120489d8c93050a087460041fd8082029400480a300960124600821d17ad056e8a180408293006c8be40a38aba066c0cb854b033a2c945748c8b0036049c20d804b02b607f41258bdf1f7e12042278c6f13c2028c00b803b171a40e47c387a502920f5a0fecb2515d2322c093815b0096106c00d855d0336065c2a5819d048e2f7c7df8481089e31bc4f08a1f002e00ec0fe8b8d14be052c03a902107ad091e0ad804b0836006c0ce8199092201dc2348cb70f6e16d43e483dd16be447c07f828b1811056e025841b0036066c0ce819908da31bc7df8bdf049601dc3dc8813092612848ab8b5e80130294020810706ae066c1a2819d0a1a005c00c815b164a2ba40938009196e1b0c12385ed1f7e00f412e8bdf171a092c14482f905fa328c8a187b70f723edc409890f055a31541348f9505ea0c441898bb5197e13f48cc42fd886e25aa17cc465033a066c00b803d171a3efc5ef834506a6103421884af200e0fb465184e30a5e32ec17882d114310a26592819d03363efc5ef824b002e00f45c6812700320be42188ca324022ed41448a9c85f32c940ce819b1f7e2f7c1258017007a2e34093801922860a263db87c9034202ba123c041014a056c0048cb715d2049c55c8b25033a066c28680170032188c0c88c6f084e11b446f8bdf00762e34480824f048e1f545da8047051201d43db8f8704320f5c62a84cf098e125424682fd05f246e23eac19d0336005c00c8b2511be2f7c01d8b8d08da109c31191430f6e3e1c416917f19450a26023813b00ea1ed43ea828892030104052815b164a2ba4637846d033a066c00b801911be2f7c447855d0a9612044b6488f833a066c7a54009808202940ad8ae9164a06740cd850d002e0064083855d0a9600242408c6f08da237c5ef864b0bde0d141a6821903ea1a0c62a86d7111e330a46fc42720450026083864b014a056c592819d0336143400b862300820d5c1a2854b0bda3efc817825d17be092c00486830d0e1b5c0b38cc30aa6152c1a985590de63f9c1f68437194616a42cf8a30801300f45c68ae9024e2c9400c819708ca0f841f5827502622d7c48088df008a02441ee81490011056e286810706ae0d142f1815b0c961b5410e825d0d0643fc800415b8a1a08848b6815a89a310c42138c6a82b73ec43208041148e049c7d8843d0aba152c7de84810a1a0d142a9834d02b60f1c2d484d1124a316c6248c6318a211b4361859f1541249603d89250d861b4c67049258f72204c3db8fb7032e24941dd8c8303c208745f8492593ba29f405482b089a3152c2a985a9165a2c5c5908b370d860eec2cf8a8682b7291c7d8843d0aba152c7de8481033a066c00b80190082041c2ac892516322c8426887b71f0e42f4598874f13b60b0c0ad84ee924b01045238fb1087a15742a58fbd090206740cd850d002e0064083819714ce31dc62486c322861edc7db892506ae0d1412e8bd30d0a45443a78c7a94cf01041ab834508da299c65586c3043a09745ed824b1451299e236801900822a8c36184d10f6e3e1c898882d17ce00ec5c94a478aba152c7de8481020e010455f8af115ba1b0c2368a471545293e12e8684948f2b641a2834d0db62bf4447c3c7077629fa286c88f22da223c2ae819b0a9606742868a471f7e120481d4a47820e223c28686d50c96178c2ae8357068a152c12e8f9b14cd14362868ad1157e223c020835703360d141a6819d05222bc413986c3148e3efc21c825d159a092c5044a47957e15742a5848115ba11b45238641149d14360208127111e041c2f1855d06ae066c1a2854b033a3f1c5878049221214342408ce500ee1ed4357828520be2cb2286d1091f8e2c3c0248041024e066c0ce8fbf21ea26dc59680770a1a0a12884cfc7161e0104093819b033a109c58c8fbf21ea26dc83f8b2c9f8f223c8b68fc6a1eb223c7cd8106a1cb109c5fe507f809245741425073884e31da81dc1070bc60d5c0cd8345033a417a7e3c041024e223c08385e30aba0d5c0cd83450a9606747e384812076417e32586d50d06))) (q (q (ReplayFast.packedGroup 6 0x121420d8433084e323c6598c730bce25e40058106821302440848045181a1e845dc801b03561ed40b5827118691e86606801b008a24bc0d587b70f6a3e1c2498c8f0f9e1abc10582f50f411f3e2da86010c1632cc668916908721f3c639492f883610cc2188c8f1966426c65347a1833606642498c8f00d606120b5c7cd0d5e0814072816b0f4124a6219860122c1249613889089243016c083490180ce44da47fc41b236d23f600580fe91ef37cc1ec48ef8b9e18b22b6c06501fd0dbe2b6836f0e9523b60b787191785239e0cc813701f5239643488e3892e23862498c929117125c59648698aba154c2a585591f7612445ac4845892e30e2372c1970332028c3a386e4905f2d2424b8c108e8f168c62246e591ce07740e788f6814706640cb80a28c93066c0cb90ce8917180444543d78b7a0dc650d82ac849f0eec59b41a7981a2ee46478c590c1a106c86d412d95aa0d141ab812d04c62afc5768251140d04b656a824f025a1b0c578412d8c96069c308824f0d6a178c004812d1586018c564806515a2019c57080a506ae0d142a58371044e09743408643081a21dc57c83b7a302059a1b8c64b0c22178c0328ad521e208b417e824300c62b240338ae100ca2b4456c88730ff6204c17f8353069a0c640cb819904d203b415488e1039e23ba17ec64b0b96002c1a2854b06a6156434081ff1e921d4c8c086f2849f069c004812d1586019c570806515a218340318ac9157e2b5405280430aa60d341a9855905fa092c566822715b20c6417f83710daa093c572851b09f629d21b8cad115aa0d5c1a68af1052209cc8928a3d07761b6c57e42fd834e00240968ac300c62b240328ad100ce2b8456a80a50086154c2ac82cf15e2184436a864b049e2b9428d84fb125e03b4878424f834e07ac206824e859f09cc8ac8284849f069c004812d1586018c564806515a2019c5708abf014a15742a5887709222be457886130daa192c4348add090211b449480ed0d59069e004812d1586019c570806515a218340318ac915662afc56a80a50086064457482fd04de09cc1358af10da2106443b8b4515f22b7430c83d70caa192c2f690b50b962bd437285d1215221ec43c887d1f6e21c435790030b7a21cc87183ff159a2b6417a8305091613d47cb8649108a2b1c4178afd049e069c16783b70e8e0dc21ebcad5157e02942ae8357068a152c1318aed090a094423791a885fb2b0c0328ad115aa2ba40338ae10c1a018c02182090ff21fec3578f87102621e417e8aed04660f5c07688e30c1a42a42488d550ba22bc456e8af50c96186485a48e395922b445708553069a0d4c2ac8af90646147c281830914750f5e561806515a2010c0338ae10c1a08243fd881305fa2bb43fc8fb70b7a2b342f7800b032e0f5c12181ff05be23ac56343d795860194568804300ce2b8430682090ff6204c36882ac825b00242498ae100d62b2456a806d15a209c41a680db06ae0a3c09642fd84a21b1c156412d81b602940cc812d037623b20adc0a5025a232a052c009014a2c4c08b810515aa016c5a640a5824604740888abf00b62c02051c8e3123901060518041082610a464340a398ce31bc20e8c6a8083322c2088ca2801315742a580090146056c240804106ae066c1a28197033a0f5c09082230436097400b808501120bf44728425014a2322472cc6f17be092c47f488f8832109463343d78012028c0ad8b1904462c9421283d68a1b005c0448406848f091c63340a5814a2c62051c0a30a1a3de23f6c43b04e9143628680088f9315742a9854b0ab22c741258dee8a1b021480940a386ae028c0048041020e0d3414787c90a1a451c3ea87ed102e16f43f9884102b63554890481796be09c460447ed979209c45a147d58c9643e2286c0410f9204841a68357051e143400447c9869a0d5c147800900822c3c580811504e214360cd819d002e15742a5803309020214484849d0112241a267c4931601131e2498b42895f124c5aa43dd881e31ba1ebd013011226c217ec92111ca02a447e415b833606740ad42f986ae0d34674415b8066005a052c24b17a5028e00480312025002617e84af02b6010405280090146041c24e83dd098e11b458e82f907ad131e633804b0922124c63b8b550c961b5430886ad051647545fe43dd82b60bf425784a1093a01040938465014a002405181070aba0d5c0cd83450aa6152c2ac819d1f7e097489d83d7098e37bc649824b07ba468440b44c78aba154c2a58559033a0664025849109262f9c7dd824b01fe01dc134916e87af0f5c58e44af833606744db8fbf19c90bf60ad84650082029400480a3020e0d5c0cd8345033a2afc570846d15ba3efc12e913b0919056e0838041014a0024051855d0336152c0ce815b05fa2b347df8481095e1252056c7c9015912be447913a85fb056c17e4495891a2b8217ec00915c20bf4246c49115e10bf61a2835703d209740208107014a002405185e305f907ae2f1848c82b7041c02080a50012028c2f1855d0336154c2a58559033a049c0ad840d0836109c58e8c671f7e37bc12581eb07ba324c246c6d51fed0f760ce81990d86457c15690dd16b107ae00d8811102e1f241a480ad000601ca0adc041024e029400480a302b607ac58e43d789222cb20f5c19b033a07ac5858fbf19ca124459682f98926) (ReplayFast.packedGroup 6 0x18347f848e98012010c0528071032e29fc8f08bf5161e2e846df86d100362f24474807704661ed43dc8f9710262de4156813b13a929fe05291d70ffd239e070800903561b5c47380ed0aa6152c2d789d294fb29d400d8a7d083630245da8877197d29f621091ea94eb2c945838b0f166a108443b48e78356078603888e6835705ac0f08c8b03562d624cfc4cf08d2059a267c553069a0d4c2ac86f30e9e1dba0d5cb1d086606ac1a48881241e30a20f0c1e102d6002402180a511c610844cf84cf003601dc3da8349200622042498869008601a459e90a716da2d342ff80e10bde192c8178a752151267e4cf801b099d267e038800900de17fc2108043014a066403b87b50d5e400c1ff84f509262d244cf90e294cf174c1ec48e389262d7a234c64b0ece1b5c35541e182d6002402180a506ae0d344db8a6700ee1edc7db846903c2083c14744c78da22232234cc8b18521f247e78bd683c300240388231042a0294021816b14ce07842348a5f111a238c6df86bd165911a6070864b0d5a1ad444684c683c300240388231042a01a40528043136e03840b58a6700ee1ed480187b71f6e30c45ef8b2516be2ed40f084690932429c63785df196e32fc4adc95b1975299e20d84331915297e5a1849917cd05ae004807100da05ac11848238c0e0a14104827d16991f3e6048c11230a2ff20b5c071001201b4033806b008602940988a5f0f9e05ac2198b5e82d710cc5928bb51812205c00d809102d61ed454e47cf80ce01ac036804310462c945da8b5f1812205c3e7482380da019c533882316922d9c580801b20fd208e03d84970f6a208c6084a6781c2192c2f7861b0b96019c035806d00861b445338b49167a2c04300801b00ee1ed41a486af110242ac3168b6d14eb17443758b6a94cf01ac036819900f61ed4357918911f22e8252fc34d0012019c1ab806d051e01ac0708bf5169a30c45898ba50c02006c2199065035630e43db87b50692192c30d8f870d5e22046aa90ab184a310485a8c3d0ba218b435a86cd0d561d9c6224a479fb230e2518c035025d28867d08ad0943300240168016940f00244f0c02d20250f761ee8c8a93bb002c016800893b741247fe88c493a706640cb88d5a08e23524b6c3450a961a1434185eb0ea525ae030805b11c7238c5a6492f8c321ab2412c00900b6018452e47d38bbe0b443e947cf803606ac048816b0f6914363058f64834709c417f91450345041e35881ee81c314345b187cf104a041c594803901c2018480940e18a1a03840838b2906ae0d1412f8135034d24860cd819d00da005a46fc439212d2096070854b0aba11fc28681071652209409a8357068a065c0ce802d04be035a412c54b0aba11fc639850d16c603845f181071652069c8228243005a2bb40878427008a1e862f0802b2049143661a819b033a143403380170a1a019c0708be3020e2ca41ab834504be069c0958aed003e040401c803518e62e4421385e1136201ec3db83491f0e22045a08ca7087a32cc8b89185198d14360708be3020e2ca41ab834504be069c0958aed0202066c0ce8c8f083626c42868c0d00ca005c01c803518e6113c5c885e1033e088462c450d820e2ca41ab80e1068a097c0d3812b15da106c4d88be3003e04042ae81970a96067402b860d223e01dc00587b50692035c3579003110211fc49082b51965069e2ae81970a96067406a80cf007211fa070c1071652066c0ce8037002e038446f8bb881c314346478825186a016c57687a1181a143464780e1024e21dc668807b13621e84606850d191e03842488cc70c32069c30680430f6a0d2435790031102082c1ff892105ea13d46598fb50da218b42e88cca834f143402180e10f42041c59480370aba152c23f90450202237c03f8aed034e26c4113844e91bf14346478063104b124c5b1450d808603843d08c0d00c2019c0358aed16c62ee4087850d18e6008461a8271061601dc65987b50d5e081417f822718b11436035806700c22bb40218b63021e2ee407087a1181a041c59480370a1a32cc30090db18b230d413888910da21fec3ff881306920ab403b8243003a420c16f8b908a1b2ee45b18c0d06ae0d341a98439044e30d41478c59063209c417f8a3881c31e84606850d00862094576841b0866109c218892f191e32cc6398ca71772019c8708b631722043c00e8227153a038462c48258a1a01846478419045232ca3d0c50d00ca01b43e78b628a1b041c5948109806e404a083c0a102122d8c3d0896b104a1434576811b02122d8c05088df1966041c024820100ce018c11381a691bf1434576811b0036012403b87b520061abc3db8f87104a04245b1819b033a06643008d55041631cc7df806700c6323c5dc83ff02de258a412c50d15da006c08d8109157606445f188df196610cc2ea896d181a01248fb80771b7e20924b6c10916c60284032810691bf04245b180a111be25ae60680650011237e5f188df18e625ac3d0c50d15da02843d0496b8a1a2bb4024801b023604245b180770f6a1abc80189b11243066421c8443191e329c30690e3214a0ffc10482f5177213d41348e5491bf1434576801b11be30d2286c10916c602844904109833606740848aed092e124c6638c8f0c360184286410981420424004806d0f9f124c6474109814204243d0c55d0a96)) (q (ReplayFast.packedGroup 6 0x131465d82c101aa17ac388870f0b921d3c341806d00e21b842dbc8a30269138613d898e865b09ec63785e10042065c0ce812700ee1e843db82431f0e434c06b427b81c2066c0cb819d0bda00e423e82db07ea035c822824304b604045ef801f04f6302449080171916010c032806900ee2d7c5da87b70f6a3edc80181ef0932429c2ef8cb7197e1cbc4ad427b803e0404038804900ee1edc3da8fb70d5e07bc2da85df110e082465d8b5f04d2138c4808452835706ac0b5832d09c2002c01c8035006e09ec38d87470da21f3c45188030ba647648c291df17ce2e4c2fe819f19ba316c189905b04d216dc41f884310261eac15781f1075e3eca2dbd185226a20cc66c85b7108d200e0cc8bd3170a175463b85fb0c5a21ec4408fb706923fcc54e919e8f9f1b4400580390e3600dc01a80e110062f4c5c28b550baa011403b87b706923edc44081f10c5a0b442fe85fb18f631fc3e78c7690071b44005871b006e00d403880e1032e22447fa8465026a0354121807b0f6e0d247db88811f9e46148ef8b750bfa44d440148918332210c7c387bf10f601dc8ef8045008e17f459e8b6d062e4262401cbe717da2fac3e7c64b0dd617ac817474789c2244c0b58037179a00e4612832d00161c6c01a8b7d00e203840cb85530a9626c422a807b0f6e3e1c7db8e7107b644d40f88c3d0582052c387874f0e8e16bc4f5471b83320404093810f207e2d3213dc4e1001609ec0808127021e3e9213dc07b02d6138401b803500720cb40d580a10692220438d87cf009209ea3e7c34911021edc7c380e117ea2ff43e78b790da2192c30d913523be30542fe85eb18320ad637585ca84f717543db8fb703e23f3c1b3834911021ed43578191056a24a48f08ab70d7608dc13d88028e372f4c5e68bc90ba61b44300862c89c30cb40d5816b01c2066c0ce892109c2119423e88e7135e23fc03b87b70f6a3e1c35788e91fea2ff4448801700ce1c6a4d7c16b065a138447381ab124226bc53448e781c2065c0ce8101024e033c4738f8111d129a647f8076935f038423e84650f6e0d247c3888111d23fd415a8bfc91ff066c0ce863289c306ac196816b0336065c0ce80d7208a090c08084e11f9e1fcc1a480770c67010c00b44e1a08a0404070819d032e035c12d8921179a2f2436880490c0201dc3da83490d5e220444891e123be1382196c1ab02d601c40708197033a0064010801f003a192449081270da20cb423e80d70486096c5e48633135e138638d826912010cb65e98b850bde096c0ff82df046506ae0b5807101c206ac32584e111fe0064010801f003a0cb40cb819d01ae096c5e98b750bda0b6c1fa84e508a523fe47f812714d21edc03d4a699f6e263c093807101c215740cb85530a9615640ce85ed08fa0b6c1fa80d708a6138c121825b1f9e37bc5f5804b0bfe174403b91752151263e038898e91ff0384325800b007200dc47f8a6908ca02fc53a8f8714ce319c5e98127098d23fe01b8039001615742a9854b0ab2090c05e8a751f6e3f3c6f78bd3024623fa53aca750f6e45f253ac19d0332012c024804518022d6414580f494d300dc01a8039032e066406a810114d21edc03b804b0092011c6338b8917ae30045d785d3033e45ac6264a6981c23edc53a8b8514d22f4c35a85d503e21a0c16885eb18f529d67db8f8701c2174c1ed84c511fe2e245eb913503e2325c16085eb00f61c4434183490dd61ad44408c9b0bfa477a47fc04b00ee0d2444088fe89c303840cb819d1852012c2ff84e10c9201dc3db83491f0e3edc44088e711d2035c01c8035122630945be862d07b644d435a84c5187a43044b648e988ca11f47fa8c2491cf0384121825b1f9e2f32324c197033a1922270c0e1032e067408084e100320084068847d1849138608080e1032e067427080d1019e119423e824304b630947fa8bcd10861eac7e744e1807230942ff84e1095a477a0d5c1ab024e291a0d5c16b0356291c47488e7192617ec35e8a7523b2461253ac0e1033606746338039002e0a24021916091cf03840cb819d009601dc3db83491f6e22042488a7511fe31dc473847d1f9e29f612180d691ff17fc47f4a758bfe00e463b88ff8ba642a2474c0e10336067400c8021003e239c14484990f7a1c6a144c55d032e154c2a58559033a37bc1448c6691cf065c0ce8c7705122f9a38dc197033a2d541448b428c93006432441ab8356291a324c021003e30945e6828988fa096c06b42478092002c00c911e835706ac024816b014206441238abd0c92002c00c803700ee2f9c13d82888c93091c649807101c2065c0ce86d1111a2f9c12d80d7065b26c423e844e848f01240708197033a1af4142871b059e1ffc2e98243069201dc00c80d708fa091a0d5cc01092230420b5c1ab02d607860048357069a019414881e082d7239c070864b001206ac031806502d623fc474832d191630245da8877125e32fa196c16b035623fc00480630086002c0528a750ffe0d24424807719ca006c00e8b1d160e2c0c32485ff065a2c8253ac16b0356239c47f88e901c2192c004806300ca24bc53a8c01175e42ac64d4a75801206ac03180650086029453a8a7d003601dc3da90030da227565d290a7188123a6004806300ca010c13480ed11d2322c6008a7f23c123a60048043014a23a45928c090036) (q (ReplayFast.packedGroup 6 0x192c36a8357069a3fec30886d50c963fe400441e183c212662ae85530a96156424884931f750cb6302860d18210b0e1fb8f77228e119a0fec2c3017a07f4614841b02d60cb42218c250042126430986492025126624c816b065a110c612802103fa30a420d84f9148e03842f183450a96192c36a91810b96059c375867f0d0230f4232824304b617745e6868387b23e040f744f983fa291c0fe8c290096038420d832d02d6110c61280210c9213e432586d509261ab41458b4c89f33104304819b03322fd443b8ba509f213d41ff818510960bd440090e28c933104324810f169a01940318bf510ee2e92324c04b00ee1ed42499003169a018c4ea449982d60cb42218c25004203840fe8c290836012c2f1855d06ae0d142a580a51626120403b909f08da1edc3da8c391f0e1abc325861122760f642e5825d0bba089c10e8c3d18422fd4375807d18810cb607081fd1852106c0b585e300e20d142a9854b185a11341968009014a2c4c00d8491135230e4620864b0daa18442e5918102ce16a433f83df09261ab43548b4d0e3e03b4496432d81c202f40fe8c290836012c0b585e300e2065c0ce864908fa035c822824304b604045e6807713521edc3da8c411f6e400c30981ef0b6a177c85283ff187a2e947ec84f50dd630e47e5864b205e08b2161c1fd185209ee20d89b083fb09ec20681fd00ce2d340b580e103d6211213dc1fd00ce2d341a680bd12420d5c1478bf5009205ac30a80e105862c4c816827a858707f41a680bd12420d5c033828f17ea01240b5861501c2192403c87b50d5e208c13dd103187107f605e9012833f119453e40bd8016002401c80bd184a109c0058009006a02f45be8037179a00e4612801902d6067c614827b0442308488981fd185a011c84d8ba484f702f40cf8c290016002401c8c25006e2f342f0803516fa00640b580e117ea01240d58c3920ca2d347bc810100ee1edc4d88f87087a2d0461641ab8c2a002c00485e30c961b5438d419f8016002401a80bd16fa00dc5e68039184a0064070816b0bc6012c0fe8c2104421d1c61c82f909322d3205ec00b001200dc01a8039003205ac0d5832d04f60b0c05e8221033e012c3418803105a07f452f482d98ee12645aa48038016002401a8b9309322cea341cc5b09322d420fec4e121421fca0cfcc6717122f5c5ac8c4d0bc204340cf40bd80160024038803903560b0c05e844d136102f60b581ab065a09ec161800b001206740cc8f7901fe02f405f81fd0c8226c20fec61701c2178c34186850b92190c1068221068a40dc4018197033207f43c389490f9e065c0cc879f83ba075c49d41fd83360664394879f0a66061441683b903fa3132416c199131a25644d388ed1339200e0cb85530a9606642d78b9d12921f3e4ac81d1128909ee0b5832d0c2e002c00480e10bc6192c36a827b205d0cb619681ab00160024070816b0bc61d1c0058c0118220be4676432d8356002c00480e102d6178c161832d0e8f192c36a86110e37172c13dc27b09a3192c1dbc3450a961aa41db84ce865b080400c800b05f221a4024810d00ee1ed4357828511c10b0e00580090072091e213841b18cd06ae005800902d606ac87380490c2a00dc01a80390032002c07085e309a2091c1618b75024e01dc3d087b70f6a090c7c386af22ca0a14232913b17250b0e01c84d1009200dc00c80e1232a1edc3da8f870d5e0a1409382c316820f645ed8cab08ca1e84121913a858700dc07085b50bc208245f382690bc60d142a5864b0daa172c355899f04f719fc0658680848f134402480e1170a2f4c093919520fe36543da8c7718f61abc32585cb0dd631fc3058887223e2d520d5c12702d6002c00480370356091c13d803900320cb4110871b00f61edc3dd8f871f6e20841618c4922222f42161c00b001200e401a8037068a0d4c17485590a9613bc00c80e10e8e2f4c2669135105a2fac23287cf0db61d3c16147cf868a154c1a6854b078e16a45f883bb0b3e2a023a3c0e1059213844879151048631ec397921719051cbe36d90c08e3731ac5ed8c510bc2067a270c5e11b190cb60b5800b001206ac1238035065a08845c0432d8016002401b803516ea00e45c285e1003205ac070807b0f6e1ee47c38fb7102645940f78465048644ec0058009006a2e4c361832d092e2cea196c19d033203fc134914884f7002c8734247835605ac0058009006e00d401c801917fa2de45e485e1024e01ec3db8f872166301421e89b08357002c8b6816b80e203840b581ab081a0b6c48881ab02d6038420682db084e31ba0d5c16b035630c413d8c6f00421384604871b19160cb4091860d009201dc12389b50f690cb60d584e1181201240b58c3104f631bc010807101c2049c196807717be1edc2f7825b03fe3e1c11982df05c22e3489a8cba8e3706ac2708c09009205ac618827b18de00840708197033a1c6c0058067024e0cb45af807717be1edc3da825b1f0e1abc06b90df08ca47c238dc1ab02d6066c0ce871b17be00dc00b471b89c201c40f4823089c306ac0b58c3104f631bc0cc84e1124201b401a8037171a2f7c2f0872f033e1c6c62a80471ef91cbe080810d1ef22d7a38dc1ab02d630c413d8c6f09c2248401b8bdf0bc200d45c6802101c2065c03b87a10f6e090c7c38fb707b20f6c89a81f108ca) (ReplayFast.packedGroup 6 0x2b3401585e10c2e10342f18ad9026205ac3a7816d10861eac0ad84e104862b1c273872e82db00ac2f0916507b6119426290be82d72b6456a8345069a0f1c57e86d307762a22098cad915f22b341a9855915ea1bcc37391510fd619142e540a381c2178c0518cfb014603842f18ff7026105960528357068a23ec114825c826304c40b2807f02cf0d5c1a6829102cd0596048849482b700ac2f081ee8263024409840a38146184c07086d50db6024409884950aa6152c2ac805d0a3e16bc29e40a381c21b5404880a3026300244f084948147038436a80910016028c05e807f092902f60cb819d019e19e406840a381c21b541a6855d01220d5c2a580a5025a016c02f828f0146209424091472056241c24e890881470d3402f805d00161b542a986db0ee2178c1a283530ab242c480589850cd61bcc03f822b06320f1c395852f01462e74372409181c20d5c0cd834d033a01c40b580bd012210340ad81650c2e05b412382db002e019414a813102cd05b6206906882cb03840b58091081a07ac048815b22960384048815b02ca0d5c1a68291081a07f40b58071048e0b6c8708009014a010c0b3813100c606443ff834902da006c00e8b0283230a1420d8c0082db106c54e8bae82cf066407d88e482cb106c649415b83fa02f40b580e106ae0d3449081650012019c147816d228e0d341ab828f00e2056a0b2c1fd024e02f40cd819d02ca019c00b416581c202f4490816b06ae0d34147816d0122103407082db02ca00845aa849718ed059605e892103fa024420680e105b6439483f9072812305940fe80bd02d6066c0ce809102ce049c0f0821d17ae007c0d18c930d8607a40c88c6683d303840cd8197033a11f400b80d700860194121807716b21ee413b91cc8347059c0b280e102d602440f0821d17ae185c0fe80bd0bc6192c36a81a3024e066c0ce81918c6606420f0c1fd02ca059c0938091017a03840b585e3032e0674600804903c207a412d8289044e035c0108c4d08ca01dc3db87b51f0e1abc1ec828500fa17746498c9b192e192c30882b483c3059c0b28c01009207f40938091017a03840b585e317ae007c03b87b50d5e0a14649864b0daa18440c881a398ce11f4154867e833f0d5c1a68ffa8323007c03b87b71f0e065c0ce87a1033e45920b3c0bd0336067400b809102d6038488580bd124207f41ab8197069a0674021806b00ce049c147816d228e059c12d822701ae11940c8802100ee1edc3da8f870d5e0f642da8209105d06465d58bfd18ee312430390da82db18548814167824e059c0cb819d17ce31dc00f87a100ee090c3db80d71f0e45ca0b3c197033a1b0c0b3824301ae11940b682850ffe0d2403b849700422d520b6cbc917fa007c505916482cf0b3c5e487a117f902460fe80bd01c205ac2f18009014a05b40b3892100ce25e40489031227640544458b0082cf07f40b28009014a05b402180e102d6178c58e801b00ee1ed4357819100ca30041428c930c961b543088166832313e44724091817a07f400480a502da010c070816b0bc601c41ab834d124201ac0338979051e04c467280770f6e089c0488b0f160e2c040d18b1681230d4c1a68319033206445fe8ba1169211b404888f503e624520c8c24f03222eac0f08b3c849f31245a881e188da24920c8c34d06a60c9417f81a306322d54236891482db400400480a503fa02f4070816b00e20d5c1a6819102da2484033828f0262241c7cd914682db002402180a502ca07f40b580e1163a07ac00d80770f6a1abc0b64191a00211940048043014a05940fe816b01c210e42218b1d190e006c03b87b50f721abc428816d0daa184427c806500c630045d78191193e46048748c9a83231b4c8c8416d8086324c1428c0100ca23920b2c1fd017a05ac070819b032e012c0b6801b003a06440528ce5136e2c0c870822716422c5c03d87b50f76400c41090d9166a184c0f081650582124459686d52302093c19741e182d606440b6801b003a2c0c67290e11642012c052807b0f6a400c86c8b350c261eec42e86af01c200240fe84c50a5214b427d859f160e2cdc03180690db64604161419181c205ac05e816d003e00840fe85e303222f4c09382db088611f45ed83f5098a07820b3c6a90cfe059c2e541e18b4201ec6e187ba832303840b580bd02da0084025819b032e067412d821d044e035c067847d02022ff4624860d0926436c5aa8bab00c6005a0b6c3b703c20fdc0fe80bd02da23940cd819d0f7905b6050804b06ae06441a6819905220cb424c80db05f203ec031810100ee1edc3da87b90d5e400c3f383ff0922123c55e8c11177a119c87184ff04de09ac182816d02de0cf43d243b783c207f4070816b0bc6192c36a8611076e19fc340824304b6133c070847d0c221b54325804b0d5a09a4268828b024e1e8425744d181c211f4093804b00ee1e843da8bfd0d5e119a267c04b024e01dc3da86af09261ab45a182690516119c5e443b781c205ac2f1864b0c220aa62e586110daa13420f0c0e102d6178c0f0864b0daa18442e583b70551059e32583450a96133c3b3816685530024070816b03c213e403180650bc6184432586d50096029403b87b910261ed480186af03fa0d5c1a286810486097435686a904d20aa42338ba1214e30643b38c1d044e0eec5fc44f98c22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c842e542a98af60aa2322c37d076d18ce32e8e8e8c130df40d946058d3a1a842e545b7804e36522cfc60111dd160620f87a28a9701a448c452d8ae6335227fc4191b1513e62ff90a889bb10945a244d1801a1a22267c39719f104fe036813e899b174450b40938bbe024a257c5e711bd12660768f2a892b162c79c448f803a2a72246c027121d122602491dc88f3013c86f42898b1a0a22135c39304d511a6015916488cf015c23344398ad2352a1eec42b21d50eee0149134876f15ec328403d807a26b21a5c055214d0cf61cf9132865f065c43342d98332218a01bc5ef006d04b616c812c817b17c405e432d86f23aca185c5811dd50bf62238de685f301b480342c3807e420a15acfb905b60972154c1b3036a02547ce428987321d82137c20d20e909ae2c384dc84af16441d3876e849f016c149424796462c842af41fd8f263e420f9c59303d71e5c2d741e98746095a0f0c599075a1dba0d5c4590ace15020cfc34b067e19e4131419180ca416a0bac57f036905b61d6901a806f00dc12d81fe82cf11cc23c855e82cb17ac053413f8c46102c2cb9077038d04c600f85d51e9d04b609f921c81ab01248f040cf9f0e3edc24440bd807a35ea052c05d1f81028e288872a81270b440f8409185821c3a041c00b080d010603180fe803303841ab834d012201040418ac30126028c570861500320a3c24b910315e1006600c809100822b94049812d01c2028c570910b15ba108c490821d006a2b34563911304422b62051c0410122020c0514093808202440418ac30126124c5704093803202440208ae515d210bc56a86d101062b0c08a812d01c2065c0ce809312422b44138830b23122b743fd847d1026035c12182ac81272b94574842f15aa04b4005803915ba11541858a2081070244020808300ce2b8400c8ae500c62b2427d806515a218342a985590a36010c070854b082e1244852887715e2212c57c88010c32119c13484690b522bf42cf8aac81070064048804115ca04b407085530a9616ac0418add084626c4226845515ca2b7421189b10b42066c0ce8641002e2b745728ad5025a152c2ac803503562b1c2778af1099a1b0c55440838336067401c80168083010403f8a068083277480980830032154c2ac804100120294030805d0a36024c0678c3118522e9461680bd09f6248a067c01900820024052834d00be0d5c02d828f1196024c030881711a602f620c842f190d024e020800900c2154c2ac801900ba146c07081eb12d608a4004806100b60d3402f8357051e02948a38165120e242c1fc87c88083277400c80e10aa615640fe82db0126404c030805f00b6017428d8113017a01043088166817b06740cb80cf0486411423280bd03d1024e4ee8093011902f62f081e08127277482280e1033a065c067866f017a018402f805b033e059a00cc019012601845034019812602440708197025a2b54098840d087a10dc5748add0da2174c0b68921003200d401b8ac7159a064457a85eb02ea035443d91850c5a2bc42fe864b205e1bac57c40d59f0e3edc7fa815b08ca090c06a417581c20244098840d012610dc56e843d15d2174c0b68921003204b401a8ac7006e2b340c88af50bd601b456a86d1033602cc05f817515e217ec8c28fa910f613147db81f105821c3c388874f0b921b844b641758122024c098816d00da16da0b6c43715ba10f45748ad50da2103456886010616477c561887900ce1abc0b6861b1202102c13485130412014c564416d80ce0be2098c093012204c45749129012203840988ae9158607ac24b8af0826326c4048812d01c20b6c488409381220384098809302da04b416d86ff136105b6049813101c205b400482db111e26c20b6c9dd012604c40708357068a0d341a9819900be016c147816d03e630045ac918904e21b4408a87fb02ea204c44782ad0bda42c480582db04861f2427281ff044a0bb20f9c1310126068e20c89b082eb01fc479890682db016c52e40938126322c0488ae9026203840d1800905b60f744d841318126066c0ce816d026211144ee81751916005c0d1c05b11c505d60f98175034507f60cb819d03f9068e0708197033a068c0fec25b019d07ce0d1840d01c20d5c0cb8553069a15640ce8175019e034412184650cde404c02f805b00ba059c147892f0a3e044c2ea81e103d312bc63341e180561a0a098c093012203840cb819d025a113c09881e0832344d4168908082db05b40488191012604b40708197033a113c0f0c03908fa035c12d8230832306440d1c08300110646070802d017a05d6040901282db066c0ce816d00be28620b6c093012204b4098cae1033606742278039002e0194051c4931585024e04880e10146112457080930daa1232049c091014611242218add15c2103407085e302622b4424a864b0c22024c1138acd005605ac3f5883b02b605d48b2416b8c1a015c35790350411024e30880e10c960244224844315ba04b420685e3033606740b5809304b600dc17e801682d704b42f1822d04b600dc0ff8f490d0104c604880a30892110c56e8ae1025a103407085e3043a08840988093091a1bac053409395b22b3401585e106b615740cd83450aa60d4c2ac82eb15ea45443f9884107b644d42628093158d04c6110844901222be430484490122110c56e80e1043a) (ReplayFast.packedGroup 6 0x20ee112821b04521ce441d887910ea30cc5fb8c230c02468c61f85f31572310c2748c2f2162309c7c785d3098a0f6c273802916fd13a630091a3187e1cfc2748c270c6242d430c8abb8d7630ea55cc601234630fc318862f0ba6309c54790b1185e446c551c6bb1856186c61d487590f2089410d8229069e0d549078c57181621d438b83010636315c1a3834f131b0f141dc898c90eb08a410d8879241e302c41d8875191a183402b8cc1154608243ff884913ae13d45598ab78c322aa2559c49119712aa639e873b0e4d2a8e1148cc10436302c39f873b04d209cc65c8aa18c321aca547c73f0e7a17d42e545d78bae2a3a43ac2290436089439f855b06b615442a48a8318e221d466086f11f8617342f785f3194a32d465e8a8f899611ac1ea48758452086c1128c0b18ae1cfc39e834f0e760d5438b860b06020c6c54485cb0b9a17bc2f98cb5197a1b9c43a8cb9151e2a7613486b2951f302c180860b00c2081c3fe886122021c7243ac2730c8e21d2544cc0b06020d641a7861b052232e4543c27312e92a0e6058c570e7e0d642ad873d06b615441a7854906aa17d421d86f10b96330418d861b06020a4465c827314712a0679891a3199929fe2ff8601180529f631886b501f929d62e985d118f923de23585d911ee12ca3a9c3790ea5288602b8a2094d309340f74a5f9106462252ec04f04e2288250dca1b0561291e1bb81ae947f184430e82309463132c2ee86fc9443180480e4885805e28c2268c73b09a1207e2c9839f038d207601085ff2146477a2ddc6c3059d0cae17f832b103a16ec35788848b77207c40e88950d5e16ea50cc2f521c5282e02b8273050a405c1554a078186120a4f5c05b0119278600f807693bb012403b49d78c1a40ca2ddc6fd0b7620f244bc89703e1275619886ac937f0ddc483415f8026057a4dbc0c504c126d62b890cb0b5116b62a685ac935f0e7c3b847538f2a1d4a4d6c3790f260f3a1e0c3270781214e30a84028ca719b432946e988721bec42941bd873206f22c0c01f0b0116261c885888b3b0e5c3744093804e024a260c2bd0981098e1ab80190caa0d14131432180c60c821c9c3930b391f6602b87d893570e4c51b48e9833623a24c7c513131d26a61c6838b071228fa4d3cd25084a34ea4cfc36d0e9125ae2f3896a931f01ac20449798c46172a4b6c03907e10fd623e83f492b72514692895b1a75248e2aa854709e105661be815889bf166c49142b98572137a494c273125125ae01c83f292bf1ca428f4945928a3b6420a8ef492b7104c6974945884210b4765492fa3f2120a496c5e50bd20baa494c607224924962f383f2861b0e4c186481b8e322a0a186c81b0619248e82389230b36411c463492383a22312490c0bf002d0ade15b83a706310f9e2df83e68e0706240a244df8e06410226cc4df09b1246604581348f3f1e7c3e743f58bda0fd2238c471143d0d8e1b1836106ca275a48ac9c10a4626ea489c061026924462e385bf0e1505d60618174921f166c82688c703ae2342293c9c10a4e26c214fc29f0546259234ec0110d3916262c4816f0379242e2818de48e5f1cbc4c949098be61c32483c57b03691d7e02d875f01191c4e2f98712920317bc0ff4185858607fc2f7847e81eb03d40c240f7801a002c07b40f5802a004c07a45eb8bd61c4a41bc83704d51dc62cb877091ff09f473c48f58076097243ac875040d23ce1b2874a91df11ac54746f18c3e1bc23b3c54f0ecd07d62df81f491db171c8634385870a26aa473cf750c96239a17bc63d05ed19fe12e864b0bde19fa379c5770abe11d427946ef8dde1c32260c4c10de521161d48199108a1f241ae48e98e7a0af41ae4677873619da319c3690c6507d62e086b2819707d4065826091cf16fc35548e58c02082a471c39f11c30dd41e548df8dd61ca2137c6150b9507f61cf81fc83d307a41a8826e857f12ec25c82be81370a1c04d48d3866a0f3245dc3930e3222ec13548a38bd62d72448c5bf0e19223e2f2870c91170e740fe46518d4a1942443c5d503e121a681f806700b6113a0afc00b02bd11a6206846890cf124c75345c98b92171439648638bd61a02428c05b207d211e2f78680908b1cfc87642418b8a1a020bec17d02ee005a04dc09b048120fe3758f710e1520be25f855e8f5b1eb428247658b161d923abc57d0cea1d5a0c2c0630309085e30b82168d1f0e5c3478280905b0e7c7a048258aee11fa411c61f0e51205e31087289007016c02f828e86f7071c0318f4082ab0dec0aa80c7035d0bde31b85ca84f30bdc13c48018c261ca23afc00d01e909e61c7830104f21d7a3f3c05d03151f2639e85ca8f7b08d4117805f20b513461d584d08f73161c26741598af60562353c56b08de1d2a314c40d0c51134635386a509a11eae33c8260879f19d41e746e98b161ba238dc54319a503ce079871a8f4b019407c47a39e82025437246838aee1a0a3b8c17f038d1d9e23086e48e8f0504177472f937e05bc4af471b81e2005a388c1c71eb2062a324c2b90de513467a982b90b95093e02f824e876f1c9432442d98afe0df41db832f03660b64268814f002d114603384508dff170c2df872c8dcb071c7a0806301f10fd601c83f48d3b00540c5468988aa471c225468387be11fa337c599075a1dca0acc159036d194635385ca8c93)) (q (ReplayFast.packedGroup 6 0x30cc02a8bb720061cec02b860d08ce438c4eb828508f209a417a808f09ea432465c40598452086c112805118662a0c41d86af18ae302c02a8bb70e7e0d642ad835b0aa20d3c2a4890d052232e43038273040e016418086f11981016665c8c71194a30cc2a485570bde17cc65a8cbd09da132c35c86dd14a1015639f873b00a620f417f82850bf2081454e8cb880a320ec80186af044a086c39f834f0e760d54274920f10f63e1c028831900aa18048c480d300b21cf42a8873b0aae2ea459f8bb300b603945e280f51762146c02b8731050a18645df40f58e7e156c1ad85510a92187c3788a8f0bde17cc5d68bbb0bae2f02072cbb30aa2155c38b8301223614741038bb104e6464c5df40d3a31218040698ba9167e03945e2830121c6081c5d88273087e09d45df40e58e763f0c5d8805708ce275c142826909ea43245df40d38c021cfc39d805980a620f48558209050a317463082691541015610d8355069e089402883191076400c39e873b1746016453f8c0300aa0d2c1ff8c1b09ea1cc430c80d280e3071c07d405980a2086c5d1822517f60d541a78319107613a4907887f10ba226c2a8855700b2187c60d8071180e14746f84071887e26c202cc07100c21cfc39e8a8f0b962ffc2f98c1700b2306c18186e70e3a13d427e8409087e301a02cc73d0e761cc47e184f500b101c639e873b0bf217f43948c1a80b3301c265852880a3086c112883b09d2483c43d8f8700a217e4300807114fd014610d8225107613a4357873d0e76014402c918904160bd404780e50c3e145c39840e5a0061abc142820b05ea0824134873b0e561cfc39d84f507fe080a047c83b0d5e0a1480182250e76023c6308b5318ba243462789d709ea1c64190808b1365023e41d86af050a08941a3834f00fa2dbc66f890d078a32741dc900313ae13d4190808b13350166028821b044a20ec274920f10f63e1c801873f06b20d1c1a7873b06aa016460183ff09ea039455b831b014a023c5bd8a8f0d662ffc1dd8189182e17cc42240e59806034e2488c12811f086c0528b7b180608945fd883b09d2483c43d88951f0e400c0188c1b21b2301c34e808f011611145ff80291aaa217c5338b11181e119412d80d2811f1ce40478bff0ba60eec0148c1707b61314488408fa3f242c42628c170ba21b9c16686fc80b3086c1128051107613a4907887f10ba21ec7c387cd00620d3c1aa8059063601c42df808f16f603945ff843b217613148c684f50a2614a460340e5914229cc603408f8c36304c02e80a51f3e05fc20081b9011e023408080e7169609dc072407186aa0d3c10d822500b20c6c018873f0e7a15242ab8a8f0b962ffc2f981fb182e0eec5bd80a5027a144c45b40598e7e156c1ad85510a92187c7e186f1151e301c2f785f317fe303c2eb8c1680a301647cc80590002086c112883b09d2483c43d8f870d5e1cfc39d805100ae03d4038827304072a8464a407180e204561a3834f078a0ee44bb40f586b21cf41a7873b04d20a44103861905ea2a3c3988c690a2a174c1ed8c89098a20cc85e8b8b1f5a3262028c21b044a01c402c8001107613a4907887d102621ec7c3873f06b20d3c39d8c0300a22d2c07a8269052218645478bff14ce11941dc91c9055e0aac08e824320c62c4207ac0f5180601c41a3834f078a26c40288b4b011603ec1dc81810aa20d3c3d18b11023a0ff448d40f5980601445a58071068e15441a783c50772266c04580f511a204743d18b1080b3086c112883b09d20164038834f068e0f148d84071989e015c5fd4059869e086c1128169107613a403883470e660fdc3f6811501b629cc48685a104060e3c5fd8ab518360164609887505f609b43e383b3078a29ea2d0c34f06b20a4453985a1149621d66038bfb068e15441a7854910e924361a7822514e608a439f873d068e15442a4873b0c361aa42e585ef0dc60f14482c5ab20b9168653989051496314c2a88549011616ac2d081291219241653983470aa20d3c2a48301195e292c43ac08b078a16ac2d083b90252247208ac7ed0436089441d84e9241e21f440986af06b20d3c1478875022a46245b7830116a504565fd8b4b0da204548a44875840624123f6c355069e086c112831b107613a4357873f06b21cec3f6828f10ea24148c4827313262da2482c73f0e762d2c13b8993182521d61038a391696022c08a89048fdb0d541a7821b044a0c6c41d86af0fda081c43a47ed8436089441d84e90e7e1cec13487ed183609cc66f89938c361aca3f6c355069e086c112831b0fda21d65398c070aa215242d585a113251fb610d8225107613a4139826906aa0d3c18d805d11361fb4045873f0e7a1cec07c869d09ea100438e85cb0d661b9c2f98cda8fdb086c1128355069e0c6c53844e98d5e0d3c1aa8bf7184618043a28ba709d221ec7c388750636310c180807d21c6081c0278c2b169e1fb4539c43f1cd11fb639d8c2f1572309c21d87ed14e61a6461d4ab9800200c44508fab217a2dfc2628c3f05ce419a43ac6af184613a443d8f870e8a2e9c801873f0ab60d6c2a8854910ea30bc55c8c2b0c3e1bc454785ef0be6309c61b85d7187d2ae639d846721c6275c13482f509ea2ae243ac6af0e7621d255cd0c91433124461d44e98e8a2e9c39d8ab9188613a461788759f8614546158a190e55) (ReplayFast.packedGroup 6 0xb7c8ca8b7e85c301240918601011e089c14285290da2049c27482e105be336c5ca85d1003a167e316917513b913a602482850bea180410582f50e7e156c1ad85510a921cec2748cdf0de2325403d87b52006445c4eb44e980920a148c48b69151e1cf439c8717215618945df80670b3e2cbc0a4834911021334274459f809200dc04a8cc91f7e167c09e8881172a0d2400e80768a53048c06a826922861cec1a4888114f9145e170890889d3242466d43b380420eca091c123011e089c0288aeb18160124619812709d232e414286c30ffe0b3c1a4824300ee008400e8c71171e0b7c16144e9811e089c619805115d6049c0918c0b09d2145c033861b04ea102c54784550a2231c42898cc1004214345db4517844e30cc0288c8d0a522a3c08a8517198114a61138c8d0c1a30cc0288aeb024e012430c8cc110ee2edc28b803f0a5227743da86af2006275c105873b0b431c644e5452980c6006c00e8b2720c22e3a28bcc8d0c1a2bac09380490e7631c4227802113ba1ed454d86af2006082c38c89d689d31cfc1ac834f0e760a3c5b086b3092609b630d8c8c8247023c113805115d6048c2138c708247023c113805115d6048c20d8c8c82472a3c0478227181601445758c3304da186c1618cb905be048c5c7801d20fd0ece09189dc84db090c54780491866186c65c826d164e096c65a83078d72049c167426d951e186c65c8243009230cc08c85ba822b1cf439d87270e5213d417a8306811f023c0288232811f023c1d981150c2618e430889b106aa0d3c18d85e904de106c1368c9c882b163470e4307a19a275a047c3070766014457585e901f62b4c56b8359069e0d54309861106362bec148808f15e5104e28a872684df1cfc39e826e87670ecc6258a8f0e760c1c62b86370c2618446118c6118ba016463286c10eb50ece028823300a22b6c1d98c4f082a2fec1ac834f0e7617a461180fb0c6e18e4308829118ba09cc1feca4d0d1a29221d9c73f0e7a0c1c62b85e904dd0c1e028862704650bee6448c6d195a186c54742ab885a42b2136c359069e0a446158c03011e3252102cc85082a2bfa08ac5e901f71cfc3e44059868e0d3c39c873b078a1e6a02ac73d0e762002028c21b044a0144206805500b203ec1838114840710bc2128c6c822b04541aa834f0632154439d85570a361caa08ac40d1f8604548fc90b109ca10646278c0304062ec208ac355069e0c6408a8413175a2ffc62582ff184e2ffc1ac873d069e1cec7b58291150e31e208aca7f06aa0d3c18c8c4f1856300c5d88c690e8a174c3578879022a18aa0dcc4e70e15045639e86cf0d7a328482a8c9481f7016402a8051081a089410d80fb022a03942a885570a3e47e485884c509ca06e46308c1b178a2e648688ce683730d1c1aa82ed14fe0d3c18c81b917f62ea46278b8318be04ec3ec41b994fe06e45d18c0316f6305c1818503059a295a0dcc30103722f045b98bb10ba20b34373889921c506e63a287fd10c206e42818203993243445c541b986021ce48498a7714ae1c7437b8b96822b15442ab851f06aa0d3c18c84191912313c6018bb1193a0bfc4c840fb80b2014420685510aae03ec28e91e281f7016402a8051081a089410d83470aa20d3c2a483c5038e109408a85f5217603ec0d980610f3e10148478948822b2eb45ff8c4b207a309a07dc5f50079034e3cf89c480b30144206805901a603d6289918c81a70144206805922d2017402a82250436034c07d86b5022a301c30091c101e904561aa834f06360d1c2148c8117fe312c6138301131903ee20681150852470407d411586aa0d3c18d840d180e30bc6298caf060229e435e91c3195903ee1ac834f05220d5418d8c8117fe312c6138c7906021af41398a3c81eb301c6178c53195e32b4636830104e6174c441820681a70d541a7821b044a0144206805922d20c6c1ac8a8f0c360a440698c07185e314c657808f1959034e028842f00a9023e1808a8680b3015402882250436023c206803100b203948fc8fff0a2a13940694059881a00c41a7835500b20c6c052808f1ffe034c072c419084a31a2069c40d00620d641a383550bea0fc485882ed03fe1ea420c834706aa0bb41a7831b189e30ac6018c9d1716326418082cd0da22962047c419085e322202cca7f081a00c439d8fff020210646278c2b18062aa430c8c950d7a09cc39582f5040e407c3fd405580a2089410d822918ae302c02a8c8d00b2034c17a83011982023c30c8ab2811f1cf439d8a8f011e1cc2069cc3318ae0d1c1a7898d181632341ac834f06aa0c6c0698619052232e46198273022a315a069c73d0e762a3c393808f98e214542088ca480b308a410d8c0b00aa32341128c57176e21cc17f87fd104230cc8798c5680ab08a4619821b18160144206822500aa01641398271197209d45b040599816315c5db82ff06aa0d3c18c840d06b2023c13a829100b1023e6058c57176e0bfc1aa834f06320d6414780599866315c1a3834f00b1015602a82290436302c1128c5700a210348b48cc106020d541a7831b18660d641a3890d052201661e283b9146d01561148c330436302c139890d19710146112821b04520d3c1aa883b0d5e014462b8c0b186601545db808f191a01647e1843f19820c6c544898e811f0144114883b0d5e089462b821b1816))) (q (q (ReplayFast.packedGroup 6 0x23e0b9803b043a01440c7808f03ee188c0fd8a8f0b9a0aac17086c50c5a21ec4408f87069203548a18c2685c330cc6388bb7024e008423580471fa10aae036862322fe188c0368455080d07de0478655031e05cc01f803b043a32341558c2a81ab008442f408f831e05cc01f803b03ee03542fa81fb1856023c64c40d583ee063c0b980d50bde30dc155d1b3150103560fb818f02e600fc01d873f0e7207ec6158c9918d21b448d1802109ba21ec58f8f871fea119406a8c9083f71cfc39e897883ef00fc01d821d0e7e1cf46468cb50c460b820c7c1730076087439f873d0bf22a3c0c781f705c232d20fbc03b043a05cc2fc8a8f031e07ec2fe81f705550b862f785ca855700fc39f855b06b615442a482aa83f700fc39f855b06b615442a481fb0da217f4155cc2b188630dc2f786f083f700ec10e873d186632d436185ef014e32e20c7c18f0d961b14619418f831e31c461381f7824e48120c7c5b5004211ac1ec88431f0e1efc43d8631228630ca0b9c03f00760874028873f0ab61cf42a48aeb15ae2b8c3118a8f0b962b7c2e685ef0be607dc0fd8aef15ee1b1c318887b11123e1c23f846b07aa05cc33186fb14c505ce39c8aa50df6196450a403f8076014401f812389222bcc30e873f0e76124c359828b158904662488af2807f00ec10e803f15661cfc39d861d0d660a2c03bc49316c100fe01d873f0e7a108401f85f5205e01dc31880bd8da22aea03bc03b007e1cfc39e85f5205e286421091b2807f01dc01d8219007e02f461f84210096207435a86cf00b233aa05ec04b0e7a1ce42f982ab0f6e3e1c38584c50765028e2b384b509a611642c2912c807f01dc63e8c27084217fc02580a3007e063a051c84b10921efc440807924063cc400e8b1b18ea2e1c1738036807f13d403b8c7d0be600ec61384210bfe012c01f8bad014632048828c6d02322c6c05e8881069201e400e8b8705ce05ca05ec73f0e723cc43188c750d6a02f208cc4210e7a006c08c920320da0d2463a88811fa6029c63c40a38e7a1cec31083170e6100fe27a873d0e760d2c01f8c8080ef10842ff8077184e023e8d991a280ef10840258321230500fe310872680770144047812301462fdc569803f17fe10b401d8c0321de028c091805115a600fc5ff808f17ee00ec601804b064100ee216802100ee301c1708c170292306c266887b11023e1c1a483b3077613145bd803b05be058c09e812722722e8a0a4c73d0e76052203bc42d0e7e156c1ad85510a9201dc60d86f10bde17cc6078c170d8e35f41ee4077885a174c010873d0e7217f450b88a110f62dec7c382df076642f42628713182d00fe02880a315a62fdc091803f1806049c2198a8f0c364794609403f951e01440518ad3011e2fdc0918421007e301c36884911826186460d90c5220900fe1708c170ba210840258a8f007e124427c8127182621e4440861920060d2460d834b00ee2e8c00e8b7b05be1394833425b806e04da055c73f0e761aca051c05102461804055808f15ae096c43c86af05f60bd4801887b05c22bdc2e880a315ce12c4571842f15ee0bd42748afb0dce2b9c7c3873f0e7a152439c855708022a3c2e58adf09da17bc2658aef10e22aac32b83d488030bd42748afb15ae0d641a7861b05222bcc24482730802292a274c73d0e76208a258c73b00ae107486c89d7222e2bea051c12300a202ac047860115ae096c43c86af23122b1417d900301462bec8558acb09622b8c39d90110b42275a258c0630a26464c244cad706b20d3c39d829115e609cc52a871914a50bee10390e304d209cc57185d715e5028e05182f5062a425456540a38e7a1cec0518f6b15c6448c579425b815601440478ad702461804368862b0ba20b8457b41498c3e144439340bd84b6211a055c1230156108405e86af10f2023c1708149230630fa0a4c123017a1abc43c80ab0842483c09140ab817a1abc43c87f91f0e048c300808f0e7a1ce40a480ab0a2e2a3c24485d1187e10cc90740ab85c202ac6138c2f07ba30fa055ca750c0202ac3158435085a1af417d43b38ba610b487e4149817a1abc43c87ff0692048c300808f05c20ecc54784890092173c2e88c3f193233342198149086e0b6c5994489886618b43688aa28767023c17080bd0d5e21e43ff83490ff23e1c0918a750866180431683b30da2309a1d9c6010c5a01240108a67096201da06ac25b0d0d02f60918433011e1cf439c8517024602f424484e911020d241d98049024602f424488810692052443c9003050a4624300820b05ea03541348c7916ae2c6c04a852921562eb403185d718d2275c6c784f502023f0403b801d170d175e39f873b132514a663c873f0e762a8464044e994ea02aa244c6010092309c2e9862f064322041a482aa85c31cf439c8516817b048c047873f0ab61cf41ad85510a921ce42fa82e1017a12243788c43099a0c82244c0bd0e7a1ce461591830643145c61f40bd951e21e44408349017a30ec30d86191856310c8558ba70642124c5a74321a006275c27a8321020201ea05ec0d504d212245a786bb11020d2443d88890bea0124300873f0ab60d6c2a8854909d20b0c121852900ee006c00e8b1516fe00dc61b85cf0c8e124433388711856119437880bd18861b9c61f45298202046c58a8095092230ac03380f889d3) (ReplayFast.packedGroup 6 0x2bfa034d169178e010c0a48cb100762fcc00f8047086a01e43da86af03ee13a460f82f511c9010e02180a680ab00ec11a404398ca00ec5f980a515fe0d1c1aa80691962010c677805519d60bac16586e714c222b42eb841f183e321465085e703f501560218cef014a2bfc0348cb100762fcc00f873f0e7a17942e5826f0c2e32840f28c1e8087010c02a4069808601a402a8cee80d331941428043014a00ec39f873d068e0d540dc82eb14c2296c1808303183e2f1c30b898f0b9632842f382048087029457f8043198a01a403e8ca103f600ec5f98c65003e0bd40d28ceb0be2321421689b0808701a403e8ca103f6188c0218c6500762fcc0528aff003e0d3c1aa85e50bce33ac64291510fe621041ee8cb11f9a263c18e407d80d20294632803b17e61cfc1ac873d068e0d5403e8cc50c2e172c2f285e70bc624b4675820519ae311c12f82cb049a284a03ec03b17e602940988afe80d30bd4632803b17e6029457f801f069e1cec1aa8c1f06360c648b48ca121c61fe43ff8fb7069245442c08ceb1962059428a81f122821754662404398ca00ec5f980a515fe007c1a7873b06aa010c17a806900fa307c18c818300d6328487187f90ffe3edc1a491510b0233ac658914102ca221c662407d8426010a034c34f06aa0c6c034831c808731940528aff0e7e1cf42a88557008601b40348ca1178e01f4677851f0606140c5378215040a10842e585e7198901f639e873b102d010e0218cef00fa13a4650407d808633bc60f8c650e7e1cec306807d0ffe119c41e8269178e018c5b8827d1542338a03ecc1f0c1a010c6778c6500762fcc0528aff003e1cf439d834910821604658807d19d645443f586af08ce20f45e380630a2a2dc4398827d0c32338a03ec7390e7620fc8578055098a32141d98cc48087010c031806b16e2124c650404398ca00ec5f980a515fe007c60f804300fa1fe47db915119d61ffc4248349178e159c03981bf1942019c5b8810d188d06fe57f9105040a42bc65840a598ca0d642a8834f06aa155c62380a500b6017c030805d16e20a3c60f8ca1178e0c6413882ff037e33bc28f85031475029663280a5014e0a1412c82230e7a0d3c39d835506360c643098412837300ec39e83470e720d540dc428580762fcc39e873905820b2c4478cea84b3029c052803b068e1cf439c835504b206e62f281b9111d096602a8cef18ca00ec1a3835505d6088c60f830114b5059601d8bf30e720b0416582c919d609645cd40a7807608bc6628347069e0f1c623873d217232840b286d10832292c54a8a7b05321b8c3708a250ce6029a0b2ccc5007631946238347069e0f1c39e83550da2106454a8a7b0dc61b841068f4502ca0baa052c0a5183e42e46588ca113621cfc39e841d082233146428617022b179c2e540a5996231940528bc7022a328420b88a4822b0d3c1aa8201063213a4100803b0aa2155c28e8fe5045d0296100803b18ca311c14287fd10c202948b48cef0c160c04117873f0e7a3f9430a84f50e3a1b9c67585e50b9502966328c4719620a143fe882104020d1c1a783c706b23284052811519c60a441398417077229020dfc03b0e7a1cec40087bc814b0804632803b17e615441a783550aae33bc18d8519060202940df8b9a822b186420b8114850b1cfc39d834b1942015c233828500fa09a46718aa119dd0d2e8b48cef0c160c042f482070696338a238c02f1ffd09966428cd700762fcc1ac855b068e152459c8265090e094c23843d784960f5a342c6850bda12023e3c7390e761e6a3d4c0b512411e7e05d8dc88163221400b80b102b9042608480088eb7254c0e8893c8ea7165c2fa47458a9215442d747419b3e23fc75c47338f123f7a394ccd7049a311a378c3590de11c9e20c84331a451c4e0628480837306e417446fd849a13322fac0ef0be905ae0b587eb02b51bde18584e710311bc601d825e8cc7198c10f8f668d9f03bc6f646bd87561af2360c6751b6d0e9e2bb84f2862b0e9c2cc81c703c20c541e646bd8d460a5235cc337079906c62bf81b083571f740d5410b9a3204746784105820a042c678411799ea045c6ac451b8b1e146a333c39f244119967518e3304a6359a331c39d201d197e2ed8a6882b709340ad465986ea44fa32bc945083e10d42158ecc8c63104420e8d268beb0ea47a045ef86e60f2a2dcc4790b72199a2f4c30104e6081a2ebc5df0056225c5184567808e159a2d0c04b003e40922cfc5d50c59159e00f80788a53176c4448fb70cca07b43a082c10e19145e1bb84f689a70db432f85630e950dc62ef824b06e238d2266c5df05960ee450d81ec858b0b14266842f1c1e06ec6d744cd9c1a06ec6d642c5882e106416244cb8ade16aa1edc02b07b512c62b98752891315442a4890488a7114c4d8440195663232190c32107b10eee30081270da2167a1adc49716c90d2e13485d6864340844ee4317a17a3dec7f743078e7e184439d86a885f71cfc1ac834f0e761aa407e861d051d0b9e30e86b285c3094451542ab8cae3cda0fbc73d0e7618841898728831f1a4434c8a9682e72b8c64a8c2b192203560248306811f32342078c7080a310bc20b8c8c807f1af402782ce807700ec047840d2172023c01f803b043a014457184331919023e0b9803f0076087404785f303f6323461581271cc5)) (q (ReplayFast.packedGroup 6 0xa443118f5a814f029c01d83590ab60d1c2a487390902293a053c0a705f6035601687f0814f016c17d403f8086024401f807d884a26c201fc6d100762f542ea803f04962c6c03e8bff014e2b7c219801f0775029e5ff803b17aa175401680a714ba1fdc5ab40a7805a2ffc300803b17aa17540728061011a04ac52f8b5680fb01f410f8ade80fb00ec5ea86d1024e223403e403f80762f542ea86d1007e2b7c2198127003e0eec446807d17fd00fe1ac83470076029c12e86d1005a035463c821f17fe12446348061011a0404095803f16ad035636b906f043e2ffc01d8bd50baa0d641a78269051e09d463480e51441029e368873f06b20d3c39d80a715be03540728129023a186c36b82750d56087c147411da17231e401d8bd506b20d3c5ff829104e600fc47d83d716ae04ac58d40d586b20d3c51186d7043e31e45ff829104e62822053c03b17aa10cc00f8a231f9e1b5c7db8c7910f617ec2cf409180d2010c01d8359068e097c0488bd518ea093451280a70b7e31c421980e522c62b7a053cc7100762f5463a824d0bb61b442a4855b08fe0d641a3825f0e7a1ce439d80d50866039410180a715be31f4030870b0e1a04a416081ed0fde204c15883af20ba1e6c297918f0db90356638803b17aa31d412685db0da215242ad847f06b20d1c12f873f0e7a287c511846f0dba172c51f8b1b205e418c5ff8a5d16ad029e01d8bd50bb61ce40728203029232042fe86e70c5628cc1558a2a812315242ad847f00d200ec04880a70bee035423584251521035601d8359068e097c39f873d17c2093423586cb143e28a420786dd04da172a053c069012215242ad847f00760d641a3825f01aa029c2fe8601084a11ac50f824d17de07dc5e540d580760d641a3825f00d204c45f040a7884a1b1c2ec80a708d600ec39c862d1c9621ec0148f8716ee0f5417184c50e1d029e36385d90056093482b409180761ce45f28cb50da200ac2f08425014e03548ef887b1f0e3edc1ed81f1098a024206ac5fd0c02001c0fb8c0e814f32d401d873f0e7a17dc66680a70bf2172a053c03b17ca178439c91df10f6029c54c4069844201a203ed0b918d101ce1288b0c80d3010c39f8359069e1cec03480730c2a09d436c828f0d5501ce039803b06b20d1c2a8834f0a921ce439d822b00fa0a4412f816b01aa2bcc6568cc9021a10c436581651445035601d811d17ba301c57380d51951047601d86c3023a2b4c5678aef04e609340b28a0c823b00ec2188127023a303c5f282730c0e012472389e0823b1b0c2ad854904de179c31e847f11de04720b5c22b185e30ec56b8c3708621adc0b28a9480e700ec1ac834f0292426c115829100e62fdc5e78c43174e2b5c00f81250a1901ce1aa834f21360c8c39e816b02e6304c5d18ad30d8604a44d88047003e109c0398bff0f6e179c87f803d1f6e1b6c5bd8c0f0126191c1268529182d05ce0c7817319be060c57d418fa1362efc56581838252007c83f417382e62bcc093801f0a1905ce1848a8682d70d541a7832300762fa45e58bef173e09cc3618309147a059631e826e826309342358a2a823b00ec5ff8c7515be2f5463c80d5849a0352034c069008504662488be880d31cfc39e82f7045601a439e87390e761e6c19b888f060e047420d8118823b0d641a7829100761cec08e8be918762bcc6098cdb024a177c8138a4b053a2a5208ec18f07f9045639f873d05ed043601d8be9049a332203ec6db0b561e62034cc030e7e1ce41158ae31856012409280690bc61b6c84b8681192a090c2dd4069985600ec5ec873f0e76324412681730db2229a021c10d00fa33140348ca1008608ac20d8afe821b01f46628043021a088460f410d80d2328403e8cc50e7e1cf40868ce30c22311c2e5861100762fcc39f85e70bc618f4642816b19ad0436345820100fa331439f83590e7a0d3c39d8c47052209cc526868d05ee2922053c02b1f0e3edc1ed86fb03e102961398a0c80fb26c40348419194101a639f873d014e01a46628615022901a6053806919de00ec5f985d50bfa01f45cd810d1f6e21ec31586d1188d01f605380a5196200f42df89b1086601f2086c03b17e6009c39e873903e2024c160907d19d5029e4d88c85014e109466240cf84e604741eb40a7990a029c2138afe814f08ac02140a580d233bc2a8834f06aa155c29080a5190a029c5e3851d09fa0be460f8323061229bc214842b198a06b457f40a7814a01a467780a722f63312053c03b17e632142f0802b00861cf439c85fd08520c5c4508fef19d62e6c43d82e3027a3e1c06783db006a13142f58264814b029430a8cc5085e01a405286230c2a029c01d8bf3198a175460f8cef142e04c443d887915fe3edc357810c814f33bc60f85210aa20d3c1aa8557178e147419184fd20850296290806919de00ec5f985510aae029466285d5014e285c43c86af02ca2f1c28e90ab05f2307a0b2c06919de0294662803b17e617540538a1710f21abc43d8fb7021a2bfc00f8fcf0262307c0fd85ed0e5104c601d8bf319de33142ea8a17003e22041a4804900f10436035804300762fcc019821f183e023462391890b7a2dc40958b38814f02942178cc4814b1cfc39e811480d326c40348cc5029232c430f91c50e7e1cf403085cb15fe179c2158c8480d3187c034807da2c6) (ReplayFast.packedGroup 6 0x313c5ec8c9904961332038c0330aa20d3c7ff8070817b00cc02f80bd0dba0b6c099808c817b1cfc39d82e680e700fc85c901080ab01cc01f862700060152039c0430006029c01f89b10c4e42e404780590e7e1cf4039828b0dba17b410885ca80e742e41a78627011e42c401580590d6a0d6414a80730dae044420c803b189e2f6464c86fd192102c625a80af8ad21ba2056c03307dd02ae45a859c814f26c401f80a5085e42e420c8c88814b000c01d803f0c4e08ba01fc03f0086000c1a78347078a04543e340918bc61b6c340403f8006029c01f803b06aa0d1c1748c3318ae0d3c1e283b9130500fe0538055007608bc017805f011a00fc6388c3318ae0ee41a78347078a00ec5f083590ab61524048812b164e0974240824b08da2872048cc7118ae15441a7835516c226c47a0808f08460be465285110a26330418e8bb7060627e201fcc3318ae0ee41a78347078a00ec5f08355007e430c1758a11014a093404840a78076315c02a822f00be0d1c1a783c518660ee401d8be105922e3c01782c10aa20d3c04680a502562d847a080b1027a2edc0dd8958814b30cc1dc803b17c20d641a38b2704ba092c4b4409185b632d2034c08d005e06da028c03b179d000e4d88069000630cc028800300d2010c048803b17ee2f3c0158601017a10cc21784250baa18ac56b8c2f184e21ec43c814921623edc3578c43187e024c8558b7f174e144c8c540918aa20d3c1aa8c3317ee0244015842f04ea186c6178b4f0292263c7a08c4306462e9c0dd830913f50246619803b179e17545fb86010e762a6c317823110f21abc8018091238630aa048c73d00ae0ffc87184f50e324674621405180d2000c02889b0811f03940474051a17200ae61984191855000e03480430e7e1ce4015803f012200cc02885ed05b6333c4c2868108ca1ad436b89b1043e00ec1ac855b068e15441a7854906aa155c1488003164e2c345888b2f04e610bc12390b109ca0bc45998b0505a228d2001c359069e0a4401d83470a9202940018be1179610bc1398bdd09ca06d45bb81a113b1000e011824b014e302c0908273059e0ab400180ad1021029e12580230b7a1fbc3e580cf0232048427280af03422dea052c03b19722fa460985d5091501de5938419163d01464d8806900560244053803f06b215441a7805100be018402e805b0246072c147807f00e609c403b824d0926324203bc8fb01ba27c2039c0ab16c101460218069005602440538033007e029410f8051011a048c06a810d196a32342ed807300ed04360218069005600fc04880a7014a087c0288033011a048c06a8359069e1754039828f015609c4507824d08323242055c41916b501ce08090b100661cfc2ad85490e7604ac242807307e20fbc2df84e5021a1fbc40980ab04d24724156410d9c6a07b459982d1160903561ac834f0e721cec36e82910f360ebc094810d017a04ac06a4129996a323465c824d0d96282a091cc0b0832300a028c0a7014a0144019808d0202087c2ad873d0aa2152439c873b0aae16ac24483af066a1e6435a86dd1ed6146415888111f6e04a47e08189024620b40958484825315242a885ab00a200cc01f855b068e0d3c0e38129090a06d41f8875b0b9a1cbc71a8b08825315441a781c70a9216ac019803f0e7e0d6439d812b051e0b1435985bf07e2030c3ad89f280a309340288ca8824715242ab91e8823310bc60340a5814e00fc1ac834f043e046465a8c0b049a1b2c09182750dba32e414880a4824732d4365824d18160d641a78b61051e09c44938a0c8233087c053803f0232303c08ec24d12e10466053821f006600fc1ac834f02320a3c8e0810d8dba02f408e8a0d021a09341ad411d8ab615442a4855704e244f208cc359069e09d436e82910fe202f406ac55b0a9212140398a29141a09cc664846f165d029e01d855b0aa215242ab881517c22f942e781a31bde26c42178bdd02922fbc10f85fd179618ac43c86af215629cc5cf4091805600fc0348043007602440538119023a20545f08acf17b210cc51186dd0462124c06a8b46823b00ec08e90110462483c43d8fb71f9e007c0918ae2823b32d45758c8d024e176c20d85a08233029c01f873f0e7217b416d86810d0e1b5c20081190d6a00ec39e873b2022289c33582310bf208442cf8a0910f61a647db85bd165d046601d8118814f00fc01d873f0e72029c2f682db0d021ad436b811d023304645ec411d84962c9c5608b1f024e2232053c03b014e049c08e8be5196a131c648411d814e049c01d824d17c22f6421985cf23b213e206ac73f0e76187414586b2814f00ec567824d15dd024603490b9007608c2039c03b012201cc5f24091849a092c595403f80760d641a3825d05b61bc2015c069007600fc5f08c710bc20244121802b15d6109c09387a10b42012464690b9181500ae1ac8347007609741218be10bc200ac10f8c0b03de1fac35780d5014e323206ac4931b2e2d82053c02d00c202340958b61136211e4211860b194a0524660409180d200fc638803b17c20244021855b0aa20d3c2a487390e7626c42078427084632345758ca500c2029c08e812901aa263c0e3875f02562c9c240874281ab156c2a4873907ce035424041299972125c5b0411d8dae239a053c359069e047414a86d7014d04761ac834f04ea)))) (q (q (q (ReplayFast.packedGroup 6 0xbe418e87751396167445c8f3f0c62272201dc5f10aea177c01d877b0c6222a40518279037b12744d840a3916a1f7c3bd856b0e6e258c4e081950b1a0a243b184591056140424b81bc8077177c4e487370f22422c01d87e510320c2c2c78521028e1bd44b189c113760654051463190d625c2317c2370532116e2c6845a8c5b128c46c461d92aa073c49f4613818217c62f889628c13268c4b181d311b117c60e7894c8bd726e425089c686c317ac1b089a08bd70a8414e896888b71a6407182ea860b0c140de41ab8326116c25a81aa8bd3250c38c89468bcb1e5c47145e1866a261a1c0c53b1e8619041c045df85f2272a1dbc3b704ad15f61c189c881ef03dc4f5437d8afa100a0a7c37d0c12053c3cf81b48baf1dec4e545bd8532161425a90850a0a216c40545bb8f2a1be22d0c3271285167e2c389c083b3268c4a681d911b1160620382f3122515f6038861b21720a4a1c2c32913950c1e4e489a30f06271a0bec793070902ee1dd830701ce0aa41d98f9d068202ec3cf817d1051159e07786a31e5d04362b3810c8af70a9c48b45798e3238522b3c02f026d150645a8a430b3a2a3224fc49f1371077e0ef88d888c705542a084628aaf022c09b454983ae268a265c6a10995150611f82908a5303a407680168a3b0ddc4df905109321e7a28cc2210dc1145e0998135005a035a286c1d112c513f64a081d112ad076e0ed88d885672654159898889d3258c0e8894c89a70e6c7c944cf84a628aa04bc09705a913360428136899718d4370443b8d1a1a444c042478e6a091a083c78d020d06be28981ae85570a74155432388760c8a0f2c29d03c9085639b821482cb174c0b24027804e1f4a16cc19705b10d8614c896e82230d8408844c7934607744a6449b82fe071215acfb9056a097a05ec60b0179041e34d8106891715dc1f484ee82d705ac3a040df81be03744fb41078742041a244c5432195121e25e816688f3170c2df895e84cb00cc01784ee82f705ec13243a983363eba1c0c6e104fa1aca035c4b70a3201ac85b41af8a2206ba1bdc51521ad0c660cd882e835f19bc13a816c82ab193c04e846282070c644ca40f1871a0e5c4d540c7802a12fc82740b791b202dc2cd904c816f165c22e8381016e0ea411c8f41038e03c40bf80c711ea06ba05bc45d08f2165c1cf81c702f2199c05b8155020508ee37d89ba816f0e7c1bd838101f21e8c00680b7148d05562cb839f038e05e41bd819902aa08ec3d18f83148e152416a4479a0b2236222ed05311b1058e009800b02c510d648a8aac885b181436f442b91860a42214ca85103629aa210c5c323a10f861f08482883f422444f4103873e040a064c0c9060503ce2b488f281733e141979051017205f4079441d87be14f4491418f9ed2063a181c3a506060254899441387360cd408144118ae207ca200c16901e50ff63cb851687cf18ec37143dd878e3d021edc4bd0c910e563488395115d023e1cf8597011e199a086c3ad0219023e04781c687af0e843c68f9287ab213424d407780ee0f1e07591aa81e70ea407981c2860f0eec1d2857b03863d040bb854f0f3e0c1c1d943bb81d623c21d9cf9d224d0d1e075834687271e3c2b7914c83d7163c0f5437988be172a1adc78f0b610d3e2c78d0c869706c40618f2c868f039c7ce81b0866f1ebc24d42858b1e0a12191c03300c20232190c79711c10c762c985750b5d02f618480bc8633262419389a2862f019c7f243078f3e1dac04f43038b2605f40e3415d851602543d2407387420de42be8072816f005c0ae8163016e241a17dc05321d10be62ba914e84b3009c12c42eb872e3d1a174c56f0a750b5e2c9908a859f11242d842bb86fa05d2155c2370d1d0a1625b852f0a3909f6370864b0dc509e6299908c806308cc018822e84ef187414590fa84db0b5c377426585763b22131c4f52229096609d87d2848f15ac22c8540831715e42f285e30ea101de0e281c30a8601da03dc427024a01ea007c00f0016062a122c19b0166098a02cc59900b105261d58148837b16340de403f88ee00fa121c78109a5085613e827884270dec38842058b0e0e4a101c3970ec9041e2ca81070edd01ce3c480730e65043686a810d1bd907ee06287aa82d705ac6e082711d2107de2f080a483df04ac12e41ed8f1607820f2c2370d22201c41c41e38ae2412a0dfc591037d072e2c88f16837f1e2c3c241b98a6616c20dbc4cb0ade11720d2c777099d063e2b18779133d060e34c817381c622ca0b5c68b0e8209dc1398d9a82cb109472541178ae21f0a082c105022d05263518772827b18548c340d18cae256c21186311a450046008800b01a104c61cf8e2c825315bc1ef8f8d0a6a155427741238b26015208cc23f0ca504561d480ef0385033e1d480ce82230a64802407380e61dba086c0e703c503961bb8575048a03940d941078e461c7c2e540e5903e023c19e40d58b221e3c1d0876e819f164c89981e3038d02f600f8049020e082a053c59101f9029601084270641023e04a803503c501de19f81b480e718647f18f8880e3019c20240598e760eb47ac40558ae216ba021c6030bd100fe326809908c500ee3c886f70fc9000e0528003136100ae01687f6800701540218003007e029c03986272172023c858802b00b21ad401d80bd00e2040409580770832) (ReplayFast.packedGroup 6 0x30c27a89c90476055c0a8854912c602ec1a3812f00ed08ee160859b0e1e245429c823b1e310d7e24f8f07098d0c9e4b481dd12790bc607591fb00ba04d2078c0f1148a0e3c53642b98b7e170483d41cd8ad207320f9c57703e5090e1af824280df03b4037408f86ee023a063c19b018d090e1c483c0839b1bec21c900d09a906ae01c81368293064c0e6411986be0c9c0d540b18a4602c2039c3c90b3616cc46c849f058201cc1e4859b01a60aec3678753022a03bc17881c30e56046412182b9029214f4293918d03810bc61e482bb134607741c042438e56090c1e782f108510f3e0ee85e912a10f261608fed00e50efe46c83b19bc2127a1d6c6550032059a1d0c4d702cd0c76328831c871b05cc4e0409f847a03a423080b5013d083e79986a880df01fc107806e86ff3e9c8c3437388363bd21b6c54511550bc627a872b02e6090a12ac8671b3d090e2cd8539122a3c6a0b9c17313950526265866b07ce10b208cc0ef023205243ce42138c7218fc2e541d1a32e0744149416d9f82084a0a4c0ef0b32159c35e86a3029205b41a88343052622743108fb505e20864176411986fe19d43ab87070e02181408c82930dba185c7a441d1851e3dbc7b6861b1b0507066dc84931df101ce039897d067607040ca825512c607444a882a7048509560e0819509ea166c3228539122a258c4e582a703121cac4ca816f0af1090e0c18942838306541d08f3a832b15244b140df81be070205bc5630aca253a050c95d03a2251a039c9c104aa0e3403981d1093e37844a640978ce21b8a039c49f071a0dcc4be833b0b3602dc03989ad03aa23547c289d31192236c2bf836d0366025c46e8779032a15ea039c0b700e6075446b88c911ba0a7411b877d08b501ce05b849f0b36165403981d511aa235c46488db1f0a028412142558676258a04bc3730e760e843c685951fbe025c1e44243846e0a7420f8242832b06542ce88b9117a22fc40487e104a90e6609987b3026d0e3619d838d075a07740eb839913a10eb63e783998576127a1c6c33b121d034e15d80d2854b0a944b2438b86fe0f3a1bdc5c71121084e2cc83ad0e7615dc1bd8212870707ec112886e825f1f9c097433b86762622018c22f006224021c0c4ab12950dee2aa8577083a13ca1b3c23705360d9a1bcc4a3137106d679a88d9092a25c2047c49f0afe47f404781b486d712ac4e3433b8676268c1cf8f3a86cf1c64101410d818604340d8433b867626221b2c0c50cf224bc0fd40b3816604da1b1c0eb078e1ea41f0433b83be127c0ee82bb12990c362c6816f0e320c32196c0c302650c8639287210cd60c2a18ecd8305210c563c6831486331a4c34a88708617120c7e483e906f10c1616b89a685f30d046f442d7884610bc2188d268533018c7e28040810f003447e4081810e020400b42838c32172a140c00f1ea109fe78086971dc909561cc8737046e1a6407187c1060a0a0a0e6c367046e073210ac3190f5108162cb849a83e71ea40f941c3874a0eec0e181770f5204ca0f9c483090a0fac230801683db038c34885891c26421203ac40d00e9073634c820483570e3441b41738e32265206ac1cd11b100ee01d89c50bd603543cb85b10a6626c424e89b881ab07b401d85eb138a1e5c0b980e5073e179416b81f3079615bc1b989b90b3e1cdc06a89c312e6253c4de81ab131505ce4dc81ed138a00ec2f58797042a0c843e28172842b17ac4e2803b0f2e16c40f6825505021e5c13f86b9042909fe3cb83fd1f2605ce1cd897d0d3205ca12ace2d07360cb433484b111161e5c2d8827f1fce18dc12a427f8eb2222c29d83811e9218d412ac6e10d1605ca0f6c03b0bd609540f689b884ab19644e541ed938a00ec2f5827f04aa27243cb85b10502272c0f6913e850314d40de427f938a0e1401d42558eaa272a10ac0d5139107b61b980d482e727044be899502e6258a0d4c777139103564b8894d13760dac4c440a986623f8406a878f0c32421c18a872c8077268c01d862d137100ee01d89b8814708dc14c89ce807727142f5803b0c260cc42c980c1070602a43ba83b1077e091c2d885af03da37b486b80d9014614842b0856f0e2e036c0b4868b03521cd44e089bb129a12d40c988568353253c4bf89bd1386064c25a84590b0a141442a8859104e202419d82808153271401d86130b2602a438a81bc815327142f5803b0c260cc4060857d0e6a0d942b580a9014625f44dd894d139611642c5859d032622e43ed8f3f104e1d2426486a7035102a62b5873506620304054897d138226ec4a68587096a064c307859c815315ac39a80c1138226ec4a689cb096a064c0f6886521ae11642c288310e2e14840b487ac814707b41bd8864807717ac4e2803b066225f401d80a305ae164c0548775077e16c42d7856f042a091e2eb89c8842b14843ba838b03da37b486b80d90e2e145406d81690d160be44b889c1137625348428585096a064c40682468153028c16b830b042a25c4330886b115222c445a88050b3a09540548950842b0e2c1b189cd129e25cc2c586990b3a064c11b829905d622f446080db10121ec4899827f02220e9410a899686170e2c16b878b03da453c4328ded21ae036438b856f0a42036c0b485150d160be44b882370532201c43542f9871625cc4e185bd1379028e198897d05ae)) (q (ReplayFast.packedGroup 6 0x12040a287a885a33e9c20342c79b9610646e641b9873a0f2c05d829701620d043e28f93058e0cc404581b9026a04dc0c480e90072005c06b81450a9a0152163c39d079602ec14b80b106820cc40d582c7013e15c402a80171b22153438142c7835602ec1ce80b107960d0c1a083cd06620fbc1878189105214a415341ab810a06aa058c2c701620e747c985ef02c2139c2d842c7873a3e4c2f7839302c102c61ce8f930bde05842b785af073a0f2c1a183cd01620a9e147821f026902c62d8839d1f2617bc0b0830f07960d0c2a7834101761cac82083cd09ca14d4153839d1f2617bc0b0830f07960d0c1bf87c51c5a15bc4d8803b104a1204058812b02610a9e15386050c7a1b8c338803a854f146414840bb81761dd446941d5826226c205dc08f01761e3c2c882f0817702ec0ea86b5058e0e741068677068610aa144cd891c6d07564e385e1011d02ee20982a7011e0e7471682c70e2e075405d89ed13de0a2445c8f3f0872423c4f340bb811e0e7471689c903aa0c141638717017622e414489ca8177023c79f883906de195484782a708720b4405d8a2c83ab0c14209808f06620b1c38b89d1140a0bac1ce808f1c5a0cc450186b510720dbc4fa865501760752182c08f0b1e271c3cb82f180aa00ea175c8a9116a1d72153c2a713110ba675486b71d550b1e19a82c685af15cc04742d18c6610e454f42c7874640dc1a0820d06350aae2368d551be605b2150c60723490646118823506260642140c2810832103c77242819daa1094780426b8bf617fc3008e8684bf031401d42438482106469d4241847610bc20b8d30847710cc2188372841f10fc8f141fd8a8a1f8a0f6cccf022d07968588f5c834b17c44d141318262109439341798286061a098c131084e103c69841319a4e106c76640e78a8e3912059c54723d902c60eb909c81533ad43628eae812f1b2c75b4081867a039c075813101ca207c0f0809702f202a413c8533010215c41ad80b301b60692054c33d01ce025c4d7881f02f203ac05884a709422a4204bc6b501520cf406d813101ca078404b803b02461dd44e581e5018a155a0f2c39703da07944f441ed8f7222f440482ab12e1079655781e5145d025e19e80db026203940f080970246238c0d2c1a509422a9a0d2c39709422a944f28a2b0eee079204bc097094e2a4a04bc775067a036c09880e5073e07842c284a715322a6c4f181a5072e079445c84a1144a3cfc54880c506ea0dbc09b83c50caa025a0f0c33112f9077e2c7879700a90776341854f0e29076e26180fb0abd075e2df824083ab2804501865d13f9070e7d1820e836b066c07680090f5200ea0d3c79709ed0426004810906ae0d1400c865504be069a072c0e5011d067e24787d72229065636586c30da23c720c9c0c5090647e44db418f818a19e4241417d888e4022007c427001d028e2c580a2801f003c47b416d801e12ca0abc05b08a1054671585ff1c5105262c885b105d216ba01dc00f0075044611c867f1ec50436299834e820f0eac29540cb8cf2032a077c067232503662b8871281a742e411740b9860a0b5c21984271db102ae0078a6481431504454408f801e271203cc40d00f101de0b787191afd01ce3c886c0801f168c03981dd03ae028405c800f01a624ec4a38753127e01dc055883480ef01cc0ee80d303ae24ec05080b9128e1d4c49f8077128206042d089430b46127c1d7811104860c9c150808f1295034e050849f018612942ab89b08173168c07780a183be01ca047c0c50cf2067c09980cb01ce1dc2039c08f093e01cc4d182f10142199c08380e702f205fc058c7a90999028605089c080e7143403940a1811e168c077408f83b601ce4a680b901b2268c2d180731312034c2bf91fd028e168c0398377065e40dc192810d011e2704058800f029202844dd41498b4626ec4ca82b320a2100445d410d8b3641341df40d9934625f42d183b101a606d400740d386f20efa05cc0b901a603644f680b901a603642cd8fdb03fa3f7206cc9c903aa052482c40d3a0f202e64a680d301722694069c0d311b102ee0628f7e81730ec449b40a186ee02e204bc225136d003e4e58097001e07740eb849f12c604344a6409783be003e4d184ab138e0f5c00780778b4601ca007c78d0b46166c05081e101b21a7c19d845d093e01dc471831521ae025c14080bb0dfe003c7da84350a7207fc7328f1905a2376a050c78d0b46137c03b8097014105260be8962820f0e7c6cc40978e9a127c083863d012d04be1c8829d03d9045633e853681df01dc1b540d39e0e127a03bc49f00ee034c6f080ef079213f2077c0770675034e24f859b0676034c4ab81d7130502de061832d00b604da03bc4f5093e166c03b8de1135a02dc3c689c9047613a405dc78d079a0bc486b831501b207840b6869f1f9502de24f80771bc202ec05b84e9093e0b0409784f50bea03bc08a85430a9e04d40e18169001e061408989cb12e20acc4ca88bb04d60b2c0c740b78176127c03b8de109d2127c09789ad1bc202dc0a889cb12e226544a6814912f905461b487350b06127c0e180db139625c44a6897d0d32064c1cb859d046e0bac45c87c10fb63cfc3a5874904a20b1a097c0c50cf20e0c7ab40bb80ee127c4d689c880ef127c2638077021a065203bc4c706be166c3ce849f0362) (ReplayFast.packedGroup 6 0x14d431c863f04c6110c71880210096049403a84910f6e38ec7c3828504be0a1e232803a850b2f342ec85dd1c7238f432587d51f461d3c43184d10e1d098e0268e3304f6110c71881250d6a003c71c86d5092238ea105c00b07e5013684d8de5087a390c14282211c4e082c71f82fb0ffa4244184860b1a0609240268e311b0a438418b82631b8d0a1685c822c841710f40c6404da1363794026843d04161ffc1a4822b1a06043c124848f1c6243846e34283a3c601c409a42818b223432138c5e7212d09b6375828284cb19ec2f9875083db07b48f7416d881a05b212fc40d07b1097620683fe84af129c4d84249884e26c2122c5251361090e20b89b0848310cc4d8423da3a60a2211bc4250555003e010800e82a3189c0a841eb853a0e52027c04f054103c64d480f083c3422c047417d8bce05f2040c081011d069e0f0808e832b16ec0474173884626c2072c4150ec5037612685db04e20ab4408880f11121abc2dc4077849200ec061820300ee0e140ca82490076030c0728575118e24d41fe81eb1196060c4e04077849200ec06180e506ee01dc06f81a701ba258203bc385032a00ec79a80e50aea01dc4b0895307fa07ac4aa8367138101de03b816f895226c203bc385032a0bd4124803b018603942ba832904f227040c4872b02e605bc092807710a233fa0cac195049200ec0618203895a23620cac9c700763cd412480c301ca15d419483fd03d6037c4e081951332259c4ba88cf046e0a6c0b98202832b1e5c269413f86c20a9207fc195047a0ba2036c06d012a04fc07f423fa096023a11ec6bb0d8a3ac210cc62300da163c20541e5810a01fc00b418780ba1f9c8ad8186822b00ec10c808f0a5a079408a423b9e86101a0dac1b5136108e600a801301fd086612f8136817302e422a89b0842317b480541ff87f226c20fec797016107be299808e83bb14d404741d58d4218dc7aa41d18cca07446b1824d1ae1074612582511cb10726243866a8373078c04741b7926e24e43bd891e836b347c68e841b1d7506ce22781d4830b0f4c4d841718a1214fc28341418642095a09cc6790dc504c62c8878f00a904b62a285ac82231b4479040ed8b1e023a074c13908a5035e1d58d7881a30cc404740978aea44340d9910f00b60722037c3ab063901ae0588797073a38b41ba82391ece097c12e8225043221bc0888290806b01ac29780b10b4a1dd406b840d000600d47b3823906ea15bc05d839d1fda1264153824501da03a41bf835d10de0afc15a855f02620884231406b81ae103401a8f6704720dd42b780b10f1e0e747168331017601bc2c784b71a1a0ad427784ed05c60dec46f828500d63e7a037c56f01621dd406b840d000600d411c83750f1e1e5c1ce8e2d066202ec04b81891fda01bc122835d057e03b443780d1056a3dcc27640ed9ece08e41ba8663044a07ba068c40d10de0ad406840d7806a3d9c060823906ea0e7471680bb136215bc29a871503fa15442a9835d01ae13bc09681b681af0f8c1f2886d04da13c204bc37f03a100d606b85350a3a26c406b8535211e025c8f180b10f2e0e7401a8343078a035c04b822b0b4a423c05d878f0e5608f41ac8357028204cc28b821f05263db40769029220d050611583510662050404285288283423c0c4872b10521394076c28f0501025e06b8535211e02ec1988189006a08fc1a880b1026a04dc143837d012e04c42728039105214a204bc78f0f2e0e74716809681af0e7401a8343047a08fc058878f0f2e38b405d8141026a04dc07682a9050e035c0b889b081af423c79e83e507be035a0b8d08f081a0df409c80978122423c04b414183fa15bc84780bb06620624058878f0e560e7401a8343078a08f41a882650932022c10f822b002e0df441489b1051e0a0427584c100760fa46c18625050e06e209cc2410476090c6974035806a00ea094c08502e100d67f680bb01621e3c84780350f2e1dd41ce8e2d066209a40808189030a04a409b8133000606d41bf82c5027212ec414814106820af408b83c5042208ac24182c30252423c39584c513620a3c00382b3052d0616162908f01760cc40c4803501621e5c1ce8e2d033612ec414834106aa0af41e2814103fe077415385a506fa04ac0c242c5813e12643d484cd002d0ace1598027058e356c365837085673c9420c8f0c852f397c20c8e6a851f423c1c6421186f6138c7b9830b025607520ffd16709161c320c2c6f3220e3dcc0ea41419146459c1d385a502cd00d62b780b10f1e1e5c3ba839d1c5a0cc405d803b013e423c01a802f1006005c0cd8153028206140eb88a303fe13b42d285350006102426d845f01221cac4d8838d050107fe847906b052208044e58963132a0acc18689c0830b0e74401908f06621da4058878f0ade1e5c0ee82d1030a04ac14782950422088c0e184e5136206e61628962830b120c2728116806b00ec09b80b1030a169409a81b50eea14d400184db08ee03b43d4839d07520f0c0a98035211e02ec3c787970372025e395838d138e001c35b8096830b00ec09a80ed026e1ea40a08153006a0e742b780b10f2e38b468680b30aa206141d483c303fe41c445184ec83ff12240ee83e9046a33ec11641b9876a3db484b81ff045d02c61ce83cb06820cc405d80b1052e06e401d857100aa3644073854d0312))) (q (q (ReplayFast.packedGroup 6 0x10f42218135016a031406184650d6a040409680eb008215b413681e70d22069c73b8ea51a363a746ff860d004207dc03a80790f6a089c357883d1d29069e04785710c221f5479986ac81d7023c01d8257021a00d406286b5025a04d405f857108ca040407583c70606069c10b869104ba1e1c02c89c908be00fc31c89d51d6239dc68d8e9d0cb6029212ec6b501fa0e34395825c850b022c12b426d8c3a25da0e1c08f0ae218440e14265811e04dc224844723dd098e13c825684bb04dc01a843b1d6e1ad401d80c50259096e04780030eea1d12123c6050db9055e0ab903e80c301848c941d99c0613ec76341d384b608c20a5cd4d04f63c2208cc491032903260d58924804f07e412181731a4500162db8005004d01a68878068815f14cc01a803b1bee272c05780c901122704123894d1346073c4b180d112fa24642ab80db018a028c4b840c98a6603244e040af807637dc29985350a42270405780c9807601cc3c8838b029502be01a89c1139600ec04489bb1392268c46c81d903a63cd42c98971054612544be82d9015e26240a3811923e603244ca414b807637dc29a852102961e4433a80e71bd6110c371414b89ea00d404489bb129a27244c4814b015d091e29a852105763c1c06181b1026e051c2228f8d01ce1dd44dd89c9015f12d40578988835306a484b423d8c2208d60d48642842b11ec10a401f803e01d210fc21f00fa1a5c77d421f9dbe068c7674203890600ea100c01f241a45420e9c1d312c5034e30586e701a507f600f920d0cbd07ce287840283d716fc2c041db82de24d20d4c63d138e066631f8256832b3a7434b8ea48317062c34b827b1a51062e76782491a65060e723807482831e2c0a0413f87be14d48f741319a7a09ec77b412f8cf60fa41328705031617da091cd4f1e4609ec4298f0a81b31dfc4d140d581aa1a5c13d8d2c81ab34e41248ed6817709246a040b1849207e476d40a7814e164c68683a50776071c29d817703e5029e2c983a52266071c0bb8362810f090478a408181023b741248d3e810305cc0fc8d2c80ef11841cc40358076023c01a8df700ee023c01d80350822258a03bc9c100ee023c01d8035082204fa03bc9cb011e00d40fe85e112fa060c4ca4035806a029c04789c700ee00ec09889cb0d1a02043b188b9117a3cfc40481eb010e272441c894c810f06544be4081811e020440f8962806b023c01d80bb0102207c2b8803512e201ac0628133073204dc043809d235e03640458cce806b023c01d80bb138e020440f803512e203140998399013a3fa412b40a7811e020440f8077024603543ba89c7007604c402a80b1014e10ec01d813113961b4c3648eb1035219f44b84123811e020440f8775138e00ec05d81310162272c0d489c112fa258c716812f0736265205dc08f0102207c09f4081938e00ec05d81230406020406282990265048e05d803b138e055404781230f2a08041cd81990532246410141998ae20664040859320961c543b387a3090a1a1421081d703b508060c4869d073e02042c986e48177271c05d8081040502ee4e381890176080a0c8c203138d048e01d812311a60622091c123011d055612b89c6827f01dc06a41118d960442096c361027e25da04fc09f016f06c405b8f9c820f00ec79a89da815712442498da2801f049c365800e8113091c4d1406d88fa1b6c05c40518d621382026c5b1011d0116096851a800302ac0268e37011e14d40008d03008a1b1471c812500a206cc1fa813711b101460008d03011e01340228125047a02ac29980ef026a2362022c0011a0602ac0478533009a38dc0288d85021e01142498e33086e38c42e98021232e340c055804d1c6e389c300807522ea18a2028c0011a0602ac0268e3702aa357c0288e33086e01b47188021007611940b2405182aa357c0288e270002340c08380ab011e14d40268e3707ee17fc02581b307ea38e42e78629092221e40448e3a82ab014471380011a06041c055804d1c6e046c00d82371c6210dc71985ff0096124403a8e3b0f6a022614583b520060644188825d121638fa028c001009a08041184001820e02ac0478533009a38dc222843f022638c4719805b0ba617fc02884dd0c52357c43d8879025602547c386af043e389c000893280a302ac04785330226016c21f8e33088a38c40268e3700a22f3411e86cd0d8a390471c85a50b4e02244e084ff1abe025400b88931c7e140c6f281430abe11dc0aa4107809a38dc0558107088a38c421f8e33011e14cc089808b045e13fc6af849102ba38ea083c04d046901b604a85fb0c0238ec71380ef0a960a2c036400180020a1c7fa40ab8156013471b82411a0502ae0558e2f009a38dc03e81a31c6238cc858821f1f8638f47138e3f0dce083c0268e370c0213d42898de501a70bec184912a8157013471b83250346034c719404d809a38cc03c8d03089202ac34b8e3121c205f485882fd0066371c2978e3d022627ac09581b11abe08ac0d08e2f05de0b344a040ab80f2340c224804d1c6602ac34b8e30815701e468190e12162371c71e81071c5e0bbc16680aa820f01e41158d0280f30134719827b011e18e431f8263088638c4142802104f6012c2488e3b050e041c12f88430f7e01e2083c5d90bba38e471e864b0faa3e8c1368106850b0134719827b011e) (ReplayFast.packedGroup 6 0x185400d8cf504ea1b7c11a401b81b606ec0bc89ff030a04d449540078076008c11d80830162050c85c8e8b01c2099407a818d1c32001c18482fb0ff21ff47db9091041613d4076850b021a445488391f91bba35d4733803d003617342df81f1080e0b040b1420b84ca063400390b91d1603d470c82fb0ffe0d24105807109ca36ec6ee810f091d09960fc8f12828702c44298fb10016050c49240b18046020c76f82651ba618541798da722f6382442984f5217239fc058810f031a067c184800684cb008c76f861505e6369c8bd8e091f62214c01d80830162043c086816302be0aec0bc88f8847732d463a85e704dd086635880928107008c6948d410bce185410c808307e1086603c86150bce214c7d882f301da002c67a83f3021a0294257821880470904694802304ce34f2011c03b04ca04348fc8d070baa144c67e8511000e142c07684f515de03848838cf12172008c68782fb0ff23edc0f882c101a63524857823a84cb01c467a91cf0433125c6a3420b880a100c2df820a83db07b40d1807d1b9d07b66eb86971ba103a60d182411a6d02ce08881dc81533c0c1208d38813f00ec0dc8265006a069402680a90432272c13280350eea06e405980330182030c0f6809f01d2268a018c03105f20ce20dfc1ff138106b60f48aa103d20b9c18f40e381c60a4411e40e384ca270405480b305fa006414c81bf1396088c14981b904ca06b44be89630d32038c0ff8db2853304ac02686db022d0a5e05f804c85231b640264265815202cc076814304c908fe11f81f9048634e211fcd3f04f63be20c4c2bd03121cac0a290c30981084e0cd84bb220d03a64b889630c5e25f2054c0b3026e084c054804d003202fc0d580e91bc6030c11f81a4842703fc03c92108167006414880b3009a1b6c109803a8523095c14780a9815203b4141428f80f200ea143c615046907760ee819900690776026819903ba0a1a144c6971c150a1e026828701ce03fc01d834b03490a1e06b804d017203fc29d4285897614ea050c0a106dd05de1d2817707b90a06140807d0d2e3bfa140ced303463b8a136ce9903463a5a12ec1a31c0d095e12b825c804f009c1368d250d2e34ba13cc1ad062e04d2136c27b04923b2a132c1f70159098e27086b10085095e133824302e63b320edc25703b5067603c819d1ebd097612e8ecb03463b6212ec69700fa3bd2047c2cf011d029e053808e845b3e2c04741418282023a09fc13f011d02be057808e808b011404742198502023a10bc219011d077e0ef808e830f061c04742139bd6023a0f6c1ed011d08261db808e80d701ac0474097812e023a100cd91011d039e073808e816702cc04741498292023a039c073011d07de686808e822f045c04741cb8396023a0dfc1bf011d033e067808e80ab015404741e7936a023a0f1c81f011d075e3c2808e839f453c04741c39bee023a0ccc30f011d0306060808e82f3479c0474143a11e023a096cf8d011d04462d2808e821b14bc04740ff8ade023a075c591011d035e2c9808e817f1e5c04740b98b5e023a054c5ab011d02962d4808e8123169c047407b8aea023a03cc571011d006600c89c680df023c01d86b5060e036433d866d076e272a031c0d7011d007e2349021003d01661d08cce80af03440d24041811e423c2b882791f1a12140d58cce8033006401d80c3050a04da00cc08f007615c4131808f007601041428137018a02fc09a86b5003206cc03380ef01fe102c0eb878700ae0344181825c8033023c01d8041050a04dc23e80ff08ea02fc09a85710d6a006406883c700b203f200cc08f007600d4142813708fa01bc02a8135008203fc07786b50092364c03c80190d8a30cc7508c311d5a441c28180631bf5006623e80191d4630dc00391070a0637f4031c06302f101e601d847d018a02fc35a86d10d9604b465a80191df6001c29491070a06050c70c406f811e00ec020828500de16442d289cb01b20444054406f811e04dc09a80e91a1a02e4033858f08fa464c07f40418076010413282568083023c01d80c30082078c686858f00af00d40d24049806a251c4ce81cf12b90106047803b050a04d406280c3017e1ad412b810d088600d402085290092026c145828d038616443c386a500aa364c10988e909820e1c17282dd04590126047804104d200ec1428257021a10f42218535018a02fc23286b5020201bc36186d30d9601e402b82271e3e0b0403d85310f6a1eec35788210092447473d40498092082423385b5014a3b4203dc0352362348202bc07b1a2234ac69a8d0900ae18342348f61041101ee03d8ed11ca23a04025801f0c1a391a03dc09110861efc03d407980760314142804100de1b2c36986c3026a02fc2948257020208740478617033600ec0868035087a110c29a857108ca1ad40cc8221041a03ec03c80eb1a8e353c69084772182169408187470abd03ae298804b0f6e3e1c0488ef11ca23afc774820121823bba048c02108d2097c73a8e6f0bba430473940799da234d472d807b204211a2037c08f04d2095c21e803b021a1ad403c84910d7e1adc3468ea71d46272c2d285e30f0e3f5c210809103ae01bc10685c880f310f4221846502023a9468d8e9d0096008403a87b70f6a3e1c357846904be01e42da821d041239da020c08f00760a1412b810d006a)) (q (ReplayFast.packedGroup 6 0x11c36a814b1d4e07f42478e610f6e47e411387d1098a138c763814d059a3c3a010c03b00f2185400dc1f30171003e01d824903e202a400f800b001e01c48e78dbd092e048a007ccc30152000c07681990a22142c88391f91e52059c6bb8e6d2172003c00d401f847e020400f802104ce07e46a24021847e020400f80871a7d007e42980ed0332029403c8fd4801f3a342ed82530179002e0078e0b003e00842f3800b1c22090c13d8e171a02402c0cc81be8017008400f800f1c163ec4429800b03322492010c01f001e382c70d82410346099c6808e111c2e42c47e191c300de388c7128e210ba2180c37386bb0c561b8443d83191561007e0078e0b00d20132007c3d1005200ec2328027001e04040478d0100421904026843d1c22012c248801f00ea38846fa87b5043a1abc6fc846704d2069a013c02907a209240d48e431a01003e0278d010052009c21e8e11092238840258021007600fc2498d811c02003c0938e1f12621b543ea827707f609a40c18df8804f013c01d803f00520f440eb802703ce03ac09e81bb1b02125c710404f807600a41e884490882075c0f38e1101d606ec039402980b6013c014405b9c36357403b8e00809f386c3688e00805300ec02780611c36174c0e383d108ca05b44278f8704be00a46e2805b1b02124c708843f0099016e016812b00b6025443480cf01f101860e38e1b1a0200ec01084651fea37cc0b6404f838e386c1e8803b08ca00fc0278d01036600840878d8101de38842fd8164809f071c01d803f0202386c2e983d1012e075c225868901ae085c03085f902ae37e47108d81009e406431440978202386c2e981c7087e384424884931c4236040ae805b012a03e46fc8e0104d213e480c846680ef1b44090823680e712447104069888a3404092800d11b100de03d824f006e0cfc034406f81d63f0c8e1876c80bb1dd419283cd077a268a01fc0ed03de075a01bc07b049e0a541a18068805f1a5c0d18e4c804b00640d9803b004a00ba008c9c1002207fc11d401184ae00dc0d9802f138e00d429d80ff0022036409787091396040c0378172806f095c0ee853a804b095c29d81dd017e042c4d183b904ae14ec07f81b300fe009409987a9001202cc12d84bb0abe00fc10f818f021602ec112811d0225009612b853b036606fc09580b704e200948a981ec804b06cc095812d08c207940ee80bf090609c40c78465010a042c08082570d6a139c0a98281020624040bb807704d208341b88e491cae05440128164805f00bc0168187037e00bc887805b00ba00d44ed80370396037a02ecdaf00fa369201bc2570a7619140398035036e05bc12b853b005e443c02d805d032e000c0df823b022200dc10f80350206033404b890301ee07a41128113049a3a8403e8e9681ef240c08f89ca806f0654262825708ee00dc26c84db02260a0412c81ec805f00d412b853b037e04b424184610cf219d4017809702b203dc0818141036e08ec4e583b31aae1b5c1278903023f234446580df0145040e0818339017500be01a89db037e09c40c3802f03da068408f88c484e335bc03e8d6a84df0a2c2b642118d2e12440d18ee083ab1a5c24884931b510626395818903aa172a104c66b04de0eb427941c583ba09920bbc0d702ed064600c819082e73ccc104407780ee04b208cc11902e505e610882b92015042605f80188013066c00487a90211009e2268026827f01e410040b7816e030c09f809e812f025c017847113d605e20c3c0d713d602340e28013030d09be25e84b90a7509b625f828484cb14ec04f41f79e121a5c77640af807602bc0fb425d892e36820b0c2d502c106de0b781b684773c0c03e8ed6841717f4315901905f507c669682411dcd071e03e8e1a832b065412e8e048377184487b4177874a05dc0e341a9851238420cac07d0d2e383a0c5c00d009903a60748d4304f63c020c2c28f040102a6054818504f635120c2c1a3015105ce6ce84970329050e0868282826311bc170411b9c9e1a5c72c410b84da1a5c03e8ea0820b35b434b8d708073041401c846f099d04166b286971acd02ee05d869700fa3b0a05bc0ff0696118405b40e384e64492070c1ab07e502ee75e81a31d7502c603d80b881071a5c13d84911a5500f601e86970492345a01ecd1504f63a5a01ccea30d2e3a6a006c0af0031001e00d8007031600f47ea8079124a00e438d800d010602e2006c00d000e07e409840838036001c0c5803d1faa01e44928039090a156c8fc800d01c2008c13d8d710236020a01ec03d001a049446c408384c20744481403d800e062c00d80e101c6020c648803c810709ec006403d80460772006c01b000e062c0708d3315de090c098800d0046077406440238222032409b81ab09ae441c6f1400d800e062c00d8d33001a353413884911a8d00360038d33048604c400d818b001a00e4492810d037d00363ba800d00f21c6c05c400d800e062c00d8d33048604c48708de31faa00e4678800b001a33dc1d9810b11d5006e003801b1a66068c6a0401b848209ec77d4011806a0c1a003c011000e01f405d4011800e185485c917b05e6004400d81a902f20a4c09a80de8037092467a40118036040442980ed0c2a0bcc7d88105017201ec03c80108037214c0cc80ed000e02e403c8249000e05cc69e909b19fa) (q (ReplayFast.packedGroup 6 0x4c04280bf000e04ac01d80c3016a08140d24007800200140d9801300121b5c108800f00fa001400081b3000e086c00980090dae003c135809f0216089405d83b9004a1ad40808e7d1da2038c1398053055e065440785150d5e010c76a400f813e000400281b30026042c003822501760ee410d8009004a1b5c35a81011d0a3bf4494827300a60abc0ca880f0a2a1abc021827e800f003c00280010366004c00486d7000e1ad4080802f1cae08dc724400f800a00040d9801300121b5c01d8007031e042c1258970800f08441384001800e0004115801b0db61b6435a80050202003c0958011037a075400f85db02320ee412682b1102222247db911902b63b4200fcdb1092e3c12007c007000208a400d86db000a120c1308039001e09341258104801f001424181bd14550006114801b0db6001404f80010236003c095801f09060984515813108d6358200fc11b04a2074434b8d60801f1b643f4400780361b6c0038005007a02fc36c803b10de268c1dc81b5044e25c41268083001d002610180058076008c04f80050042096c0d5855900b20db413680b503c9001604f825b0046008402a87750356007c03c8005033a0eb4004853b23f203840c985c3004e00640e186dd02f21a2c014802b090a04cc2ae80db013609bc294828d045e05840bd90550a3e05a44e580e512c500ae23a9107042a0d341ab88028053002400c809f004201540f0877507a2148415d81b1028e27244c481cd1375009e010818102fe435c23c40098042096c1d680050012007636e80188013008412d819d0046027c0f282130266036c03c807f0012157c22f845709ca06c41f4810d075a42c400f80050a421a2c01380d102aa070c0df8247031213048fa871702d2007402440278266036c010805500f208e40538027039e0062013c68b0eea03f405f81bf01e2272c1c6859f07aa1d82011c0210356096c00f8005013e04dc09a80c505b600640e186dd0046441c0cd80090a5201944768233046247e4161810d06660e3437680e88047001409b82db00321b740e181350356027c26b826d01c214a40fa4021813e03b40598264803f027c0a181eb01c1001604f80c9021a09e401d85e70032027c064863701f604340df84d701664384010801f000a2e2488340218032179c01040058bce006404f80c90c6e03ec26b80b3007606741f5810d037e138c26290e10202007c883821306a60d1464b81e515c200145eb822705da3c7a00fc971019203fc04f84e3003218dc87080b30bce03ec01d82091f92157408681bf03a208a411380070046007a010c021026e03144b6402185fa08a40fd401f803e017475382511ae5007e6b482511d2500762c2833702e1003e68282491c91002e007800a802302ac12e8ec48017004400c800b0076070c04440138022006400586e3007601e433a81cf0111004600c818b009a077429d81df0075003e16b818b04020712005c04d001a0714005801d00260f4434b823b001e088c744400f80161454042801d00261a5c1e8823b045239840cc80ed01623c4400f86b51d4e04040078f0b0daa07dc23580dd002236d2007c697001608a473083d104563fac00782631bb1007e34b8ea707a208ec0058235045608f42fc8617001e02147858e891fd609cc180820700a23762009c013001600740088ed7092636aa00ec513038900460ee802b0a76039c00e400f9d8e1a5c760400b8036002c007804d01ce00ec03c812d08fe0804016820f0022061c0a48035044627ac4ed81bb020e05ac01b825501ee0a7c4bb401d808200ea00dc1850389002e007800b00270714076819900aa02b2005c00b001e00cc191808d13d6017c009822b003e006c01380210039009e3d3813f231500860078323008a06fa00fc00f002608ac019808d064642bc02281bf003b3c0c1338ef88037006c7308dd91d1236d47878f03003a3a9a00dc1a30035007610c918880373c9c6de8e8d1cda377c75780930c1a3972009c00f0066023402f800b002606640be822e8027004c007803313d60c8c0058113009a42c417781bf02de376476382c91199004e007803313d60c8c861808d00be002c00d90e1008a07044e081bf00263c3a00dc00f011a017c117400b801e08948fc8199001e086c7dc803300160c8c4f5822903b606fc37086e3027209f47638e8902de240417f88cf056e06b2009c00b048a13ec0ec8e891cc20b2c195400f803e002c0078013048201f469686270152006c29d84f50a22354c85c84071a2642bc0698d50803706642014013801e007c00582410c4e02a430f86230c36000c57e8d4f1a26354c03e86bb1a5a004c6a885d10415004e2df85c709c63d0c385853b07da0b5c1168473237d003e0078d45003e00ec03c801d0026006c69c4013801e351401d801d046a2bf400183f7037e03540768199039224948fc896b0296032c685801319e5007630886151a9e124469c401384a625c2007c01f0016003c00e816f01aa0a1c35a861503e6092464181bd21723ec4429818d05e63a0c00984f50332142c7798dab0612125c77886d5000e3a7c0cf80dd1baa394c0af81630fea01ec1ed8f4d05ed007600f800b02aa09ec87080211bb200740b780271e163a9c36f907f05b63a246b9821d044239842478ec704961edc7db848c804f43846ec801d0276) (ReplayFast.packedGroup 4 0x1910002236400180af02dd000e07680350002035c30440018002000c003801900760034002804d0dae045c06181a4800b00040028018800f006400386410001001e00381370002006436e86e100760034036400781160002001c03b000606e2002c00d052d000e00680018012002c3ba8003013e024403f808500020084141850b2026157c00281e5013a001a002c09f0012002c00085810b8a0a0c086807f238203d43ba800301223f0c0108015018e001408a8365018a003c3cd81af00c60e62007c0c503c601ac1cc4005813e002400580910eea000c0008283004216042e280c70212006404f800900160004042807f1f620a0c00287750006024401090130a16157c8e086dd08ee04cc06d8021013e002400581e100fe00048e08fb10dba195404881cf00ae00240058775013e0004141810d001e00444e480f3115222d44e5859d12f90046004800b0eea272c4b880a312f5003e004800b0eea2a2c05089de800b000485c809f01ea002403f8fb1001602447e180050182053c6f08a07006205d2004c001013e04dc09a809500ce09d4004828301ea42e42858231046604a400b800f03a60072007c2d305be0512004c001225204d2000c0010031001e04c81328003001400080250366)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33349 : (runProg 6 (evenMask 217) (s33349,get4 s33349 0) p33349).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [51] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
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
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h20 h40 h60 h76 h80 h88 h103 h104 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4109 u12 12) u60 60) u76 76) u124 124)
  have u81 := (R (R (R (R Z4110 u12 12) u60 60) u76 76) u124 124)
  have u33 := (R (R (R (R Z4111 u12 12) u60 60) u76 76) u124 124)
  have u97 := (R (R (R (R Z4112 u12 12) u60 60) u76 76) u124 124)
  have u84 := (R (R (R (R (R Z4949 u12 12) u20 20) u60 60) u76 76) u124 124)
  have u39 := (R (R (R (R (R Z5033 u12 12) u60 60) u76 76) u103 103) u124 124)
  have good : Claims4 f s33349 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3506,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z936,(R (R Z5307 u60 60) u124 124),Z936,Z936⟩,⟨Z1799,Z6414,Z1799,Z1799⟩,⟨(R u49 Z2579 49),(R Z7342 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z174,Z3799,Z174,Z174⟩,⟨Z1172,Z5733,Z1172,Z1172⟩,⟨(R Z1972 u104 104),Z6564,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2782,Z7593,Z2782,Z2782⟩⟩,⟨⟨Z353,Z4806,Z353,Z353⟩,⟨Z1369,Z6030,Z1369,Z1369⟩,⟨Z2205,Z6778,Z2205,Z2205⟩,⟨Z2979,Z7785,Z2979,Z2979⟩⟩,⟨⟨Z557,(R (R Z4978 u12 12) u76 76),Z557,Z557⟩,⟨(R u93 Z1534 93),Z6190,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2365 109),Z7067,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3278⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3585,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1024 84),Z5466,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1828,(R Z6450 u88 88),Z1828,Z1828⟩,⟨(R u113 Z2616 113),Z7394,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z247,Z3857,Z247,Z247⟩,⟨Z1210,Z5807,Z1210,Z1210⟩,⟨(R u40 (R u39 Z2033 39) 40),Z6600,(R u40 (R u39 Z2033 39) 40),(R u40 (R u39 Z2033 39) 40)⟩,⟨Z2820,(R Z7654 u88 88),Z2820,Z2820⟩⟩,⟨⟨(R u40 Z369 40),Z4859,(R u40 Z369 40),(R u40 Z369 40)⟩,⟨Z1411,Z6074,Z1411,Z1411⟩,⟨Z2242,Z6835,Z2242,Z2242⟩,⟨Z3038,Z7836,Z3038,Z3038⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z5008 u12 12) u76 76),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1583 93),Z6242,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u40 (R u16 Z2453 16) 40),Z7119,(R u40 (R u16 Z2453 16) 40),(R u40 (R u16 Z2453 16) 40)⟩,Z3317⟩⟩,⟨⟨⟨Z87,Z3639,Z87,Z87⟩,⟨(R Z1091 u81 81),Z5532,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1854,(R Z6486 u88 88),Z1854,Z1854⟩,⟨(R u84 Z2673 84),(R Z7511 u88 88),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z287,Z3886,Z287,Z287⟩,⟨Z1307,Z5956,Z1307,Z1307⟩,⟨(R u109 Z2128 109),Z6668,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2849,Z7696,Z2849,Z2849⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4908 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1485 93),Z6113,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2312 45),Z6869,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3158⟩,⟨⟨Z768,(R (R (R (R Z5044 u12 12) u60 60) u76 76) u124 124),Z768,Z768⟩,⟨Z1628,Z6284,Z1628,Z1628⟩,⟨(R u113 Z2507 113),Z7169,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3365⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3735,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1144 u88 88),(R (R Z5614 u60 60) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z1906 109),Z6528,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2754,Z7538,Z2754,Z2754⟩⟩,⟨⟨Z314,Z4756,Z314,Z314⟩,⟨Z1348,Z5994,Z1348,Z1348⟩,⟨Z2175,Z6698,Z2175,Z2175⟩,⟨(R (R Z2891 u88 88) u104 104),Z7755,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4933 u12 12) u76 76),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1502 29),Z6148,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2329,Z6949,Z2329,Z2329⟩,Z3234⟩,⟨⟨(R u16 (R Z798 u12 12) 16),Z5148,(R u16 (R Z798 u12 12) 16),(R u16 (R Z798 u12 12) 16)⟩,⟨Z1751,Z6380,Z1751,Z1751⟩,⟨(R u49 Z2532 49),Z7285,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3540,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z959 u17 17) u20 20),Z5421,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R Z1815 u97 97),Z6426,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2589 49),Z7357,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3811,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1191,(R (R Z5747 u60 60) u124 124),Z1191,Z1191⟩,⟨(R Z1976 u104 104),Z6576,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2786,Z7604,Z2786,Z2786⟩⟩,⟨⟨(R u40 Z357 40),Z4817,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1380,Z6040,Z1380,Z1380⟩,⟨Z2214,Z6802,Z2214,Z2214⟩,⟨Z2991,Z7790,Z2991,Z2991⟩⟩,⟨⟨(R Z561 u76 76),(R (R (R (R Z4988 u12 12) u60 60) u76 76) u124 124),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1554 29),Z6198,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2395 45),Z7085,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3294⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3593,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1031 84),Z5477,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1832,(R Z6458 u88 88),Z1832,Z1832⟩,⟨(R Z2649 u60 60),Z7492,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z267,Z3873,Z267,Z267⟩,⟨(R Z1222 u20 20),Z5843,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u40 (R u39 Z2037 39) 40),Z6636,(R u40 (R u39 Z2037 39) 40),(R u40 (R u39 Z2037 39) 40)⟩,⟨(R Z2834 u103 103),(R Z7673 u88 88),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u40 (R u16 Z373 16) 40),Z4872,(R u40 (R u16 Z373 16) 40),(R u40 (R u16 Z373 16) 40)⟩,⟨(R (R Z1434 u12 12) u20 20),Z6082,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R (R Z2266 u12 12) u60 60),Z6843,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R Z3047 u124 124),Z7842,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z696,(R (R Z5012 u12 12) u76 76),Z696,Z696⟩,⟨(R u93 Z1593 93),Z6252,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2482 u104 104),Z7133,(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3649,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1106,Z5547,Z1106,Z1106⟩,⟨Z1864,Z6494,Z1864,Z1864⟩,⟨Z2705,Z7522,Z2705,Z2705⟩⟩,⟨⟨Z291,(R (R Z4736 u12 12) u76 76),Z291,Z291⟩,⟨Z1321,Z5966,Z1321,Z1321⟩,⟨Z2146,Z6676,Z2146,Z2146⟩,⟨(R u40 Z2854 40),Z7725,(R u40 Z2854 40),(R u40 Z2854 40)⟩⟩,⟨⟨Z466,(R (R Z4916 u12 12) u76 76),Z466,Z466⟩,⟨(R u93 Z1489 93),Z6118,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2316 109),Z6875,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3181⟩,⟨⟨(R Z774 u80 80),(R (R (R (R Z5054 u12 12) u60 60) u76 76) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1655 u80 80),Z6350,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2515 113),Z7206,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3741,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1148,(R (R Z5651 u60 60) u124 124),Z1148,Z1148⟩,⟨(R u40 Z1935 40),Z6536,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2762,Z7553,Z2762,Z2762⟩⟩,⟨⟨Z329,Z4764,Z329,Z329⟩,⟨Z1354,Z6006,Z1354,Z1354⟩,⟨Z2180,Z6706,Z2180,Z2180⟩,⟨Z2916,Z7759,Z2916,Z2916⟩⟩,⟨⟨Z512,(R (R Z4955 u12 12) u76 76),Z512,Z512⟩,⟨(R u29 Z1507 29),Z6156,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2335 45),Z6983,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3254⟩,⟨⟨Z883,(R (R Z5180 u60 60) u124 124),Z883,Z883⟩,⟨Z1755,Z6388,Z1755,Z1755⟩,⟨(R u113 Z2552 113),Z7310,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3546,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z969 84),Z5432,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1820,Z6434,Z1820,Z1820⟩,⟨(R u113 Z2602 113),Z7369,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3830,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1196 u88 88),(R (R Z5758 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u40 (R u39 Z1983 39) 40),Z6584,(R u40 (R u39 Z1983 39) 40),(R u40 (R u39 Z1983 39) 40)⟩,⟨(R u39 Z2797 39),Z7629,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R u16 Z361 16),Z4829,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1394,Z6052,Z1394,Z1394⟩,⟨Z2223,Z6814,Z2223,Z2223⟩,⟨(R Z2996 u124 124),Z7796,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z618,(R (R Z4996 u12 12) u76 76),Z618,Z618⟩,⟨(R u29 Z1565 29),Z6214,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2411 109),Z7090,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3304⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3601,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R Z5500 u60 60) u124 124),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u40 Z1836 40),(R Z6470 u88 88),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R (R Z2653 u20 20) u60 60),(R Z7502 u88 88),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z275,Z3877,Z275,Z275⟩,⟨(R Z1227 u20 20),(R (R Z5870 u60 60) u124 124),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u40 Z2046 40),Z6652,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R Z2838 u103 103),(R Z7678 u88 88),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4891 u60 60) u124 124),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1440,Z6090,Z1440,Z1440⟩,⟨Z2270,Z6850,Z2270,Z2270⟩,Z3051⟩,⟨⟨(R Z719 u80 80),(R (R (R (R Z5018 u12 12) u60 60) u76 76) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u16 Z1616 16),Z6260,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R (R Z2486 u80 80) u104 104),Z7140,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3691,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1111,Z5568,Z1111,Z1111⟩,⟨Z1868,Z6506,Z1868,Z1868⟩,⟨(R u113 Z2720 113),Z7527,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z295,(R (R Z4740 u12 12) u76 76),Z295,Z295⟩,⟨Z1327,Z5978,Z1327,Z1327⟩,⟨Z2156,Z6682,Z2156,Z2156⟩,⟨(R u40 Z2859 40),Z7737,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨Z492,(R (R Z4920 u12 12) u76 76),Z492,Z492⟩,⟨(R u93 Z1493 93),Z6126,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2320 109),Z6882,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3205⟩,⟨⟨(R u16 Z781 16),(R (R Z5070 u60 60) u124 124),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1712,Z6358,Z1712,Z1712⟩,⟨(R u49 Z2524 49),Z7251,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3413⟩⟩,⟨⟨⟨Z141,Z3767,Z141,Z141⟩,⟨Z1154,(R (R Z5669 u60 60) u124 124),Z1154,Z1154⟩,⟨Z1943,Z6548,Z1943,Z1943⟩,⟨Z2772,Z7559,Z2772,Z2772⟩⟩,⟨⟨Z340,Z4773,Z340,Z340⟩,⟨Z1358,Z6014,Z1358,Z1358⟩,⟨Z2185,Z6726,Z2185,Z2185⟩,⟨(R u113 Z2933 113),Z7765,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z533 u12 12),(R (R (R (R Z4963 u12 12) u60 60) u76 76) u124 124),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1526,Z6168,Z1526,Z1526⟩,⟨(R u109 Z2357 109),Z7004,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3261⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z5208,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R Z1761 u97 97),Z6398,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2556 113),Z7315,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨Z35,Z3574,Z35,Z35⟩,⟨(R u84 Z1017 84),Z5438,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u40 Z1824 40),Z6442,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2612 113),Z7383,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3849,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1203,(R (R Z5786 u60 60) u124 124),Z1203,Z1203⟩,⟨(R u39 Z1996 39),Z6592,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u39 Z2807 39),(R Z7646 u88 88),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z365,Z4849,Z365,Z365⟩,⟨Z1407,Z6062,Z1407,Z1407⟩,⟨Z2236,(R Z6824 u88 88),Z2236,Z2236⟩,⟨Z3018,Z7831,Z3018,Z3018⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5001 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1569 29),Z6228,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2424 109),Z7094,(R u109 Z2424 109),(R u109 Z2424 109)⟩,(R Z3311 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1070 93),Z5522,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1847,(R Z6478 u88 88),Z1847,Z1847⟩,⟨(R u84 Z2664 84),(R Z7507 u88 88),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z282,Z3882,Z282,Z282⟩,⟨(R u93 Z1287 93),Z5931,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2115 109),Z6660,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2844,(R Z7684 u88 88),Z2844,Z2844⟩⟩,⟨⟨Z406,(R (R Z4902 u60 60) u124 124),Z406,Z406⟩,⟨(R (R Z1462 u76 76) u124 124),Z6100,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6855,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z724,(R (R (R (R Z5026 u12 12) u60 60) u76 76) u124 124),Z724,Z724⟩,⟨(R u16 Z1623 16),Z6274,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2495 49),Z7157,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3353⟩⟩,⟨⟨⟨Z113,Z3721,Z113,Z113⟩,⟨Z1127,Z5594,Z1127,Z1127⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6514,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2743,Z7534,Z2743,Z2743⟩⟩,⟨⟨Z299,(R (R (R (R Z4748 u12 12) u60 60) u76 76) u124 124),Z299,Z299⟩,⟨Z1343,Z5986,Z1343,Z1343⟩,⟨Z2165,Z6690,Z2165,Z2165⟩,⟨Z2871,Z7748,Z2871,Z2871⟩⟩,⟨⟨Z504,(R (R Z4926 u12 12) u76 76),Z504,Z504⟩,⟨(R u93 Z1497 93),Z6134,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2324 109),Z6896,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3211⟩,⟨⟨(R u16 Z791 16),(R (R Z5112 u60 60) u124 124),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R Z1735 u33 33),Z6368,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2528 49),Z7264,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3430⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3793,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1160,(R (R Z5702 u60 60) u124 124),Z1160,Z1160⟩,⟨Z1967,Z6556,Z1967,Z1967⟩,⟨Z2776,(R Z7577 u88 88),Z2776,Z2776⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4781 u60 60) u124 124),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1363,Z6022,Z1363,Z1363⟩,⟨Z2197,Z6766,Z2197,Z2197⟩,⟨Z2956,Z7781,Z2956,Z2956⟩⟩,⟨⟨Z551,(R (R Z4969 u12 12) u76 76),Z551,Z551⟩,⟨(R u93 Z1530 93),Z6182,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2361 109),Z7029,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3267⟩,⟨⟨(R u84 Z923 84),Z5247,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u39 Z1770 39),Z6406,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2575,Z7331,Z2575,Z2575⟩,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3527,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z953,(R (R Z5310 u60 60) u124 124),Z953,Z953⟩,⟨(R (R Z1812 u97 97) u103 103),Z6416,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u49 Z2586 49),Z7352,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3800,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1174,(R (R Z5740 u60 60) u124 124),Z1174,Z1174⟩,⟨(R Z1973 u104 104),Z6566,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2783,Z7596,Z2783,Z2783⟩⟩,⟨⟨Z354,(R (R Z4810 u60 60) u124 124),Z354,Z354⟩,⟨Z1370,Z6034,Z1370,Z1370⟩,⟨Z2209,(R Z6794 u88 88),Z2209,Z2209⟩,⟨Z2982,Z7786,Z2982,Z2982⟩⟩,⟨⟨Z558,(R (R Z4980 u12 12) u76 76),Z558,Z558⟩,⟨(R u93 Z1535 93),Z6192,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2383 45),Z7082,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3279⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3586,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1025 84),Z5469,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u40 Z1829 40),(R Z6452 u88 88),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2617 113),Z7396,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z255,Z3861,Z255,Z255⟩,⟨Z1215,(R (R Z5811 u60 60) u124 124),Z1215,Z1215⟩,⟨(R u40 (R u39 Z2034 39) 40),Z6630,(R u40 (R u39 Z2034 39) 40),(R u40 (R u39 Z2034 39) 40)⟩,⟨Z2822,(R Z7655 u88 88),Z2822,Z2822⟩⟩,⟨⟨(R u16 Z370 16),Z4862,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1412,Z6076,Z1412,Z1412⟩,⟨Z2243,Z6839,Z2243,Z2243⟩,⟨Z3042,Z7839,Z3042,Z3042⟩⟩,⟨⟨(R u16 Z683 16),(R (R (R (R Z5009 u12 12) u60 60) u76 76) u124 124),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u93 Z1590 93),Z6244,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u40 (R u16 Z2455 16) 40),Z7124,(R u40 (R u16 Z2455 16) 40),(R u40 (R u16 Z2455 16) 40)⟩,Z3318⟩⟩,⟨⟨⟨Z88,Z3641,Z88,Z88⟩,⟨Z1095,(R (R Z5539 u60 60) u124 124),Z1095,Z1095⟩,⟨Z1858,(R Z6488 u88 88),Z1858,Z1858⟩,⟨(R Z2675 u124 124),Z7513,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z288,Z3889,Z288,Z288⟩,⟨Z1309,Z5958,Z1309,Z1309⟩,⟨(R Z2133 u97 97),Z6670,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u40 Z2850 40),Z7699,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4909 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1486 93),Z6114,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2313 109),Z6872,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3169⟩,⟨⟨(R Z771 u80 80),(R (R Z5045 u12 12) u76 76),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1645,Z6286,Z1645,Z1645⟩,⟨(R u113 Z2508 113),Z7174,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3366⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3737,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1145 u88 88),(R (R Z5622 u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R Z1920 u97 97) u103 103),Z6530,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2755,Z7546,Z2755,Z2755⟩⟩,⟨⟨(R u39 Z320 39),Z4757,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1349,Z5996,Z1349,Z1349⟩,⟨Z2176,Z6700,Z2176,Z2176⟩,⟨(R (R Z2892 u88 88) u104 104),Z7756,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R Z509 u76 76),(R (R (R (R Z4934 u12 12) u60 60) u76 76) u124 124),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1503 29),Z6150,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2332 45),Z6950,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3235⟩,⟨⟨(R u16 (R Z799 u12 12) 16),(R (R Z5154 u60 60) u124 124),(R u16 (R Z799 u12 12) 16),(R u16 (R Z799 u12 12) 16)⟩,⟨Z1752,Z6382,Z1752,Z1752⟩,⟨(R u113 Z2549 113),Z7307,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3542,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z960 u17 17) u20 20),Z5422,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6428,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u49 Z2590 49),Z7361,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u84 Z186 84),Z3813,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1193,(R (R Z5750 u60 60) u124 124),Z1193,Z1193⟩,⟨(R u40 (R u39 Z1978 39) 40),Z6578,(R u40 (R u39 Z1978 39) 40),(R u40 (R u39 Z1978 39) 40)⟩,⟨Z2787,Z7618,Z2787,Z2787⟩⟩,⟨⟨(R u16 Z358 16),Z4820,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1383,Z6046,Z1383,Z1383⟩,⟨Z2217,Z6805,Z2217,Z2217⟩,⟨(R Z2993 u124 124),Z7793,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4989 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1555 29),Z6200,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z7086,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3298⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3594,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1035 84),(R (R Z5478 u60 60) u124 124),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1833,(R Z6460 u88 88),Z1833,Z1833⟩,⟨(R (R Z2650 u20 20) u60 60),Z7495,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z269,Z3874,Z269,Z269⟩,⟨(R Z1223 u20 20),(R (R Z5850 u60 60) u124 124),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u40 (R u39 Z2038 39) 40),Z6638,(R u40 (R u39 Z2038 39) 40),(R u40 (R u39 Z2038 39) 40)⟩,⟨Z2835,(R Z7674 u88 88),Z2835,Z2835⟩⟩,⟨⟨Z380,(R (R Z4873 u60 60) u124 124),Z380,Z380⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),Z6084,(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R (R Z2267 u12 12) u60 60),Z6844,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R Z3048 u124 124),Z7844,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z714,(R (R Z5015 u12 12) u76 76),Z714,Z714⟩,⟨(R u93 Z1594 93),Z6254,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z7136,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3651,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1107,(R (R Z5548 u60 60) u124 124),Z1107,Z1107⟩,⟨(R Z1865 u104 104),Z6496,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2708 113),Z7524,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z292,(R (R Z4737 u12 12) u76 76),Z292,Z292⟩,⟨Z1322,Z5968,Z1322,Z1322⟩,⟨Z2150,Z6678,Z2150,Z2150⟩,⟨(R u40 Z2856 40),Z7734,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨Z478,(R (R Z4917 u12 12) u76 76),Z478,Z478⟩,⟨(R u93 Z1490 93),Z6120,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2317 109),Z6876,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3182⟩,⟨⟨Z776,(R (R (R (R Z5055 u12 12) u60 60) u76 76) u124 124),Z776,Z776⟩,⟨(R (R Z1656 u80 80) u88 88),Z6352,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7229 u88 88),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3756,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1149,Z5657,Z1149,Z1149⟩,⟨(R u40 Z1936 40),Z6542,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2763,Z7555,Z2763,Z2763⟩⟩,⟨⟨Z331,(R (R Z4765 u60 60) u124 124),Z331,Z331⟩,⟨Z1355,Z6008,Z1355,Z1355⟩,⟨Z2182,Z6708,Z2182,Z2182⟩,⟨(R u113 Z2921 113),Z7761,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z524,(R (R Z4956 u12 12) u76 76),Z524,Z524⟩,⟨(R u29 Z1508 29),Z6158,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2337 45),Z6992,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3255⟩,⟨⟨(R (R Z904 u17 17) u20 20),(R (R Z5184 u60 60) u124 124),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨Z1756,Z6390,Z1756,Z1756⟩,⟨(R u113 Z2553 113),Z7311,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3547,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z970 84),Z5433,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1821,Z6436,Z1821,Z1821⟩,⟨(R u113 Z2603 113),Z7377,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z218,Z3837,Z218,Z218⟩,⟨(R Z1197 u88 88),(R (R Z5776 u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u40 (R u39 Z1984 39) 40),Z6586,(R u40 (R u39 Z1984 39) 40),(R u40 (R u39 Z1984 39) 40)⟩,⟨(R u39 Z2801 39),(R Z7634 u88 88),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u40 (R u16 Z362 16) 40),Z4831,(R u40 (R u16 Z362 16) 40),(R u40 (R u16 Z362 16) 40)⟩,⟨Z1395,(R Z6054 u88 88),Z1395,Z1395⟩,⟨Z2224,Z6817,Z2224,Z2224⟩,⟨Z2997,Z7818,Z2997,Z2997⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4997 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1566 29),Z6218,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2412 109),Z7091,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3305⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3613,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 Z1040 84) u88 88),(R (R Z5506 u60 60) u124 124),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R u40 Z1837 40),(R Z6472 u88 88),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R (R Z2654 u20 20) u60 60),(R Z7503 u88 88),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z276,Z3879,Z276,Z276⟩,⟨(R u29 Z1255 29),Z5875,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u40 Z2056 40),Z6654,(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨(R Z2839 u103 103),(R Z7680 u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4895 u60 60) u124 124),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u84 Z1441 84),Z6092,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2273,Z6851,Z2273,Z2273⟩,Z3105⟩,⟨⟨(R Z720 u80 80),(R (R Z5020 u12 12) u76 76),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1617,Z6268,Z1617,Z1617⟩,⟨(R (R Z2487 u80 80) u104 104),Z7141,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3343⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3710,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1114,(R (R Z5574 u60 60) u124 124),Z1114,Z1114⟩,⟨(R Z1869 u104 104),Z6508,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2731,Z7530,Z2731,Z2731⟩⟩,⟨⟨Z296,(R (R Z4741 u12 12) u76 76),Z296,Z296⟩,⟨Z1335,Z5980,Z1335,Z1335⟩,⟨Z2159,Z6683,Z2159,Z2159⟩,⟨(R u40 Z2860 40),Z7738,(R u40 Z2860 40),(R u40 Z2860 40)⟩⟩,⟨⟨Z495,(R (R Z4922 u12 12) u76 76),Z495,Z495⟩,⟨(R u93 Z1494 93),Z6128,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2321 109),Z6883,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3207⟩,⟨⟨(R u16 Z785 16),Z5092,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1723,Z6362,Z1723,Z1723⟩,⟨(R u49 Z2525 49),Z7252,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3417⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3773,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1155,Z5671,Z1155,Z1155⟩,⟨Z1956,Z6550,Z1956,Z1956⟩,⟨Z2773,Z7561,Z2773,Z2773⟩⟩,⟨⟨Z343,Z4774,Z343,Z343⟩,⟨Z1359,Z6016,Z1359,Z1359⟩,⟨Z2187,Z6730,Z2187,Z2187⟩,⟨Z2942,Z7768,Z2942,Z2942⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4964 u12 12) u76 76),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1527 93),Z6172,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2358 109),Z7008,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3263⟩,⟨⟨(R u84 Z920 84),Z5217,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1762 u97 97),Z6400,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2557 113),Z7317,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3575,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1018 84),Z5442,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u40 Z1825 40),Z6444,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2613 113),Z7387,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3850,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1204,(R (R Z5787 u60 60) u124 124),Z1204,Z1204⟩,⟨(R u39 Z2003 39),Z6594,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z2815,(R Z7647 u88 88),Z2815,Z2815⟩⟩,⟨⟨(R u40 Z366 40),Z4853,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1408,Z6064,Z1408,Z1408⟩,⟨Z2237,(R Z6825 u88 88),Z2237,Z2237⟩,⟨(R Z3020 u60 60),Z7832,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5002 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1580 93),Z6232,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2435,Z7106,Z2435,Z2435⟩,(R Z3312 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3632,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1076 93),Z5526,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1848,(R Z6480 u88 88),Z1848,Z1848⟩,⟨Z2666,(R Z7508 u88 88),Z2666,Z2666⟩⟩,⟨⟨Z284,Z3883,Z284,Z284⟩,⟨(R u93 Z1292 93),Z5935,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2116 109),Z6662,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u40 Z2846 40),Z7688,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4904 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1481 29),Z6102,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R (R Z2292 u76 76) u124 124),Z6863,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u16 Z729 16),(R (R (R (R Z5039 u12 12) u60 60) u76 76) u124 124),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1624,Z6276,Z1624,Z1624⟩,⟨(R u49 Z2496 49),Z7158,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3722,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1140,(R (R Z5595 u60 60) u124 124),Z1140,Z1140⟩,⟨(R u45 Z1880 45),Z6518,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2745,Z7535,Z2745,Z2745⟩⟩,⟨⟨Z300,(R (R Z4749 u12 12) u76 76),Z300,Z300⟩,⟨Z1345,Z5988,Z1345,Z1345⟩,⟨Z2166,Z6692,Z2166,Z2166⟩,⟨Z2877,Z7749,Z2877,Z2877⟩⟩,⟨⟨Z505,(R (R Z4927 u12 12) u76 76),Z505,Z505⟩,⟨(R u93 Z1498 93),Z6136,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2325 109),Z6915,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3216⟩,⟨⟨(R u16 Z792 16),Z5120,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R Z1736 u33 33),Z6374,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u49 Z2529 49),Z7277,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3452⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3794,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1165,(R (R Z5714 u60 60) u124 124),Z1165,Z1165⟩,⟨Z1968,Z6558,Z1968,Z1968⟩,⟨Z2777,Z7584,Z2777,Z2777⟩⟩,⟨⟨(R Z350 u103 103),Z4799,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1364,Z6024,Z1364,Z1364⟩,⟨Z2198,Z6770,Z2198,Z2198⟩,⟨Z2965,Z7782,Z2965,Z2965⟩⟩,⟨⟨Z554,(R (R Z4972 u12 12) u76 76),Z554,Z554⟩,⟨(R u93 Z1531 93),Z6184,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2362 109),Z7039,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3268⟩,⟨⟨(R u84 Z924 84),(R (R Z5255 u60 60) u124 124),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u39 Z1782 39),Z6408,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2576 49),(R Z7337 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3531,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z957 u17 17) u20 20),(R (R Z5311 u60 60) u124 124),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6422,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u49 Z2587 49),Z7353,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3808,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1186,Z5742,Z1186,Z1186⟩,⟨(R Z1974 u104 104),Z6568,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2784,Z7599,Z2784,Z2784⟩⟩,⟨⟨(R u16 Z355 16),Z4814,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1374,Z6036,Z1374,Z1374⟩,⟨Z2212,Z6797,Z2212,Z2212⟩,⟨Z2989,Z7787,Z2989,Z2989⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4986 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1536 93),Z6194,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z7083 u88 88),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,(R Z3285 u60 60)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3589,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1029 84),(R (R Z5470 u60 60) u124 124),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u40 Z1830 40),(R Z6454 u88 88),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2626,Z7397,Z2626,Z2626⟩⟩,⟨⟨Z261,Z3866,Z261,Z261⟩,⟨Z1216,(R (R Z5814 u60 60) u124 124),Z1216,Z1216⟩,⟨(R u40 (R u39 Z2035 39) 40),Z6632,(R u40 (R u39 Z2035 39) 40),(R u40 (R u39 Z2035 39) 40)⟩,⟨Z2828,(R Z7656 u88 88),Z2828,Z2828⟩⟩,⟨⟨(R u40 (R u16 Z371 16) 40),Z4864,(R u40 (R u16 Z371 16) 40),(R u40 (R u16 Z371 16) 40)⟩,⟨Z1413,Z6078,Z1413,Z1413⟩,⟨Z2244,Z6841,Z2244,Z2244⟩,⟨Z3043,Z7840,Z3043,Z3043⟩⟩,⟨⟨(R u16 Z684 16),(R (R Z5010 u12 12) u76 76),(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u93 Z1591 93),(R Z6246 u88 88),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2467,Z7128,Z2467,Z2467⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3642,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1096,Z5541,Z1096,Z1096⟩,⟨Z1859,(R Z6490 u88 88),Z1859,Z1859⟩,⟨Z2681,Z7515,Z2681,Z2681⟩⟩,⟨⟨Z289,(R (R Z4733 u12 12) u76 76),Z289,Z289⟩,⟨Z1315,Z5960,Z1315,Z1315⟩,⟨Z2136,Z6672,Z2136,Z2136⟩,⟨(R u40 Z2852 40),Z7701,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨Z455,(R (R Z4910 u12 12) u76 76),Z455,Z455⟩,⟨(R u93 Z1487 93),Z6115,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2314 109),Z6873,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3170⟩,⟨⟨(R Z772 u80 80),(R (R (R (R Z5048 u12 12) u60 60) u76 76) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6288,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2511 113),Z7187,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3368⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3738,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1146,(R (R Z5644 u60 60) u124 124),Z1146,Z1146⟩,⟨Z1924,Z6532,Z1924,Z1924⟩,⟨Z2756,Z7551,Z2756,Z2756⟩⟩,⟨⟨Z321,Z4758,Z321,Z321⟩,⟨Z1351,Z6002,Z1351,Z1351⟩,⟨Z2177,Z6702,Z2177,Z2177⟩,⟨Z2893,Z7757,Z2893,Z2893⟩⟩,⟨⟨Z510,(R (R Z4952 u12 12) u76 76),Z510,Z510⟩,⟨(R u29 Z1504 29),Z6152,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2333 45),(R Z6972 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3237⟩,⟨⟨(R u16 (R Z802 u12 12) 16),(R (R Z5162 u60 60) u124 124),(R u16 (R Z802 u12 12) 16),(R u16 (R Z802 u12 12) 16)⟩,⟨Z1753,Z6384,Z1753,Z1753⟩,⟨(R u113 Z2550 113),(R Z7308 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3543,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z967 84),Z5427,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1818,Z6430,Z1818,Z1818⟩,⟨(R u49 Z2591 49),Z7363,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3816,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1194,(R (R Z5751 u60 60) u124 124),Z1194,Z1194⟩,⟨(R u40 (R u39 Z1980 39) 40),Z6580,(R u40 (R u39 Z1980 39) 40),(R u40 (R u39 Z1980 39) 40)⟩,⟨(R u39 Z2795 39),Z7622,(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨Z359,Z4821,Z359,Z359⟩,⟨Z1386,Z6048,Z1386,Z1386⟩,⟨Z2219,Z6809,Z2219,Z2219⟩,⟨(R Z2994 u124 124),Z7794,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4991 u12 12) u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1557 29),Z6210,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2398 45),Z7088,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3299⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3595,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1036 84) u88 88),(R (R Z5491 u60 60) u124 124),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1834,(R Z6466 u88 88),Z1834,Z1834⟩,⟨(R Z2651 u20 20),Z7497,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z270,Z3875,Z270,Z270⟩,⟨(R Z1224 u20 20),(R (R Z5854 u60 60) u124 124),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u40 (R u39 Z2040 39) 40),Z6640,(R u40 (R u39 Z2040 39) 40),(R u40 (R u39 Z2040 39) 40)⟩,⟨(R Z2836 u103 103),(R Z7676 u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4886 u60 60) u124 124),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),Z6086,(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R (R Z2268 u12 12) u60 60),Z6847,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R Z3049 u124 124),Z7846,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z715,(R (R Z5016 u12 12) u76 76),Z715,Z715⟩,⟨(R u93 Z1595 93),Z6256,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2484 u80 80),Z7138,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3684,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1108,Z5550,Z1108,Z1108⟩,⟨(R Z1866 u104 104),Z6498,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2713 113),Z7525,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z293,(R (R Z4738 u12 12) u76 76),Z293,Z293⟩,⟨Z1323,Z5974,Z1323,Z1323⟩,⟨Z2151,Z6680,Z2151,Z2151⟩,⟨(R u40 Z2857 40),Z7735,(R u40 Z2857 40),(R u40 Z2857 40)⟩⟩,⟨⟨(R Z483 u12 12),(R (R (R (R Z4918 u12 12) u60 60) u76 76) u124 124),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1491 93),(R Z6122 u88 88),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2318 109),Z6877,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3183⟩,⟨⟨(R u16 Z779 16),(R (R Z5056 u12 12) u76 76),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6354 u88 88),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2522,(R Z7232 u88 88),Z2522,Z2522⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1152,Z5662,Z1152,Z1152⟩,⟨(R u40 Z1937 40),Z6544,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2768,Z7556,Z2768,Z2768⟩⟩,⟨⟨Z332,Z4770,Z332,Z332⟩,⟨Z1356,Z6010,Z1356,Z1356⟩,⟨Z2183,Z6710,Z2183,Z2183⟩,⟨(R u113 Z2927 113),Z7762,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z528,(R (R Z4957 u12 12) u76 76),Z528,Z528⟩,⟨(R u29 Z1509 29),Z6162,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2339 45),Z6996,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3258⟩,⟨⟨(R (R Z905 u17 17) u20 20),(R (R Z5190 u60 60) u124 124),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R Z1759 u97 97),Z6394,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2554 113),Z7313,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3548,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z972 84),Z5434,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1822,Z6438,Z1822,Z1822⟩,⟨(R u113 Z2604 113),Z7381,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3843,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1198 u88 88),(R (R Z5783 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u40 (R u39 Z1985 39) 40),Z6588,(R u40 (R u39 Z1985 39) 40),(R u40 (R u39 Z1985 39) 40)⟩,⟨(R u39 Z2804 39),(R Z7639 u88 88),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u40 Z363 40),Z4840,(R u40 Z363 40),(R u40 Z363 40)⟩,⟨Z1396,(R Z6056 u88 88),Z1396,Z1396⟩,⟨Z2225,(R Z6819 u88 88),Z2225,Z2225⟩,⟨(R Z2998 u124 124),Z7822,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R (R Z4999 u12 12) u60 60) u76 76) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1567 29),Z6220,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2420 109),Z7092,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3306⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3614,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 Z1041 84) u88 88),(R (R Z5518 u60 60) u124 124),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1838,(R Z6474 u88 88),Z1838,Z1838⟩,⟨Z2660,(R Z7505 u88 88),Z2660,Z2660⟩⟩,⟨⟨Z277,Z3880,Z277,Z277⟩,⟨(R u29 Z1267 29),Z5902,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 Z2084 45),Z6656,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2840,(R Z7681 u88 88),Z2840,Z2840⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4898 u60 60) u124 124),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u84 Z1444 84),Z6094,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2279,Z6852,Z2279,Z2279⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z721 u80 80),(R (R Z5023 u12 12) u76 76),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u16 Z1620 16),Z6270,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u49 Z2490 49),Z7144,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3718,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1119,(R (R Z5585 u60 60) u124 124),Z1119,Z1119⟩,⟨(R Z1870 u104 104),Z6510,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2734,Z7532,Z2734,Z2734⟩⟩,⟨⟨Z297,(R (R Z4746 u12 12) u76 76),Z297,Z297⟩,⟨Z1336,(R Z5982 u88 88),Z1336,Z1336⟩,⟨Z2162,Z6684,Z2162,Z2162⟩,⟨Z2867,Z7739,Z2867,Z2867⟩⟩,⟨⟨Z502,(R (R Z4923 u12 12) u76 76),Z502,Z502⟩,⟨(R u93 Z1495 93),Z6130,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2322 109),Z6887,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3208⟩,⟨⟨(R u16 Z786 16),Z5093,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R Z1733 u33 33),Z6364,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u49 Z2526 49),Z7256,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3422⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3774,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1156,Z5694,Z1156,Z1156⟩,⟨Z1957,Z6552,Z1957,Z1957⟩,⟨Z2774,Z7563,Z2774,Z2774⟩⟩,⟨⟨Z347,Z4775,Z347,Z347⟩,⟨Z1360,Z6018,Z1360,Z1360⟩,⟨Z2189,Z6743,Z2189,Z2189⟩,⟨Z2946,Z7776,Z2946,Z2946⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4967 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1528 93),Z6178,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2359 109),Z7022,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3264⟩,⟨⟨(R u84 Z921 84),(R (R Z5219 u60 60) u124 124),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1763 u97 97),(R Z6402 u88 88),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2558 113),Z7319,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3581,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1019 84),Z5455,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1826,Z6446,Z1826,Z1826⟩,⟨(R u113 Z2614 113),Z7390,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3854,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1205,Z5798,Z1205,Z1205⟩,⟨(R u40 (R u39 Z2031 39) 40),Z6596,(R u40 (R u39 Z2031 39) 40),(R u40 (R u39 Z2031 39) 40)⟩,⟨Z2817,(R Z7648 u88 88),Z2817,Z2817⟩⟩,⟨⟨(R u16 Z367 16),Z4854,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1409,Z6066,Z1409,Z1409⟩,⟨Z2238,Z6829,Z2238,Z2238⟩,⟨(R Z3023 u60 60),Z7833,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5006 u12 12) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1581 93),Z6238,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u40 (R u16 Z2450 16) 40),(R Z7109 u88 88),(R u40 (R u16 Z2450 16) 40),(R u40 (R u16 Z2450 16) 40)⟩,(R Z3313 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3633,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1082 93),Z5528,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1852,(R Z6482 u88 88),Z1852,Z1852⟩,⟨(R u84 Z2667 84),(R Z7509 u88 88),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z285,Z3884,Z285,Z285⟩,⟨(R u93 Z1299 93),Z5939,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2121 109),Z6664,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2847,Z7691,Z2847,Z2847⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4906 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1483 29),Z6106,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6864,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z750,(R (R Z5040 u12 12) u76 76),Z750,Z750⟩,⟨(R u16 Z1625 16),Z6278,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7162,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3729,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1142 u88 88),(R (R Z5605 u60 60) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6520,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2748,Z7536,Z2748,Z2748⟩⟩,⟨⟨(R u39 Z309 39),(R (R Z4750 u12 12) u76 76),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1346,Z5990,Z1346,Z1346⟩,⟨Z2171,Z6694,Z2171,Z2171⟩,⟨(R (R Z2889 u88 88) u104 104),Z7753,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4931 u12 12) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1499 93),Z6142,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2326 109),Z6931,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3232⟩,⟨⟨(R u16 Z793 16),Z5144,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R Z1737 u33 33),Z6376,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u49 Z2530 49),Z7278,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3458⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3795,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1167,Z5721,Z1167,Z1167⟩,⟨Z1969,Z6560,Z1969,Z1969⟩,⟨Z2780,Z7588,Z2780,Z2780⟩⟩,⟨⟨(R Z351 u103 103),Z4803,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1366,Z6026,Z1366,Z1366⟩,⟨Z2199,Z6774,Z2199,Z2199⟩,⟨(R Z2970 u60 60),Z7783,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z555,(R (R (R (R Z4976 u12 12) u60 60) u76 76) u124 124),Z555,Z555⟩,⟨(R u93 Z1532 93),(R Z6186 u88 88),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2363 109),Z7054,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3272⟩,⟨⟨Z926,(R (R Z5282 u60 60) u124 124),Z926,Z926⟩,⟨(R u39 Z1783 39),Z6410,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2577 49),(R Z7338 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3538,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z958 u17 17) u20 20),Z5418,(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6424,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u49 Z2588 49),Z7356,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z180,Z3809,Z180,Z180⟩,⟨Z1190,Z5743,Z1190,Z1190⟩,⟨Z1975,Z6574,Z1975,Z1975⟩,⟨Z2785,Z7601,Z2785,Z2785⟩⟩,⟨⟨Z356,Z4816,Z356,Z356⟩,⟨Z1377,Z6038,Z1377,Z1377⟩,⟨Z2213,Z6801,Z2213,Z2213⟩,⟨Z2990,Z7789,Z2990,Z2990⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4987 u12 12) u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1552,Z6196,Z1552,Z1552⟩,⟨(R u45 Z2394 45),Z7084,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3293⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3591,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1030 84),Z5472,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u40 Z1831 40),(R Z6456 u88 88),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2628,(R Z7489 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z262,Z3868,Z262,Z262⟩,⟨Z1221,(R (R Z5815 u60 60) u124 124),Z1221,Z1221⟩,⟨(R u40 (R u39 Z2036 39) 40),Z6634,(R u40 (R u39 Z2036 39) 40),(R u40 (R u39 Z2036 39) 40)⟩,⟨Z2831,(R Z7659 u88 88),Z2831,Z2831⟩⟩,⟨⟨(R u40 Z372 40),(R (R Z4865 u60 60) u124 124),(R u40 Z372 40),(R u40 Z372 40)⟩,⟨Z1414,Z6080,Z1414,Z1414⟩,⟨Z2247,Z6842,Z2247,Z2247⟩,⟨(R Z3046 u124 124),Z7841,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z688,(R (R Z5011 u12 12) u76 76),Z688,Z688⟩,⟨(R u93 Z1592 93),(R Z6248 u88 88),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2473,Z7132,Z2473,Z2473⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3644,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1098,Z5542,Z1098,Z1098⟩,⟨Z1860,(R Z6492 u88 88),Z1860,Z1860⟩,⟨(R u49 Z2682 49),Z7516,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z290,(R (R Z4734 u12 12) u76 76),Z290,Z290⟩,⟨Z1317,Z5962,Z1317,Z1317⟩,⟨Z2145,Z6674,Z2145,Z2145⟩,⟨Z2853,Z7704,Z2853,Z2853⟩⟩,⟨⟨Z459,(R (R Z4915 u12 12) u76 76),Z459,Z459⟩,⟨(R u93 Z1488 93),Z6116,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2315 109),Z6874,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3171⟩,⟨⟨(R Z773 u80 80),(R (R (R (R Z5051 u12 12) u60 60) u76 76) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1654 u88 88),Z6292,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2512 113),(R Z7203 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3370⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3739,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1147 u88 88),(R (R Z5650 u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u40 Z1925 40),Z6534,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2757,Z7552,Z2757,Z2757⟩⟩,⟨⟨Z328,Z4763,Z328,Z328⟩,⟨Z1353,Z6004,Z1353,Z1353⟩,⟨Z2178,Z6704,Z2178,Z2178⟩,⟨(R u49 Z2895 49),Z7758,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4954 u12 12) u76 76),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1505 29),Z6154,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2334 45),(R Z6973 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3242⟩,⟨⟨(R u16 (R Z803 u12 12) 16),(R (R Z5175 u60 60) u124 124),(R u16 (R Z803 u12 12) 16),(R u16 (R Z803 u12 12) 16)⟩,⟨Z1754,Z6386,Z1754,Z1754⟩,⟨(R u113 Z2551 113),Z7309,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3545,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z968 84),(R (R Z5428 u60 60) u124 124),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u40 Z1819 40),Z6432,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2600,Z7364,Z2600,Z2600⟩⟩,⟨⟨Z194,Z3823,Z194,Z194⟩,⟨(R Z1195 u88 88),Z5757,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u40 (R u39 Z1982 39) 40),Z6582,(R u40 (R u39 Z1982 39) 40),(R u40 (R u39 Z1982 39) 40)⟩,⟨Z2796,Z7625,Z2796,Z2796⟩⟩,⟨⟨(R u40 Z360 40),Z4828,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1391,Z6050,Z1391,Z1391⟩,⟨Z2220,Z6813,Z2220,Z2220⟩,⟨(R Z2995 u124 124),Z7795,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z564,(R (R Z4992 u12 12) u76 76),Z564,Z564⟩,⟨(R u29 Z1564 29),Z6212,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2409 109),Z7089,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3300⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3596,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u84 Z1037 84) u88 88),(R (R Z5496 u60 60) u124 124),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u40 Z1835 40),(R Z6468 u88 88),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z7501 u88 88),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z273,Z3876,Z273,Z273⟩,⟨(R Z1226 u20 20),(R (R Z5860 u60 60) u124 124),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u40 Z2041 40),Z6648,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R Z2837 u103 103),(R Z7677 u88 88),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4890,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),Z6088,(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨Z2269,Z6849,Z2269,Z2269⟩,⟨(R Z3050 u124 124),Z7848,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z5017 u12 12) u76 76),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1606,Z6258,Z1606,Z1606⟩,⟨(R (R Z2485 u80 80) u104 104),Z7139,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3690,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1109,Z5555,Z1109,Z1109⟩,⟨(R Z1867 u104 104),Z6500,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2719 113),Z7526,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z294,(R (R Z4739 u12 12) u76 76),Z294,Z294⟩,⟨Z1326,Z5976,Z1326,Z1326⟩,⟨Z2154,Z6681,Z2154,Z2154⟩,⟨Z2858,Z7736,Z2858,Z2858⟩⟩,⟨⟨Z491,(R (R Z4919 u12 12) u76 76),Z491,Z491⟩,⟨(R u93 Z1492 93),(R Z6124 u88 88),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2319 109),Z6880,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3195⟩,⟨⟨(R u16 Z780 16),Z5062,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6356 u88 88),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2523 49),Z7248,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3385⟩⟩,⟨⟨⟨Z139,Z3765,Z139,Z139⟩,⟨Z1153,Z5666,Z1153,Z1153⟩,⟨(R u40 Z1940 40),Z6546,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2770,Z7557,Z2770,Z2770⟩⟩,⟨⟨Z334,Z4772,Z334,Z334⟩,⟨Z1357,Z6012,Z1357,Z1357⟩,⟨Z2184,Z6712,Z2184,Z2184⟩,⟨(R u113 Z2928 113),Z7763,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z531,(R (R Z4962 u12 12) u76 76),Z531,Z531⟩,⟨(R u29 Z1510 29),Z6164,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2356 109),Z7003,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3260⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R (R Z5191 u60 60) u124 124),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R Z1760 u97 97),Z6396,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2555 113),Z7314,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3550,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z988 u81 81),Z5436,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u40 Z1823 40),Z6440,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2605 113),Z7382,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3847,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1199 u88 88),Z5785,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u40 (R u39 Z1987 39) 40),Z6590,(R u40 (R u39 Z1987 39) 40),(R u40 (R u39 Z1987 39) 40)⟩,⟨Z2805,(R Z7643 u88 88),Z2805,Z2805⟩⟩,⟨⟨(R u16 Z364 16),(R (R Z4846 u60 60) u124 124),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1406,Z6058,Z1406,Z1406⟩,⟨Z2235,(R Z6820 u88 88),Z2235,Z2235⟩,⟨Z2999,Z7825,Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5000 u12 12) u76 76),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1568 29),Z6224,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2421 109),Z7093,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3310⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3619,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1044 29),Z5521,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1846,(R Z6476 u88 88),Z1846,Z1846⟩,⟨(R u84 Z2661 84),(R Z7506 u88 88),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z281,Z3881,Z281,Z281⟩,⟨(R u93 Z1281 93),(R Z5907 u88 88),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2110 109),Z6658,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u40 Z2843 40),(R Z7683 u88 88),(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4901 u60 60) u124 124),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u84 Z1450 84),Z6098,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R Z2290 u76 76),Z6854,(R Z2290 u76 76),(R Z2290 u76 76)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z722,(R (R Z5025 u12 12) u76 76),Z722,Z722⟩,⟨Z1621,Z6272,Z1621,Z1621⟩,⟨(R u49 Z2492 49),Z7152,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1120,Z5592,Z1120,Z1120⟩,⟨Z1871,Z6512,Z1871,Z1871⟩,⟨Z2742,Z7533,Z2742,Z2742⟩⟩,⟨⟨Z298,(R (R Z4747 u12 12) u76 76),Z298,Z298⟩,⟨Z1337,(R Z5984 u88 88),Z1337,Z1337⟩,⟨Z2164,Z6688,Z2164,Z2164⟩,⟨Z2868,Z7740,Z2868,Z2868⟩⟩,⟨⟨Z503,(R (R Z4924 u12 12) u76 76),Z503,Z503⟩,⟨(R u93 Z1496 93),Z6132,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2323 109),(R Z6889 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3209⟩,⟨⟨(R u16 Z787 16),Z5100,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1734 u33 33),Z6366,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u49 Z2527 49),Z7259,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3427⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3792,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1158,Z5696,Z1158,Z1158⟩,⟨Z1960,Z6554,Z1960,Z1960⟩,⟨Z2775,(R Z7574 u88 88),Z2775,Z2775⟩⟩,⟨⟨(R Z348 u103 103),Z4779,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1362,Z6020,Z1362,Z1362⟩,⟨Z2191,Z6759,Z2191,Z2191⟩,⟨Z2953,Z7777,Z2953,Z2953⟩⟩,⟨⟨Z550,(R (R Z4968 u12 12) u76 76),Z550,Z550⟩,⟨(R u93 Z1529 93),Z6180,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2360 109),Z7026,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3266⟩,⟨⟨(R u84 Z922 84),(R (R Z5232 u60 60) u124 124),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1765,(R Z6404 u88 88),Z1765,Z1765⟩,⟨Z2574,Z7323,Z2574,Z2574⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3582,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1023 84),Z5464,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1827,Z6448,Z1827,Z1827⟩,⟨(R u113 Z2615 113),Z7391,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z244,Z3855,Z244,Z244⟩,⟨Z1209,(R (R Z5799 u60 60) u124 124),Z1209,Z1209⟩,⟨(R u40 (R u39 Z2032 39) 40),Z6598,(R u40 (R u39 Z2032 39) 40),(R u40 (R u39 Z2032 39) 40)⟩,⟨Z2818,(R Z7651 u88 88),Z2818,Z2818⟩⟩,⟨⟨(R u40 (R u16 Z368 16) 40),(R (R Z4856 u60 60) u124 124),(R u40 (R u16 Z368 16) 40),(R u40 (R u16 Z368 16) 40)⟩,⟨Z1410,Z6068,Z1410,Z1410⟩,⟨Z2241,Z6830,Z2241,Z2241⟩,⟨Z3037,Z7835,Z3037,Z3037⟩⟩,⟨⟨Z671,(R (R Z5007 u12 12) u76 76),Z671,Z671⟩,⟨(R u93 Z1582 93),Z6240,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u40 Z2452 40),(R Z7117 u88 88),(R u40 Z2452 40),(R u40 Z2452 40)⟩,(R Z3315 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3635,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1083 93),Z5531,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1853,(R Z6484 u88 88),Z1853,Z1853⟩,⟨(R u84 Z2670 84),(R Z7510 u88 88),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z286,Z3885,Z286,Z286⟩,⟨(R Z1304 u81 81),Z5954,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u109 Z2122 109),Z6666,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u40 Z2848 40),Z7693,(R u40 Z2848 40),(R u40 Z2848 40)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4907 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1484 93),Z6108,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2302 45),Z6868,(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z767,(R (R Z5042 u12 12) u76 76),Z767,Z767⟩,⟨(R u16 Z1626 16),Z6280,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2506 113),Z7165,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1143 u88 88),Z5608,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z1905 109),Z6524,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2749,Z7537,Z2749,Z2749⟩⟩,⟨⟨(R u39 Z310 39),Z4753,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1347,Z5992,Z1347,Z1347⟩,⟨Z2174,Z6696,Z2174,Z2174⟩,⟨(R (R Z2890 u88 88) u104 104),Z7754,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4932 u12 12) u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1501 29),Z6146,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2328 109),(R Z6947 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3233⟩,⟨⟨(R u16 Z797 16),(R (R Z5145 u60 60) u124 124),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1749,Z6378,Z1749,Z1749⟩,⟨(R u49 Z2531 49),Z7282,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3797,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1170,(R (R Z5722 u60 60) u124 124),Z1170,Z1170⟩,⟨(R Z1971 u104 104),Z6562,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2781,Z7592,Z2781,Z2781⟩⟩,⟨⟨(R Z352 u103 103),Z4804,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1368,Z6028,Z1368,Z1368⟩,⟨Z2204,Z6777,Z2204,Z2204⟩,⟨Z2978,Z7784,Z2978,Z2978⟩⟩,⟨⟨Z556,(R (R Z4977 u12 12) u76 76),Z556,Z556⟩,⟨(R u93 Z1533 93),(R Z6188 u88 88),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2364 109),Z7066,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3273⟩,⟨⟨(R Z934 u81 81),(R (R Z5295 u60 60) u124 124),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1789 u33 33),Z6412,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2578 49),(R Z7339 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3505⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33349 ok33349)
