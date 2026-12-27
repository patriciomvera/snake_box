import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s39401 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 14496235600) (lf 57349)) (node (lf 14563877001) (lf 6641602569237720039448) (lf 14563877001) (lf 14563877001)) (node (lf 1548459) (lf 105564793733166) (lf 1548459) (lf 1548459)) (node (lf 6510338135) (lf 1098969578946330662) (lf 6510338135) (lf 6510338135))) (node (node (lf 84122371432583) (lf 3359023) (lf 135247849717808) (lf 84122371432583)) (node (lf 100617059377319) (lf 6715398554930970476572) (lf 100617059377319) (lf 100617059377319)) (node (lf 11953940565910847266820) (lf 116561118134336) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 16443547813) (lf 7231790284410349322248) (lf 16443547813) (lf 16443547813))) (node (node (lf 9731956871) (lf 3195245) (lf 9731956871) (lf 9731956871)) (node (lf 8707709974640019669132) (lf 95668115193886) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7584096337) (lf 1130533257969762312) (lf 7584096337) (lf 7584096337)) (node (lf 69826438324271) (lf 129751768203276) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 99516339658901) (lf 7822194185559232315408) (lf 99516339658901) (lf 99516339658901)) (node (lf 64324987412517) (lf 9371909852132142661672) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777753) (lf 10403102742) (lf 1777753) (lf 1777753)) (node (lf 13724904574675183108148) (lf 10066722838) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 1409392645) (lf 3195149) (lf 140753058660456) (lf 1409392645)) (node (lf 85837127663780156267462668) (lf 9371765728147973521432) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575917) (lf 100067638165556) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 135250333057072) (lf 1843297) (lf 1843297))) (node (node (lf 7379382255801213173892) (lf 3277117) (lf 1107993268392165444) (lf 7379382255801213173892)) (node (lf 57727112241161) (lf 7896026204447548293148) (lf 57727112241161) (lf 57727112241161)) (node (lf 1761415) (lf 139651399532616) (lf 1761415) (lf 1761415)) (node (lf 16040911015) (lf 7231862342004387381256) (lf 16040911015) (lf 16040911015))) (node (node (lf 26939175854089) (lf 3416479) (lf 26939175854089) (lf 26939175854089)) (node (lf 131403384971431) (lf 105563719991326) (lf 131403384971431) (lf 131403384971431)) (node (lf 1089988771796639890) (lf 1130494775330652172) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 17114718439) (lf 1044912086343876620) (lf 17114718439) (lf 17114718439))) (node (node (lf 30238247673875) (lf 98965710602256) (lf 30238247673875) (lf 30238247673875)) (node (lf 1499191) (lf 8855247897879028072492) (lf 1499191) (lf 1499191)) (node (lf 123709622509769) (lf 16845684774) (lf 123709622509769) (lf 123709622509769)) (node (lf 140204310421719) (lf 1044917583901753366) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 7231862348606289805445) (lf 3375385) (lf 1044925280483147812) (lf 7231862348606289805445)) (node (lf 999903581552459918) (lf 139648178307096) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362592287) (lf 9372026952319524274228) (lf 4362592287) (lf 4362592287)) (node (lf 140752589652184) (lf 138003205521488) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 1946263563) (lf 3457357) (lf 1071986461069115472) (lf 1946263563)) (node (lf 15637749897) (lf 116558702215196) (lf 15637749897) (lf 15637749897)) (node (lf 15638143177) (lf 131956428636256) (lf 15638143177) (lf 15638143177)) (node (lf 132506789388489) (lf 1152996279987863560) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9731948684) (lf 5829873768000938803216) (lf 9731948684) (lf 9731948684)) (node (lf 62125695688745) (lf 139648580960286) (lf 62125695688745) (lf 62125695688745)) (node (lf 121510599237829) (lf 698140415144149006) (lf 121510599237829) (lf 121510599237829)) (node (lf 62129722695761) (lf 8560027918612425900046) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118209782161559) (lf 109960827043856) (lf 118209782161559) (lf 118209782161559)) (node (lf 100617327796375) (lf 8855337969871575646252) (lf 100617327796375) (lf 100617327796375)) (node (lf 778315) (lf 16510050422) (lf 778315) (lf 778315)) (node (lf 2056435) (lf 127554355527716) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1237127) (lf 3178789) (lf 972868784883367974) (lf 1237127)) (node (lf 125906229469349) (lf 7084306414808068325404) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325167) (lf 117659958689846) (lf 17114325167) (lf 17114325167)) (node (lf 7852597349) (lf 1130533264412213352) (lf 7852597349) (lf 7852597349))) (node (node (lf 774698310208405636) (lf 3375457) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 59926403915789) (lf 8855193846986918133790) (lf 59926403915789) (lf 59926403915789)) (node (lf 7315529797) (lf 10402988040) (lf 7315529797) (lf 7315529797)) (node (lf 16040943787) (lf 8707908112678497615880) (lf 16040943787) (lf 16040943787))) (node (node (lf 29139004465171) (lf 9371657637358869921808) (lf 29139004465171) (lf 29139004465171)) (node (lf 91882494649641645491159056) (lf 7822230227550390878248) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 65426915254295) (lf 1071941932995690510) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507124990184) (lf 129752305074196) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 48929945346069) (lf 6420169582758764707864) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953395353) (lf 7896017207143898185774) (lf 12953395353) (lf 12953395353)) (node (lf 2056403) (lf 1130534359360454692) (lf 2056403) (lf 2056403)) (node (lf 70927023743041) (lf 655408) (lf 70927023743041) (lf 70927023743041))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 16375513168) (lf 1106053)) (node (lf 253979) (lf 8855211858086892765208) (lf 253979) (lf 253979)) (node (lf 1564843) (lf 109962840309806) (lf 1564843) (lf 1564843)) (node (lf 6376054815) (lf 138001863180336) (lf 6376054815) (lf 6376054815))) (node (node (lf 110512261111943) (lf 3244337) (lf 1062977062656868400) (lf 110512261111943)) (node (lf 127005875364007) (lf 95667980976156) (lf 127005875364007) (lf 127005875364007)) (node (lf 125908377182341) (lf 117660629778496) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449944167) (lf 90169080578056) (lf 7449944167) (lf 7449944167))) (node (node (lf 96217938911371) (lf 3285391) (lf 96217938911371) (lf 96217938911371)) (node (lf 34637904994343) (lf 98966650126366) (lf 34637904994343) (lf 34637904994343)) (node (lf 53331750363153) (lf 1130537656016338952) (lf 53331750363153) (lf 53331750363153)) (node (lf 13503584177088541573166) (lf 140746884644876) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 117110136316053) (lf 9371720687753653223440) (lf 117110136316053) (lf 117110136316053)) (node (lf 11363716799950764785684) (lf 9372026945722454507560) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 53332287348809) (lf 747682760361295894) (lf 53332287348809) (lf 53332287348809)) (node (lf 134706416615604) (lf 127553416003606) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 4630683653) (lf 3326223) (lf 140753327095916) (lf 4630683653)) (node (lf 990895282651873428) (lf 105563317338136) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4094009373) (lf 8855301945472603127860) (lf 4094009373) (lf 4094009373)) (node (lf 12986944728738600517712) (lf 972885282054144068) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7379454317793767399556) (lf 3440961) (lf 9076843027138708570180) (lf 7379454317793767399556)) (node (lf 57727649128457) (lf 7822284264148849655836) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729796874309) (lf 131955623329876) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 7231871349203642138632) (lf 1908841) (lf 1908841))) (node (node (lf 44531361882121) (lf 3441023) (lf 44531361882121) (lf 44531361882121)) (node (lf 855780147877691534) (lf 109961766567966) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327672078421) (lf 85221547048972) (lf 64327672078421) (lf 64327672078421)) (node (lf 9372026984762366017710) (lf 8707836057283482812428) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 47832447000599) (lf 100065222246416) (lf 47832447000599) (lf 47832447000599)) (node (lf 11437512784544503578662) (lf 7084369473998944649260) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123709622493337) (lf 13154607172) (lf 123709622493337) (lf 123709622493337)) (node (lf 140204310323383) (lf 882787995705966614) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 2617319431) (lf 3375389) (lf 1107975676205858852) (lf 2617319431)) (node (lf 55528894308389) (lf 6641539521041959993372) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523341879) (lf 7822284278442500816950) (lf 8523341879) (lf 8523341879)) (node (lf 942183) (lf 130852286480464) (lf 942183) (lf 942183))) (node (node (lf 1946263557) (lf 3293521) (lf 8707908156658962727000) (lf 1946263557)) (node (lf 3020251147) (lf 117658213859356) (lf 3020251147) (lf 3020251147)) (node (lf 119310502109321) (lf 139654083887216) (lf 119310502109321) (lf 119310502109321)) (node (lf 1080992019110461640) (lf 8707745983091911983112) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1543675923) (lf 8855139796094808195088) (lf 1543675923) (lf 1543675923)) (node (lf 35737416605737) (lf 7379472340983537303592) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311307415701) (lf 747682759824424974) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129722499121) (lf 972855590743834638) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 100615985488007) (lf 116557896908816) (lf 100615985488007) (lf 100615985488007)) (node (lf 135802505322663) (lf 7896161321232462676012) (lf 135802505322663) (lf 135802505322663)) (node (lf 1007699) (lf 747687708499165220) (lf 1007699) (lf 1007699)) (node (lf 115457138711704186634616894) (lf 135250937036836) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 40133852209159) (lf 3309861) (lf 8560262118987189125158) (lf 40133852209159)) (node (lf 810742502202318980) (lf 92369446043676) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1441187619047702576) (lf 131953610063926) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7315693605) (lf 1099009161364930670) (lf 7315693605) (lf 7315693605))) (node (node (lf 1171471) (lf 3490145) (lf 1171471) (lf 1171471)) (node (lf 90673421238059478307651596) (lf 6420241643651337650206) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12249124504285802479628) (lf 747682759421771784) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 7584194605) (lf 9003074032256896827400) (lf 7584194605) (lf 7584194605))) (node (node (lf 29139004465157) (lf 7084306408210998558736) (lf 29139004465157) (lf 29139004465157)) (node (lf 3557187603) (lf 100066832859176) (lf 3557187603) (lf 3557187603)) (node (lf 12618104419557713788950) (lf 1130538755930636302) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 7986913395) (lf 140747421515796) (lf 7986913395) (lf 7986913395))) (node (node (lf 1261056275853262868) (lf 9371648634557661675544) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 105565331456152) (lf 9371756733043346669614) (lf 105565331456152) (lf 105565331456152)) (node (lf 9224371956932425629850) (lf 1153011674963247140) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304358904001) (lf 15972810800) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 129756868477016) (lf 1204359)) (node (lf 1302683) (lf 7084333434206809341976) (lf 1302683) (lf 1302683)) (node (lf 1466523) (lf 117659421818926) (lf 1466523) (lf 1466523)) (node (lf 17114603743) (lf 138003205521456) (lf 17114603743) (lf 17114603743))) (node (node (lf 92919001325701) (lf 3359031) (lf 1153051255569743920) (lf 92919001325701)) (node (lf 1035927981128999046) (lf 7379508363183486566428) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1026937276696404100) (lf 1572928) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7449927719) (lf 9127460872) (lf 7449927719) (lf 7449927719))) (node (node (lf 10671480967) (lf 3195253) (lf 10671480967) (lf 10671480967)) (node (lf 25841409253391) (lf 7379517371482252951582) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728595) (lf 698136016963354636) (lf 1728595) (lf 1728595)) (node (lf 132507192090799) (lf 76971183046668) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117110136283269) (lf 7822203192758487072784) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702322573461) (lf 7084333445201925619756) (lf 134702322573461) (lf 134702322573461)) (node (lf 53332287332377) (lf 1044920335768289302) (lf 53332287332377) (lf 53332287332377)) (node (lf 2023543) (lf 140747555733526) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11074084997) (lf 3358995) (lf 140753863966836) (lf 11074084997)) (node (lf 10551816850382935736334) (lf 116558433779736) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953559197) (lf 7822320306140008218676) (lf 12953559197) (lf 12953559197)) (node (lf 12987084341976316444752) (lf 1130533261996294212) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 80396297311661228071944203) (lf 3547567) (lf 1071975465952673872) (lf 80396297311661228071944203)) (node (lf 92919941079177) (lf 9371810766343270563868) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259970569) (lf 139652204838996) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282160193960349040680) (lf 9002758780282980319240) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 10035389073414974177288) (lf 6198790635077291409424) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1071961176664227982) (lf 117658348077086) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327672045637) (lf 1130531059214909452) (lf 64327672045637) (lf 64327672045637)) (node (lf 62129856946225) (lf 9529851918) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 87421443301523) (lf 7822284257551779889168) (lf 87421443301523) (lf 87421443301523)) (node (lf 12282388647) (lf 100067101294636) (lf 12282388647) (lf 12282388647)) (node (lf 1008925627905638552) (lf 15570526312) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 1144050111280234678) (lf 8781695096670051434518) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 9597689991) (lf 3490077) (lf 8707908128071660404772) (lf 9597689991)) (node (lf 10773348927599370633253) (lf 8855148809891132719132) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 12953575607) (lf 105565330604086) (lf 12953575607) (lf 12953575607)) (node (lf 1925349) (lf 135250333057104) (lf 1925349) (lf 1925349))) (node (node (lf 95117487743115) (lf 3359063) (lf 9445795942803289505896) (lf 95117487743115)) (node (lf 15772000427) (lf 9372026939125384740892) (lf 15772000427) (lf 15772000427)) (node (lf 1663051) (lf 10402881584) (lf 1663051) (lf 1663051)) (node (lf 1080992019110232232) (lf 1044909887320621064) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 12013707411) (lf 6198817656675055681552) (lf 12013707411) (lf 12013707411)) (node (lf 62126769446957) (lf 94569274638376) (lf 62126769446957) (lf 62126769446957)) (node (lf 9003002018649834406084) (lf 1130511268139532302) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 70926083956785) (lf 82473304375316) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 6715326495144419672198) (lf 9371909838938003128336) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12282405033) (lf 8855401020266358947884) (lf 12282405033) (lf 12282405033)) (node (lf 1810635) (lf 1130511269615927332) (lf 1810635) (lf 1810635)) (node (lf 141304358953151) (lf 11140726822) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 40134926016521) (lf 3227943) (lf 972885277557686320) (lf 40134926016521)) (node (lf 1026919682631049348) (lf 6641602571436743295004) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1441222253865320496) (lf 7822320312737077985344) (lf 1441222253865320496) (lf 1441222253865320496)) (node (lf 15906709733) (lf 76974940848136) (lf 15906709733) (lf 15906709733))) (node (node (lf 25840603750411) (lf 3195235) (lf 25840603750411) (lf 25840603750411)) (node (lf 130303739125901) (lf 7379472335485979164702) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040681615) (lf 882790748243132424) (lf 16040681615) (lf 16040681615)) (node (lf 131957302051044) (lf 675616913140924428) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 83418980840616371656237060) (lf 8855193839290336739344) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12282405043) (lf 105564391079976) (lf 12282405043) (lf 12282405043)) (node (lf 14967054551) (lf 738675560972320788) (lf 14967054551) (lf 14967054551)) (node (lf 16443662515) (lf 81369229557780) (lf 16443662515) (lf 16443662515))) (node (node (lf 84122774184073) (lf 6420223625954293252120) (lf 84122774184073) (lf 84122774184073)) (node (lf 499755) (lf 7896026214343152943150) (lf 499755) (lf 499755)) (node (lf 6510321693) (lf 91269867634726) (lf 6510321693) (lf 6510321693)) (node (lf 141304291786944) (lf 13153992772) (lf 141304291786944) (lf 141304291786944))))) (node (node (node (node (lf 872488965) (lf 3293449) (lf 140751984918616) (lf 872488965)) (node (lf 10478020865789331144716) (lf 9371729699350954491928) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2056347) (lf 131953073193006) (lf 2056347) (lf 2056347)) (node (lf 14967038111) (lf 130852286480432) (lf 14967038111) (lf 14967038111))) (node (node (lf 110511187435657) (lf 3359035) (lf 1044942872669454404) (lf 110511187435657)) (node (lf 22542605918217) (lf 98966515908636) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646727) (lf 117661166649416) (lf 1646727) (lf 1646727)) (node (lf 1908967) (lf 130851011411976) (lf 1908967) (lf 1908967))) (node (node (lf 1187857) (lf 3342711) (lf 1187857) (lf 1187857)) (node (lf 91276186993368266130636814) (lf 9371765731446508404766) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14295916691) (lf 16845471756) (lf 14295916691) (lf 14295916691)) (node (lf 140203907735727) (lf 882782498147827724) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7822230218758660702340) (lf 95667175669776) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16443154581) (lf 95669054717996) (lf 16443154581) (lf 16443154581)) (node (lf 12691792317210304249880) (lf 1098963531296833558) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 13798732086116386390070) (lf 8560027923010472411158) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 13221601413) (lf 3195157) (lf 8707610890496253411364) (lf 13221601413)) (node (lf 86441664369572064459407374) (lf 131951596797976) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 864795044384964764) (lf 8855401024664405458996) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 123709958095064) (lf 1130537660042870852) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 11476787339) (lf 3260741) (lf 1071984262045827152) (lf 11476787339)) (node (lf 128104447402121) (lf 109961632350236) (lf 128104447402121) (lf 128104447402121)) (node (lf 57730333745161) (lf 9372026971011221946454) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282160193960214593576) (lf 972852292208689160) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 79724190736521) (lf 7379382255796850196496) (lf 79724190736521) (lf 79724190736521)) (node (lf 26941189365777) (lf 131951999451166) (lf 26941189365777) (lf 26941189365777)) (node (lf 134704738771155) (lf 1130534357749841932) (lf 134704738771155) (lf 134704738771155)) (node (lf 70926084202577) (lf 134149948997646) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 100615985504407) (lf 105562780467216) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819292311) (lf 8855301941074556616748) (lf 12819292311) (lf 12819292311)) (node (lf 778333) (lf 15973179502) (lf 778333) (lf 778333)) (node (lf 1040507) (lf 11006246948) (lf 1040507) (lf 1040507)))) (node (node (node (lf 10134610055) (lf 3440927) (lf 1062940778772693030) (lf 10134610055)) (node (lf 99517413531813) (lf 6346436651858344083484) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819292335) (lf 7896161326730020814902) (lf 12819292335) (lf 12819292335)) (node (lf 1990891) (lf 1130531064315183192) (lf 1990891) (lf 1990891))) (node (node (lf 95118293082253) (lf 3359067) (lf 95118293082253) (lf 95118293082253)) (node (lf 1417261) (lf 6346436652957855711262) (lf 1417261) (lf 1417261)) (node (lf 1663115) (lf 1130481580922486792) (lf 1663115) (lf 1663115)) (node (lf 7181262891) (lf 1152996279988125704) (lf 7181262891) (lf 7181262891))) (node (node (lf 14161436819) (lf 7084261372214724771856) (lf 14161436819) (lf 14161436819)) (node (lf 62125695639569) (lf 7379481348182792060968) (lf 62125695639569) (lf 62125695639569)) (node (lf 9003002017000365523092) (lf 1130522263255973902) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419363561) (lf 107762072190996) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7896026205551489900678) (lf 9372026932528314974224) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12282306713) (lf 131952938975276) (lf 12282306713) (lf 12282306713)) (node (lf 1827019) (lf 1130531060825522212) (lf 1827019) (lf 1827019)) (node (lf 9445881521099197104318) (lf 130853024677926) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 79791760605864921497911300) (lf 3375405) (lf 118753162035248) (lf 79791760605864921497911300)) (node (lf 10846928735012546469894) (lf 8855211860285916020764) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 140750441922748) (lf 7896161332227578953792) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443613413) (lf 9445363544462503018504) (lf 16443613413) (lf 16443613413))) (node (node (lf 96216999387275) (lf 3228009) (lf 96216999387275) (lf 96216999387275)) (node (lf 846771849111306380) (lf 9371720695450234617886) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130856783528078) (lf 972862740790706184) (lf 130856783528078) (lf 130856783528078)) (node (lf 130307833233580) (lf 107761535320076) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 99516339626131) (lf 6420241635954756255760) (lf 99516339626131) (lf 99516339626131)) (node (lf 16308953267) (lf 116559507521576) (lf 16308953267) (lf 16308953267)) (node (lf 16577650899) (lf 85222083919892) (lf 16577650899) (lf 16577650899)) (node (lf 9224480056519836713138) (lf 8707908119275567382548) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14563877015) (lf 8855193843688383250456) (lf 14563877015) (lf 14563877015)) (node (lf 417835) (lf 7379562416274619760686) (lf 417835) (lf 417835)) (node (lf 15101305045) (lf 1044926383417786406) (lf 15101305045) (lf 15101305045)) (node (lf 141303352131776) (lf 130855037943876) (lf 141303352131776) (lf 141303352131776)))))) (node (node (node (node (node (lf 90117) (lf 3227907) (lf 15570108496) (lf 90117)) (node (lf 972861642219094152) (lf 7084324427007554584600) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1548443) (lf 9371810776238875213870) (lf 1548443) (lf 1548443)) (node (lf 8523620447) (lf 1107976778201088038) (lf 8523620447) (lf 8523620447))) (node (node (lf 92918464454791) (lf 3457327) (lf 140746078945328) (lf 92918464454791)) (node (lf 96218610196615) (lf 7084333436405832597532) (lf 96218610196615) (lf 96218610196615)) (node (lf 125908377215173) (lf 9371900858127027437632) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369543845) (lf 666607517010395144) (lf 15369543845) (lf 15369543845))) (node (node (lf 96217938927759) (lf 3162479) (lf 96217938927759) (lf 96217938927759)) (node (lf 1062952877763625100) (lf 95668115193886) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6510223377) (lf 1071941932593037320) (lf 6510223377) (lf 6510223377)) (node (lf 69826438291503) (lf 130851279847436) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 117108525703317) (lf 8855211853688846254096) (lf 117108525703317) (lf 117108525703317)) (node (lf 64324987297813) (lf 9371954888128416448552) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332287348821) (lf 10067337238) (lf 53332287348821) (lf 53332287348821)) (node (lf 134706483601589) (lf 107762206408726) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 2483134469) (lf 3162383) (lf 130857722298476) (lf 2483134469)) (node (lf 103914386137229) (lf 7822284261949826400280) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362575901) (lf 100067638165556) (lf 4362575901) (lf 4362575901)) (node (lf 53332690018385) (lf 140747891277872) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 7379454313395251101828) (lf 3350935) (lf 1153029265336959044) (lf 7379454313395251101828)) (node (lf 26940786647049) (lf 100066027552796) (lf 26940786647049) (lf 26940786647049)) (node (lf 126458200129670) (lf 8265105231896812109908) (lf 126458200129670) (lf 126458200129670)) (node (lf 2023655) (lf 7969732104954111623176) (lf 2023655) (lf 2023655))) (node (node (lf 44531361898505) (lf 3359103) (lf 44531361898505) (lf 44531361898505)) (node (lf 131403384971407) (lf 9371810767442782191646) (lf 131403384971407) (lf 131403384971407)) (node (lf 1744981) (lf 85221546786828) (lf 1744981) (lf 1744981)) (node (lf 140203773452463) (lf 1062926485121794060) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 17044108140551) (lf 9371756716550672252944) (lf 17044108140551) (lf 17044108140551)) (node (lf 65424633258007) (lf 98967589650476) (lf 65424633258007) (lf 65424633258007)) (node (lf 123709622509721) (lf 1269808) (lf 123709622509721) (lf 123709622509721)) (node (lf 140204310421687) (lf 1062931982679670806) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 1105927) (lf 3408153) (lf 1062939679261065252) (lf 1105927)) (node (lf 8191210140077751713934) (lf 6198817663272125448220) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523358271) (lf 1474612) (lf 8523358271) (lf 8523358271)) (node (lf 843877) (lf 127553751547984) (lf 843877) (lf 843877))) (node (node (lf 24740957921293) (lf 3490125) (lf 1153051255569743952) (lf 24740957921293)) (node (lf 1044928033423917192) (lf 9371900838335818137628) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14564270217) (lf 1835104) (lf 14564270217) (lf 14564270217)) (node (lf 132506789388457) (lf 882780299124572168) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9731948680) (lf 6198808649475800924176) (lf 9731948680) (lf 9731948680)) (node (lf 35737416622097) (lf 6420241649148895789096) (lf 35737416622097) (lf 35737416622097)) (node (lf 134705007239381) (lf 1130485979371716622) (lf 134705007239381) (lf 134705007239381)) (node (lf 62129722695729) (lf 747675608838094862) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 100615985488019) (lf 109960827043856) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968418983) (lf 109962706092076) (lf 135801968418983) (lf 135801968418983)) (node (lf 1007711) (lf 16846340214) (lf 1007711) (lf 1007711)) (node (lf 2056427) (lf 129753378816036) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1368199) (lf 3195173) (lf 1044926379995037734) (lf 1368199)) (node (lf 99517413499013) (lf 7379454319987958022172) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325151) (lf 117659958689846) (lf 17114325151) (lf 17114325151)) (node (lf 7047258181) (lf 1071984265065775208) (lf 7047258181) (lf 7047258181))) (node (node (lf 774704907479523466) (lf 3408225) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 90671650296583557193433100) (lf 92369580261406) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5436383245) (lf 16845438984) (lf 5436383245) (lf 5436383245)) (node (lf 15772246187) (lf 9076842994153359736840) (lf 15772246187) (lf 15772246187))) (node (node (lf 29139004497941) (lf 6346436645261274316816) (lf 29139004497941) (lf 29139004497941)) (node (lf 91882494649641645356941328) (lf 98967321215016) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 12618104422856315822162) (lf 1130534357884059662) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 140753663541484) (lf 130851816718356) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 48929945346057) (lf 7379400274593406222360) (lf 48929945346057) (lf 48929945346057)) (node (lf 105565331554472) (lf 8855247898978539700270) (lf 105565331554472) (lf 105565331554472)) (node (lf 1728667) (lf 1098968479434702884) (lf 1728667) (lf 1728667)) (node (lf 70927023611969) (lf 14496235568) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 16509747280) (lf 1138821)) (node (lf 221203) (lf 94568200896536) (lf 221203) (lf 221203)) (node (lf 1564827) (lf 7896161322331974303790) (lf 1564827) (lf 1564827)) (node (lf 8523603999) (lf 10402529328) (lf 8523603999) (lf 8523603999))) (node (node (lf 84122371432581) (lf 3277107) (lf 1071984262045827120) (lf 84122371432581)) (node (lf 819750800968704134) (lf 95667980976156) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 125358554284229) (lf 117660629778496) (lf 125358554284229) (lf 125358554284229)) (node (lf 7986815079) (lf 91268592222216) (lf 7986815079) (lf 7986815079))) (node (node (lf 10671480971) (lf 3342703) (lf 10671480971) (lf 10671480971)) (node (lf 26941189316623) (lf 98966650126366) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843385361) (lf 1107970729612066824) (lf 62127843385361) (lf 62127843385361)) (node (lf 13503584177088541540398) (lf 738667307924226060) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 99516339626117) (lf 6715398548333900709904) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148170917) (lf 1376296) (lf 12148170917) (lf 12148170917)) (node (lf 53332287348761) (lf 85222217875478) (lf 53332287348761) (lf 53332287348761)) (node (lf 134706416484532) (lf 129752439291926) (lf 134706416484532) (lf 134706416484532)))) (node (node (node (lf 4630814725) (lf 3408145) (lf 135255903092846) (lf 4630814725)) (node (lf 990895282651873420) (lf 105563317338136) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11658630518499183001628) (lf 105565196386356) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 12987084341976450695256) (lf 1130522266879852612) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 1138699) (lf 3473729) (lf 9445777908613570691140) (lf 1138699)) (node (lf 10920688686960707141640) (lf 7896071240443822080028) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 44535120437257) (lf 131955623329876) (lf 44535120437257) (lf 44535120437257)) (node (lf 57731139051561) (lf 747672310303211528) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 44533509398541) (lf 3473791) (lf 44533509398541) (lf 44533509398541)) (node (lf 1071961176664260774) (lf 116558836432926) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327403610181) (lf 137998105182220) (lf 64327403610181) (lf 64327403610181)) (node (lf 1974385) (lf 9076473702282449567758) (lf 1974385) (lf 1974385))) (node (node (lf 30238650327059) (lf 100065222246416) (lf 30238650327059) (lf 30238650327059)) (node (lf 11437512784544503578646) (lf 7822239236948668891180) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 119311307448473) (lf 16845930564) (lf 119311307448473) (lf 119311307448473)) (node (lf 140204310192311) (lf 1044917583902015510) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1543626759) (lf 3391773) (lf 1153011673150652452) (lf 1543626759)) (node (lf 29140078338053) (lf 6715326497336932417564) (lf 29140078338053) (lf 29140078338053)) (node (lf 4228243487) (lf 7896071254737473241142) (lf 4228243487) (lf 4228243487)) (node (lf 942187) (lf 138004682096720) (lf 942187) (lf 942187))) (node (node (lf 3020136461) (lf 3342673) (lf 9445777919608686968920) (lf 3020136461)) (node (lf 7181017131) (lf 9371909845535072895004) (lf 7181017131) (lf 7181017131)) (node (lf 128106595131529) (lf 139654083887216) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992019110461608) (lf 9076680864566774104072) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 3422740499) (lf 85771570872336) (lf 3422740499) (lf 3422740499)) (node (lf 26941055115281) (lf 7822194198753371848744) (lf 26941055115281) (lf 26941055115281)) (node (lf 134705007206597) (lf 1130494775464869902) (lf 134705007206597) (lf 134705007206597)) (node (lf 70926084153425) (lf 1071934784022380558) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 118208171532423) (lf 9371900831738748370960) (lf 118208171532423) (lf 118208171532423)) (node (lf 135801968320663) (lf 8855392013067104190508) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608356753915930) (lf 1130494776941264932) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 115457138711704186097745982) (lf 140748495257636) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 13745036271621) (lf 3326245) (lf 8707908129171172032550) (lf 13745036271621)) (node (lf 1026919682631073957) (lf 92369446043676) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 11806492703664705601584) (lf 1490998) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7852564549) (lf 1130537662861443182) (lf 7852564549) (lf 7852564549))) (node (node (lf 25839664226315) (lf 3514795) (lf 25839664226315) (lf 25839664226315)) (node (lf 90673421238059478307602444) (lf 6641602572536254922782) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12249124504285399777292) (lf 1130494775062216712) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 13429734148749317144620) (lf 78074720927756) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 46732801187861) (lf 7379454313390888255504) (lf 46732801187861) (lf 46732801187861)) (node (lf 7717953587) (lf 100066832859176) (lf 7717953587) (lf 7717953587)) (node (lf 12618104422856315822102) (lf 698140415546802196) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 7986896947) (lf 738671705970737172) (lf 7986896947) (lf 7986896947))) (node (node (lf 10330573011789929414664) (lf 86871619387416) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105565197238424) (lf 7084369475098456277038) (lf 105565197238424) (lf 105565197238424)) (node (lf 1810525) (lf 91269867372582) (lf 1810525) (lf 1810525)) (node (lf 141304358772929) (lf 16375513136) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1204363) (lf 3178761) (lf 130856380121176) (lf 1204363)) (node (lf 1269907) (lf 7895990173451506008088) (lf 1269907) (lf 1269907)) (node (lf 2056371) (lf 117659421818926) (lf 2056371) (lf 2056371)) (node (lf 15101321375) (lf 127553751547952) (lf 15101321375) (lf 15101321375))) (node (node (lf 110511187370117) (lf 3408183) (lf 1108016358136594480) (lf 110511187370117)) (node (lf 1035927981531652230) (lf 7896017197248293535772) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 125358554259588) (lf 139650862661696) (lf 125358554259588) (lf 125358554259588)) (node (lf 7986798631) (lf 118756383326216) (lf 7986798631) (lf 7986798631))) (node (node (lf 11745222791) (lf 3277173) (lf 11745222791) (lf 11745222791)) (node (lf 61026049810447) (lf 8855256897381701435422) (lf 61026049810447) (lf 61026049810447)) (node (lf 5839167571) (lf 698139315498287116) (lf 5839167571) (lf 5839167571)) (node (lf 16175194343) (lf 972854491231944716) (lf 16175194343) (lf 16175194343))) (node (node (lf 6641530511650192507012) (lf 7895990169053459496976) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12685058213) (lf 7379481350381815316524) (lf 12685058213) (lf 12685058213)) (node (lf 48933972287513) (lf 1130533258909286422) (lf 48933972287513) (lf 48933972287513)) (node (lf 69826975162423) (lf 6125057705276382412822) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 13221568645) (lf 3391763) (lf 140753998184566) (lf 13221568645)) (node (lf 10551960965571011592206) (lf 9371900836136794882072) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12685058221) (lf 109963242962996) (lf 12685058221) (lf 12685058221)) (node (lf 141302345490649) (lf 1071964473856475204) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 9597722763) (lf 3178821) (lf 1108004263508508752) (lf 9597722763)) (node (lf 128104447402149) (lf 7822320292945868685340) (lf 128104447402149) (lf 128104447402149)) (node (lf 57730333810761) (lf 123159664394326) (lf 57730333810761) (lf 57730333810761)) (node (lf 108807456308923179341512744) (lf 9445480638052814864392) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10035389090457605750796) (lf 6420151563962208682000) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 8781505959233624260750) (lf 117658348077086) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135043605) (lf 1062934733606715404) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926084202601) (lf 9530114062) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 100615582834835) (lf 7896071233846752313360) (lf 100615582834835) (lf 100615582834835)) (node (lf 12282388631) (lf 9371765739143089799212) (lf 12282388631) (lf 12282388631)) (node (lf 977398781112287384) (lf 16846225512) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 1112522164304265398) (lf 9445777883324803252246) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 10134560903) (lf 3522845) (lf 8781695104366632828964) (lf 10134560903)) (node (lf 10773348923201055662084) (lf 86871887822876) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 12953575599) (lf 9371810780636921724982) (lf 12953575599) (lf 12953575599)) (node (lf 1990885) (lf 138005219033168) (lf 1990885) (lf 1990885))) (node (node (lf 95118293049483) (lf 3424599) (lf 95118293049483) (lf 95118293049483)) (node (lf 11745452171) (lf 1277980) (lf 11745452171) (lf 11745452171)) (node (lf 876619) (lf 698134917183275016) (lf 876619) (lf 876619)) (node (lf 1080992018976014504) (lf 1062924286098538504) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 14161191059) (lf 6346391609265000529936) (lf 14161191059) (lf 14161191059)) (node (lf 62125695672337) (lf 94569274638376) (lf 62125695672337) (lf 62125695672337)) (node (lf 8117540287063797563540) (lf 85221681266702) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 111225898279995991998988336) (lf 90169885884436) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 7895918115861830975622) (lf 123154966773776) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12282405017) (lf 117659287601196) (lf 12282405017) (lf 12282405017)) (node (lf 2056413) (lf 972867689868099620) (lf 2056413) (lf 2056413)) (node (lf 141304358887615) (lf 118758396592166) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 40134926082057) (lf 3309863) (lf 1062957271447273520) (lf 40134926082057)) (node (lf 1368103) (lf 6715389547731715719196) (lf 1368103) (lf 1368103)) (node (lf 1441222253865304112) (lf 7896107289032050409536) (lf 1441222253865304112) (lf 1441222253865304112)) (node (lf 16443580645) (lf 6051162634893771505672) (lf 16443580645) (lf 16443580645))) (node (node (lf 81604190059559036492267526) (lf 3309923) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 130304812884133) (lf 8855211861385427648542) (lf 130304812884133) (lf 130304812884133)) (node (lf 1958111) (lf 1130511267736879112) (lf 1958111) (lf 1958111)) (node (lf 1080994218402152620) (lf 90169349013516) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 86321931657363) (lf 92368640737296) (lf 86321931657363) (lf 86321931657363)) (node (lf 12148170899) (lf 105564391079976) (lf 12148170899) (lf 12148170899)) (node (lf 16577667287) (lf 747682760227078164) (lf 16577667287) (lf 16577667287)) (node (lf 16577880275) (lf 882786896194338836) (lf 16577880275) (lf 16577880275))) (node (node (lf 10268893333) (lf 6641584554839210524696) (lf 10268893333) (lf 10268893333)) (node (lf 1007677) (lf 100067235512366) (lf 1007677) (lf 1007677)) (node (lf 761941) (lf 137999850012710) (lf 761941) (lf 761941)) (node (lf 141304291655872) (lf 118760409858116) (lf 141304291655872) (lf 141304291655872))))) (node (node (node (node (lf 1409359877) (lf 3326217) (lf 129757942218856) (lf 1409359877)) (node (lf 10478164980977407000588) (lf 7379508360984463310872) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9224227824150015983770) (lf 1425454) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2089183) (lf 138004682096688) (lf 2089183) (lf 2089183))) (node (node (lf 110512261177481) (lf 3391803) (lf 1062957271447371844) (lf 110512261177481)) (node (lf 57727112241189) (lf 9371756723147742019612) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503909065) (lf 9371909869724328706120) (lf 15503909065) (lf 15503909065)) (node (lf 15638257831) (lf 134149546344456) (lf 15638257831) (lf 15638257831))) (node (node (lf 9346855575561) (lf 3449251) (lf 9346855575561) (lf 9346855575561)) (node (lf 91277957943850287122169894) (lf 7896071241543333707806) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16309215443) (lf 738675560435449868) (lf 16309215443) (lf 16309215443)) (node (lf 16175194287) (lf 7969876222341210996748) (lf 16175194287) (lf 16175194287))) (node (node (lf 7822230220957683957892) (lf 9371729694952907980816) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134702859460757) (lf 95669054717996) (lf 134702859460757) (lf 134702859460757)) (node (lf 123709622509781) (lf 11007123492) (lf 123709622509781) (lf 123709622509781)) (node (lf 13798732086116386258998) (lf 8781388851895389683734) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 11074183301) (lf 3277077) (lf 9002758795676143108132) (lf 11074183301)) (node (lf 855771350710796430) (lf 131951596797976) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564735) (lf 117659824472116) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942040) (lf 1107993270875504708) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 13624270987) (lf 3293509) (lf 1099005860212703312) (lf 13624270987)) (node (lf 11342749833) (lf 7896161312436369653788) (lf 11342749833) (lf 11342749833)) (node (lf 14564270277) (lf 1753174) (lf 14564270277) (lf 14564270277)) (node (lf 132506789404873) (lf 1062924286098276360) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 79724123619464) (lf 7822104113566684741648) (lf 79724123619464) (lf 79724123619464)) (node (lf 62125695688749) (lf 9372026940224896368670) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311307530389) (lf 1098963530625744908) (lf 119311307530389) (lf 119311307530389)) (node (lf 70926084202545) (lf 135249460641806) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 118208171548823) (lf 9371810759746200797200) (lf 118208171548823) (lf 118208171548823)) (node (lf 12282290327) (lf 105564659515436) (lf 12282290327) (lf 12282290327)) (node (lf 761939) (lf 16846274670) (lf 761939) (lf 761939)) (node (lf 1007731) (lf 107763145932836) (lf 1007731) (lf 1007731)))) (node (node (node (lf 11208351879) (lf 3473695) (lf 1098969576328527910) (lf 11208351879)) (node (lf 95119098552453) (lf 6420223628153316507676) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819292319) (lf 116560447045686) (lf 12819292319) (lf 12819292319)) (node (lf 133056612319460) (lf 1130533263338471512) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 95118293049477) (lf 3391835) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055082509) (lf 6420223629252828135454) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436432453) (lf 698139315229851656) (lf 5436432453) (lf 5436432453)) (node (lf 16040960235) (lf 8560262102494514708488) (lf 16040960235) (lf 16040960235))) (node (node (lf 7748434236364146507923) (lf 7822131135164449013776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62126769446929) (lf 95668786282536) (lf 62126769446929) (lf 62126769446929)) (node (lf 9003002018649834291348) (lf 1044920335231418382) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 141303419347177) (lf 9932767252) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7896026205551422750854) (lf 1179664) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953493673) (lf 1409068) (lf 12953493673) (lf 12953493673)) (node (lf 2056415) (lf 1062939682415673380) (lf 2056415) (lf 2056415)) (node (lf 9408965512754617893054) (lf 135251071254566) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 79791760605869319544422404) (lf 3391789) (lf 127550328799280) (lf 79791760605869319544422404)) (node (lf 10847144912193109426215) (lf 94568469331996) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 1613893) (lf 8265096213702441074752) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 78074452492296) (lf 15906676933) (lf 15906676933))) (node (node (lf 9731956875) (lf 3260777) (lf 9731956875) (lf 9731956875)) (node (lf 1062952877763674276) (lf 6715398556030482104350) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 6510223433) (lf 1130522262853320712) (lf 6510223433) (lf 6510223433)) (node (lf 131957302001836) (lf 9395896332) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 117108525670547) (lf 6641602564839673528336) (lf 117108525670547) (lf 117108525670547)) (node (lf 16308920467) (lf 9371900844932887904296) (lf 16308920467) (lf 16308920467)) (node (lf 14430134423) (lf 1044920335634071572) (lf 14430134423) (lf 14430134423)) (node (lf 64329148440629) (lf 9445777882225291624468) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 10268876937) (lf 92369177608216) (lf 10268876937) (lf 10268876937)) (node (lf 94905178124558540946620442) (lf 7822284274044454305838) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101304989) (lf 1130531060959739942) (lf 15101304989) (lf 15101304989)) (node (lf 3162371) (lf 134153572876356) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 155653) (lf 3260675) (lf 15838576720) (lf 155653)) (node (lf 1269787) (lf 7822194189957278826520) (lf 1269787) (lf 1269787)) (node (lf 2056381) (lf 7822320302841473335342) (lf 2056381) (lf 2056381)) (node (lf 6510338079) (lf 1153012774474874918) (lf 6510338079) (lf 6510338079))) (node (node (lf 110510650499207) (lf 3178801) (lf 1044953867785797680) (lf 110510650499207)) (node (lf 127005338443943) (lf 7895990175650529263644) (lf 127005338443943) (lf 127005338443943)) (node (lf 117111478853765) (lf 8265105220901695832128) (lf 117111478853765) (lf 117111478853765)) (node (lf 9003074085041038983332) (lf 8707529810309797806088) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10671497359) (lf 3211631) (lf 10671497359) (lf 10671497359)) (node (lf 1433647) (lf 9371729702649489375262) (lf 1433647) (lf 1433647)) (node (lf 7583965201) (lf 1130534357481406472) (lf 7583965201) (lf 7583965201)) (node (lf 13503584177088541573222) (lf 134149814779916) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 99516071190661) (lf 94567664025616) (lf 99516071190661) (lf 99516071190661)) (node (lf 11363464594523139899412) (lf 131952670539816) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 48934106603593) (lf 16845553686) (lf 48934106603593) (lf 48934106603593)) (node (lf 134705544077493) (lf 10066984982) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 4630618117) (lf 3211535) (lf 134156257230956) (lf 4630618117)) (node (lf 846763051944411276) (lf 7896071238244798824472) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4094074925) (lf 9371765743541136310324) (lf 4094074925) (lf 4094074925)) (node (lf 70925010280529) (lf 107762542051396) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 7379454317793297612932) (lf 3375425) (lf 8560262135479863541828) (lf 7379454317793297612932)) (node (lf 57727649128485) (lf 100066027552796) (lf 57727649128485) (lf 57727649128485)) (node (lf 1646665) (lf 117661971955796) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 8707601867903835865096) (lf 16577781927) (lf 16577781927))) (node (node (lf 44533509398543) (lf 3383707) (lf 44533509398543) (lf 44533509398543)) (node (lf 131404458746023) (lf 7896107270340352737310) (lf 131404458746023) (lf 131404458746023)) (node (lf 64327403610195) (lf 882790748511567884) (lf 64327403610195) (lf 64327403610195)) (node (lf 16040911023) (lf 1152998479011381260) (lf 16040911023) (lf 16040911023))) (node (node (lf 30238650343447) (lf 7084369458605781860368) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424633159703) (lf 98967589650476) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441666201) (lf 1007664) (lf 119311441666201) (lf 119311441666201)) (node (lf 135805995245751) (lf 1071939182068629526) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1006706695) (lf 3424537) (lf 1071946878650023972) (lf 1006706695)) (node (lf 1351717) (lf 6346391615862070296604) (lf 1351717) (lf 1351717)) (node (lf 4228309039) (lf 139650057355316) (lf 4228309039) (lf 4228309039)) (node (lf 876645) (lf 138004279394384) (lf 876645) (lf 876645))) (node (node (lf 1946296333) (lf 3539277) (lf 1108016358136594512) (lf 1946296333)) (node (lf 1400875) (lf 8855401011470265925660) (lf 1400875) (lf 1400875)) (node (lf 15638012041) (lf 139653010145376) (lf 15638012041) (lf 15638012041)) (node (lf 128108474212521) (lf 7969876220142187741192) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9731932296) (lf 6346382602065745772560) (lf 9731932296) (lf 9731932296)) (node (lf 62126769446959) (lf 6641602578033813061672) (lf 62126769446959) (lf 62126769446959)) (node (lf 121510599237781) (lf 10403037198) (lf 121510599237781) (lf 121510599237781)) (node (lf 70926084186193) (lf 78070694674446) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 118208171532435) (lf 9371846788543219826704) (lf 118208171532435) (lf 118208171532435)) (node (lf 135801968418967) (lf 109962706092076) (lf 135801968418967) (lf 135801968418967)) (node (lf 778267) (lf 17181139072) (lf 778267) (lf 778267)) (node (lf 2089087) (lf 130852890460196) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1122313) (lf 3227941) (lf 1071947978161913894) (lf 1122313)) (node (lf 125906229502117) (lf 7822176177757792567324) (lf 125906229502117) (lf 125906229502117)) (node (lf 9371810785588483047582) (lf 9371909859828724056118) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7047258149) (lf 1130534363923857512) (lf 7047258149) (lf 7047258149))) (node (node (lf 774704907278172292) (lf 3440993) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 90673421238059478307651620) (lf 92369580261406) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7315529741) (lf 738675560167014408) (lf 7315529741) (lf 7315529741)) (node (lf 9224444023324234301610) (lf 9445777875628221857800) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 46731190542357) (lf 6420223621556246741008) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466419) (lf 9371756729744811786280) (lf 1466419) (lf 1466419)) (node (lf 12617996333166656897046) (lf 1098963530759962638) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 140753663541480) (lf 134150351650836) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 48929945329673) (lf 8855139800492854706200) (lf 48929945329673) (lf 48929945329673)) (node (lf 105565331554456) (lf 98967723868206) (lf 105565331554456) (lf 105565331554456)) (node (lf 2056395) (lf 1130537657895387172) (lf 2056395) (lf 2056395)) (node (lf 70926084087873) (lf 15570108464) (lf 70926084087873) (lf 70926084087873))))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 17180917840) (lf 1204357)) (node (lf 221195) (lf 94568200896536) (lf 221195) (lf 221195)) (node (lf 2056383) (lf 116559910174766) (lf 2056383) (lf 2056383)) (node (lf 15101321431) (lf 16844980272) (lf 15101321431) (lf 15101321431))) (node (node (lf 92918464454789) (lf 3391797) (lf 1108013059601662000) (lf 92918464454789)) (node (lf 1035927981531660455) (lf 9371729701549977747484) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 116561655931012) (lf 9371909865326282195008) (lf 116561655931012) (lf 116561655931012)) (node (lf 7047274535) (lf 9127198728) (lf 7047274535) (lf 7047274535))) (node (node (lf 11745222795) (lf 3457393) (lf 11745222795) (lf 11745222795)) (node (lf 61026184060967) (lf 9371756724247253647390) (lf 61026184060967) (lf 61026184060967)) (node (lf 62128917192721) (lf 1130538755527983112) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203907735787) (lf 738667310071709708) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 117108525670533) (lf 7084333429808762830864) (lf 117108525670533) (lf 117108525670533)) (node (lf 12148170901) (lf 139649252048936) (lf 12148170901) (lf 12148170901)) (node (lf 48934106505241) (lf 882790749182656534) (lf 48934106505241) (lf 48934106505241)) (node (lf 1103514964915290292) (lf 130851950936086) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 9463472261) (lf 3457297) (lf 140753461313646) (lf 9463472261)) (node (lf 8117414155484147122316) (lf 7822320290746845429784) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559221) (lf 105565196386356) (lf 12953559221) (lf 12953559221)) (node (lf 12987084341976450695248) (lf 1044942876092203076) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 1006739467) (lf 3506497) (lf 1044953867785797712) (lf 1006739467)) (node (lf 10920940892388331929636) (lf 105563585773596) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 57730333745221) (lf 1736788) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129453998121) (lf 7969741112153366380552) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 44533509398537) (lf 3506559) (lf 44533509398537) (lf 44533509398537)) (node (lf 1071952929991475342) (lf 116558836432926) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 48933972254741) (lf 972862741059141644) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856946281) (lf 90169483231246) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 47832447049751) (lf 9371765723749927010320) (lf 47832447049751) (lf 47832447049751)) (node (lf 11437512780695877238806) (lf 7896026213243641315372) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123709622395033) (lf 1269840) (lf 123709622395033) (lf 123709622395033)) (node (lf 1144050111280365782) (lf 1153003976569520150) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 2617368583) (lf 3440925) (lf 8560262117887677497380) (lf 2617368583)) (node (lf 55528894341157) (lf 7084261378811794538524) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341871) (lf 8855301946572114755638) (lf 8523341871) (lf 8523341871)) (node (lf 1594336947366314084) (lf 134150821412944) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 80999653353768227677749252) (lf 3391829) (lf 8781713156148537688168) (lf 80999653353768227677749252)) (node (lf 11745468587) (lf 131951865233436) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906121) (lf 2080894) (lf 128107668906121) (lf 128107668906121)) (node (lf 8855486620552901755048) (lf 9445615746041636225032) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 82814444134824463330082835) (lf 85771570872336) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 62125695672361) (lf 7895981175048344272936) (lf 62125695672361) (lf 62125695672361)) (node (lf 121510330671253) (lf 85221681004558) (lf 121510330671253) (lf 121510330671253)) (node (lf 70926084153393) (lf 1152999578523009038) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 118209782210711) (lf 8855401004873196158992) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653868811560468630) (lf 116559775957036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827037) (lf 90170355744804) (lf 1827037) (lf 1827037)) (node (lf 115457101795695841518534718) (lf 11140464678) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 22541666230281) (lf 3162407) (lf 9445777892120896274470) (lf 22541666230281)) (node (lf 1026915284316102788) (lf 9371702679952213475356) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1441222253865320508) (lf 139650191573046) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 7852564517) (lf 1108016360619688046) (lf 7852564517) (lf 7852564517))) (node (node (lf 25839664226311) (lf 3539297) (lf 25839664226311) (lf 25839664226311)) (node (lf 95119232770189) (lf 6715389548831227346974) (lf 95119232770189) (lf 95119232770189)) (node (lf 1958091) (lf 85221278351368) (lf 1958091) (lf 1958091)) (node (lf 132507057873069) (lf 81373255860236) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 83418980840616371656237074) (lf 7822176171160722800656) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 7717969971) (lf 7379562412976084877352) (lf 7717969971) (lf 7717969971)) (node (lf 14564384979) (lf 10403086356) (lf 14564384979) (lf 14564384979)) (node (lf 16577896691) (lf 7231871355800711905300) (lf 16577896691) (lf 16577896691))) (node (node (lf 1261056275853262856) (lf 86871619387416) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 516157) (lf 7379517380278345973806) (lf 516157) (lf 516157)) (node (lf 6510321749) (lf 882796796832153638) (lf 6510321749) (lf 6510321749)) (node (lf 141303419248833) (lf 16509747248) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 80273610948740) (lf 3211529) (lf 134154915053656) (lf 80273610948740)) (node (lf 1269899) (lf 95667712540696) (lf 1269899) (lf 1269899)) (node (lf 1400987) (lf 9371909855430677545006) (lf 1400987) (lf 1400987)) (node (lf 1827031) (lf 138004279394352) (lf 1827031) (lf 1827031))) (node (node (lf 110512261111941) (lf 3424567) (lf 1153052355081388080) (lf 110512261111941)) (node (lf 1384489) (lf 8855247889082935050268) (lf 1384489) (lf 1384489)) (node (lf 1761481) (lf 139650862661696) (lf 1761481) (lf 1761481)) (node (lf 16040927463) (lf 127552476479496) (lf 16040927463) (lf 16040927463))) (node (node (lf 11745353871) (lf 3162487) (lf 11745353871) (lf 11745353871)) (node (lf 34637770711055) (lf 100066161770526) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430150867) (lf 698140415009931276) (lf 14430150867) (lf 14430150867)) (node (lf 132507192058031) (lf 1098955282677366796) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7822122132367603810436) (lf 8855220860888101011472) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12148056213) (lf 7822203208151649861676) (lf 12148056213) (lf 12148056213)) (node (lf 53332287234073) (lf 1071941933532561430) (lf 53332287234073) (lf 53332287234073)) (node (lf 69826975031351) (lf 738672805482364950) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 10000375941) (lf 3424531) (lf 747687701318516772) (lf 10000375941)) (node (lf 10551960982613777399830) (lf 117657945423896) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12685058205) (lf 116560312827956) (lf 12685058205) (lf 12685058205)) (node (lf 141302345474265) (lf 1130534361507938372) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 11476770955) (lf 3195205) (lf 1153040260453302352) (lf 11476770955)) (node (lf 11342766217) (lf 7896107269240841109532) (lf 11342766217) (lf 11342766217)) (node (lf 48933703852041) (lf 131955757547606) (lf 48933703852041) (lf 48933703852041)) (node (lf 13282128667113555558440) (lf 882780298319101960) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10035389090457605750792) (lf 6641512492847125954576) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 26941189365801) (lf 9371909846634584522782) (lf 26941189365801) (lf 26941189365801)) (node (lf 102762089264516544363790356) (lf 1130533258238197772) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856913489) (lf 118756785979406) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118207768879251) (lf 8855301925681393827856) (lf 118207768879251) (lf 118207768879251)) (node (lf 16577388723) (lf 7822284272944942678060) (lf 16577388723) (lf 16577388723)) (node (lf 1008925627905540248) (lf 15838961772) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1144050110474928310) (lf 8781713111068560949270) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 11208302727) (lf 3359007) (lf 91264834207782) (lf 11208302727)) (node (lf 10773348927599102173188) (lf 86871887822876) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 12953575583) (lf 7896107283534492270646) (lf 12953575583) (lf 12953575583)) (node (lf 1925351) (lf 140747891277904) (lf 1925351) (lf 1925351))) (node (node (lf 86321394720901) (lf 3490135) (lf 86321394720901) (lf 86321394720901)) (node (lf 15772016811) (lf 139648446742556) (lf 15772016811) (lf 15772016811)) (node (lf 614411) (lf 1130480481410842632) (lf 614411) (lf 614411)) (node (lf 1925227) (lf 1071931485487497224) (lf 1925227) (lf 1925227))) (node (node (lf 12013723795) (lf 6420178585559972954128) (lf 12013723795) (lf 12013723795)) (node (lf 35737416572945) (lf 6715398561528040243240) (lf 35737416572945) (lf 35737416572945)) (node (lf 9003002018649834406036) (lf 137998239399950) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107241) (lf 91269397528596) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7896026205551489900690) (lf 131951059927056) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12953510057) (lf 117659287601196) (lf 12953510057) (lf 12953510057)) (node (lf 1810587) (lf 1130522264732368932) (lf 1810587) (lf 1810587)) (node (lf 9445881521099734106334) (lf 127554489745446) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 79790579942186610048679940) (lf 3326247) (lf 1071964470836232240) (lf 79790579942186610048679940)) (node (lf 30239724216359) (lf 7084324429206577840156) (lf 30239724216359) (lf 30239724216359)) (node (lf 17248559295) (lf 109964048269376) (lf 17248559295) (lf 17248559295)) (node (lf 15638241477) (lf 630578717843881992) (lf 15638241477) (lf 15638241477))) (node (node (lf 9961448974183116652550) (lf 3178857) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 130303739076749) (lf 94568603549726) (lf 130303739076749) (lf 130303739076749)) (node (lf 1826959) (lf 85221278613512) (lf 1826959) (lf 1826959)) (node (lf 1080994218402152620) (lf 91268860657676) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 99516071190675) (lf 92368640737296) (lf 99516071190675) (lf 99516071190675)) (node (lf 16308936883) (lf 8855337967672552390696) (lf 16308936883) (lf 16308936883)) (node (lf 14564384919) (lf 85222083657748) (lf 14564384919) (lf 14564384919)) (node (lf 16577880243) (lf 1044916484390387732) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268893321) (lf 7084306412609045069848) (lf 10268893321) (lf 10268893321)) (node (lf 516147) (lf 100067235512366) (lf 516147) (lf 516147)) (node (lf 6241820701) (lf 972868789379727398) (lf 6241820701) (lf 6241820701)) (node (lf 1157564758318907584) (lf 127556503011396) (lf 1157564758318907584) (lf 1157564758318907584))))) (node (node (node (node (lf 2483101701) (lf 3358987) (lf 130857453863016) (lf 2483101701)) (node (lf 10478164998020038606868) (lf 98966247473176) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1548349) (lf 139649654702126) (lf 1548349) (lf 1548349)) (node (lf 1826975) (lf 134150821412912) (lf 1826975) (lf 1826975))) (node (node (lf 110512261243017) (lf 3473723) (lf 1071964470836330564) (lf 110512261243017)) (node (lf 26940786663433) (lf 7084369465202851627036) (lf 26940786663433) (lf 26940786663433)) (node (lf 14430052487) (lf 131954818023496) (lf 14430052487) (lf 14430052487)) (node (lf 16577847527) (lf 135249057988616) (lf 16577847527) (lf 16577847527))) (node (node (lf 26939175854093) (lf 3187075) (lf 26939175854093) (lf 26939175854093)) (node (lf 91277957943850287122169870) (lf 8855301933377975222302) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430134419) (lf 1130493675819008012) (lf 14430134419) (lf 14430134419)) (node (lf 17114718443) (lf 8560172032700990390284) (lf 17114718443) (lf 17114718443))) (node (node (lf 7822230220957885309060) (lf 7084360451406527102992) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 134702322458773) (lf 6715425585324827770924) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441764553) (lf 16845668388) (lf 119311441764553) (lf 119311441764553)) (node (lf 13798700558169410289718) (lf 9076545764274534137878) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 13221666949) (lf 3162391) (lf 882795691481890852) (lf 13221666949)) (node (lf 999886538786652302) (lf 1245208) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592311) (lf 9371909858729212428340) (lf 4362592311) (lf 4362592311)) (node (lf 140752589668572) (lf 1153029267149291588) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 7453250302387237781643) (lf 3342661) (lf 1108013059601662032) (lf 7453250302387237781643)) (node (lf 15637749925) (lf 8855392004271011168284) (lf 15637749925) (lf 15637749925)) (node (lf 15638012101) (lf 139652339056726) (lf 15638012101) (lf 15638012101)) (node (lf 132506789404841) (lf 1071931485487235080) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 79724123619464) (lf 83572547584016) (lf 79724123619464) (lf 79724123619464)) (node (lf 35737416622121) (lf 1294366) (lf 35737416622121) (lf 35737416622121)) (node (lf 134704470319301) (lf 1107970729880502284) (lf 134704470319301) (lf 134704470319301)) (node (lf 62129856716849) (lf 738668407435853838) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 100615582834823) (lf 7822320286348798918672) (lf 100615582834823) (lf 100615582834823)) (node (lf 16577388711) (lf 105564659515436) (lf 16577388711) (lf 16577388711)) (node (lf 761931) (lf 16375832692) (lf 761931) (lf 761931)) (node (lf 1007723) (lf 11006509092) (lf 1007723) (lf 1007723)))) (node (node (node (lf 1171591) (lf 3490079) (lf 1153012772662280230) (lf 1171591)) (node (lf 125905692598437) (lf 6641584557038233780252) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325175) (lf 9371900852629469298742) (lf 17114325175) (lf 17114325175)) (node (lf 1876069) (lf 1071975468972752984) (lf 1876069) (lf 1876069))) (node (node (lf 6346382602072256233604) (lf 3440987) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 59926672416805) (lf 7084306415907579953182) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436432397) (lf 698140414741495816) (lf 5436432397) (lf 5436432397)) (node (lf 15906726091) (lf 8707836055084459556872) (lf 15906726091) (lf 15906726091))) (node (node (lf 1220629) (lf 86871082516496) (lf 1220629) (lf 1220629)) (node (lf 91882494649641645491191848) (lf 95668786282536) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1761367) (lf 1130531059349127182) (lf 1761367) (lf 1761367)) (node (lf 1153054011731837160) (lf 118757188632596) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1253401) (lf 139647641436176) (lf 1253401) (lf 1253401)) (node (lf 12953493657) (lf 139649520484396) (lf 12953493657) (lf 12953493657)) (node (lf 1826971) (lf 1130533259848810532) (lf 1826971) (lf 1826971)) (node (lf 2105473) (lf 140748629475366) (lf 2105473) (lf 2105473)))) (node (node (node (lf 79791760605869320014209030) (lf 3457325) (lf 129749620490288) (lf 79791760605869320014209030)) (node (lf 10847144907794660253702) (lf 94568469331996) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5704851525) (lf 8855392024062220468288) (lf 5704851525) (lf 5704851525)) (node (lf 15906676901) (lf 8707502788712033533960) (lf 15906676901) (lf 15906676901))) (node (node (lf 87420906365063) (lf 3309929) (lf 87420906365063) (lf 87420906365063)) (node (lf 1062944631225090188) (lf 7084333437505344225310) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7583965257) (lf 1044920334828765192) (lf 7583965257) (lf 7583965257)) (node (lf 1957999) (lf 118756651761676) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283283) (lf 7084324422609508073488) (lf 117110136283283) (lf 117110136283283)) (node (lf 1089971177462849682) (lf 117659019165736) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 16577650839) (lf 1071941933398343700) (lf 16577650839) (lf 16577650839)) (node (lf 64328208916533) (lf 90170020102166) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 119307280490633) (lf 9371702677753190219800) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564861) (lf 7896071250339426730030) (lf 1564861) (lf 1564861)) (node (lf 14832803997) (lf 1130533259983028262) (lf 14832803997) (lf 14832803997)) (node (lf 3187075) (lf 135253084520516) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3293443) (lf 15972810832) (lf 1161938600137375748)) (node (lf 237595) (lf 7895981166252251250712) (lf 237595) (lf 237595)) (node (lf 1564851) (lf 109962840309806) (lf 1564851) (lf 1564851)) (node (lf 8523604055) (lf 107762541953072) (lf 8523604055) (lf 8523604055))) (node (node (lf 92919001325703) (lf 3211569) (lf 1062968266563715120) (lf 92919001325703)) (node (lf 100617059360903) (lf 8855220867485170778140) (lf 100617059360903) (lf 100617059360903)) (node (lf 125907571875973) (lf 8855401031261475225664) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892455) (lf 82472499068936) (lf 1892455) (lf 1892455))) (node (node (lf 11745239183) (lf 3244399) (lf 11745239183) (lf 11745239183)) (node (lf 26941189349415) (lf 8855247890182446678046) (lf 26941189349415) (lf 26941189349415)) (node (lf 62128917192777) (lf 1098963530357309448) (lf 62128917192777) (lf 62128917192777)) (node (lf 13503521126143666995246) (lf 135249326424076) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 117108257235077) (lf 94567664025616) (lf 117108257235077) (lf 117108257235077)) (node (lf 11363716799950764785700) (lf 131952670539816) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 48934106603545) (lf 738675561106538518) (lf 48934106603545) (lf 48934106603545)) (node (lf 134706416615636) (lf 118757322850326) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 2483200005) (lf 3244303) (lf 135255768875116) (lf 2483200005)) (node (lf 990878240020267148) (lf 8265006119719660945432) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094074909) (lf 7896071253637961613364) (lf 4094074909) (lf 4094074909)) (node (lf 106390194929471084095537232) (lf 138001863278660) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 7379454317793767399558) (lf 3408193) (lf 8707836088069808390212) (lf 7379454317793767399558)) (node (lf 57727112224777) (lf 9371765730346996776988) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933703852101) (lf 9371909876321398472788) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892519) (lf 9002749773083725561864) (lf 1892519) (lf 1892519))) (node (node (lf 26939175837705) (lf 3408255) (lf 26939175837705) (lf 26939175837705)) (node (lf 131403384938639) (lf 109961766567966) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135158341) (lf 1130511268005314572) (lf 64327135158341) (lf 64327135158341)) (node (lf 17114718383) (lf 8560262104693537964044) (lf 17114718383) (lf 17114718383))) (node (node (lf 47830836387863) (lf 7822239221555506102288) (lf 47830836387863) (lf 47830836387863)) (node (lf 11437260579116744491030) (lf 9371756731943835041836) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 123709622493385) (lf 2056240) (lf 123709622493385) (lf 123709622493385)) (node (lf 140204310323415) (lf 1107967979624464406) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1543577607) (lf 3490073) (lf 1098968476816900132) (lf 1543577607)) (node (lf 29140078370853) (lf 6420178592157042720796) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228309023) (lf 139650057355316) (lf 4228309023) (lf 4228309023)) (node (lf 876647) (lf 138004547862608) (lf 876647) (lf 876647))) (node (node (lf 3020038157) (lf 3244369) (lf 1153056753127964752) (lf 3020038157)) (node (lf 3154485291) (lf 117658213859356) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906181) (lf 1966192) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789159081) (lf 8560172030501967134728) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1204243) (lf 7379400270195359711248) (lf 1204243) (lf 1204243)) (node (lf 62125695688721) (lf 7084324435803647606824) (lf 62125695688721) (lf 62125695688721)) (node (lf 134704738771141) (lf 738675560569667598) (lf 134704738771141) (lf 134704738771141)) (node (lf 70926084186161) (lf 882783597659455502) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 118209782145171) (lf 116557896908816) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642742935) (lf 9371846803936382615596) (lf 105015642742935) (lf 105015642742935)) (node (lf 680011) (lf 17181925504) (lf 680011) (lf 680011)) (node (lf 70927023792239) (lf 134151425392676) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 13745036271623) (lf 3260709) (lf 1153012772662542374) (lf 13745036271623)) (node (lf 125906229436549) (lf 8855193845887406506012) (lf 125906229436549) (lf 125906229436549)) (node (lf 1581121) (lf 123157516910646) (lf 1581121) (lf 1581121)) (node (lf 7315693637) (lf 1130534364192292972) (lf 7315693637) (lf 7315693637))) (node (node (lf 774704907479523460) (lf 3473761) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 90673421184014633310388236) (lf 9371702681051725103134) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7315431437) (lf 1130493675550572552) (lf 7315431437) (lf 7315431437)) (node (lf 1941613) (lf 8781713103371979554824) (lf 1941613) (lf 1941613))) (node (node (lf 46732801155093) (lf 6641584550441164013584) (lf 46732801155093) (lf 46732801155093)) (node (lf 3691421747) (lf 8855256902879259574312) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151126) (lf 1107970730014720014) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140753663525096) (lf 135249863294996) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1261021641035644936) (lf 85772107743256) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 100067639099544) (lf 98967723868206) (lf 100067639099544) (lf 100067639099544)) (node (lf 1663131) (lf 1107975678689460260) (lf 1663131) (lf 1663131)) (node (lf 141304358904033) (lf 15838576688) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 127557845188696) (lf 1138823)) (node (lf 1286299) (lf 9371720692151699734552) (lf 1286299) (lf 1286299)) (node (lf 1466539) (lf 9371900848231422787630) (lf 1466539) (lf 1466539)) (node (lf 1843423) (lf 118757658394672) (lf 1843423) (lf 1843423))) (node (node (lf 110510650499205) (lf 3424565) (lf 1153049056546455600) (lf 110510650499205)) (node (lf 1035923583082487942) (lf 6715425576528734748700) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 125357748953220) (lf 131954281152576) (lf 125357748953220) (lf 125357748953220)) (node (lf 7986864231) (lf 107761266884616) (lf 7986864231) (lf 7986864231))) (node (node (lf 96217938911367) (lf 3482023) (lf 96217938911367) (lf 96217938911367)) (node (lf 61026184060943) (lf 7084369466302363254814) (lf 61026184060943) (lf 61026184060943)) (node (lf 12396716473473078722576) (lf 1153006725885853704) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16175194347) (lf 7969732107153134878732) (lf 16175194347) (lf 16175194347))) (node (node (lf 117110136348821) (lf 7379481334988652527632) (lf 117110136348821) (lf 117110136348821)) (node (lf 16443154611) (lf 139649252048936) (lf 16443154611) (lf 16443154611)) (node (lf 53332287332425) (lf 85222218137622) (lf 53332287332425) (lf 53332287332425)) (node (lf 134705476960436) (lf 135249997512726) (lf 134705476960436) (lf 134705476960436)))) (node (node (node (lf 10000343173) (lf 3522833) (lf 135256305746036) (lf 10000343173)) (node (lf 1302559) (lf 109961363914776) (lf 1302559) (lf 1302559)) (node (lf 12953559213) (lf 9371810779537410097204) (lf 12953559213) (lf 12953559213)) (node (lf 12987084341976450662480) (lf 1130531062973005892) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 5033517067) (lf 3522881) (lf 1062968266563715152) (lf 5033517067)) (node (lf 11342766245) (lf 105563585773596) (lf 11342766245) (lf 11342766245)) (node (lf 48933166948361) (lf 139652204838996) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282160193960349040712) (lf 8707610875103090622472) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10035244958226898321416) (lf 3539327) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1071961176664260750) (lf 8855401012569777553438) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327403610133) (lf 1044920335097200652) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129856946257) (lf 91268994875406) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 84023517546404981246148614) (lf 7379562399781945344016) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11437512784544503480342) (lf 100067101294636) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1008925627905638600) (lf 2056272) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1144050111280365750) (lf 8707908120375079010326) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 2617434119) (lf 3473693) (lf 8707836070477622345764) (lf 2617434119)) (node (lf 10773132750418941878276) (lf 7379409283991684235292) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 8523341855) (lf 105565330604086) (lf 8523341855) (lf 8523341855)) (node (lf 1892581) (lf 138005084799056) (lf 1892581) (lf 1892581))) (node (node (lf 86321394720907) (lf 3424597) (lf 9003074085033454960744) (lf 86321394720907)) (node (lf 11611234443) (lf 131951865233436) (lf 11611234443) (lf 11611234443)) (node (lf 1044953874296242312) (lf 85221547401228) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1049465172316979368) (lf 972852292208951304) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10134659219) (lf 9371648630159615164432) (lf 10134659219) (lf 10134659219)) (node (lf 35737416605713) (lf 8855211866882985787432) (lf 35737416605713) (lf 35737416605713)) (node (lf 134704470204565) (lf 882790748645785614) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129454063665) (lf 8707908115977032499214) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 118209782145159) (lf 117657408552976) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953510069) (lf 9371900847131911159852) (lf 12953510069) (lf 12953510069)) (node (lf 1810643) (lf 882795697320525860) (lf 1810643) (lf 1810643)) (node (lf 141304358953199) (lf 107763280150566) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 40133852274697) (lf 3211559) (lf 107757508788272) (lf 40133852274697)) (node (lf 1026919682362613892) (lf 6420241642551826022428) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 11806492703664705601584) (lf 139650191573046) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 6778560549) (lf 1130538762373087342) (lf 6778560549) (lf 6778560549))) (node (node (lf 25840603766799) (lf 3162467) (lf 25840603766799) (lf 25840603766799)) (node (lf 130303739125925) (lf 7084324430306089467934) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663119) (lf 137997836484616) (lf 1663119) (lf 1663119)) (node (lf 132507057823917) (lf 82472767504396) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 83418980840614172431630340) (lf 7895963147455695224848) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11289920813158069854226) (lf 7896071247040891846696) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 119311441748119) (lf 9933119508) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443662547) (lf 882786895388868628) (lf 16443662547) (lf 16443662547))) (node (node (lf 1261056275853246472) (lf 9371657641756916432920) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 499763) (lf 7822239238048180518958) (lf 499763) (lf 499763)) (node (lf 794717) (lf 1130511269750145062) (lf 794717) (lf 794717)) (node (lf 141304291786976) (lf 17180917808) (lf 141304291786976) (lf 141304291786976))))) (node (node (node (node (lf 1089541) (lf 3227913) (lf 135254426697816) (lf 1089541)) (node (lf 1286173) (lf 95667712540696) (lf 1286173) (lf 1286173)) (node (lf 2056363) (lf 131953073193006) (lf 2056363) (lf 2056363)) (node (lf 17114587351) (lf 138004547862576) (lf 17114587351) (lf 17114587351))) (node (node (lf 92919001391241) (lf 3506487) (lf 972885277557784644) (lf 92919001391241)) (node (lf 26940786663461) (lf 98966515908636) (lf 26940786663461) (lf 26940786663461)) (node (lf 1892553) (lf 116561655005256) (lf 1892553) (lf 1892553)) (node (lf 16577798375) (lf 129751499767816) (lf 16577798375) (lf 16577798375))) (node (node (lf 6420178585566483398790) (lf 3252619) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 61026049777679) (lf 100066161770526) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309199059) (lf 10403020812) (lf 16309199059) (lf 16309199059)) (node (lf 17114734831) (lf 1152998479011119116) (lf 17114734831) (lf 17114734831))) (node (node (lf 7822230220957885309074) (lf 95667175669776) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16443154597) (lf 8855220876281263800364) (lf 16443154597) (lf 16443154597)) (node (lf 12691792317210438565960) (lf 1130534358420930582) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 13798732086116386390102) (lf 7969732112650693017622) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 11074117765) (lf 3178773) (lf 7969741127546529169444) (lf 11074117765)) (node (lf 10551960982613777399822) (lf 9371909843336049639448) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12684992669) (lf 116560312827956) (lf 12684992669) (lf 12684992669)) (node (lf 1153045214564942040) (lf 1098986071620747332) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 13624254603) (lf 3227973) (lf 1062977062656868432) (lf 13624254603)) (node (lf 15637749927) (lf 109961632350236) (lf 15637749927) (lf 15637749927)) (node (lf 57729796874249) (lf 131955757547606) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282160193960348811304) (lf 74772159791112) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 10035389090457605734408) (lf 7084234350616960499728) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 35737416622125) (lf 131951999451166) (lf 35737416622125) (lf 35737416622125)) (node (lf 119311307530437) (lf 1071941932861472780) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129856913457) (lf 130851414065166) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 87421443301511) (lf 105562780467216) (lf 87421443301511) (lf 87421443301511)) (node (lf 12819292327) (lf 7896071249239915102252) (lf 12819292327) (lf 12819292327)) (node (lf 1008925627771322520) (lf 16846258284) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 2056315) (lf 91270471270436) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1122439) (lf 3408159) (lf 972868784883105830) (lf 1122439)) (node (lf 10773348927599370608644) (lf 9371657643955939688476) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 17114341567) (lf 109963377180726) (lf 17114341567) (lf 17114341567)) (node (lf 1990887) (lf 1044953871208480856) (lf 1990887) (lf 1990887))) (node (node (lf 95117487743109) (lf 3277145) (lf 95117487743109) (lf 95117487743109)) (node (lf 1053937981860438154) (lf 139648446742556) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1925323) (lf 698136016694919176) (lf 1925323) (lf 1925323)) (node (lf 7449976939) (lf 1107960283043332104) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161207443) (lf 6715326490739862650896) (lf 14161207443) (lf 14161207443)) (node (lf 62126769446953) (lf 7084333443002902364200) (lf 62126769446953) (lf 62126769446953)) (node (lf 9002984002601856041108) (lf 972862741193359374) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419363565) (lf 9932505108) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7896026202252887867526) (lf 131951059927056) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953510041) (lf 131952938975276) (lf 12953510041) (lf 12953510041)) (node (lf 1827027) (lf 1044925283906158628) (lf 1827027) (lf 1827027)) (node (lf 9445881521099733975230) (lf 129753513033766) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 79791760533807327459983364) (lf 3457321) (lf 1107993268392067120) (lf 79791760533807327459983364)) (node (lf 56628540203047) (lf 7379472334386467536924) (lf 56628540203047) (lf 56628540203047)) (node (lf 17248559293) (lf 109964048269376) (lf 17248559293) (lf 17248559293)) (node (lf 15638241445) (lf 630578719991365640) (lf 15638241445) (lf 15638241445))) (node (node (lf 87420906365067) (lf 3211625) (lf 87420906365067) (lf 87420906365067)) (node (lf 130304812884109) (lf 94568603549726) (lf 130304812884109) (lf 130304812884109)) (node (lf 1958031) (lf 137997836746760) (lf 1958031) (lf 1958031)) (node (lf 131957302050988) (lf 9395634188) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 117108257235091) (lf 9371702673355143708688) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282388627) (lf 109962437656616) (lf 12282388627) (lf 12282388627)) (node (lf 135804250415255) (lf 882790749048438804) (lf 135804250415255) (lf 135804250415255)) (node (lf 16309182643) (lf 1153002877057892372) (lf 16309182643) (lf 16309182643))) (node (node (lf 119307280507017) (lf 7822176175558769311768) (lf 119307280507017) (lf 119307280507017)) (node (lf 516139) (lf 9371765740242601426990) (lf 516139) (lf 516139)) (node (lf 761885) (lf 1130522264866586662) (lf 761885) (lf 761885)) (node (lf 1157564758318907584) (lf 129755526299716) (lf 1157564758318907584) (lf 1157564758318907584))))) (node (node (node (node (lf 4630585349) (lf 3490059) (lf 135255500439656) (lf 4630585349)) (node (lf 10478164998020038606860) (lf 100065759117336) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362575925) (lf 139649654702126) (lf 4362575925) (lf 4362575925)) (node (lf 17114587295) (lf 138005084799024) (lf 17114587295) (lf 17114587295))) (node (node (lf 6198790635083801870468) (lf 3506491) (lf 1098986069003206724) (lf 6198790635083801870468)) (node (lf 57727649128487) (lf 7822239228152575868956) (lf 57727649128487) (lf 57727649128487)) (node (lf 1892567) (lf 1638472) (lf 1892567) (lf 1892567)) (node (lf 1958119) (lf 140746616209416) (lf 1958119) (lf 1958119))) (node (node (lf 44531361898509) (lf 3219847) (lf 44531361898509) (lf 44531361898509)) (node (lf 96218744414351) (lf 105563719991326) (lf 96218744414351) (lf 96218744414351)) (node (lf 16309182611) (lf 747682759690207244) (lf 16309182611) (lf 16309182611)) (node (lf 16040943791) (lf 972854491232206860) (lf 16040943791) (lf 16040943791))) (node (node (lf 1237015) (lf 98965710602256) (lf 1237015) (lf 1237015)) (node (lf 9002857884217955877012) (lf 7084360466799689891884) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441764505) (lf 11141341222) (lf 119311441764505) (lf 119311441764505)) (node (lf 13798732086115580952630) (lf 82468741185558) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 13221798021) (lf 3326231) (lf 972867685371478052) (lf 13221798021)) (node (lf 999903581552459926) (lf 139648178307096) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592303) (lf 131953475846196) (lf 4362592303) (lf 4362592303)) (node (lf 140752589668568) (lf 118757658394704) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 1155085) (lf 3391821) (lf 1153049056546455632) (lf 1155085)) (node (lf 128104447385737) (lf 116558702215196) (lf 128104447385737) (lf 128104447385737)) (node (lf 13490495625) (lf 139652339056726) (lf 13490495625) (lf 13490495625)) (node (lf 128108608430249) (lf 1098953083654111240) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 79724123619464) (lf 9371630615761105649680) (lf 79724123619464) (lf 79724123619464)) (node (lf 26941189333009) (lf 139648580960286) (lf 26941189333009) (lf 26941189333009)) (node (lf 117112149942421) (lf 1153006726154289164) (lf 117112149942421) (lf 117112149942421)) (node (lf 70926084186217) (lf 7231862345302922264590) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 118207768879239) (lf 8855337954478412857360) (lf 118207768879239) (lf 118207768879239)) (node (lf 16577388695) (lf 7822320301741961707564) (lf 16577388695) (lf 16577388695)) (node (lf 778323) (lf 16846323828) (lf 778323) (lf 778323)) (node (lf 2089211) (lf 118758262374436) (lf 2089211) (lf 2089211)))) (node (node (node (lf 11208417415) (lf 3522847) (lf 882796791798988838) (lf 11208417415)) (node (lf 99517145063557) (lf 6715371533333206204444) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819226783) (lf 8855401025763917086774) (lf 12819226783) (lf 12819226783)) (node (lf 7315726437) (lf 1130534362850115672) (lf 7315726437) (lf 7315726437))) (node (node (lf 702640716170477700) (lf 3318163) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 59926672416781) (lf 7379454321087469649950) (lf 59926672416781) (lf 59926672416781)) (node (lf 5033730061) (lf 1130485978969063432) (lf 5033730061) (lf 5033730061)) (node (lf 15906726059) (lf 9445705818034183798792) (lf 15906726059) (lf 15906726059))) (node (node (lf 15944596496403) (lf 86871082516496) (lf 15944596496403) (lf 15944596496403)) (node (lf 91882494582086001678942224) (lf 9371729708147047514152) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 65427317923927) (lf 1130533258372415502) (lf 65427317923927) (lf 65427317923927)) (node (lf 1153054011731837160) (lf 127553281785876) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13745439023113) (lf 139647641436176) (lf 13745439023113) (lf 13745439023113)) (node (lf 12148088985) (lf 139649520484396) (lf 12148088985) (lf 12148088985)) (node (lf 1728715) (lf 1071946881670430756) (lf 1728715) (lf 1728715)) (node (lf 70927023743073) (lf 13153894448) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 79791760605869320014209028) (lf 3506477) (lf 130849266335792) (lf 79791760605869320014209028)) (node (lf 10847144912192706764806) (lf 9371720694350722990108) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 4899512325) (lf 116561118134336) (lf 4899512325) (lf 4899512325)) (node (lf 16443547845) (lf 81372987424776) (lf 16443547845) (lf 16443547845))) (node (node (lf 96216999387271) (lf 3342697) (lf 96216999387271) (lf 96216999387271)) (node (lf 1062952877763674252) (lf 7379481342685233922078) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5436416017) (lf 1130531058946473992) (lf 5436416017) (lf 5436416017)) (node (lf 69826572574767) (lf 127552744914956) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 86321931657349) (lf 7379472327789397770256) (lf 86321931657349) (lf 86321931657349)) (node (lf 1482805) (lf 117659019165736) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571222) (lf 1130534358286712852) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1675403390463279156) (lf 91269531746326) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 14563877013) (lf 6420241640352802766872) (lf 14563877013) (lf 14563877013)) (node (lf 1548467) (lf 8855301942174068244526) (lf 1548467) (lf 1548467)) (node (lf 123160135106716) (lf 1071947981182058534) (lf 123160135106716) (lf 123160135106716)) (node (lf 3195139) (lf 140750642741316) (lf 3195139) (lf 3195139)))))))
set_option maxRecDepth 524288 in
private def p39401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22d23cdc223033519263cf86490f3549ae00f925ca4d31a4c1d2827ea4cf00f493351938d36464a933c4c709214996185827ca4c7118c30f823ea4c30c3413e525f8cb21e1a92ec66b0a5612028e4c4bf2391496e2cf92598a2a15fa92bc76d0cfe196a92ac52d0901494e2db84950b6149461d292389e1b007400c8f0c9033237c40c524f83ee493602980a4a4971a8c924c0570945491e0168139240d491633986cea487075c0ea800d020a0282413c917104d490632b923f8aea128a91ec00d0012074291dc00903a548e6346804f04fd48de1609235899a029a919c5f90c1a18e289fc063227d48c60dd86190afd48be0c185fd0aa948b6307863ca297186c38b87d4985b11848a54ba5985a076620f8421174907560ec801103a91e6634586610ed21abc47a891d122a1e62818d0311f960e0c7b4522b806e09a2914c4410c0a468a3c7c14f03251e2e2fc85a70c711bee3c786530f151bde37d86510ded21f6487887ca44f089c0a79104a44b0b1c18e52238d0609c229fc53f0bd1037605980dca4431db43c4521f8eda19fc3c4424188060ff43098240a43b042c00a521b838605541cf83e4a433116c22f8292a42f053c0e952158c9e484e328872891ff228c47f521180460b84129520f829e0662906c6db0df1482e0598116a41318542f45207816603823dac7bf0fe51ec63d886570f69481683e907f0e5a41ea88cc211223217a2901c17b23f5480635282928c83114c8a7463f8c82173431f51ff875624a444ac91b112947f634e87cf0f5d47ee2fe8472a3f30bec18182cf01bd453622f914c8457083c11551f78166037a8fac215041e037a8f9c5170ef1244648f8910a3e30e340c951ef859e00528f6c1010285244e4338909122547ae201841505f147a6350865aa3cf43dc409456f82ae15bc29051e5856a478e35091e180aa0a3a8efc0512365477603c886390c6476e48f8814a3b323e4444c9171111475e35991d584fa474e87b88f49193237c46451d1923a22128e7c12b1e0947361668328919f246c46751cb899247260198490a38f196c3e087730bd1471631087f8a3871a5436551c1884611b28dfd1bf23823f5414b8fc0a3830a9414f8fb6a37f3ee47f2829b1f9946f602980a0a36f1f048db51bb871e106a8dcc60f0c7146de3b785e8a36b198c25686b4a3670b3405c8116a36346c4095811d1e6546c677581251df546be0a78194a35b06ec30c824281cf187c23187d881c7038c00580e6a357140c09950fd88b643f28d1d1a30c5546a63df86170f561f5a8d3c209088e069411a51a58c5a468e23791a191d223ac456423f842208fa8cec6112339467e2f6858f0c4d46763df87eb0acf115c3ec419d8ace202c42c4197832e00340ce40a980621a041cb82bb04dd029e0548009014d200601e848c8fff001c40087fea33718b43e5919992462382422c91b1089465e23087daa32b19d4245519387760adc14851918e6e1a2435b518f8cca094a8c6c12702523f828c5c5730945462605c831f022d461e33986caa30b1a8c3b683bf0f65460e1bc841aa303004c0e9517fa1b6031c53d517d829e075a3edc7bf0fb545ee01f8014a2f319ec24551778cf6124a41cc91f1071240e48e89029ac3358c6b085e8a2eb1a0c01f848e9177237c45d5173923e218a8b8c76d0f6545be1bf83e4a2db14b4516486b82a2106a404c80910d502f610a80bca2d744bc24048d79212235a42fc25b0029204642f862d102223b28abc01303b521568ab8854a2d31bf41975167863e106a8b2c7bf05261a8435287daa2c71a94148516182aa07428afc14f03a1438e2fd90e2a2bb1c9c8adc115065d456621b8228a2af24944705155831a05ec00a515382ee061c00a5151822a453e166832e845317f4114514d8c3a084408a8240a2971efc30d87270fb145263538292a28f10c423c5145947e0f845c65137841e44da41dc9091075450e3b68786a283247c45a513f8d4e0a42468c92511a144f642588e290f7248443d48d591d6235289dc7e9198d202e40588d2a27323544758896a26f10c411551359176237c4345133885e449a898c88f12362132897c8b5123e23da896c2cd06551b4e32787ae8da31b4432786d2a2571a743d7490d86b201b4746480d901a2432894c3cd0667103c1995127859a0bfa892c43d21fd448e406882d02654486453884b9242212a88fc259223b10cc17c511b88422f1288cc157047d2236490888ca22f144c2b3511587164432889c35b08dd44461b8910ca21f108c55c510d859a10cc20d510b82ba07a2884c435220f060423951058456089c21a8198a20710fc21e8beca20309d47e650ff86ce0eaa87ec211037208fa87dc67f092143e643090f7923a21b2477d0e508e122be40888ae8ffb1ff4477864c9107243c4414881924a220287ac14f002943ce1088240a1e314542aa50ef914a43b64928854a1d724b442ec8eb10b9248e4928922a1d310cc17d50e788de439649189251149438e21b822a901f10fc2118207066e11bc06188ad043e203c42850e1840e030c10f90df8266437642589211055436e06580c5130908a610781830451436632c8655042208fc0dd81b90f6511ce107822888e311cc1f68470a1af081c2f88423043918c61048605088208d2317c6310b7218ba86ac43d08e1434e37284150bd1) (q (ReplayFast.packedGroup 6 0x2326464930500ae4c2446c531d80aa245a401c80301e94c6e2ec863ca60b015c48784a30c9e3ef49828033091d4c6634b86cea62f10c423952df88aa08ea7cdc45b04753e6627c80b7816e037a7c9c37302b523667c9804b1f823edc7e288d91f713e4e7cc8f931f364b7c7ca53158e361b42989c7590d914c461bb815a9007209c401530f8bb218e2986c48f091a19fc2aa46b991ea1ade35c86430d6d4c2e309823ca1f7153c87d53078c9e123a97dc057121d493e0198f3ea3a7187c121512988b244a28b5c40f0799414e30e823c91932324006805303ea2472820d1d320693d0681a8663005245aa464c053121e232279fc675091d3cf630785b49193014c97d81f7249e028408c93071191232e026830b0d1a09f2464c2951f7a128c48b93090d0e193c2da8621091e232c79e8f411e7e414c81a850f119223f2465c621052a232c829850f113623e47dd8fc1206b198c35948cba08240d4822804d0e6a0c5c287827d10ea232a984c69f09454c1e0298fbd0946193c24793059f8212a47dd52fb80a63ef425189170d3e4b247dc8f2d1f823edc7e292df809a2362964cfc109663efa829c74f0e7a414a950c67b091d49fe0a7891ca487136400a5227819e005290dc45b23e3184c87951d58bf6089a882c7590da143868dc860f25f9434e350828e924b16cc2da89218bf248b248fc61d08c643ca48ec1d303ae116c48dc61d21e5245e35384a2921f1a6425148b383c222ca484c14f243523ce25f92fa91d7016492148e9841e489a46fc20f2209237621490e091b71a3493f48d98d1a4752463c7c321a5230e02292c89183012495048bf82a247c210ec207043908c61048230846f082411b421f840e087a110c2070441086610382188437081c10d4239841208e211ac209046908ce10482328f9b1ee43e647c98f721f223e5c7b90f9522c625692de90a722c4429482f916220ba402c8eb1009228e47588e8914323ac461484791d6211a414c8a31051206e451881a900f237c403489f921e230243bc90f10ed20b6487882c903f246c40f488f9236223a41ac921106920c64908830903b248440e489d924222fa445c92511150536492814c816324940584891924a2242215c90908550dbe484836e9137245c4634821923e20823fdc91d0ff51936479864c8b9723742e5488b91b2172a41ac8db0b9510ae450842a87f7227c1fd4833913a0fea418c89b07f50dbe445836e829b20c40a6481f906a053240ec833029902c640e80b0900b207c0584007900a001a401c803000d1fee3fd8006900f201c0035299841e4a62919c59b246549060309240a46f080491b51f38f8247ca908c6692421452e3df914aa35b08448d645678f7e159a8c4c05b2311438e10790e282b7084c0ad47798f821de23eac7bf0fa91f5e3df87d68fb31efc3ec4225841e0892113c20f044d08b6107822c8dcb1f0c372423d842208f2121c211048508ee108823aa2c7017c8b152bf8c364afa95bc6a3256d464e02f9192a35311748d440e78f7e039a8a4c06322914c0e0d88014a60303dc00a483f895a20fa97fc6450e0d4b9615a92caa30b15f48c243038d1a4b9413f42fd85fa100418152fd8ba213e297dc03325f319fc24752f78e361d8297ac7370d614bce17b841aa5bf00a496f527f853e49fa978c68b25ca4942974c4c30ae6492a888c67b2521214622c9110864b21441fd88eb113d0c8615a805523ca1a84190832525d14bbe1bf8198a5db015415a927490eb228c43a52eb8f9e1ec2974c29125cf0ec420d51d5853e464418691d4a5af1a7496b527f861a1cdc8eb483f805246d489792de8f3b1e7493f883ea5cb474c35a51638796458a971c3bd25c31a9414648cd9242233296fc66324a94b768908468a5b71a941de91708a9b054c2f4453f8a9a14fa96cc31704f94b5e3e787aca5ab046c03c52d380be0f2c90052d18cf2450a967c01b03ca01ea966c10d0029234e2b185cb11a6246c46e52cb877644fa964c68d25414b1e33186890e6e1aca962c12700f149d63529274a5871b6c37848ff903623fc35952c191fe206a95fc727232d4ac60fd92b0a57b479c03a523f80c248fa95dc53b0bd14ae627a85e8a56f01842be84a2a56b00f4247519b8c06466a480c91f1201208e48e8822920f245c48352b390da0d7a947c1f9251d4ac601780a4a55f1c1c956c8751146242a933c67524cd4aae3f392a98c2218f2953c107014d499e2a492669133249444c83faa4ef1a6493b52a588ae1fa423c52a388660e7a950c29d24c94a7e3078636a53b19c436d87550de907f60fe855b805e02822abc5570b9e156a94dc6730eb2470a94cc5fd044d4a5e2078328a52b196c16a8711065d474613e836110db474443652938d360ae4265927a916700a42968149090206bc459883d923a20f2948c039091d4a3e2bb928d877e0752945c399032d4a263ba87aea50f1f1c3825285829206ba91fc699098248fa941c67100724a0625e848ea4ef19d493b518b8d2e13048c543c98c361f6a1e1c3c30792106a93fc8a3123123c648f88f10c99245648e8914a4fb1a6425e927b8cea1b3a93cc00301e901fe00980e480fb01f4000807ea4ef12f43645275877a0a42939c01f090145f60f9917ca4e3497c378526f820e050a936c84b10ad476e16a841a916b13dc0a1479fa3b6) (ReplayFast.packedGroup 6 0x1242a1ac5fb286950de3f3863ea86b438c239803501a605cc00a5433912a2162a18c6a1051950be2fd8472a85b1c64230832b2857016c1975425886e5092a14c9230f95509e28c815aa84b17ec9f4542381b2089417f82f902fe508633e826ea83f10bc9ff541d893e196aa0dc2750751506630685a30c75505e2d191b8a82b17e42d491b8a7c3194c9f054118bf650429f6c2bb27d9504e0838640a8231fb4916540f8c2643f29f9c45f27e5503622787c921d608daa05c795196950260b1821ca80f0e7c20782faa80b102417d540388ae1fac23c5401831e11ca71ec7c71c794ffe2298478a7fb14e42f453fb8bf64c5a9fcc7950f914fde2eb8550a7eb0d9c44c53ef8c1a4fba110c4250be6032c0b58220a7e7040c8f853f18bf218ea9f7c59b0c754fb601880a491ab235449653eb8d0209aa9f4c0d904554f9e4258842a7cb0be49f1c2d10de14f8632c86f0a7bf00ec13453dd85020ca29edc3d50da14f6633b826aa7af17ec89b53d58bf608aa8d5c0c701de0ce411b91ab27a720b442d53d18cde4d929e7c677006209b29e6d2fb098a070405252fb898a4bea9e5c045024201d287ac05921e94f269b2812723b94f1e0a7857ea78b05441be432780b60c9a9e1c01d024e47749ce518d8c3208fa419d18d00f90c763468049266609fc1b38445063a220c41953c18d1a19943a786b2964b14cc59250d380b6434a9dfc68d0d694ef601a922703354eee030849503ad0c56332801d0d1a011440a881322e643dc8c7825511864ccc13f8367084a0c4418a889910f20ba29dcc01b095e49529dbc4b70d6d4e2e341938aa76b0a8c336838300ea4ece4318254a6f700ec9bd52ef8cde4bba9d8c61921e54ebe004826ea75b050c07153ab8ee20df23cdc0350f354ea6147885105214e9e02f83bb05214e9601d8681073a09ba9d1c74f0d6d4e864df84951399234e300851311a54e7e01c848c91b312ec46c539d8cca4d929cdc683007e124a9a7c819269d4e66444835ea72f199447f539585ae106a370c6e105ad4e4e00f807aa7231994344873726a24d9296ac019008a4b529c7c2af25954e362ba84bb122d4e2e01f8490a713006434481290e6a23fe47f8078a70f15c42b685e8907720ec12a538585da106a9c1c54910014e063379254a6ff19bc12982d9240d43ee01e90faa6fb0b6c1af534385664d0a940c67525014ae627792b8a4c31a44930537b857a19dc385c39504dd1c2633986c88c8f1c24323870a907720ec0b753798cea131c36753778d3212f492253758d220124091831700f24dce8f3827ca6e31a649b7c4c10d9d4db634d86cea6d71a9c147536983ee46f29b3c43504494d9601182db04a5172e46785caa6c71a0413751d986be476435b53618b9a15fa9afc433224d4d7633b935b898a4d6634c86cea6af06d40ad535580a607d405253538cee09b29a8d17311ee1aca9a7c8fd0d6d482628a9208a69b175c31c534b858202929a4c2a5095a4d12989c69526254d1e01882fca68b19bc129913509014d0e34d867726830a44147826f10a209b299fc68304dd4cf620482fea6771a0c1365339806209a2433c057098a028a41dc83b10cd4cde01586650d6623dc8b98253266b0b6492352ef8056120412a852325dd3e563468f94a5770eec8a492bb227d4cce34682a104f9224e44983aaa6631a9c083828ea65f273c4e98583138d0c9e193932d8d420a4a869c32721a54cae00a81c3022d4aee140811503a93cb62a292ba8007000c796532985e21b7c05a527f8d4a0a3a820c58b139d3f1616a865a9de70cbc20782d3002a056c464c5d70bbe13e22a7c15b00290c0e2a78492828f1954378400380064cba05ac0b505ad000e9958fbd1f721d3c09283031192129425f8ef30006143c44d88f91f76198c357868b25da3f22001c4bf0d4e015415a913f051e11641d0874f024a3eec001871b1ed5000e3318305094a41047e2832f005a1a2416986af002a23dc47a81472282208c41e88b11ea649fc7be804b01ea000c240859126593bce18180550d4e23247de8fb9013a0a3c04c874f024a3bcc38d89d49de70274994804b1de54cbe46484c31f7d4cb62c181aea08312fc8208fbaa65723242628fc0a653129425f8fc51f763df4344866303e23d4c458912f0d5d3bce049809900aa129425f86a71f8a3eec14786890cc60c1435788f711ea450441184e3116203d47798f53015600540b980dea64f115c23c504d88aa11e2181c3031e593dae51c858b19690c0e7db88c9098a23247de8303094a130c826491b88aa246a181c8c9094a3ef402b84bf237e16047e083031ed54c962fc91b8a6471a5433887550d95413681f904d0d730a7c35c52f18ce21b2a975c50113a9412e22e841aa093100411543b38766075a822c3990aa141062718ef2a07b1dcc96b45978bf2154a181c04b0d1a1ae481f903d0cc646d4978830311ea23ec82483a121ee235c351827d22e20c5c82390450a564bac82586250b3206a42cb4f9591961d3c8204f6b8d7240fc7b5903c8d73232c3a790f70d713dae346804d0cc646d441f830311ea0e8487b88cb1f2a45f47b553218ee61eca98fc61f21e54c760529305805a0502464d31d119131560be815a964b19ac24048c9a5f62322588cb11164a069462a4b118352069c58848c991923cb246cc5490921))) (q (ReplayFast.packedGroup 6 0x51b40cb83991b3120fe9658d6a8d6b198c66980250d6a0a54152829f19ca33a441f88b124ba336c9d28d06907f49d4685868b228223dca8686ae8d6b1ad434386890d161a346818d0b19d20ef493a8293064e0abc1828cd719ca047416d939d23b221a445d8e4c8d6b00943318213041e1ad441f88f719b645048b9848124ba4f442918d0719ca0e6401d819aaa1f1adca86c74f19e9542e03e8833025a34a2726c68b0d12198c395874f19ea007c93584810a46393433c92d1258639b2a83c6db23d1540610982110aea074aa7fc68b0d6953f613182f8a9f7195437c54f98ce253ae3aa86c8a6db19d4263936ca54f1cb4358406980d2368a942c201254d01a60348db482bf011c0ef807480d3537c034815f19c134ce2a3839e82bf057c01984e71b51057ea7c8cd280d3345c03494df1a660a8c334936510d22064430812705be019400b8403082a0bfc942807502be4dde27b813e82bf005c107894509ca53ac060803d0ff6057c6bc5285808a1394908c4f71aa534cea80928480d317542f394df0bba178c4638415081601a41958d33052a484415182a929d610442f1803f26ee375a908cd33052a10542058069065617542ee85e70bc6231ca6f841129f6484423d9507054a33f49bbc69b0cea49d432d93770ef14846a7d8cd309ce33c2699c069060a537ca7e8d3329f2334c0958cf49a67005ca7f87312422334c01980311a4a34cc68d866706be094ca84d173110d484639882df06be221c8b984e72422541ea83803f00663392a83ccf10062373aa7fcd371a0600cca7f54fd80d20c14a6f80172a0234cca7e866904a62194444950506be1cc43a48e48aa0b04b40938d28aa070eec91e5501842a084c8bd94eaa9ff139c71954fda50a346aa7bc213042207740ef8d871bb70eec0e840699bb601a46cd54f38c0a0fc2942c4e51f7920f6960807880d353ec6ed8069052a53a415182a5051e1a6c67e4069a9f6338441e8ddb1b7234cc398921110ca13944448869024e0d7c1868d9f29d6049c69994df002e100c20a82ff041e00f46bc86a722920a3c9428a79018201a425284bd2722390a034c20f14f220645e0891729e628240af8069100d53ce0ee81c100ea011c6c75285856e1d8241ed4fb29be376c6dc87311a66005c68d8cd30cd20a8c129886121ee53cc41e8d1f0092498241ec7311a3619a400b82a304a645cc47b8861107a4a1415b8d2ea50b1a2435984a5096212e46928d2d007a4e3448b91491a2634542ae83a1008e077c94254f38806105417f94f3169e53dc68f54fba9be53e601994eaa9eb0c3c08e835e9bb7376c6dc52af8d360a3a6edc215042645eca6f80310806105417f86d70e624abca7a8cd31bb64dac68f4ddb853a376aa7ac4e729e953de147869b0ec153d616f8cf129e64dac6f654f3861a0a745a152af8e6200c410a821322f60a5495782df09ce33c409382af1bda21b6186869100920d7c436827ca9bb12dc71252af842a084c8bd8d2509c234a26edc30d0d220124957827c9a67376ca6e8d329bb70b6c16f8dda9ac33584187830b1bfd35862f385dd0baa178c6a4830d1ac153c66f6830b1a9d53be8f38078a9db110423654eba9d613942708d24a9d734a42738e24a9d353a414b82a319d153a66e4829d19c9539ea7382a5053e3722a73cdd7052e37e2a72c4bf097a0b0aa71c09b05854d461529351231d53868b988f70d61537e10982150029537616e8d1aa9b7069c11954d9872e09aaa6bc0cb043d53562c789c0a9a719ec33c8550a9a3225445454cf8be25022a66c1c503960052a65c2d3065d53261a5806d026d531e22d8619039a08faa62c6010c063232a61c5f1295506e622d81b90475530630c81bb047952fe30c81bb047d52f622d81c9047552ee2f894ab297344f431554b78be252aca5ad13d0c5952ce3178133105f20bc47654b1869601c409b54af8bbe17642bf43f1846e0bae42a862a85cf0bac1f882e6a95b167ca4754ab8852030c10f4b238c06181459154a985020cb2a53c64f0caa1be43b054a58106050aa51c45d2943186c3eb549f8b9a1744a2c549388420cdca49549d9d4a41441509038a937025c0a254998b8e136c29a43318e4e0cb619884090659525e0c19298a8eb10d4a3a5495820e1c6c1975493858e0ba2a48c7e729171c64a45548f8306154aa46c7dd2459522e23087d8a91317ec88454878fda18faa42c3270285520e0b994818a3a056aa3fc5cf0afd08e6305844f0f2a08e2a3ec05b051551ee37f9479889e182c3e545678c2e159aa3bc4d9017951d60c08224a8e719f413654718bf646e2a37c283050e0f9a954c5fb255151b61dd805f22bd4f163ba93c4a8d710b49ff4239835a1f348758238a5531fac954516981d245a2a34c61b0acd0fbe1f783a6a8cf017c14554658cfa09aaa31c275063151862fd922ca7df17e49f751fb886247eaa2fc4e90b82189a1c3c34d048e0b941fc8386a8bb0a04195545b858e0cec17454598e36041c27c54578c1a18f2a2ac6110fb550f626c943ca8a71e8c3d494518dde1bb432d544f88861f22a26c1070651512e21b80d9044a05cc0bf8081012e47bca1154498e2e1d8aa1fc0d7287d511e16681070e4e118419754458fba18faa21c35708d5510637f87caa87f034400a543d81f602f2a1dc63f0c7218443f854398cf6) (q (ReplayFast.packedGroup 6 0x279620585dd0fb627942718d3c93cb12942718d371a2a1cf42b093a113a21d6c3e38d3e936b26d471484ab1c7d26d625784b51c4920ce17c86f68d9b191415b927c8c8b368c10982150c8a334c67a8ce9025626d43668d03061a1a4439e878d22f6339401182db06be221c442917312064bfc12946cd906612944f286990d9920ce3228cf519a6084c10a883300d2279450487550db619c420a8403199f0be437a4a098c8a33a466989e51b4610541098403081608541958d03061a1e348bd84bd05f2339416d8b928f1b33d43c68cd2936b191467a8cd31b46084c10a94e9106745ec3c6c4e319e119166d18213042a191414e94e91a3e37c48bd8cce8c8b368ca8289e500d219c420a8213080608543228d1f009220cc3c689b500f2204c87b926119fa34da3c6c8330c8a347c0248da32a0a084c10a917b14121e3469b807923ce4982419c6451a3e34a46d1950513ca084c10a84ab096a3494696917b1412499c91f878d1a6e344c68a81df10bd191632289e50d3220ca504c9e5141201a2419c4a50bce10542ee840b042a0844366832b106613e266bce251b9e1cf49be485f80924af493046cd80d219c420a82130806085436d87550dea1b3442f82f88c8b368ca8289e500d219c420a8213080608543228cd719fb1b6c3aa86f505f2005412d932299af006466b804900f2204c87b92611c92138c7194cd79be2333e2718dec8c8b368ca8289e500d2105410984030bba102c10a917b097a0be450486450092011c6f88dff1b92362439e82db256e2f043ed8e030eb62f1c3e38e048c8b0854109917b003201e440988171206222444d8ccf1be237fc6e4873d05b64f24287836317821914321875b0e0a1f8c7024ccf803201e440990f7102a45cc10a821322f6083c9308ddf05b6093c53b8015007a35f40b080c10ffd28263aa927693cb136c6d184150426100c10a8d2f19fa390c6fc8127053a279473184e31c5a45ec17c8dd705860b6c9bb896293cb012414e81270032084c10a873d061a49844388873111220641af807905b612ac6eb917b1c592736109820f00760e540ff8192936b006400f8d2492e325c44ca897d067626d24cac337068a260a4b8c979132a0d444c648d3856e1b2a3c6c01d0032346a26dc0690f1a1b6c26d84150426100c10a883f0cf645ec17c86f88f1b136c10982150f1a45ec41fc83f0962537241fccf5095233c23c6c4db1b460854108878d19a6340c6728cf50e6e0b6c152939d0256219444494f506be335c1828833828a045a3c6c213042a12e415484b1096e54147128e3f1a523c347248fbd0e6e0b6c9ce886510d2222440c835f061a37c49c680151b1e00f40af8d788d6b39749638e2889b736646d18ce105521ad403482052a0a1e346678d2d1a521d3c6838d1b0cca007469d8815102e20648a0889b11fa1acc344868b1a6e20fc2b99309097613dc692850f027e12042f684db11a627323c6cd5700d219f46cc92c3042a084c6ab917b1b463384a8286b51b2a46446d186b519c254146ab8d950e9e08541098015007645ec1228d99055201a410792111aee38cc41986890d66198471b8e4d13ca1e340a289708f1b19f412f825b0dea196432a878d0b5627e62cf84a293cb27e44f2825b01962822726c1dd03be39326edd5011b19365610a821322f638fc9088e249aaf368c67086b51b3636546ab4d9999c201a46d186b51b32084c10a8ddb1c7e355c6e9917b2323138c7144d5785524f0c9c880451cba13dc6ab4ddb80d2368c35a8ce11b3236546cd80691b46338435a8d991bb654146ca82a9042608548bd8015007648447198d771066464296dc6590df120ce00c88fd103220cc0af81dd1c9b5404726521180320aa496d88fd10324844271883302be0774a808d8ea5b74b1c2718e489bb71caca8282a9269e376a908c213042a45ec00a803b1af2138c6bb4e4d842608546c38d8f22f6138c6c64ddb803220cc96a807903ba011ca808dda9b2b0aa49ce93c3272221a40228047103220cc0ee95011b2a376e27b8d409b33541439582a91a5a341c68d801d1a76206447e872b05521ada69dd50b00f207740238d3a9a0f0aa410982150cfa45ec00a8d25002e00ec6898d072a16057c0ee8d3baa023452683c8151032450447e8b25258e40d469d8d370d161a3436d8d3d1a3e1db48f4483d907a40d266dc8fd206922ee152939c8f1f15cc96d46b59b46084c10a86b50f1e334c678917b19ca0a949ce917311ee0854109917b19ca0a94a87478f9b52368c1548213041e08548bd88bb1a36199400e8cdb11ee23f48b9881904aa542c1bf81dd03c6079468a8d13007a1e3a66dc6b70e9e34a245dc8bb024e0854109917b0552336c40c88fd0d6e1d3c7de4cdb8032084c108883300f207740f180491b0e376c6e448bb85524e749c8886922e6206447b88bb0d6d20fe1548d3d1bce4f0c9c880451cda13dc6b346b59b4601a435a82a9107e205440c914111fa1adc72691b4907f1ad4154883f228223dc35b92c711771d3c6948e4925aa484241fc2a9003e198c23d88b1090249742918cdb024e20cc03c81dd107e01241078e01251635ca41fccdb1066078c0ee8213042a20fc15788bb0082005245dc20f042222ea66dc20f1a2634ec1cc819703ba07cc03d80471a2920fe1078211106607740f1883f1177) (ReplayFast.packedGroup 6 0x335a688c2d901c9343e07282f51f79342e107821519a6377a681c20f042a334c6a34cd7802e00746e68cd385ea0392079c06900ca234c031805d01e60b0c09f8cd2939b37e46ff92c71bd903ce034806300ba0184021800909b6335c68180f31ab612dc6a940f3894a01944698db5139a12dc41f84b91b1e34a46f894391c7e0064056830b0a9203cc6bc881302bd27366978d911bf2347c7218019015a12d40798e57102627340af8d7a9a07017403080630086234c6818d2f1b22356c6fc8d1f1c59340e469804300c6018402e8d030bce177468584f89a07354c6c78d291be2340c00c80ad06163812685cdb50db619f434f865b00ba0184031804311a61d3c6858d491a823444346801900f2204c40c90f711fa49443598d670cc21db46b24d0b80c6234c681881321ee232c6cf4d03a5aa345a66bc40b00d2017420a8063065201844698db51bd635347098d231b16382c3468019096e4dd496a8e191026206436d869f21ee23f427192511c0e388492b8e1d0cc21acc395874b0e521f3c71148d39b6a0a54469919119ae366c66e806300d133e6252917491a71a64469829519ba01a433884990d9d33b6338936e99bb00dc78648d38ce238f414a85dd081633b434d88d3232633c468793231a06328c3ec93711a1633742ee85e30afe477467c48d39c7a33b414a88d30d3633c46f491931b0e19c42ee840b0bc64c8c6518ddf0fb2379c9b8857f23ba374a678c67119e1234e34d8671052a0a8c9918ca319e2234a651c41508164b8ca15927491a7388c20585dd0fae234c71091931b1619c42ea85e300c64dc46cc80691c1e15fc01c80351c1635d42b086250c6e154465148d39c42464c6c5869b0ce217742f188d3248a1d5470c84c11c1e15fc8eec56123b933b6a748deb1b9a0a6467651dd8f8e32f28c8ce3d19c1366e6cd82a71b613c3633e82f504d935d66ba852d1c0d398e09c80689c7b38f4004802d00d1393633893709c7b015ca6f479f8f3e4b3a41dc66d070620ea716c01925aa02b4702c0f31025375e87c82529b731054201820f042a037c071803705f53666109821500c600526cac66f005647741294d578d321b2a69fc29900f103ce41190f704f203cc0d587fa9a7b0a6425b868d272d34ee30582369a6f197c15086b2907b20fc41e8e249a5b382c72492611be13496877846c9a37018c9b54d13914e11a267ec4b70cca0a9c9c44cf590fa22aa674d0db129533966d18db1053e367a66bccd71bd60aa46fc4cd7853a0a847094cd389b625ca667c5e70bba13e25a7c30b12c92d2e45d89e5aa120d7a4e8c30d2566498237ac4df1115136e0348da31a2e04740938d4500a23382034c4db00d2334c4e88b4f0dea390c15c93228deb136c1098215199e2d3c6948da319a6274466b90d31aa60474350828f060a136c6748e2500d21b6c2ea84150806083c2f182f919fa3ef415288bb29be21940178cf511122d244f2847d0dea2d2c33c855899af136c15a8cd2969f136c66982b51b46335c0348cd309b633a44e886a126460a3c68b812b082a084c2018215002a00c417c8b4f09c600c41078ce51a2633d45a44b4f8e9e12a438d8ce51a262d3a66bc06909b633a44e893231a2e138c7164a6388ce0faa4e8c4db19a60ad469d84db19a6368c20a82130806083c10a89d114c634a47248e430e6e4dac00a830500620be47de82a51176296443280c52731298e26d8213042a333c6d184db19a634ec67494df002e00bc9b5830514c604ac2718e2d1b9e38cc6898cd72a1222ea531cd2f1a4a12a45314d139c5a0a946e749d193a233f46748ce51a2612a469782db1bad344e6748ce50426085400a8017005e138c531c20f1a3634bc69b8d130cde0a943a786891e824b1c29688f71a5a45cc261825502d6298a69dc4db19a601a433882b90d3634ea67ecd2905b63ef2672cce51a4933c63ad86ca99a7136c6d18069082a100c20582150422334c17c8cfd1a7a34fc195811719e20a54a73867126b534ee26286ce99e3046469d8cf11a2d34ee69d94de9a7f13dc67e4d3d99fa368c27b8d079b3e0c346dc4cfd9b5a136c6d18cfd1a0e33a427194f09a3f356c1858df89a0f36b46d18cfd0256102c20a83290806334c17c84db00d2084c10a8ce91a0e005468f94e71a760b6c6e784a91bad34ee4bc808d1685347e2f385dd1a29341e6d68da319fa04ac20584150652100c66982f909b601a42f38213041e177410a80151a0e539c68ad29d09f1341e67a8947011a2d6267ec4150806334c17c8dad09b6368c03485e70426177410a8d1f1a22346c14b84f9002a00cc6928cfd253a3e546974cfd9a4a4a742548d2e928f251c065897e99eb025404789430196258a674c213042a33a2678c2db1b3533a6019801499cb0b6c6e74cd3842a084c26d8ccf80620052504c41508160854108811709ee0caa4f2c72b06be0b6c7de89d18062537a366c6db0eaa1bc2322c69b0d95136e26d8db10c8a01a420a84030ce21b3436d875526460acc667478d856e4c8a366c0690ce219143538da3082a177420585e30d9a0adc965936b26e249d419787db0afe243c998878d2a0a27947248e3f1b1e39442b089d10f8e1b2c3ad8e5493cb12942ee85e30afe102c3ed89e51c6638a471d8d8d0e7a15849d089d10eb638f24f2c5dd0bc615fc4f284e31a59)))) (q (q (ReplayFast.packedGroup 6 0x30b2697c1a50c6134b63fc80e69a5318042f8862a839b07347cd419d833a08d2691c4091a3f0ff417d4135846e4f4c09a4d1789f2174431b4d15886a08a2688c609034e08d2687c1050279342e2c5862e9a0f18143dc87df0c5a466c47086fd21da190407482369a07184c3f6863c99af1874669c10521e533463158ccfa3321f22651c583222d2fb622c93dc96f7187c23187d694131c5c07349cd881e0ffc12c82fa936b1e6c27c496d818a087a3cdc05d24150ebe23191d284e300dc17a8270875b0ebc1fa83ac80ff00d4111807f0f35259e0a893aa9287012499948d38cfa0bcc1364303807a0c0a461c4c5249d2306015866f090122de029814f03e2075a458c1a7107f06a458a483d96b60d0c5b847c784260854102478f8ae61ec23c6c67924e11b361c182548d7301640ed45e380a2398a000ce3d0001104610080a080030004670431d805619bc12940f380ba2822000c0f304260854000804380ba0052000c043094a36d400086990ce253ac667404381e608541098015082200046da928301e636646d188d3041e0854021805d0bc6334c18e45e38d3219c43aa84990d910c7618e86b90bc63894696801f29dd1ae610782151bbe38cc6888d948bc7083c10a873d1a2227446e48d951bd910466da80010bce1774034805d082247ac68a441180d2000402e8db5057a4c8c66742b38566337218ec12d063903ce6d1800900d200e40008db5082a102c34c85e304e603cc8c5923f098253e419584111b5a12ac6d444118822102c13983cd1a0e37046c083a517d903ce0248699006e00d401c8017001236d433888d3136a03cc35c8d711af204b403c8d9510260b6487b9261253a35f235cc039136a012401b801711a636d436688151026450487b92610f1a04b435c93b91ba639746ca82d925391ae601b8db50cde1ae46ef478d9f7a4e0471f46cd80f24b3c0968e3e8d7319c436640f3936a01244698db51aee373c7128e2901e604b4967885f276a204c7198e3721ee1b6c32d876d1c761a4c46084f71a9d1ad60f2916c8bc7367c0008699001201a401a803911a636d42ee840b0baa178c35a85530d7204b47128d791c7e14b415b878d194633c43ec8e491ca239543e38b7a8d7336d40008d9f0d6a1ae42f185d5001201a401c80350aa6234c6da8415041e102c15b878d227e346c197933112da250c0b2816b12620f4c4b346b9801201a401a8d6c8d6b19c418ac2b726e103ce0f283151c5100060328db501e600042529111107e36c218ac1dd03be376a102c037002900066d880f31b6a083c10a8001040a005c00e8d0e840b00040798205062a1ad4458431581e6000410283150d6b366401c8e24862b000410286b911a6084c10a831522f63ef47248e0b1be2199435a43159c0e37b418a80491c0e353c09080791c0e35843c746b991a6010c031883c840b000446982050d72010c41ec05d1c1620f46f846b9840a000435c88b19be2012470588d309ee20f66a9812129de230a35cc2050cc611ec00088d31c160c546b086b9008a1e3c404c12100f11e3e409881921ee23f499989cc8d73352472486b58092236a18ac0651412392408c86890e6e37c4024883c840b000407982050d6a04646cc803711a6083c18a88f722e6038c16c918f1f791ad627b8e0b063b04846a9420591a636640798035006e198c66b800100ca083c102881522e60c5427b8fbd231e0b649d642059b3200d401b866319ae01e410284f7062b39249638da2840b01146a9400181e6234c00086b9001200e401a8037040a0c546d1874f063a13dc668866319ae4b1c81a8ddf1afa1a2c73683bd24020c1435a88b7117a222440d880906c201f412a846703ba45ba35ad2c7164a22c4734878f0d69335e004821111ee23f48a091731032120403c807d008e077466b95031ad5335e66b94f699a308446e78d770cca38cc34486b311fa206403e815f03ba540c6c6431d8e9e00e418a8037006a234c6da8cd11b9e35dc6a78665008a01e440a881922e623f412a86b307061a2c3448e371c760c747194cd18e9e00e418a8037006a01944698db5041e340c0a180e305b2342c40a881922e623f48c792c7206a35c43458b2519a1342e03c80451a89340e10888bd2282206c47b807900fa40d4022804703ba1a2c6a08d67079648f266bc16704a933466ef8de71bc60c7636d876d0cf247a218ac8d3041e046409681231c0e353427b8e190d121cd481a88f722e6345c07142058d7200241028119025a048c5048d4c840b03cc35c803500120004469820500f201f4024804703ba35cc6c4950103ca37d2102c0f30d7200dc01a8039000202fc469881911fa335c18a804904090c5640c88fd102a45044698db51bd637b44e68d730e9e1b6c34f8b25206a380434586791c061db432d42058cca234c40a917304aa463c212881911fa204c87b8205278234f49998cd10e6a0b1c18a831c99af373c6e68dc90cc61d3c34686b28d73366400080f311a6083c10a80e523ea0b6408c86b9231e21a440c80790092367a35cd1f5023236d410a820f01ca0bd416c8d9911a637346e4874f0092274403c8ddf102643dc4618d02800303cc4698db5041e08540008017003a335c6cc812d0e9e039416c82f51b92274468586b91a0713dc6814d1791a636d416c82f5231e373266bc20f042a) (q (ReplayFast.packedGroup 6 0xa44194555588660e2caaa556d89264e6c01c82f8aad710cc1319526aad310cc1319530aacf031410d55658bb2558e06980bcaac31c6c196555fa43a414aaaed4512ab74e4432d55598a260672875c727257e1a949be4ec1889e43aa759ceb31d820a7c772519b80a6466aaabd0ed2a3d5556177841aaaa708fc02c90f2aaa310cc0c580db0449553e4918d6aaa9b3f3479883171fd1552e016809eaa93470c36586978d2e1f6aaa3d1b324160bfaaa2c40f05f1550e01680a0aa831e1c1cf553f8d4a016c147553d924e35aaa9dc0512a6e027aa9cc051014654de0058116aa6b14842f454e78dfa51a2921c609089e35ac0d694e68e5b4044809872d201d090e30e921d048613e40db9242aa07187411f950321e554ce02981d6aa6300b417c50eb859a0ca489680e90dfa43ac69d552f801a075aa96c32f06521a84a95c055052154a600780dea65b015499650eba1d651e28adc2cd22b5443622f910c9c5b1bbc716515b88be456aa93c0db05f1445e2c39116aa4b06941d555238e2e1d920c7c5fd031d548630a845d0f565452a8fc60b234d244e21e846c8f03244c3c0551d8c3e118c98f551b881e0e7aa8cc7ab0fb5545e22d861f047e0efca8ac7170fb5544e3da8dc6a2b71c6c8ad50dba1b63bdaa88c40706e6543e90e90f284334b7410c550d8c2a245aa85c7910dfa1f32a82c25905f9540e0d8921caa030b549c854ff88121f6aa7bc4d70e3a1b92a49ccf5292553d69e4896c8e471184391832b0d4a3e6aa15c717285553c6211896ca9df1fcc7f754eb8072154aa74c05100b2080a786c1f9047d05c63fc8fee82db3c34497400582e200140b654e7a1d608d2a6ec84b069e5362a6dc18906e650d2a6cc8a708dd535e38c80e6a9930a2489654ada8f245a469d54998376259aa47cdc51b8e21428a8c72722a151b62f59108a8971f0c168841aa4ab182c92a5303836e4c0aa20c0510145448e891885aa87300dc07054358362509a90ec11124390c66448888104ea0c62a15c61b0fb123ce4798552a45f167c28a922ea81b112c11b52cd82264b32a04c21306e644329d0c10f2741500612f8014a7f303bc2258e5c920f524c357c87d109d0fe648388f90d5d0c66a0d83f906314fa613191f6a7bb482c0049206860310cc377826506014f4e30f90fca7a308542f384f90932045a9e7c179031600529e4d12108dd4f0e877846ea7831b047ca44db8002136c9dac6e71b714eb68778236a63f459402d931e879311741e453ab881e100420a8fc4a743042400a539d82ea005288cc23f2232075a9ccc3750ef14e5e42388aca2a311848a8539189ae1b929c6c37300294e2688683750cb53e563d48f94a7030a0c087832ca6fb0cac999832ea6eb1a8c3d9536b8f7e465c2f486a30ee615e43d9535b8072133a9a4c473266208aa7e2cfc508354d1601b9352a677016c93a533380b60a42998c03501c14bfe1158473006a481a971c7170c361174a2987daa5ab45f41cf52bd84ea0cfc7e652b387d24a0e12c82c2a36346c477b8fe1023e3cc2938c05b058549ae8d9920b223d499e0948ef6a4cb11848a7525786ea106a92ac0ef046d493e0d68230a44706241cf52118ca6193c3d94e3d9c7a0e7a8fac41b05a2196a8f5cd25234d47a68778468a3bb00e424951d38026075a128d17304a146ae30d87d4a33701441d751918fba30b288ac2cd0866000488a82f8a2df02e416b516d84c60bf281ac38b08353e6e30f84630fb5063e0c7822c9f2b1e8c32d4d738bfa35ca786c8af08d939b61df823e9cc71c647314e698b56523a731c6c70ec1397630482369caf110411b4e5581d243ca728c45b0835392621a8d9e9c8706b430482349c7f36441368031099d38f620783008e1f1c3c389865a9c7710d42394e3781d238ce30a84f89c5b10cc1328e29859a0bea712c0c729911c4638887150cb5388e22591aa9c430a8c9e44e1d9a8e512a70cc0272769383e3dc919a9a2f183c68b46b5895e1ad242fc29d10bd34de3468d368b7b16f4a4c4e07854a4f0a702c02b2691380e2548f949c0319fc2454dff889a5102651c601194537e633094fe8d9b19b43664995868626526fac515295937c607f94a49bdb1824a6d415f8036057a6f5c60b281937a621394089bcf0a949c84de380c64cc26efc02b2689376e0149254876705541d94dd3809a499240fc20b103d0536105814c903b082c40e4805841a2012058c20d0161373e2148d7a9ae3182c6b84d6b889235aa6e6c0612a01372634094d89b6312bc9354b2580522c926d4c1f328d9368e21b93e89b3f17f4a0048d9807a23626cdc0612719232e14f88ca9b3311548f84d5b886208a24b3c61d1ab509c633e827087230e444b343038cfe0c0a6c8c03f2675363e15f93ce922f018c48b4d8d807e488a6c4c44f21da248c6c44d8b88aa52fa6c4c60b1ae208d43c8819f0afd361e2308723050a44b26bec5ef0a0218b26bdc5f729ad35e62fb92dd29ad35de2fb846d2242535a6bad17522220be26b9c473045602cc8aa418d831a08b26b8c44f0f9135ae30393f89acf184422e87d69acb10841a784689ac317d4a55496d8bee25b26adc45f022a090a6a9d07903c63e7a6a7c6a30af2128a6a6c7e30c0618aa6a4c4372869351e06c94749a8b0a1438a912c9a83186c23181050fb64adc1d74d3d8ff2) (ReplayFast.packedGroup 6 0x3f14133839f25a219cc97b568d8012002c08b80d502895a269dd9517aa2e2b6c19b8ad8aa2f0cf41a48ae8a777181422083f0a63f28d42c48a2e92135a24b4f951708c610d4a818d9f1211466e1b994269213186c2319151263e1c5c7cd9679086a1fa41f4825912120ebcb4682c323364eec9688760ad1b1b1c95b490984b210d423187171f361fa430d968d05861a5c3ad969b139a1dcc90e81790eda24240ad568d886a1c5c7cd82c10ec2487496883732d195a7eaa89688ad3b162c2c88ca4ad1b05e41cf4979ad1a25e41a4896496870d3c1a183551685354e6a98eb6ad3710d490e81790dc95a662108986ad2f0d5441e46e58e2e1b0c3ad865b0f0e135ca8d86e4ad2b1b1c8ca569386860d3c5cc56918b1632228e9c00f23a55a26b4884630e2e3e6cb3c861b123e08fcaa9810b077e15f4b4456918e2e3e6c2318435041e186cac4914d297e436448f916f2d1f495c9ba568d866e0cf44b1568b867e0cd44be5689886a075ca978179044952b649190ed059a1164a5656878bfa368ab42d5eb24da390ab41c10529815a0608281b88623112c1048310acff373c89095a8acfb025c0a1567b88b6335ab3cc105123d1abe06586e90d5d508617f803b284159de2288478a42705ac1c295eaa387470c34a9212874f187422a8cd2862343b4448889904620c441d3567585025132b39c3672a494f7e91593df044959c620d83b106514c9e2189326ac8b111cb22566f8d021e226fac5fd1be9218e03d886304a559b62fe822aacd70f541ed837caa6f0144a9b80a0acd30f1420d46b9acc21ae20e8d66103a1549e12d9526accf1d04841565f81b654460bf8224a5ab0efc1f243c5878a597a8b8c3bf299a54448b892d4accb07d411f55e3abc654cab31c031013d59860098011022d597e0aa965d8eea0df2a19c367088e50cab2dd0e71ad559660d691feac070694b015657a95e38cab2ac2a120b906362fe843701b60632b29c29b1da156f622495bca4ab113492a56518892182cacdc1a52b3608d2b27c2471f71590e3f09642ac9b18546c4564b8bfa4822b24d5d32a8555d690e95750029471e35191c6ac8f13fc09b564590b222541c05525858e1094418438186ce5492172c87b10620e04172504d88624132a68c367087a244ca6883a8ac870d6c7f7564183ee08fab1fc343087e53d2b1ec2f90db619f4378563b88ae5842b1cc84b1bd14fd622293f48ee31dc43c45131a26237a2b1bc61b0cb63e5439087daa4b71eac92d5635806a064ab19c7dd283d58c62e692fcac5f0a04b16c459225905b6221816c9e4b147c3bc4e799e4a04ac0968e7899673d3484181211db1319e6598c669e4b3c940938ed8ac571f041bd841aac53004c00680deac4f004c06f562584b60b0ab11d0ed124652b2b10c42712d9587e3f7941eac3b0b3408a8becab7b181cade42398dfe08e2a7ac42329e9586eabd8de8ac3300b406f56178c9e1ca2b0ac1a923fd584e22a9611885e11e2b07c7ab257d58360d381e8ac171b1c3b356098eda1ebab03c1610299546622e95189af71a6432d46afa8b61abc6bd5605850244a2b00c45d2c01580e223889121da0e9c118827301d20ca2b00c7dd2855569638d94a88dc35694426432386461b82affc03501b947fe224879523fe35aaafec2f92beb19f4afa55fb859a449cafcc2fb2bef00dc33b826eabeb00c413755f38ce61b2c32b8788abe319dc17e55ef8382185492d55ed8cea155aaf5c4270bea05ac10e54ad889e52b2af3c2cd2bcd390e2238e42abd3193c3c455e7a1d61c9c896533f90960872447c03f267d0e16426888f070950ce0d68609075650cc11a55e58ce61e22af1c00d0022027aaf0c03726c5577e01a839eabbb400474981231e6932ce3ca8cb2abb749b46e755d982463a32acbd5971149575e99191beabab1084172515d88be4572a97d5d32a5e0382ae9c00f00120382ae8c60b089e08d269dc44f1a75573e21e8468aac30454ab055cd8dfa03a419655cba27e0cb232ac6590caa1ecaae4c6a50f6505b60b687caab8f0b4ca3b55b9a59a56e2ae2c4d72411570e30b87daab8350cc1d355bf850a0cb2adec7950f99476e3e191daab77248cadd86fd28f156ee3dc8447041243b44918d3b074603a444c82c5065d07260e481c300291c96392805f065156e619694cb050e00521d1c4490c1635c41d18234a4af1f0492b47258e4a0cbaadbce951d160a6c74455b58c3626d4ad9c5d109b24d22370c0b90dc1524ea4995a8a7770ebc48493baa337466c05055b18d8e1d92ad7c84b295556b63b686d30f0d56ae28e85e8aa1f1874a8755a9884211baad3c8592b4b21140f455a3a36e1e1aa0ec4f909ae5072a88c61d2a21568603081d6ab3f13640704e5186e23942aced0ed1bd9556630485872ab1566e42c884503cd56660178194ab2f248c6b855958d5e0ba2ac9c7dd1411074602c81d0aaff115cabf5591858e0b8aac7d20b00120372ac6c45521e5562e35187aeab13187487e558788ae50aaac2d16f0835560e33c86730eb956062f085d30aa555fe3f4942aaafb213c06182c710fa0b8a34bc6950d2d55ee890846caaf3144c0cec6090339437686e8136a7cf4f9c0f755718bea55c2abbd20b001247daa94d54b005a54a2abac1b720a555ce2fa84232ae3059410e556f80a2015419447258e4a))) (q (ReplayFast.packedGroup 6 0x265c1aa8b5c931b2bbc57e833912b125e641c96a892d325e4b458969168d25e65c88b5706962632484cb4312f1099e38b80051212099a88dc6570c9e1e1a484c61b09f2174426c8e3b279e126425096a084cf24243f4861b0e2e0014133872b22360b64932862109f2174492991491c76404c7f190011e6a3f4c0ae8125061e01344e88933131625544c6829d087a1814acd511b8c361c5c00284352b6613e2002d11b000a5b2c2f780e904ce24243f487dd287256e424a96bca8730014b6595510bde03a413387e90f7e1f74a1c94f3107210ecb6b511b800a5b2c13389092dba160488d818128ea53a4b6d920aa2375b7400295510f7e5b6402e8909000a5b2c13381d10b02554421a861b2366551c905926b22360be43ad822b013e4e6c2e784cf0afe5a82b6ec0052d9617bc07487dd277650e2b65c43501b2040407d96caadb711841ef95e6a8730014aa887bf28725b6623096d7a8124b32a1cc00512121fa4a1c87971fc25b56281895ca8730174935511ba4160c0421a820f0e2e1f4435192572ab9336e27d8c0896df27ac2c88b2a92b70964a82911f0eb610248b282c2907320e4a794915867a25d2481cb310b062caa41cd3bb0896111c5f5479790721e5c1a1835515b520e64aa8959067a25423cbcafd067e2b721b2c6a300ba46ccaa3925728a1001613389090fd21c5c30d87c50fba0d94203843b08c21f4400294388e0b41e475c84ab20e100162f780fb020204640748435042e1cac1bf911b03ba0604a3a9107248e03542e7914907be336c2c0895b033e001411882d72d7a12545fe8b6f066a2eda118d517046243b4452846d08422d4c19e8b9a800b3f847f68fe91eae3f34746868f003612d40248077102a204c41c8903122a001438285830c961e5a66dc62129e6336cb44d6892d3f2b7457e833515dd336e7f68fe91eae3f347f18e8d0d1e006c66d85af0aea153a66dc049094a130425d80771fca3f7c40c82a119b5446e07d810101d25a7cb5c96d5248e4f3c88d8e3aadab10d4b65d3cf04495a7e2f7862129e6452492990131fc63f4cb65830d15f950e61b287d108c210ec0748267121210d43f4861b0fba18842f793dd28ea08ac0e885cf2292494c2bf9439202e3e1ca798fd3074a2c52a1cd6b92d3a50e4b4f8a0aada73f8ca7995b52d51446e8a4911b13e25b46b688a0d941a2f12b68c3372d9f30242ca8a1693e3160424a96c92d3a27c4505511b8b9e1604b6684950afe2cf40cf823121da229423795a9223628362ca8a0cad9b5a74a1c95a914155b2e57a833716055b2636382c32736133ab61c8ad11465abe281862ead533144b578afcab6b56d4574834312a556d619b834f12a950e645290ed167a181411b49399e260b8481f436584ce1c5c30d87db12720d924adc18128ea491c1014939886a041c08080fb2d7e4f3c71d82250b9e03549ba8015256e3e4a1b2c7170c361f6c21a820f04ce0d9432b92570f425afc05c81132d86128a372c60508820ea63168855046d0d9649c85810e2e186c3ed826726ea4adc1b2818128ea080c059802d01c10d9638b861b086a099c3ed9375127203a448487e90fba5ae47e2895b0c0a110411b885921da22544528365240e08940bc92cd2d3e5a4cb5443658fd224e4b5c87170c361f6c3518791086a099c48487dd03160894016803707d21b943b082c325a209cc1cf836507525a7c5d8495b95ea0d3ca6a895a92731c5c30d87db086a56d4089810d2872186c38b82670fb656d4089810d2d8624e2b63cadd15de0d2c4ac56c592a60d244a84939886a4f3c35192b7044a1ecc0708039005a15cc10190011fe63a4c7ae8fe31f0e04b425581df12715b0e21a937528730dd43b693cf073e50e411255b58e2e186c3ed826712125afc9ba84350e2e1884ada9475044a16dc0c590011dfa1234b60c4e31fe55afe21a820f0cb245bc92b56bd98fe163c63a4fc588e222948768fc516795aee2818950ad5710fc21082c72b525aac8d156b99452164463f56b7972616544ff56b588825ace6928236ad63112ca7956af888a53cc59056ab914a170c2e28898a6eb12549ba541b888a506a4b4c335067225a2b54d4d513015a7e238842108da244c1a7844112ad5a363008b30ab732c7c3028c4f088e08dc87688e10c5a0b5c28189b285af160c63f4267886a367cb4f968d0c361c5c22e87db07a6099c3d487a3086a1efc107837108365aac0bc80152b725abc16b94510e2e54841e886210b621d8424c927d2d515abeb4f861b0e2e135c27c56abad1a186c38b845d0fb61ea43d184350f7e083c1b8841b07a20ef419696ab289651447ca8265073e19cc3b0568d89b25a32b55c2d70ca25502b4fc20f086a11741b887170c361f6c1e987a90f465484b4f944b2d555ab606c8144ad5718842d8865b0dde1d8436086752d535a84b53cff32022138480056a580a20052b51c5cf02b55a7e38b861b08ba1f6c3d1820f086a1efc1b8841b04ce5a7c0bc80b900855a86b4e931ead3f0dc421a83bf07a25504328916f2b72056c2e78e3aaa8309b4aa042678316099cb46969b8ba238eab46c7170c3613e2133c7170c3611743ed87a90f46099ca28826301b60bf2133c4350316099c923822493e30d2419b89f09f8b181472b4267886a1c5c30d845d0fb60dc40c587a30f52083c3df89092d1a) (q (ReplayFast.packedGroup 6 0x3f9c7f18fcd1fbe3a347dc969d0cce00ac024807705324ecab82c6c10d761c5c3df87c7006e005495c93530a3e0bb4aae47738ee60f4c9ba5689a9e65a22b81c2d1238e1f6ab80c2c307a24592b7fc121023a39c2b7ec34f06aa2d42b7dd6df227d5be6219950504b238a4abb56958846108453e4fd9a45225544a08953087e59fa3cbc7971fb25a5477d56f7a0961f442b98266ade3080c1f456cb83f607d42a7569582363a427ecc11f024639c2775c0570062028a4e6c85504691e5e7998eeb025239ea180c7170c360c0427c84d7000a1e5c4e692bf24ca0cb4a54828301c646c45a18fd90ec21be433d92110ae6379a7ecd69523165b024e6c7972d96001438b83010c3613e426c89cd0ec25bc47ec96192deb4b8cb79d14905853f6638b87610dde18848d88b4325c6452416191c91fb15bc638b87610c3613e426b862101c61be48d8867b16863f62b6fd521122d3f6648a8de6939b1e5cb6580050e2e0c04310861b09f2135c3ad96950d321b0c48a8fd9086654144e691f905f600d4b794fd981c646c45a196c0922b0f7c9294797ad961fa400287170602186c27c84d92de2346cb7687971cc646fc4b991b12c32576448a8b729cc710cc3ad86992dbe1b3a3cbc7170fd20014180861b123e5b2cb7896ed1a3613e426c84d70bde1f7424b96f50ec246fc4b991b101be0bc4b0c803925c6398c26783e908761604aec87970c0a53cc3158b471fb22d5aaeccf312bb23f82b7ac4330eb61b048fc82fd05f600d420796f38812196c1cf876d0fb55bc638b92bf065a0ef4ae556ed81c646c468d8909206a553493e91bf12c95b2e00287170602188430d84f909ae4e6cb65825904c2038c37c91b10ec22d0c36396c107be16dab65c7170c360c0427c84d72d964afc19695cb050e56cc7ca867d27815b2e30d871706024e6c3f480050c42247c27c84d90bbe17bc81a826504c6037c8d88b432dda379c92996f10b5e1284a0e8575002a0dd4b6556f18e2e1fa4002861b206a099427c84d904c6037cb76876105de4b8c2ef87dd0932398c00a8407087605d40ad819f220e1e5c175c60505d608d2b76c75b0d321b3c26096e9a0223bf42738ff2a06b038c9e84393872640d2825c7bf06e2412ab72c1f502b53f167e296bcadc70e54101568f830a05d490e568b93f616545bb55b58aee08fa71ec433007200f471e4a31ad3a28d42c18a30931b56d44c655e7abce3bec0938e90abcf04ac0968e70ab730174351865b0f42128aad9c7170c36548422e84a30f521f6aab6c40f08020e7a9e8c909220d499e7f092671d19441e7f0876f9fbe138c77b42d785ae3222180c0050c4217fcb45968f2dca10cc180876e95fb140c316476f8e2e186c3df805d0ede127c57e91972292551cb71851b28a12bf624f87bf2dce5b643d094511b711dbe02e861b0f7e128c48b86a32dc6465cb3096ee86031294b7284330fd20014b4786212d1617fc2f780e90e2e1efc3e287dd0e56017424a91b31cc6102c23087d1220e4ae493591492a8e1ae4ad983010eb61dbcab68afd0b0220e43cb87999fda3f347f58fe51f020e943cc4afd8bde379c57e95b90bde5ba2731c49508661c5c30d826700024f443738e632bcd5b963f480052d1e1884b4585ff0e2e186c3df87dd01c65b948cb87db08165bb4b3080e30c4217fc2f780e909de01748a492b92dde4e1c6cf96bd2dd22d0ab77c4a30cae1482b76c7170c36465c38b805d092a045cad9800b0ca6196424986f90ec21b1c26092fb12125b047f08ef71d1a04a457e56e5800a038c31085ff0f7e5b94b7356eb8a06276ab74cb3d0a061b92b73c05d0d4601a4b6c84a2adcb0014310968b0bfe1c5c3df84950caa484437c87610d8e1aec99987b30ee65b8e07992b8ad1f188400285ff0e2e1efc1088f9b2db25a3ab70c6772dbf19ccb6ed1f905fa0bec01a951aad1f084430d968b0e2e3e6c31080050bfe5a3ab6dc3732d955b662bc92b8adaf28f4b66c5910b2a325ab65c17502b55a3e32a921109de471ab45c621000a17fc30d87172a4211743ed87a30f525a2cb4796c52aee56cca28876105fa541498cc67726315b161668e2d2ab95a3e002968b0e2e186c22e87db0f525484b4796c50226128a6f3cde720023fcc254900ead833bf4b609000ad8b128c004848d07a618842d780e32a6e5a847498fe31dfa40047f984ab0256251ab47c7e9000a5a2c38b861b08ba1f6c3d195210c4217fc07487dd2b664f043ad80e30c425a3c1e985b0ad534eecb62569b869e2b621fccfeb1fd23f9432386610d120fe2b47c4a51bce2bf41e9969d2d722dbc2208a0b069e5b326f3cfe31dfa4004809900f1bce3efc9cd96c0a7831c5c22e861b0fb61d84a8093c0ab671c5c30d87bf2cc24f44ad9568b84221c5c30d845d0fb61e8ca908621000a17fc3df823f038656ce29092b89b3f3f8c77e900120263f4c095830d09f6263a4b4c67b0df1001621a8d9f000924264848968ab371e5c2f78838a6d745d41cb8556a20f186c277936b1369099eb4787da800b1c5c00282670c3613e426c91070e2e186c002969b09f150e687691a6a65f10d410792fda71a106a883d3cf00ae050a133c61b0e2e001421a826725fa441a7ecc8ed115e0f7c48a8470968f0c3c1858fd896872bf424a94d5138d2bf6310932e922b2bf41a1891495fb) (ReplayFast.packedGroup 6 0x624b7853c1899e120c37c4e3f8cfa38fcadc46b988c2186c3f4875b0d2e1ae414895212782243a911c65b27a21e0c91153fd8ba2177c3c286750aa11ae630d871708c21a5ca80912d0d720cac200840f257e4ff40c48203230a0e7a9fed3d12b660fa29e8d3c107d11ae633b93531b22196c0c887830aad0d9612190410e2e1fa400282312aee0d940289441013e045c24b8189097e02e42ab87850f0655749e843658e2e186c1b287db08ba452420483fd04860014abb8b6d0fd208c435c8cfd05f2242235cc3e903125b8c9b584950d714b46b458d9e86cb54fc38b8b6d0ec21b9c00087d104860014abb87e925a233f4484843306c933f67f08fb91fca3f347f48ef719fa3a32968c7170ec21b9c00090410cfa234c1b2826ca083002c004811696db1d6c12180050fd22db25fcd04112792db6abb805d25a210ccaa345438a864ff2121c4630c3643cc12194ae935f2db44d78355067e2fe24d7c9af067a263a5b6c96b16b20d0c5b654af8e2e39b267ec04919f939b630d8f9b08c64adc11f42438e2e186c7cd8463046252bc24a8e6d29b6024c1214e6d847e39b4af154afa95e08c423195410b56133c2429502aa8352bc00287e907d21c5c088811524fe1fa438b876125c624240718fe11d1a3f947e68fe91dee012467e84e31f7236447ef54af84621fa43ad86c10d76118c30d823f0222045438b8f9b092a49f426094af26ea1e0c2ab818902fa075aa57c46304221efc1b887a323ea2424b8151f5886647d2968c9091a833f9c7f084e51ded2bfe7f18e931fe63f4c8009013107212ac1868afe8ee71e842bf45e78be217b45604301873e46dcaa042318c361c5c18080050fd21efc3ee86210bde08c427c85e709b21dcc6a092d1052a0f7c2db81430282020c04695b3091a0394219944722920b043b082f125fa10ec3e896ef2d7a5a845b794af0c0a067c11a90ed114a2384236862d09f6443ab77cfe320023f4c8078f351c063fcab64c8e310965a92b59c84b043d5a965dd8dcf15594b4638b83010ee6186c11884f909b2177c00287e92d4a015cad996c90ec24c7404596b302823374968840703ea4ac42a756c980ae1d6c34c86cf0cee19ccb83870507d25ace04580e502815a9611881430601577e27d8ab68ee70c041188773273b026c0a1477386021dcc04c82310285379e5ad8c0106922e623b9c717060208c430d80050fd21dcc3ed891588ba0fa23b9c7170c3613e42f384d9092a050c2628761011e1f440a080e508664b8c17882668b5f00d49ce4579ab664522118c9150c4200142ff861b0e2e1efc2bc87db081616bc002830101f61c5c30d85790fb6577c1188097011a5a9448a848d0272102c08086210bfe1efc95c87730a3a1d6cb508de6abbf1c5c30d85790fb6117448a8301046200143df8621081603ec08081070bfe4ae48a487730eb60b0c12f82592a351dce204876127221af4361890f0a36196a2bcc915060208c40808621000a17fc2bc86e700021dca2bcc7170ec21b0c35e86210bfe15e2a03c7a10cb515e638b87610202186c277890f0af21e84463c8c70cb524561808231020e188404d8915280d546e0728144aa2f212c6e75407ad924c861e89148a4ff186c8a4927f08ba1f6a2d7c4ef0b5d4b4637380010f7e10cc968814501ae0bc497e52d181164b427e2c67d1f8a1be28eec18500291dce3df95b323b91c16219940684630c0400287e90fba08c43b9870496a32d4419b8b5aa5a31efc3ed92fd25a25c1ca8d4cdba37e2e2a382c7170ec245e4373800101f60404083810501d218842ff85ef0c361efc27796fb2b664ae48ee87db07fa102421d85af0e0a04e46f396bd167a1814372823721da229499091bf220e0be45a8833719b54c8601880150a3a11b4211910f0b122b22382c6210f7e17fc38b87610dce000427785af0c360404ad991dd0fb60ff407d8107020a051466e93210e0916be9c385aea6430ff420386ef0cf2577c07251dda5721a8cb6c93208e0b18842ff87170ec21b9c00087bf25721c1432b849f0f0e5bbc1b98153073d1c1607495b30c4217fc38b87610dce00043df92b92df645e430d84a32db21f6c21d8704a10b1e843d394509f8b10cc177826325f91c162f784a30a36514438296bd1f8a545cb4a86052d651c1641c9689210a415c75c870505422b7a3b9c3010e2e08c43b980990272125426184bf1462379a3b9c621000a0c0411887170ec21b9c00081070bfe17bc3df814519ba27c42678d1b257246fc3b949f18cf647723b9c301020a03a438b861b0fba18842c092530ee61f6c21d94f315c908c618080050fd21f743ad89f104615c2620383fd073d5c1e017939d01495c161b9839eadcf108c56942318e2e465408086210bfe186c3df84ef2b661a6448786cf0cee19ccb73823123164e1c20587daadcf03ec080861b0f7e04e42f196e725721f6c28e840707fa0054017839e846303ec0808107020a03a431085ff028a5a9cb5e970307d208c406b943f29be147495c423181ca545c01a84410406067c11857039fce5a7e7f0969d89c23f7a9d9d5172d3d27c6180810702021aec14786c1094a1d6c07d81050c4200142ff861b0e2e04643f4837f09de49f424a84c1098a0514b8293b32d4e0b5c4f8843305f6102420a970293e303944f8800d006a080c1e981daa767))))) (q (q (q (ReplayFast.packedGroup 6 0xcac3238c990f421e9c9d586c304c20b0a323cfe31d26404c7e980490c8e4ab493041d18a7a074402d857883a31c5c118853d048639b430d8d9f1932548428a81d10afe1f4402e81170172196435c97008cb31c5c3ad86c3272256e229ec24307be001411882430e2e1b1c3b08e3f0a7a1e6404a91df0cb11e6612c84cf058612148c48659a3ee447a29ec717000a08c412186c70ec21fa471f80e30a7a025432c92cd06e614640be815b092a0f440ea4659892a12fcb608bf9220e5a4cb488a2a8a7b001407187170462090c36387610fd238fc2f786e70002186c3df872b2782133c32c86df0a7a12543cc8461257e0cac14093748f330174074966103a64c8425287c50fba234c21d845d0fa25b4c3cc95e717f138fe30d84631f3604540858111047e4b4c71f843304b20b0c04a86a322e138fe23188d3012a5334995865524221be2469c6e700021efc9e0970104cf1b7c1c942438486099c4698c550286015c100931c98ab130c0a148d38e2e186c121826709f217442ef823118aa5bec4698e3f0ec2534c7318189256a46fcb4596ee9cc70e6c2a99111027d38fe34c93fd0d9d3156118824304ce1c5c30d84f909ae17442ef8497092a31543b094d3028612fc6f3c55118ef1e0c32d4c55a5f6050a501c60529e64eec225862b17fa28441fad59d11c109b65778dcf1499099e1218a0304da04043f495b307d2080413687dd0e2e1fa40748243020a041c2c082670bde363c0a287170ec233748df83f484cf280c136824304621fa4080862104ce0fa42cf890e940709b42618a0296e700545abc37318a92b7637c80150f0a05f42ac4a03800a090c08287e904da160438b81071b1e03a43ee814514061d8466e91bf07ea2b662f88a6a87eb1b9c05f83f525c620e457243f596e60fd456c93bb08962d5a56cd3b315b22b74b558ada96e753ccb448ad915ba524c56d4a03898209b24c5c45d1f2a1f6a136c24313161c5c0838d8f0ec209b466e8cda84db090c38b898b0ec209b408095b301f608c43f48a0308662dcc63b83e905f20624045840f002a1464b724c77846209b435c4b73828a090a5b6cc8b0b1231da501c0fb0202264c2518515028a0fa404580152e0e27d61b993569327193ca7d498b84da090c07d81010462152e34c927d0d9e1e142ab819127a109b638b8243020e363c07d810104621fa42a580990272023c26284bf0ec2262c1368785295d262e3f48e3e84db09b488391bf13262dca2a5c4ef048603ec080861b046200143df898b099e12142a586e7000214fc29e814519ba039421982f1073e101c97e454b8e2e1d8229ec54b0a7a4ae24c5c2310eb649f43608497092a1c5c4fa81890aae0f4c3c1898a93eb090c083875b24fa1f743f480052e0605143608497092a040408296a707d21c5c30d87bf06e211743ed87a313ea10cc8fa84150f8e0bea4fac0e927662db4b4889f514060cd45084b6d8c0a5b9cb5a4b51ad3a3f9a4c9cb51067a379a4c5c61b0f661f6c204955a926f110423748f39316390c4c948d3a2ea536a35cc39526d50a467f18fe51d1a3f34150968a8487090c11887170c3613e42ef85d10522015c911839b09860804053439b91e61552148c2430fd2001411882910736234c38b96fb0c3613e42e885df065a1ae449b8189135e25cc8df89b3a2ea0e5c2ac49afabb204840928e90926f18842da952107d1234e00287e904860a441cd82310b5612ec24c88d31a3649d495f48d38e2e1d841968e3f20690e6e38b87e90d32130436796fb0cee0cb473196ec8523090c3f4800504620a4438b861b09f2135c2e885df0ec2534c37c92e307360fa421981890406154c95b94ff1ae91ae67998f3109f626ba1cdc761092e0fa42e885df031215541b2c78328a10a4638b861b09f217442ef87e90eb61a6493e93fd0aa615443678191073a0e6c24c91f90d725bb2133d52107a616d2121c3650486099c14883f9a5d24afa148d04109865102133c71706ca1fa4002824304621efc3ee8267060a118495f81130f222db43b086e70002234c35282912752548407187170ec21b9c000858101d2186c3df87c50e5613bcb7d8543094a16ac1fc95e70bde5aa4b638605277618ac49b89b311c2069c468856a99fb254c1a496c691a71b9c000810d022644b419586df1f8a038c67e91bf11a52db6089918b257d234eaf3897484cf1c5c5b687610dce00046c7824320820d9407487e90462186c3df84ef00ba150c4da81170172099cad988d319fa447448448d38ec21b9c00085810fd21f143ee872b11a65bdc1f481f92b363f847f28e8d096e1e62133c7170ec21b9c000861b0fd212542d5849704ce33f44848e3fa5c60fa2133c67d11a609b482596f704ce514420391f29b1f016c93f4c99a63e162c2ca8c9886cb08c41b2811322c6488c95f87e90e2e363c3ad933b08c24afc896832b081e100436f8e3f2a7e1be2911c1890322027a6c7d2bf2676118430d87170ec21a5ca80810d022644b41958d8f081e1004aa086c12445550636797072a7f1e141cf54db8aa60e742a854af8aae4f460be8014a2c708c4121836502261ae408692bf08c21c5c3b086e700024f448c486a522c64df41b8861b0f7e13bcb7d84cf090a14fca138014a7a308c43f4836502261ae438b876108c244b419586df27824afcad992b707d2) (q (ReplayFast.packedGroup 6 0x1e5464447d1956203144dd47998f32288c2c58c788f3316442c18a248ee726244cd8337137503ce07983db04cd188e2288453229115e61ed87f28aef00fc71e44f59546490c563440b96be5ac4573439b997a160c65743739cee3b4c2738ec2860300143f942858c063342130c435031600e411240f381e6090e1ee826683a3579c9334117a07e415c14c8eb881e7074424a849709ea13bc002862104ce494c08b80f30eb6090a079c3cf227e03cc02e87610d820f3c3d8842d0c4211d48fb85ff050a4d4c1308301032a054c1cc8f25118d09861b98260850b0bfc20b91192365045e13383cf227e03cc3109253085a074424a84f509de045c3ad8285099e19ec01e803f0bfe568c1cf411784ce0f3c24a800d2b42002c89f862124a6074402e84f50ec249f423a823f022e44b451880e32d810e36792865a86eb194c96d4285801a17fc1304267800a18843f9426188260dd4a9a41d1800a18840e8823187ba1fca0e8c62124a608c40e88761048745dc267423384663ab414b8ea284670a8c14e9036817310d4107805d044a08ac1c685d3083602e49e742318c42494c0c5843503a21d8426789f10449074624a875b24fa28c4b5340878c0a53cc315844f088e2384632959d14410016310861b0e2e0014118824303a2021c27c85df0ba213640a180970106026c046814101ca08cc3b0911104c216d42ba8b7284c341141cd42338eb61f442bb890e810f090c1198261010e0244118861b0e2e074427c81890bbe174426c839b03ee2dca130c61b0e2e08c412181d104660014130862100ae02840c8803309f2177c2e8839b0ab216d43c287832839098604e809509f2136425f84c3092a037c8d88bf92d81097e1ca89b28467090c1ef80050462090c0e882330e2e186c27c84d70ba2177c12f843324ca096413091f90eb65bd2130c2590c3600240c895b30af2256c16180390d7a1b0c63b855884bf0014118824303a208cc38b861b09f213642ef80e304be4afc19692b700c6245c5ab80150f42234c244941c84bf1c5c30d81d109f2136426b85d10bbe090c118825f0ec21be4130867b04ce0b0c0318adc84bf188438b80050462074430d84f90bbe038c121823309b20a1491f85b516ae15cc25087db080e0ff400a819104be34cc469428584861b0c35e87170462074430d84f90bbe174448f84d7050a4a046f342858c360024ad9890f0cb648f43b942338e2e1264363861b09f2136426b85d10bbe1d841199265050908ce07193c1046612ec56e4233890a234a0e8c24307be188400282310486074411986230e2e03ec080840b0b6915de12c84330a2a0bec69191ef0fb615dc5ab440b8a2a186c3df84ef0aea15cc5ab87db080e0ff42058f2d0a8650041cf46238e2e03ec083809b0d8e1d840a2826701ca0a1612c96f484cf097c99082c28467186c38b81d101f60404083810501d2090c118800504ce0a1404b8139011a08cc21982592a0a0be495084092d821f6c8428c9884671fa400281d1020a090c0748107020203ec1428097011a04e411882670e2e0a54291872b0f321d844c992a109465b0488380150a2a05f45ab819f0466401c8018ff11eb61a242568f40846717bc31195df2da22c7c119885710960fe40658a0c8f33074408381010486041407d80e905820a1600282310486099c1ef8799028a035c14247d184b210cc3ad86c305f6123c8f7817d0aa50a1612c84330c361c5c2bc82850eb6243c17d8d230a2a47bc3ed857d16ad1e663f480050462090c13381190fba051405f80e50072005c2f787172b6615e457f923d0f323f848038e911fa23e140f1885e8f3317bc31195df07f221248768b3d1cae32421fcc21f08522832133c71701361b1c2678761090a546c12c92e3229253920e8c26703a2090c38b861b0c421e643e883df07f254da3e8c4631f3659043e8479984ce074412186210f320f7c2da4839859a0be23ccc6210e2e001412181d104ce26343cc80e32aee5be437782cd1b0e4afc3d0955c8f33548431087170fd2001412181d104ce26342c080e90fba20e43cc82592a0a49ac3ad9270907315cc95f47998bde20e43cc8978931b186c2318f9b07be1f46ada85b484cf07441218231000a1fa43ee826709861c5c36387610dce00043df87d104b21bb437782c300b649ac2308d4527111f4637380010c3616742d5858101d21efc07187d1257e4a3c27784bb1e5a234c8cd92cc8fa3038c2f78a0316421e664c696951dee3f8474681291fb1099e38b82430d8e1d840e8861b08c6045408581110986099a32cc503136d099e37380010f7e5c041338fc48a7b031452242858d720b0a0e8c24307be090c142825908660014118853d0e2e196417c8e6d23be074232cc7170166037c0c880390aae1e0c736957708c23514b6241d184860a1412c843305f20b340e8428584860f7c14246478a060b5627d89c0850b1c5c11882430a7a186c736828500a20284a9b8191006611842ab87850f060b5415a832a85ab11843df82d527561be434b8760850b1c5c29e80050486038c73681d1257e191c8c48285122e1e8432c87990fa2579c4e1c9c3128f165449e48d38322097c02047d181c63f9477b8fe11d1a12dc09489468f33038c7f18e9320023bf480795e7096e251a32cc75b0d86556a323c461060a0a543df87c50e56) (ReplayFast.packedGroup 6 0x15d471f440b8816039276dc443087e10f45fb4ec59d8a12a476d4eff947e162c65e4ef59416162c5e94ea38be22a9456b8ac924862952205c01303290fc6751840b15c6113c1f84ead8852087a751c6030c0a2b9a73dc4291779398e007800901c9394657a8dcf14a534ceabd821e93eb05d44fa49bd9d6e0a6482a49579d1a3f842558fde8b6b08c42f7862a8463180c3028601166902e612182310e361bf42da8581137a02e40028621135e255c3f94cfd8cfe124a4abc7dd079e17bc5a7895d0c562384876892312ae24fc8d389ac969f180c3028960928f11046884231800a18843f98243046216d42c089bd01721f7431083cf07b611d43b089b32b96494c68d8e49135e1b9c000894712e655548df49478bde25744a386052971255622091c0928f2614479cdcf12951ae6479895484bf03bca064231800a188411885b50172130434c88c92c621d6c2c080050fba18842db8e490fe60f6c12f92450d72251a4d9c5db0bca13e22dac0050c4208c4699871b19fa02e44d78267079e0f6c89f85b51e6a3f8c7e989b3169d33f6002862104621d6405c80050e5618843f98467079e0f6c67e4e3f80c2128a71ec9cd0c59379e353865a9b3f1814424884b21da238c11b81250c59361e51f8595194135de71984a29a67099c1ee83db079e119c05c872b19fb44fc4bc85b5135f57644d78e7b025a3cca668c2a70532418a2bbc5770919333e32d82d12ab931de30191a497f3108c8d249b393663b6c14f8eac96e7193c2514a83999e18b2515d42911c126f630e80b9000a18844de4a038c5e468423849bda1e611543f940e18026003407040b989ee02e24c7c4e71df5263614b82a31d55255ea3c87cb12aa11144ab494188660bec9f482fe8d7310ccb6e438d8886383a0c7c18f180e5ac4593418f8be22ae2088c435031d02e608880b9000a392413383dd07b60f3c23a842d08ce03a43ee838d0ec21b9c35c8581128217bc4c6898f2aee44fc896498f83a20b544ae8daf1d22400c7f094f3222a0aa4225844f16bd26362c080e90b3a021c4ae81d12aee0bc424b937c928302e4088800504ce119c21683dd08ea0f3c1ed838d0d7216043b08e490fba1cac07485ef1326038c99981d1130a25040658ef71ce23c0c77f8ef505521a24186804923a11ae63b086e70002263437686ef131e1ae44de968b227e46fa4c7c05d092e46cc92b865a931b1d84724872b1326038c99981d112f216d65fc8543892a270a1c6c26707b60f3c1ee842d08ce02e400281111c921f743ad838d1c922a0c02e9546871b03a4071838d03a2160407185ef1282261450180cb098e3c0477d84e11df10e3607181d1071a270c16a9000871b1cac35d933312f212545fc43658a322d5a088c0050c4208c408842919d1a3f941508fcc8223187405c80050c420a443f98475079e08fc2a1898d0b6a1bbc21981110b3a45f41d98497071a0d924c6c98d0a871874310800501720a443f98475047e0f6c1e784331c92042c10885430eb6263c51580df006a444417895812376155a515c6b9022a51f48df92d0931f1bbc2198111092e12541c6917d07660d961b2839e8a87044408587610a9610cc10886bb0d820e3417e91f905f600d420784170e0a1e0c8fa438d8866042c108826307160e5ca66921d28961ec41c642918c3a02e43108267085a11d41e783db047e0a444c785430b6b15d42da45438c3a08fc08882110b3a075c8be83b3001a13bca39839f0f0a150c3e186f8931f0a444c6c2670c3a11d411f923f0ec1251e07181d11296280c4c2429184ce0f3c08a83db28fa11d421684670222042c10880b90e5628ac3ad8aff12f20a44b45898d128e261419a898e95ff133c9e084850f861b7c97e4a2b84ce0f3c08a83db28fa119c05c8e490222042c395876101c607445158bf912f128ae24a854a84c3084472840f3885235da05cc26100ba02e413383cf01e6114c89683db227d256e9e7847281e702e48d98267079e10cc07986212a8e49ac905875b28fa074403482f9168625cc1ee84752aaa16dc67d89b31c21098605c8267079e119c079861d022a042c22a83dd07b608fca3e8aff2d42256c515968b299a0744131803500723ef413082a31d212bfe31085b70e5625e256ec6030c5926f6749900f20023efc15389bc950710cc08682cd26be0bec01b80de94eb108c10f4a2b8a06256a4a8d6c712a20d5467e4951ad362542512c67d0df1271627d89c493eb14744fa4a23944629d41a18a6e94470d3c19c8a82944307444ed4a039b9e212c47186470c5d25064a78941089e53ca05cc2430171270616e82db1e4526f627d850312d526ee8bc87608af319e492f86f8817318840028579017126ce14e82a920d1256ea6a8947137902e605c895b04ce0f3c23a842d08ce03cc395849f227e18842db89792d162d0c0e880dd007200d401b91bf248a0e7c207937d04c2263619f834b2d6d09867ab8e8d0d6a3f7a05cc26708ea02e405983cf227e256c24f805d085a119c31080f30b6e1cac4bc968b16864f3c1309207006e46fc3ad92452e060e7c19f834b081e4df4b5b4979a0023f8c74990131fa604b4024830d053a1a448e8426184c212324adc0f3193218842db805d121e245c25186570c9e1e1c8008fe31d26404c7e99015201e012425b866111b5234e33a8490918f))) (q (ReplayFast.packedGroup 6 0x38ac01880570833080405243fb8e86391a1d5d34f00f902c615780b0873b1f0c3e08de687031d3c39a8e1a860f0e74138420d8f821efc35287ac84171f043df820a8163368414a82bb24be1a340588cef060e23d487b88cb19b208346b1838119f60eac2598cf68757342467d85d30bc20eac8cd8cf30aa214ac65643ab87420efc6868cef082e103434f832b1a0a0eac186849b180d0efe3e087bf2b150e0692f82bb01620a543468cef060e23d487b88cb19b208341c08d0d24a2337c2ba84f7075733bc20b840d0f7e0cac682830d183a1e54608420d84f60c34106438187020e841df923919bd0e063df878e860f02c415d8cef24be1a3414a83070d6219846b18d08860f1d3c67b420b8d4615cc3d640b1816243dc47a88731032497c34682950f82082c935919b060e19848eb8e1f096e4e8a105cd6304150db633184b124e50c1e18384b70d661d3c8dd43079c1a1a7c97a8e4a841738e410584b70962389a105c68d0d66082c704874f1c4d082e34686b30092007c03c85051c1a236c090814c8163012492f8295016212dc0d0ce0d119649840a6ce4b09ee3552058c7c124d605340588dbe829b012414a925f0832369c93088cb1c6a13dc6a840b180920a5492f84191b4e35fc47e8819208a23dc8a0890111f638e44a1830711961a3413f84450f6e007c9398b250a62149c8fc925d207e082c096834706860ce405888f106da1da43bd86eb029a13543ff81a1103a224a0a6c80509d20fec462842b10a6086a058c29524be10646d38d7f11fa206400f88f72282497402491f91c7249cc2938b25208a24444a1830711961a3413f864b09a6201444b877f06ce0e0492881e9108202c40a687fe8703497c4a182950d1a012413f844511fa20648fc836707020eac0cf81a9081a2cf48c68cba900b211c40281e903421ffa6bfce39052a4efa6b1c7c124d510666d3804924be1a3414a9261240e392c3a7812d08320e5c1ca8e6b1afe198400d8d378d664b0481f44198092498434187c30bca10642ed85d31a6e471c7374d37809249844658d630f8249446cb805d1a6e34e4822881911fa37e49384d37809209c40598e6722f634dc0a788fd1afe206400d8078a4e359bc735526b872e59ba933c73113a1497e15e8db2a49f36cc911c6771af71f0c3e08d7a841b13dc682420b8416083440352078d3e466a8fcc4b1272547ce32f92a68a971f0c2a54e2b9c5612b42598e269c5738ac2548e40a3bf0c345f951d78cc2393a475c4c30aea07dc47551c19c1238342708e16a3771cd434f8e1aa3371f0c3e086830cb538e633186611c710d7618e950906b9462616e8252a23b013414f830b22393c3e16e8f0e8cff19fc77a51718fc6513a8b1c6e913ad447e2188224a23b1a348eb5119ab6e0a9c1508fb68623110420f836708d20c44452511582ca1b84ab851078dfe383a878c4410c0a4692842c61308aa08fa834c1a52b4e469a431c2dd0546218a831c3972bc1415e02880a0a08b006414e92c49a7f007469f503f80920a7403c5037857e337281ac02b04ad3f669e490d69f9b18143ef862d233235c27e2c4312cd93d062ef85d10aa126fe28184fb137d2a0e3018a829e6b1ba45a94f25a27a18a277fc1a5088e0baa77ac5f90b3643c2751cde924da344273dc3672c2939a61a895a89c07091c7de46bd8d7a1d826bcc427043934ce02d92ae84cf0a34145864f275d021e04382669a0f17dcab34c998bfa39a25abc29f1c052bfe2118e7a95b3111c927497982ee50d2366c0270d99256e21394ce92af0434ae3471f86f63c9220ac71f2a01100e20a80010dce100c17f4787803a3ef2360c44f1a0d13d6015937e870f10941c343f9886e508a05cc4291af1021e04380b907b611d40a184f7028a5ab472480cf01aa050c08084f5020e5afc3b0934512ae1b043c383f892af1a6492283f88d7710d44ad44f599ba15e41fcc435279e4e341cf424388922faa0c7c4231a65021e3108301017210b41d383cf07b611d40a281430202021c1fc8243031d0e2e152829720c5090e12180b9000a1d643ad84f50d761b041c582fb081e105420b943f23ea147c24a8b5689eb16049ac8c9909ea194c32786730c2a1ebca1f87050a3a4f1a0c7c0b90286041ca3e8101028a090c0c7968b09ee125c3b0943f05e216d6a2882132c550e2e176838b2722152e3e0865a89eb19dc9ac43f9817217bc1e78143020e03a41d380050fba16d459e43f18c062cfa1c5c38b05da1f1c20d418fa37e339414882ed0726338c1548db2810f02e40a1810701d20f6c1d380050fba021c56c818f07e1021e043818f87b602e40a28aff028603ec08080e9017e0f3c1d38243000a1f742f7818f092a3bd459e8eff09ea34ec21496b310ad063e2f785811b0e180c2a58b6f1a76215c876884b11c20fe4aef862c822f08cc08b408781720f6c1e78143020e51f40a28aff0eb203a405f83a708ce090c00287dd0e5625e4043869926f212540c789570bde16d457a8335160116d6a79844b088e113c5fb40878b6a3a8c471808710962bd47568a5295ff0f6c1e780b90286041ca3e80fb020203a40a28475074e10b412180050fba2bfc781c4f70ec12bfe3738cdd000246fc56c83f10b023c0cb458aff13e13cc6082814296af07545ab8a309e071604267968a9457180c515862a9c7f) (q (ReplayFast.packedGroup 6 0x398424dc4a9193d05366e380b10f86105c3e08405029a1a6c15b865b0da233c492286750eb20bec24d8d33238217946d58db70162367416e8b49054613842738cf7248e34aa2f2c0b10c96389c6e88e3105ba1794923870a8bcb02c46e88e270bca176c67982a3025a51644b1464b8f821f0c32d865d0a4e192c7238e4f1ca61da472580b11f7a1b5c34787fd10c2139c6b48d2b0546491c67b464b8956129c2708e5b250a34022a8c2df1a39126e6e3814d056e1b443ac89b2829b371c3e18417081a1efc0a6869909ee1d641948728829b1a646c2864b24fa33c492291c1082e103419586990162101417d85e524fa126c02b8d7701d2491c6028fbd029a15446f94c05980a399c2708e34980b02c460285511bba13846e84c059bfa37bc2738d208aa30a5c1868b5a8937105c206832b0162101417d93ab19d6126c2a88e41095633ea2a8c4af094e33da24dcd050aa20b749d4849b1bf915462f085d30aa202c46e58de5061a3012682c5e10ba615445a48bbf27523792675c0b1082e101417d8de12656341472f8e4b274612d45a4464b9b0a02c420b84050bb610342e987bf05824e4c19582fb1b76192c6828e5f1c96399c9d184b50e924ebc5e0464b816238346758dd51bee33ec3258e5a9c1b02c47de8df31c8e0b7418687311c2133ae058873d1c1a33ac6738d01061a0b74708d3af172d383614a80b1096a04b47068dfd1bba0c34348804926e634fa706cd7b0cea13849d54dbb858238447068e1b19de385c25a872f275e32726c2c417081a082c1958da70826103491f83cd1b4236146dd8dc29b0b48fc6c24dbb9b760e948ef53af8d8635ea9d5c0b11c4e37bc7188cf31ba238d4325c2dd0c954ea614b82a319d54e8e0588de105ba399a9c9c75b0c721fba9c8c30d172d4e2608e8b4a83e300bc02981f10141367e22084230be2087c4258d9f29b14dfe28a859b0aa14de60b2821aa4770d6c28691a4a44f115cae14b4b854a0b6c5a54a658f7e1fc2173c24705cd289e06a922693e729944f947998f32289a642c67d2a0d1f1e3e3806898f7003491d4a2798f632142c38a2685230a449bc8e95053a3f529bcc2a9053e3a2a9bac34908e14dae1aa8470a6bf107ca21535b869e56a20dcc1030371280e286835b14054d5e2f88d4d234233629a9c10308be453a9a7c41f08d9379e2838de71bfd4d162fd948ca683107ca764cd98846336299dc5d30bb618f2995ce1b0546341298fc45d0fb12d1e0748b46a63b0d047f251078fbe441a97ac6031bfd441e2269106a5cf114c8964b47968e5532971c0d905f14b6e0d28d26a5a7180c57e52d1905e18a2962c44f1a214b06ad788e2a56b041c19652ad85c20b6c83e52a7813205126f2c0b11baa37442958de4a3f302c47de82dd1c1926f620b91f8931b3ef44c689bca51f02c417c527f8a2605942de888aa3b310bc8ec438d8fc60e3293ac1651eb549ce2179271a80a5842935c4491c1d387e70f895a9e170d2c1238f0aa077180c81d4d1982063462933c4e309c23c0292fc4411cd1494605f813ea49f1fe48065239acd6106a911c43f08dd481e2179402931f3fc44c79004a3f302c417d51f38132050a8ecc3211215475e0b28d06a39b1fbc9ff51bba96a373a357c4290d5d46d60588417080a0bea889c4410846444a8cdc103123d46662f8903aa1df251c87794eca22b108c88a518d8be2108c8784f259e4a57aa8c4c1ad2af139be21b8e6e937f14044df517baae205949f351718b1621544a34e6b88c239aa897d1a108d941a6002942aa08f545c47148dd8be2237281fc16720d140ee314913d12b5215642a86289e53112c7514ea781624d02737c0d9224d39ae38c832e9c7b118ca5f4e39a08e40ec14e8ea69c5f448410e4e1fa27a18ba704c60322e1379e8cc86269b7f0afc1374d9788aa4ec2485c453239920a6485882901e935fe33491889ad30b7418e4d638b9a11ca6a8c68923e5352e21792a49a870b6c7944d378c2e17a2693c605088e38f268cc45f21e5343631986350bd134261ad847099f32134467853499bf10b423c4cd9888611b2603c4e51fed2d86016935a90c719a443143b7876e4b9a36fc6db0dbe0cba532c16702c629924f9cb6114ba05944f9411b80aa4ac203ac11b00e928960228123096e01e2488c6650d65240621893fe91f71d8417e8bc0918b2314571452f8a5e3d642958f648a5f14bc2968ffa91e3154c97c8554918b1ab459b4897a27a189a449c5f90c71214e36d96170de1211e0158480903b18843f74805a606056a3ffcd4b1a860e946b447b7897e45d2325c049025a192a3bfc0490c970a7493340b18c9602c424b919a8c9745d4058439d85421a34096874f1a6d02c6911877f0f6e0e743258db71b5e02c43e187c119ba19f432d869f09c634e2325c7c30f8238c471a867d08571a7c32d439d9b5e10ac05887350ffe38c466e867d0c96349c1ce8e0905b237bc14f812b061a47623ffcdaf09c602c46db8cdd1a311ede3bf8daf016239847178cdd09c634c23bfc77f1b551e3e02b84c308311dfe2708dae8e17139469346eb861a250a352d25d225e46d2325c7c3144914c62708e448a4f1f043df86a5077a1eba26ac1f90b65134e01d870a83d721140f5449b861a2d62215c42b19f236aa23dd43f287910ae92784a9096211ec25280b119ee) (ReplayFast.packedGroup 6 0x16b431f4e5b9cb6417414d908e9cb70a5c152906c9cb311048f48e4291df0d14477947a823f108c2208605231a11bc08f93ac9ca7140c77d4e4f88463f62725c3431c69391e1a38e349c8b10846ae4e41810e330a63bc4430fc631da71cc5a1237115be29b856e9c6b334c07791229c57108c2fb821c9c4f16246944e1b89ee3e6a31bd47f0c6d385e3f38a089c231844a484e0d820a24726fec5a10c7d37ee44985f927ed37e616d8e049bef18148d34df3866e11a26f7c4232af655ca6f2cd3b2b9a51e26f0c6050be211b40c788a5017e43b411b80e9027d377618b830f20a9375e30187ca9bab16443c74325864a08826e8ce391ba2416c14c8ebe9ba30a8c14b8eb09b974464adb8fd505323f026e3c19f23fd36fe3ca90fe92ff18240d3897e9a2720c46894dbb884e586a6dbc34f1ded36ae3d387d4978f1164166832f041e10dc20d837706f22f1c6d3c0d301b600526d0c7190fb5367606380c514fd36668b189869b0b0cbca8383289ae74e8419740df801e002406f4d259a4a08d2698c00f001234c26b4c5f7018a063a6afc43f066e59fa6aec44106864f0c12f4d598bde355628190f09a7f069c2c582ea9a7304148294d3588be040c11d49b388be26ca698c613260603f411e4d2b8e4e1902690c4310bf64f5466a84729a3f187468ed0f32aa635ca682c6010f1d33ee28e81c50afd33de3d3940699e7162c6944ceb8be23532673d533001a4da266ad0850e163662669c60504bd321621180c329ba3ab2602c7e3269d258e3f18962978f0b341949127190a0be25e2c2cd01a60434a3b48298c221fac22b87d68e0f20a43834af18e4e49924e6c4231c5e33624dec1ef272e11b23eac6170fa910360588da7137a367420682a51b6526ce30991f121ea08fa4bfc44112d3569c11a496388860a124a1c1a72ab11c76390871d0cb523ee00e82990092375c13f42f385de0bcc20d4847853a4982385c0b30e1520ce879880987fa08aa3ffc2cd1a3e44b23fec04d24c11e7e337852d108d14c602288088857077c29840758db610aa00cc045003201d23c7c5ed0c551b5e28986010ac91ac630289cd0c511a2e15e93188cd300cc25f848e87571d3c09683aa8c9700c46df45e18f3e4ee22a8c033091914c600e804700f5106609280f4882f22bc48944138df6487c2a9440d8f8619c437843fb809234fa1c0c0b1054a0aa4673420baa4a229a0d0c2b5083105366d38531034200cc9508531034200cc2f0820b029a0ad408d80a504020e02105c0330bb61034b328cd30141053620b840d029a0cac27b8328829b053429881a10ffa104c2f0820b00661b5c3e187bf0aa226cc1fd86fd0d3e1994394872b0c960b746af911d1bf9192e33287bf178e2bc4a3c892d10ba34ec88e8da08aa3192c2a88bc48bc3015c0d04413854a0a5c6fd420b8342015c6e3814d0a62082c0d043818ba61784986420b80661b5c3e085db0ba61efc2f0820b26aa029410086391b66104c334838113664c242bf912b07ae1ed2334cdf3096637da209c5db0bc24bb42bf891684171ff436b8417081a0a5415a820b1c8a39846fd82dd0e920fec27b87611cca0cac9c843fb9c8a39843a4866905ba37ec6ae830b009a04941af8887110a45cc411927904a5082e15a8da10ffa0ad401986d7082e10342098381065226cc98483fb17320c2c6aa84b31ab2082c2ba83cd0ffe2eba1fdc2dd1b6d0e0620b840d09ee1d84195864b0d160e041fd464b8bb6103409c864a8d1715445cb830d1cce392c2728d38834314c40a68dc701621e3c0d086b10d16376416e8e608d6302c467382dd1a011a2e6e3814d0a621e3c0d083630a4f12dc64f4363a3f2391a0d0c78f01620d8c2938fbd1c8e33dc1528665003a1d0c0d0918e8a4f0d8c3c786d719c61d3c25b812d178225fc45a876086c7149c3c780b11bb239147308cff0e9219a409682a3003a094c4328869111220641b1835f08ce00e436b8405091a1a2c6ae805d016635cc072468b8162376400e82a3025a011418580791bf612d448b8e590b361ed2293c78f0a4e391473084e51a61149e3c785510dae02c4293868b0d623352345c74f096e04b434546b18e9e1544058812b0d1612dc2728d008aa302c435885511bb91ac616e82db1a691a2e47d937712fd149e0588fbd1c8e33dc6958669054a1d0c45d81a190c245cc87b88f70342149c34586b0834301240d0478f8dae1f0c4b446d78162105c20282f9222226f2298c14d1b6614c46e38963193e02c47de82a50dae392c39b86891c4e38ac2588cf700ae08043c788bb1a5600b4050813913651e3e0588fbd0cde538236bce270eae1b5c67b878f05b21bda3c7c4b10eae02c47de802b0f861efc8c7886122e6214c37890f711ee0c1433c89431c9e37e429346d78dae02c420b840510651b5e02b84170bb610342f0802d0dae30141948917056a4bb4972878f0afd301601684130bc204e405996cb0141258e24d8daa8ffb02c46ce470b806a43d236bc7bf10a5192e05096652415179615a83288a6336ac0a685e50a62192c345868d09c2149e72985271be514c60a685308c9702c420b840505f6192c2548e2b09623ef48fc8cf700560a948c780570402218487b84e71a56491c0168d55014a374c15a8df28c9702c432584e11f79192e3a1866700560b749a845e59c8e)))) (q (q (ReplayFast.packedGroup 6 0x3f2200cc0f51f9202ac79d8019203e3d9c6e08dc31d3a006c0af8419094a12e49c590170a8214dc95c44199d3a3f6c024901f0552402c0968079102643dc375841882bf03d47e480ab1e76057c81582af21a510ae154900b096e0eaa0afc019203e0aa439b815f103223f49db900a82bf006480f80f51f923d9c80582a9025a057c9c78f8e81eb02ac79d8019203e3d9c01380750cca0a947ed80f51d3a10ac813867b09ae23dc8b988bb231e3c1c16c920d201619a603e902a89af3a7480f82a5082213dc26b442b9d3a01d47ed901f054a009c3a18d7f10d245cc40c88f70822244421586891f1e40ac1dd8326882312dc80540f5a03e0a9407a917311ee19a4813901f09ee1042334c67b0cd103d615288bb231e4cd478340ab815603d425f8e9c81eb02ac25280f51f92006480f82a51ece009c09085310d1a205440c902722e623f433d918f05b2483426bd02b0d121cdc48840ab81ea3f2403a8fdb0032407c7b3802701560c14187902b09ae409c8f28e9d02421a3600c901f01ea3f241528f67004e35fc434881900ea3f6c298815f09723e3c6cd901689af03d47e480751fb6006480f8f67004e02ac187902b0d420c14152867b22223c1c08e88bb10d22064247800900660a4c74e815f07763e3a055c0ab1d3a048426b902722223c1c9c484f58e9e402a26bc2a50e86093e6bf82dd13c902ae1528033049e3c1c88890270e8635fc16e8865111202ac1af44119aa240aa127d3890e864a8481340f59ece03d400d824e81eb03d4127c7b71d3903d600c901f1ece0aa407a81df1f1e4e3c7ed88cb10e62064512900a81eb0aa48ba84a5019b0eac80540199ece104479d8fed00323f6c03a84d68033230c74e8121008a4a0401f80391f923c1c15182db015a006407a8305056e346a00cc0ad00362094413882122e6205c066824f02c60062208c05d0822135e7e4803f807e4a02208d00b04a63f6c2089017056e4db2208c2531fb610447f684bd09ae3a7415c80330145135e151812d096a0adc4b54411a526051401c928087f7052441d42539fda01d61298e9d00ea3ff4461901f20161d3c1fd8f3b09ee40ac1868411023204e45a58f06882301d47fe82531d3a0fec79d84f72056402c461901f006612fc02b841111fe12cc80b43fb84a63a7403a8ffd1186407c805874f097e0a5c18588cb271204944388f07111244441af82dd204d01d680580751e76106403a8f3b04a63a7414b86910e7a0fec2718f07005a04e48f343fb8e7a0fec03a8f3b04a63a7414b84a50952129c80f90170d3238fc7c7804f13a20b6416d92471e0d0fee03a8f3b04a63a7414b8119201604ac783802d09ea01d479d886121ee0fec20cc4f720550fee80580751e76094c74e82970d220c349ad926104f6129c02783a1202e23ac7c7407580ea02ae092900a80eb094c74e83fb1e0e00b4026830b00ae0a5c8058b57203e1a6426284d70d1a0c7443088651046222420c835f01561cac3a490270ce21c2403a871f00291a361298e9d098a1a6416e94f9204d135e1298e9d098a015c34c900b009a03a414b902b1aee1cf426b89d105b20b7481386710df10fee271900a84a7094c7fe93630d1a407c1298ffd00920a5c805812d07f6365481584e105b24a74813468d84a63ff4337801d096209f61ce900a84a7012414b827d203e1a341299261119640ac46cc4f71e75094e00e886f21ee45cc12988bb1afe129442fcf072222409a13ec01d00920a5c25e885f11b23cec1858531102a204c8b990f71afe09f4813864322224d9478348d989ee402c1fd902a90bf12f433a869900920a5c42f8f3b09ee402c815812d096a498480b887311b238fc40c8f6702be3e3a42fc85f202e12d4805485f824212f433a8699003a0a5c46c8e3f1ece3e3c0af81df102a217c8b9902b24ee35fc3aa9026a6c712ac8054253803a1994409886111ea01e412983530d654d6e14b83fb1d3a1cf43488119024a04ac79d8f07005a23fc7fe91e7a66e407c160886691ff015c46184bf203e028433288db03ea013c7c743fb825a0fec8f3884680fb1cdc344812d096e23fc359804711fa3e3c40c870b00fa3d9c0ee81e5257615d480b47fd852a0ac417a8fed1fb6491c3fe8f3aa6ab07940f18f670e163e3a9a8c4e11ff94d0e1eb87b0901308f411d85cd10114cae1cb9362a633003400481d697070eec1d8815a96cb084ca1f840293fb2d945368b83170227f44ad913d19e5496e30b925aa55b4ab4788530d883e534290fc337243d0c66222831887f3351c1fc46d78b061b5a179c0b105e54bd62fa9378a21b084488650458092411292dc1c124b5388e3028e22a5db02c49a152e38fbe4bd2423c049108d33ee30c8cfa9b4311846d052858bf24dfa08dc2b5023540d633790348c9719dc3254dd981623762172c42505c949e622c9670a4cb474ca9750eb88c243aa90fc43f29250c6619e83188aef45e42bb4ccf8e1e333a8ffc45d2c6d38860118e20872702c41c951f98c2e33dc3eb51df86f21de28e0c5090a1a2dd28b1c44126b544be19c8e34a25744bc315511987fa335a87fc461083541762fd9416a0b710dc9714ff986ce47fa7ecc4592ce93cde69d830f28f13cbe1a091009d7f401c7fc84e120453ac61b396589d5b2d1caa68f37061a3cba733c13905f139962fb818e9cbf) (q (ReplayFast.packedGroup 6 0x3f4497692cb006e080c0a281d1127501268008e911eb607944fb92cf040601249c78fd080f30af46d6935d274a01e47e88063227e4abc9768459006e4b2c1d883971b92080c1f582f3226501e68008ff126ba3a4425793a51eb601247f0829d259e1784409864321ee374c4238f3309ee401a012c14900961fea00ec04b015a200a00cc07b203e00647fe801d0952402a00ecfed00fa009474e80191ffa007c00e88fd103214c479d80cd1fb601ec80f86632016138c27b86691e0d01166b1823e803b01ec80f84f5003a405c03e807b203e00647fe92c72056009474e801f201604b40228079102a205c8a0889b06da148c287862124a607742154045808a236200ec07b0032009400e8581099d033600c8ffd004a3a7400f807b203e198c13e4075871e1dc2012d00b019a409c7f680251fb601d47e4807b203e00647fe84e316ae3c1c79d82f5248d009600c8ffd201600942709026804b01ec80f8fed003a0094805874f0986405c344902b00fa00647fe86631b82370c35b88f7228245cc6ed84e31ece3c1c07a8fc900560c7412a88c105b20dfc291807f064103d61588cdc804b3fb403d901f09ea007426180191ffa01f403d901f004a198c359900b09c63c1c47b914111f222248b98fed003a405c3528ddb205e3d9c1598fc904aa4cdc1bf8f3b024a07ec18e82d9005a4bbc070809b1a360c145318360804b00647fe802500563c1c7e482b119ba057c813407d80fa3a7403d901f04a6033481380f51fb6015414a8dc10cfa00c43538ea681eb01ec07a901e82bf138480540cda01600649a8401d819a3a7400e807d80f6057c80f401d80f6407c03e86b7003a402a03ec0191ffa033474e801f00f6407c33188fd10320a84783900b144a3cec27b902b1fda0e7403e8fda84a73f241528fec819b094c0668fdb00aa0a84783802d0341094e12980cd056a3f6a129cfed202e094c0668fdb122e1574a86805500323ff403d901f0cc644fc68d83a1014a028c0e095ef07a6041c7c7857f1e76012c28e88b3002a3d9c9de895684a701ec80f80191ffa00b401780311e0e3d9c7e4852d1bf1048e1bb9480819b01ec80f80cd01eb0a7c7f640cd84a63f247f680191ffa0c1c79d812301ea0332183c0191ffa01ec80f8b572015048e1298fc90246409c7f6807b203e00647fe84f720564b1c47a90f70ffa0332091c2531f9200647fe84e71e0e0aec07ac07b203e00647fe8eeb0272402c7f68b571e75037637b9026815707dc673407b81ba3f6c055900b00f63a7400c8ffd09c2138c81390371e0d01ee00c8ffd26c603747ed812300323ff406e8fdb00f60c547b383271f920af407a80490bc2199c1834327809219bc14c85e0862b03747ed937b01550c1e991902681eb03747ed80f502470a747f640f5a05601ec06e8fdb009203d47e4937b1ece4b3c40990f7024501ee06e8fdb01560c1c7c780dd1fb6012400c8ffd003e4dec15e8f6703be3fb414e807b102a204c8a090f7164a211c817902b20c64c8c78384e7204d0c1e91f9016856700647fe8ddb09c2138c7b39027060e3c1a091c8471fd903d620c80dd856e0372066c0cd2015037607a900b01ba402c74e812d1fd9037607a8e9d23263e3c02380191ffa12ac15980dd1ece00a434d8077102a4504592902f248a048c78390631f921e7c2609016856703d474e80dd1ece077c8c98f8e81eb03d478382a1a016048e00c84e31ff903d601680f50272219a07ac02d00aa4abc34d952b08b2037407a84c5262a3bca07ac02d0d3654ac02a93cc81bb0a842ae80dd25f63a7206ed00b00323ff406e8fc909c2138c81382b31e0d037607a900b23263e3c02380191ffa12ac34d8dc11b86138c783803502463cec6999333063e3fb41db812d0446365416c8de301b9048e00c8ffd0956007c34d812300f2365440b82d911361384813867119e24a74819902b0e72143c3128315202d0a8668d82a11d3a131408d42a1a01600647fe937b1f9219bc8c98f8f0d3637046e1804709560a8479d9333063e3fb41db82a31c4204b46ca8f0705b202cc01a822301c90a86805806501d2048c1508fed02860a8c24a896e854303d4805812301d200647fe84ab00ca050c4b540cd89c63c1a00ec74f1fd9006600c8e9d118612fc00e901e80330064066901f007a4a0207ac2a31fd9033606680f51fb50336066881911fa0a8400e84a500320c0c8178661277d0336055801d094a3fb48228f0700320e5413890270cbe00742528fed0e86447479d82a12736152480b9355019903d60318fed003a402c07a84bb202e1a9c25282a90756006401e81e31f1e053c6d483bb002a486414993a1299503d600e900b0976405c35384a50032057c7f683ab03c603d20afc2a91fd903d67c78da9077613cc90c832721e502ae1298fc8803b057c00c90fb205e198400e8fc9271603d42a482bb055e405c7f68e9d1fb612e402493bf11b623d481590f71196236200ec01904a63f6c9c18411056a3a7400e8fed015600646e08dc3202e134c7c7804703c6381c431885e89a700f40a78da903e6017c1dd81d7002a186440084d90a7d02ae2088419056a02aa208c4d31d3a10440af8b7689a7006408d841984a63f6a0afc019052a03d47e482a705363a7408d8fda81eb1a0c269401980323fb2055c4111d39006600c80f50f6e) (ReplayFast.packedGroup 6 0x6d27fecda7045932be51f8591195d20de38d962e8ff718ac47688af269e311228ec7fb106d072e66681cb208a3ff42f795511c92181431090370c562384929851ca06f08bc2c090369ffb17bc21b90e70c2a181431090331ffa18ac83188e09ffb185411785811b123ff2873c5fd24060634871c4730942064a831d2531b1141162f781cb1cda10dc11486210fe641142d2848d1ffe412664f847d19594116736822f206f14747fec8e10a0613ca28ec6151b12173c28e84a11ff940ce21b85cf0a3a10ac23980db033140be31689f711c13f6e9a08be68397072c59e408780ca021a0e5cfdb039640aea6383e4a03f107c5854fdb9fb62cf280bd43125c2489a805c4fb233d1c66166861708c21c646d095190f421e9c9be945100f6333a0dac1b500293ff600a80d308553fb617c82fd0ce24f8a6cfca410fbe28ea0e5c8fd2aa2557c90e81cb299a47bc6cf4fdb9cda3f26a5f8407298206ec0859575104652027c9d4bf080e06ec4bc955e902318144088cd2987728d44ad8c3a9f1f004400481989ecf28dc2c88ca68433058c10c424da29a2ff2125c24b049a386a79dc16703d10ba606386e905d13cde03681ec9e0f017c6c84ef9a342134a20bc41f082d3bce22c945c9c431f9c38b922d0eca58c436385e08bb30b3471043c387861dd4ae4404588be0b3421b8e6d008a17649d093032aca43ca022c1b102e60112753c427043d3a762d48892821f110c0874e6d886e597a402c0d30b9e2014aba4e5b8fd2522a72cc6051661388639390eb25cd386e403864c9c0f11848344dffa4da530a34dc71b0ec61a6c3b24df98dd2487a0ebc1d724ca053c8ea4de38f82460a6edc25921d1372622184411669219e2fd88669b8710dc297498f89821d9234dc6e7000219c421782cd0c824b9c37682b70d364ccc32d87c1076d09f613e898e9b8301bcb234da988ba1f9ca154d95a73e20048ea4d73886a14ba391c2cd08be08443df861f1b421c64391841b225a1dd41e187b2821f10fc60a4109859a10dc22f82111c5a495cab58711065e35cc08781091b2a50226cfc4d92ac5366e1a784a89b2b174c35d4d91a81221440eb4c3986ce506a5a6c5b120012b1661c895b158904ae1968bad05022d3208fcd9f023e047409586e49ac705748fd4d5181d234aa689ca310b623f8a09ac0ef089601b419f813499cf0694630428ba8fa0a2c02f92de8a5f17ec9ea8473006a116c29780b323e10816a288204986359148d34c078b6240625bbc443068a439c6ff4b738fd630b21d1c44f0f72082487689230746226201dc26927d600ea5abc2cd08b221447609257236a0a24a284b4b8fda2402129cd3b04a629d2592d0471af9094e12990d69567113c73245178aae145caf24a63944e5442516c45d0f5623fa512c097027d286e2c0965689d713ac42749f78a2a59324f2c423035a182469249e388ba1e8c3ed49c18882063a4d9c7ab1b4123fe30d88fe82db181c0b6496f9c360eba4b5c22907fa52fa4abd119045124ee059820329d200b400a4931830227d4a3a8a27037e0204101491189da5462483c4570fd2451a47fc7d70fb61c5c3fc48fd8a3a07140bc8f92837b06cc0de8a269013202447dc0fd260123de22a950291eb245c89445d988be4e8411d454191d6116c2fe823b21e6070c2ec8a270a822362475c0fd2979236e3ee904c91b3455494c48cb8862115468e48c180ae2dcc8e448bd8fc611b245dc275075922ce3f5863e913f247c27b8e6c80fb183403e4873891e4a12433c43721c6034c23980db136521960cf8d38902b1f141d0881490c71ec400c485f891a122c0048b728b97172c29a48278066209602b80a0904705ccaba482182ce26f240dc7f10c7d205e2fd843721c61c2c23948158f621e5400c44eb913e13aa401c7ed2c211ff630985fb0c791ede2fd8638827b026409e479f8fd618ea3c0c765099a050a3b8c3a511f51c2630d95148dd7330c35bcc910d4b1f8c66646a185da0e4a346c4430f720b1c2108d12840b0b341ff837705f6081489346838bfa45542ac4669a1da248c79b4667818a097c0778347224519861a287e52319197e2698643a27a58822f0c05d121d1506513904901790ace4e092ac84fb09f4159453f82e6289a298c0352c4e0652297c61309eb072411f44f38c5a180c3028b3e89af0d0c8d244d38bde4b4a254c42118ed122633886ce832700540c9819901a659b2215c43704550cce203833288331434a5b4411882210644f1816b145910660b18167156510465488a1b02ca30c213cc30b009a09e21c1c3830f0209521fdc04f24d10f1e397874121150f06112822707fa173411f43b1804e0fea1d5c41f18ed0e5e36394e2871f3cb42d9436d9eae0e0c7f543278bf216ca190c00514110c56a4e831520d60a647704315854e0a6c7574307883e3962159d2671df10a8606589071b9d09f64c79267180d094e0a4815f80420072092ce5b1f9503d61b38830819b16b48dc407d8a2a166c2bf407b84ba38a201dcd910076155a03cc53f0912537a031d15322bd0126131938c807f0f1c1e0841a80370af49ae8e910cee3f849b8900126f63d6c0f2801b00c601740308fd1135e050c101829d1261006e9ae8e9126f63d6c00d867726e240040f28fe11b5a00fc7f880790aae14bc257900924ba22f440d8049053a))) (q (ReplayFast.packedGroup 6 0x333c13290e8a03f2f94606816b15113f6e2138aae9e4b006c3ee86210dd6199430b948b19221f746218c1b083e1c645048b3c9c6f17c42c78f2487130d9c0b183889b5712e42568ec296df1654358471988820d0c38c49c3823e32424d9c9b30fca1f8c66547218e4236aa332c665192126ce64987df191d1c668f48cd28ccb006c08fc7e5198d006e08f89b70036463a128c6fd1c6d072e395837f05b20a5412c86c706be3f2c81088870cca09420dfc617291506260c48ffe803718843f9801b0c4200143fc4189a2e640d208fc9db0036047c8cf81bf0c2a10cc38b800520d236aca8c92190faa101c3d08ccf04ca1e141cf818907d1047e4d9801b0866270c5b78719023e072a5b7c1cb16de26cc3d2c6211a79047e3d285f1023e3d069698b409cf3110c21e8b189367270c0e585f1023e108c4d9875d16012d7e31081709387270c8ad8e790396006c4d994c708463b6c2378355068617c4606850312da44f45af4e7993860c8400d4b5f8c5a18bc301859114320f7c5af49c3a29a270a5b7ccc70a1a0d6c21185f118ee333257ec43f18391e963d288e29387531c0e58423136647e4237843d087e2fca4d9c1cb114e1e9642594f08eeb12543ba41cb83962b4a3bacab70b1e2afa3aec343244517fe30b89b285ab17c408f41bf8c42018a00dc495003626dc16a86210bfe06fc5b742d580361d742ff8b6f163e18142c085ef0a0618b416a88e113ee2bf464a42d5963e300430291e50c59006e4ed862116de17fc00d81bf8a06403480087f30b3e489a00dc01b0b021d742ff85ef037e2d3c4ef895d05aa40ba0dfc6210036018e3f9918e803717fc3ba81cb16de548438b875d07c6006c3d087a70f49006e57e8581138617bc38483fd0812018c074957705f245d416a801a80c71c2420483fd0c2a49640df95210e2e145427c963109b206d40318553007245d417c477596de2bf42f7877495fb548438b8615059a368423087a10f4e4df43d2cccf28a23f6a3bac1cb16de54841f287170eba17fc28187750f421e9c6679451203d1dd6a9087170b02185492c87090eea0ff420480e92aee0be48ba801b8dca006c7f89003095a2c9a3bac1bf0a2a185427c963109b206d40318553006600e43cb475d99221dd488185ff0a2a17bc815859f24621d743c890448eeb276c2c0875da20617fc28a8b6f039618843f9902b2462127c2508775039a1e9408584f7199e51448a9875d2b0657b23bac4a1093e1454918879122b62bf4b0487af0eea25e489187631e82042c90e91530122155c01c8e79243d3d0630a91ad09f20ff42048d751e81448e27b94c0a2072dbc38b8f9b0f4e1e8466795212246407e1f18fdb8d861d8255cc343234517fe4ed85ff231d1ed6b1f8ad28bff276c31081cb0bfe2dbc3f984952a421bec3da8ab92d7a47ea55ccab92282142431788e111da407c87688af0c0a097c7ed47b5aa421c5c30a82cd1b4211843d087a726fa333ca28825d0d8648ba2ffcb6f0c421fcc38b87b5039617fc108891f2db23e6a55cd10f220611b4453884b157130ce281881095fb17bc6198603289e24b44518afc98673b6c6b48a8d153629b4553827526192ae655c9621186548be17e939f0d0910460cb8f5d20021424208520d80664a828f3c4ed270d46864a595eb133d460e9c582fca1ff0ff499e50eb842656aa871c033007a080a5b7c49516dd42ee2868b369ffb1fe48d44df58f7e0b3487f4b6f8c4226fc92741cb8396276a488c9bf20011da621b8472875318141d44383a17a42ec7ba90990a6619ac3b4838286f70deca40449d8c2e24420f7c06503dd072e0e58617086e2dbc2fe818d21c6167c6fa8183245e43ac241822d01a606d492c9221093a3ff2871cb6f0bfa063421b8e492406438a5b7c1cb086e460c5b785ef234238f438c91e7092a5af42819141241a18b43028b26a3cf072c8d0818116de10dc8f351a183962dbc8d09227aa420f928d0cb6f2342072a8a0c58f19592dbe0e5862116de38f469e85ef244e140c8a091f9167a1b9487880ef083e2f9a8a0cb6f0c421fe40e58d3d1c7a17bc913850307be45048415227963e140c302862d11c243b46698c00a2830d541ad8b8496df460cb5c81cb0c42489c5b786050bde140c3168d3d11da22bc8a05227a3065ae40e586210ff245448fc921f8a06420a8fcc35b23f1407e47688af160210fc1a1901f08dd47ee60096af23cb23848768cd3163d073e0e781c70029460e8c181cb086e479464891fb0e325abc906c8ed115e11c41a1920ca4331c5c8a58dab0f42514466786c30ebd48367ed8b00a3f7072c50186211a7a140c31788ed115e11c48fcc343183147968f28181039610dc8cf91e7800a1c5c834914b1b56101c3d08ccf04ca560c1cf51e58396467c8d0c0050e2e41a4a90914b1b5610243d083e928a2376a8cfc6210ff2463e281900ca30732440e591512d8645062388343183544a68698e00a247118c37686ef19ee47e43ab8f9aa23b110c47688af117944666d3842aa1d743ac6fa4ffd886e06044fa8ffca1f7173c9b050eba5f248ba822c9dd12c626da0e5c1cb13b538061b883cc980b110c60245779c0215da121c443089a090a09bc62f105e04da05ec5d101791de616690448a37146c3bc5063a4a6595a822c4372a4d135e20f84d6a06f107c48941b5837e) (q (ReplayFast.packedGroup 6 0x6c1808fdb13be17bcb4c8bff130d0c063108a2d039a0c044ed41cd9f5a04140e68f4d0bde59e476d8c1f0c0618b447688af19b2367c0c58a8aa077357c56b4f4dacf217bc7d681050c421fcc7a69083061e0e3466650339e9641fc185914920c93eb66008fad0bde188408281cd2cf21fcc649844d1c1e3d348a4831720cd3f6ea638300864b0b1c1924fada98e0c044db4e419b9e37a45cf4e2997362fd470cc4211225367e9a78be698ef0cf42384bb9887e2ee25ffc33718ed2ee619b95a891fb108c489433b8dd20cea404d43f0281062e30c88fd0316035406788fb299a08f20c5c61911fa062c40494cd11f602f2192c429040e0d9c192418b886a062c112433b86761d4a254c0e31df50c0600d8301177212a45dd8bff0c421bac6008a091c462c7a5ffc301201912a600d8bff2d2617bc5ed84a919992ffe5dc8301003628245ed8c1b1c462cf25dcc01b17fe2e445dc4bff803626545dcc30113863fba5c8cbb917fe0d4c5c84bb9868e0ce45dc4b97887e56a45ed40bda1e6102405e8832932b0d6c4ca834f172d0c0631091c506020f926a2d6951fb62e92695c9af2a8646c21aec2cd06b932ce00093b508052dd6874829085370a6c7de429fa0063f4414f8fe09073141c8834047808e077c70c47718f86571200dc01b13b5071634987708037006c0e2941f02691f1e154829d20d916d66a282cd055e0a0c41c8e290b6a369a1c0c38119dd1e6e76c8fad03be3dda2b3c7432185146e0778f32826b125409a81c5003632cc873842f08f211543cd41358a06071465981350d2a071400d842f08f211446599149026a159c3e3851b16e932ce24a8503003607141f0842f08f2115459e85ef147a306c42a8bc78b2a327a5accc451c3e2b5234ac7650ec619c424a849f0d9d0e2e36d86950eaa1ca214dc38b0535207633c839e8f9b26345c5413589ee04d23e0cad3188640ec666464b884e45ea09ac135135e146e24a8b58826b04d41f0801a826b04d44d7851b23610a6e82a829b20f5146e06f802d0a35136e2288de2826b04d424a80a7135d04d609a89af01b6136c008851b892a028226dc4a11b4d04d600d81c5026a136c28d87550f2e0bf4a82864a8a374134ac38b3d07aa1c4c3b394510dde1e5c15d86fd085e0be420783db0a361e443b6850305f20b3c3cb87c1031a17f440e822d091e02248aa47c18c0a17bc3e088550c52285c47090331246113c3e647c1947a1644656451b8f82146c65986fa905f12543644135905e006c0e2904d02692d562179676905f20bc00d81c5209a136c1ea885316aa46d459e8d9f178e32ce276964a978f140c30285ef195a1644314885511c22fccaab8c1c96ab0714417850310a62d5415d8cb296ab006c21781c524e120be0e2963b0035207628a84a10d051f1e2f7850316a904d65c58b3d0a06181451e813518350d7614382050f8e106a0e2c1c500360f5c1ae41c5803607141ae862107c2207438d913f25cd20761f085d90fdd1ad64858287178d0de602c916086bb125400d81c509b61f740a6835d059a10bc93c83b709ee4b9a1aec1c50036114c21784670c420de438d92e70a060d748a08e4107cd0d7639582cd060a0b6414a82af1c5235d47f08fbd06ba3fc21bcc6b5103908161bc828904091ad600d81c508a60b3421787bf2c1e1fa469592bf0e4e176408987a125ce0f6c15782b51c5220e43738001083659ac9e2800d23ee20bc4f884950c4226fc2db86b487270e4c17c50e9acc646fa69bc7bf1a6d37de1ac833f182d2d565c68b85220e2d6a56dcadb1bee2d52702c6712be12fde30b951896eb3a447f0829d1fa12b7e1a38b84838b12542818621003607145ba90e715be1fbc72087dd03a23a447f08bf71c0a482c14e805b1fa12fde6c594c707cd2b7e00d81c516ea439c0e28b751b1e006c3f486d115be0a448e04adf838a2dd46c7801b0fd21b443ee81d120060a4405f85ef113e2fdc56f4d8fa1a6363a369c6530da5391e39b900696eb07144d78b59a36200b402b80a295bf2dd45ac8e4715bd439ea9c8d8b014d38162f78b5b10222b8a5fbc8c510222d6a417d2031b4d04c6317882f026110465808eff17ed048e0e38122838b38140e284110b3a006c1f090e72a6e1e6e3cd81d0a1cf46c44d78f39805a2092702c1c5003611d430c8575047d048679c8feb02423a6a517cc6b167a3bfc51e4411803607141f08621092a16da0e2c4950822006c873847521d2148c00d83e10a06400451781c523ee440a517cfe1052a0b6412d8e048823439c00d83db07c21254208918f2d9a14245174e059f7a467c1608033200638147f8519f83a23a4401c8ff11bbf12bc6ef50e987c243a212ec25d0585071630a823f038a4872873c495003610bc1ed83e121ce006c1f08503231f5b5c80042ffabf20bfa488c03319f91ad64888ff11eb61ad474841478c9e051a8a0c2cd2ade028c0189530a27b44f4902513388a60b3421791330f4e1b7c378513da17242dc39b90c0a1731cc43a190b890d7084c4355123a7ca0bf2719c6dd1c65440ea9b81d0a1d326bc8d8904581be550a819cbf718622fa2817c06d2b6d2156302885519a50e061c08cfea0573adc755829f1da13c96250920a8f4f0bfc33e82f88ccb1454819401b93b6006c3328f250fba1884375914b28561e843d3840928a2) (ReplayFast.packedGroup 6 0x22541ed83ad04ea2e2a51dc605188630c46354a0d885a4a924f6c60518da2b54aed91a6905713ec5b747df8fbe331a357c43101b2416ca10911e8b2316549688dc0826b021c3ee81cd026a413409a8087039a15743ee8b3d147a08242c88bdb228e1144635951f10ae170462183db1716452419a91008b8311343dc96728b2310c446080d9228e1144112814518d605740329650826b164409a85c10232038c72945c1818e031453d4591947a276c0e683a7167a1134269c7c51e9a467c3e086b1079e06946354087a33e021a0d0d57f1999021e60d85ef039a068404389db1022134c19c80c70d5e27b459e8619119656340748133105620b444e88e70c5a170427486e91476164465549ed818e0ce42f788110c5e52cc0748d9711ce20b424a89ec8d5f068404384d3198e1abc56944d380362f6a043c087183512a69078224826318bc471884b11e5021e0d0801b039a1854abf8b47010e150c0988caf119612a2098c6150bde134c471884b092a5b5c46581311419021e0439000968f06842f78b470a8620444f5c49513d52d1e0d0801b0bde18bc473882d168e204424a8af513db0ce406389ed1b822ca2043c1cd0c2a06843108581010e2fd4465925297eb006c4ed862f11c62f8e425859d8bde2f6c098d4ab15a5021e04381cd0862068400d862124a6083c30a85fd0b3a11cc9a4814d09b23cb2043c5810c5e238c42581cd2afe068400d85ef01c62d1c40892271306113470783cf17c614f47848087026114f6063853c97c70c5c8a48fd0968f06844ed4adb874e2cf2543cbe312b62a1a4f7c5ef142d068624a81a0853f48644f741a1a01a0a7c2f781cd0fd206846c386030c5a238456d83a713d52b6e6c396d70b0227da0d0c1a1039a2d1c56d83a716012b6e0e6829f03422d1c3f48adb074e2cfa56dc5ef089a28ac37e8ada968f17bc5a38a17942e3bfc5fa4b478bde112c593c3a9060340cc37e830095cb290477f8c6e86132a9c77f89e8860303a41808fe08343073414f87e90bde531c0d085812dae5b3c6c385150c061134707862d0dfa238418489eb964e16544f54309a1da34ec6c4950d168d06860e694c7053e1fa42f781a107aa0c2459f844d14561bf4572430987aa112c18483a895cb346c91843099a36482c7f041a1839a0a7c3f48309183a18bca6383cf16020f54470892321da1cac08c84671a7635c4a3c95d101d2012c34790011fc205040a180d501b248ac0d08fbd1fa20a5c8e84309839a0f3c5f3429fa01a0c2457286d12d16346c14f4ae5839a0e9c18496d70a2a5b3c2c086210fde185c2f78ae50f9e15fc0cf8bf718ae16544f58d27143d315e5938d2718ad2fde1ea81cc95cb1fbc5fb8adba29248c23b8cf4b1bba3d141868f428613073431087ef029a0c241078771200216dc2fe91e68ee310c422b861717ee1f6c80085b71c9216dc10785fd2d0e480c8fd87712cba3672184c1cd074e3ccc368862f0c421fbc0e69165202e17bc14f8fd11fc22b9456d830906160ea256dc8e121da2b6c50b51658da217bc1e78be71a360a7c7e88fe115ca0c2418594f29e67073431087ef245e2f9c8b286fd09ee0f547f08f3306030c2c180516588ae185c5fb84a122ca48c67f09007061a3f42917c3db0399489e4f68e1f9616387c52a52238dd22bda5f3ca171512387c5f34d9d89b24e52254cd9d0951487e27d85011939486652b8e1f16192ece5538dcf1765482e1858fd093072be46e78a56929325246e78982a40b2bcc6e78a509b3b36744a780cb1311419607191b09e9741fc832830b1e95271628189c49723140c97542e986a60ba245ec4431179280e3f28a0296ef1f845bb48ef8fc223ba4f2c44713c9298e0068a62904705fc4114995972204644ca50b98e9242e28fdc20f2c950e2621383888d371fb434d4d058b06341240ac55d1029068602a81a09b7f11246df51e98fc64d5a8f2c9c3198504d608c81349cf3110473c51c58bf60332460c01b197512fe25f88c0904f12fc41351c1859a2fb215fc2bf26b945c61ed86fa87270b342298403085e0e4a692c4411a4936fe0d48dbe9077009c41d49f383ba27ca25bc60922e10e7625b839ca35b1a3c94341cd839a467e27d8d9ea31f10fc2208b00a28310fc22184411609440e21f8443133543a62f890e7884644aa50dc605124e215c4718d7128f2574469d862b0f221bf40cf80e9143528b65908eff18a1073660d8a2d039a188464886eb147a2cf43ee91a9087e31ac2f78fdb834a1ac47a6c5951b3f125464f4a2d945a306a591c35708e128b62f78a2d039a188459186030c5a23843f98f4d16792c8e591843f1fb628b40e68b3f0c0a18b447088ed21da22bc8d38c77269e31bc5c783d1188d2c8e2f78d9f039a28b4591862d11c2324c3348fe0a0cf048c5134fdb8bde073451689eb0c0a188431688e114821fcc7a6c669210528b67a68fdb0c0a419c2f7862d11c243b450a8d2f0c4228b45fa50678bde3d347ed86050c5a23848768a3d1a5e439ca9086050c5a23848768d2f21ce419c37250e78c421fe4836d1a918d5419e38b903381d245246ee90329fb7073459e4fad868a2cda7a6c621145a367c514c5ef1451367e0e68b1e9453181431688e121da28a45ffd1a7189d0c060a19007265a3f420e6c621039a1bac3ee8a091385073660d8fad039a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20b4471889d0245196630291a7010e11842ff8a2908824d3c8b190691739134e30285ef04a2140c31688e7101a20b4471889d023a021c2698123010e046c00d811d04a218142f785030c5a238487691a70a87583c5d744d38c2e396c1f8c5ef0c0a140c316960f1bb9094608d89da8247031c374835309d204cc3a984d104a1047608d85ef02462cf447688af0236006c08e83f10a06277428186592d3222f21f8c621023a0c7e3f9900c823b047408d8ccd0862021c22988e121da248c00d86212ba235c4b11819f0f220b4c18f925321f64d2218fc4532c460b4c218801b0bfa4d2208ec11b0bde0474091c1230c0a3d045a741238bde18ac31685030a85047608d801b11c6212c72888ed115e2384876811b0036038c3028123063e110411b86212d2a1fcc2378f09023a276a18fc11b0246238c425801b2d49048e666811b0036021c22988e12c46248c8768de5063e41944ed411b810e188408d81230fba0fc40df91e487e3048c08d86b686cb0b3482d436188b2083c21b82cd01b2449c3d38de328a21c44a64412382462cf21aec443167d062607c80ff0029048e3028361024635f466341238246181447090ed234e31aa091c3611b3a021c08d818906c2048a140c28122d62fb2091c8e10c421fe48d48123199902c6058835c86c30d84043836508c217fc83483f086cb0d8430281890236021c34283651b0e2fd44704365810e046c0c483610d0a18142f783650c560fc472484d287e311043028c4318d6107c8f543658d0a1884220860511c223b48768923115e469c3188de5269e067c61083f102220d94513828307d11a1631087f30d0a333239bc459041e10dc16680d91cde378c3d38d848d0b11043108123114a4d3c62183d11b810d86302811b010e0d842ff868511c243b45ff46858c0a17bc3158595092a31d21b0c18902360d821f8c9231ae21e44a3c86fd21da57440cf8d3b01d2418a091c9231ae21e44a3c86fd21da57440cf8d3b01d2379422c83f1050e0a04b1194cb07d610049e78123144e08b487d85b7098604fa1f8c4590bfa43b449196231bca1004169828722aa419c1164361810e324c2f786210fe6113c39581190c423fbc1b08e492d7253cc80c8a2b01d216dc37e878086c30c141f283eb07420a5414083611fba221487b827904f61a4c6f541cba4be29ca0c4c11b010e06240e587dd185a26ca0e5c18902361cdc1f881cb0d0a1fdc42588a7114229345228a4b14a210f473448a1963e23f458a47f7a40a14044f5862e8397072c6ce43f18e6e062408d80870fee583c1f888e311da212c4578983240a09b42218e6915e91fde043960f0fed221e538925f15291fde39b811b0c4206243fb8d9d0dee40a44438acf14f9221e47688af11c6212c57f8dcf29da2ef239bc11b0312021c450873716790fc61f888868e6f511c30286210fee36741f488e121da248c8d38c6f1fde3794a3c82b720421cdc63448a1810e046c310951303123ff43fb8dc510a20fac1668fd8910f35f459b41898c42046c04381890fba06fc375468591c6212c72841898312021c083861528b210560a0814309b222820c4c087288e105408d8087023218843f983e51b820b3471681891bb61fcc376861719ee36820e5c60511c2365c8768aad1a5e2a8a0c4cfef06fe0a54395830505b20b3412c843303960d7c6ed8fcb1aea06244434415810e041c38d814302821254a5484a1070f00b4052425b820e569208dc3870236096c0438453228e18843f7841507b6041c89f8330882b021c1c3811b04b6188422991470fde28ec0c986f707ce1bec08392bf0662105467b8495055e0adc15a8685273e04ea12dc08708a6451c12d80868d5f01940a1419388a6451c0c987ee84b718847a141938862083c16680d9072637d482d86af2266447c0a8825b01fe064a7a1d60f0fdd3cce1e783d51e470b34357411b810e0e1c083871b2c6212540a1832d02364c5a2dac2cd07261abc2299147086239bc2da875725cd37c62188fc52406289a1c9c0d9072528ee2188e491f8a480c1f38df1144d134e24a96cc870f2cf41c3808709a628ea6eec8e121da469c6344d9791c2238c876884b234e373c5d74a3b8fba114c3ef8ccd0c2e46a43eb879114761f74a3544d389a6365a5d9c8e111c643b442591a71765365e6cb8ccc9b831c6c34a4c579bd2373c5d144d3889e17bc2694387870e2cf2446c5ef166e2c54280926b0dfa504a1c3cc5715a50b96446887b159a29ec54b8a690dd20d34172838698af315c0438dc11bba18145ed8e55964a331a6eec087288e33326e0c60508a617bc6ce88e111c643b4b11884b234e0b346f48dcf17460f3c5d74d9d8c0a17bc3168495243d361e2f7862b092a361a612c8e111c643b442591a71bd230926cbc6171cb532be05f839298af021c43f8453020e1c6ca658adb8282050c450c02d01c921fe22982cd2929073628081cd10fe516a0e6c5ef11462284a2f413589f63ef2043cc1b0bde07340438adb026a276c3ee801b17b6388cabf8b3d18ae413400d86f7018e140c0718f23159f1ba45674c579c462cf419c850308ae185c72a88dc826b04d46664bf79b9e2f7a5fad0ed234e31b25b7cdcf019656525a3c3352c9d2b6e0e68adb039a021c09a8ccd0c2e1f7422b87d70f2246a451e8a3b0c0a31ac8d381a510b2) (q (ReplayFast.packedGroup 6 0x2614ad4834907a225ca2a1c0630bde2b3c2c58d4d11da22bc2218a2b0dfa258c3ca8a2909be0c7c2a186f50dfe2ee4ad48349162e2dac714938108be040c68c94cb0b9a1aea37fc5ef0b16258c3ca8bae8deb018c56785ef0b16353447688af0dea108445e46f589be2b3c2f78a292cf62bd22a1c5ef0b163534471884b12c61e5437a85431b9e2a8a2a1c5ef1a9a23b445785428deb17bc2c58d4d11da22bc471884b08862f6cad48dcf06920f4453446af8f2a26aa26fc31f00c6021c65d84df0bde162c4b186858f2a31aa26fc9db0bde32ec2c58a2908ce18845de85ef1a9a23b4457844314561bf426f8cd915164d4c52a44df8bde353447688af18ee0f445c542858a06119c142431f80c6021c65d85ef0b16353447688af180a310a09fc5fd01b210dc09f42858c420c7a126c86b0331018e12682850c42018c4db4285850a3332208c53507e61bd2142c24d050a10444ed808708aa140c65d84310b16188468f8b4c8823021c34242c589be14d2142c24d050904c60988986850b5bac56786030b1617bc31388e1124635ac6358acf079e162c2f787c0849b1abc162824d192a0e9c04384310c42473414243098b165832142c5ef0f01093616286af0bde021c30182850e4a10444468501049a162c31388e112464b8c6b58308849b093428086030bde188497186ff125624b440688a30676189c5db96870f3122366348c871ad61e5473d81a9125230a44058e49222e31f2208c6030bde1044280888d0b1628a43138b0f2a9e2382446cb1b25b6312a392c285010e59ec5a742e7869a0b9a208cb1d1452321a1a5c45501b2368c88f85cd2aa645f411f4285858a1abc1d38284831b040c0c642858c0617bc043834b050a35f447090ed1246104451489ea8823021c5988603234e3182142c5ef18d21124208858b0f2a0a12208c5ef165e3dac77f434b8c4211441a542e595ca2d02162c2c5110a0b9416286af074e162c30085ef0c5623844918d6b2cf631349718309a29a2faa172c2c5010e260c16282110d5e17bc043860305ca321c5558501164a18b48838bb711c62ff4425845f0206346469a82cd1bd2176c1948f07184d0b961d382c58d5e021c16282e5192a08c43928b3f0bde162c31588e3109634fc38a8309176630941f68411195e087a392c2310bde162c31588e310961c9428083cf16b11f7e1e78c468e4b2b446f483cf18810b9611885ef197232345658b351afa238447190ed1096469c6f48c65079e30f2162c08704621abc2f782c514522c842f78a290b1618ac47089231ad60b945258b13164a14048838aed111a2bea172c5ef0b1618ac471884b14520b94280872485cb29446f483cf160d0b1611885ef058a28bc6438b1b164a14046be9107176e23845fe90ed295a469c62542c584620b141728b310bde113c7b585011afa441c1d48e0f11c2238c60880e90dfa43b44258641234e293455047a78bde318c0d28d270a0232da172cb310bde18ac4708923089e3bfca79947918be2a8407486fd0a02441c5928bf10c822eb2162c2310f4e2ccc22887b90bde082422787df07aa0f3c7b585011afa1b0447088e32c46212c1628a4d05c91f7e2f783cf1ed614046be910711c62a14b1c8be08f4f08c42f7862b11c2238c4258b331246114431083cf158a14049718be72c4610048e647258b1617bc31388e1124635ac5148b17079e387a2a0c23d116e04ea11dc8c7189d063622d90f3047617340c6422782061c9469a418d91d615040e18a2711be04ec0178226827f0634116817b027e45548f7943c827f0404042813e8d5f1e9c8a680870fbe1e9c5ce86af0206346469a85cd262e44dc0a78a2715ff014c0a146af8bde08c465d858b0c56238447290ed108a2bfc5a081a71bda07b407486ae977b5a1c3f98c0695ff17bc5148b3c82c304040b041ef81b2447c0ae81ef02891f7e0438aff155a0e9c56a85ef0fbd2bfe3d3808715fe2ef42f794c52d2218ac471884b1bd2040c22f82112d4a0b348a78c2b1c5a10cc92b8710977b0e9c57fc7a7010e2bfc5cecc95169f17bc6448a2916412bfe5678cf315fe238c4258dcf10fe2f7a57fccf311c6212c6e785ef145221fc57b4acf810e32ea526cdcf17a5292e5148d6b149528be5588aab149a28a62278d3e93d735ac58a49b395122b1c38a8a5293070e9c646497b874e32223c0c781167d25162c58a2e8fef238c4258dcf17b51e9e3fb87a691430e9c5564885874e324a3fbc3a719211f7e529844f1a7e2b1a3d3c0870d0a2cfc04386850bde1e0660e8cbd0e2b112c69f4685967a17bc2278d3f197519661a6964e8c5f4b0431744d38dd20d44269411b818e2b3c7804087810e453408d4591928a37a44bd454399b229ea269c4212cfe0fdc5b743f18c42587a0b4c34d048e410a0b0c085028500760b4816100390d2e3f79146823b0d3c2108d58823728f459e811d0fba021c616862102361bac08e42518e2a56fa08dc11b023a048e3ef8ccc8237021c12885030c0a04743ee811b003617bc5ed834b07e231b48d381a5088e216c358882d178e38940918b8a87e3140c2f7844f1fb631aa1a5c0c70a0618142f783d517160d2c2c88d9e82471c6cad8411d967a047408d801b0bde021c30282510a0618b447088ed21da22bc8d384d30cb20fc42a185ef0c0a140c31688e7101a) (ReplayFast.packedGroup 6 0xe4c1a580d9120e39240ea83db044a28c468985b1072a0e6477e8fbf202a3e1c8918fed004619b43279211201e095c1468019054a21847e990f707f505f6031808702fa06448a8808700c605f4abf81910bde273c2c586010c56238444889ab035207241ed8b7b12ea1e440c983ac839354741ed81c884c319547cd41c992ea187c22b81c92aa62dd20e4c4330d2e33c4b7086ca832709d44cb419184c2273a0bec3a702fa17bc4a2417d874e018c043957f0f4e2cc209fc10900c617bc043817d032210dc09f86010b1618ac4728845032626944ce81a91dfe3cec4ac89b108c6187c68e41938326511c1b2413f8322273c62581931636111c09f419381b210dc9319687263212a209fcc4b0bde188458d8eff034a20ac3cc813f18e506461428c8882fb0424031862102fa06440e4819322a209864af858b0bde3bfc4d541939a96064a0e4c19106c2018c8cd8d4b0bde18042c5862b11c6212c47090ed039234fc77f8ded07da03a489980bf043e2a920c8c063010e10420bec10900c6021c0c8817d13b617bc2c586010c562394422842f06960364112815d061220fc0f44191810e018c084817d06c2021c031817d1a9606441d381c98bde162c300862b11c6212c14f8501244d06462f7858b0e2a27ba0bec9cf1a961e9c1d38b328213018c3df8621021205f44288dc519661efc42882cd079e2d94a1687f882fb042404383b502fa32244db85ef07de0b920bec3b50212021c64489b900c610ac2f7858b0c0218ac47188e108661efc310836504c20644167817d155a233442582b1190105f61b8817d073e34b43c187850e39064612c84de82fb06440be81c911f60eba26fc7bf08660984167845d06e20844a25826504c63e540e48f9b22520eba215c45d20d10ed61e7810980c617bc0438109076a10ac25b86010b1618ac47090ed136e1cdc07481031bda2c8225bc087191510ae3df8f330d6a273c07486010b1618ac47090ed1bda45444ae43b58212018c04383b5050a10421dac10900c610bca238cb31bea0ed495f4411a88e273a0c6ca870a022f9a084c109031a32421b2c5ef05cb2c7c38a8c00831b021c031818d13b617bc2c586010c562394422862101b2241c1ea8fc5223e344c0ae830903d2067c9318b3916060d04571418d8c42273c06c890707aa3f146898c1316fe0d0465b410980c6021c084818d05ca0d862f786010b1618ac471884b1342256c4a542e582120e9c14242b1840e144cab892f502ca1042142c5ef0c02162c31588e3109630ac4ad8aac831b25ec4e7410982120634142429f94a237a458342858bde18042c5862b11c6212c5298de9161106362f786010b1618ac47288450e2a0c245f28163136504260848e590bde18ac6be96912afe3daa084c8e3109630ec563406380c60a140c680871976140c68588ed115e0424238834f17b90426031818d010e32ec281858b0bde12dc14f828505ca0ac41b083650212280c66543659976162c31081d5163206a472485b11f0d0d862818d0b11da22bc2c585ef096e280c1b08c47206e456c63443619cf24d3c586431f86864352172c063031a021c65d85031a1623b4457936b0b1617bc25b828505ca0c7cb0e8b8e863f2b9cb178a030e362cea172c063050a021c0c682b19976140c68588ed115e11c41a18c1e831b0a7c14280630bde021c0c682b1197a18042c5862b11c223b487688af128e0b948a68af91c322c62172cedb0c02162c895842117bd0ac62f782b113ba10dc06c8cbf0b160b94aa88da3044a17340bc88fb0a810ac618f843b087a3b6c73c89ad059a040c06c822706520d94158813a863f17bc26f8cbe831b021c0318285053e0c7c2f78cbd0c02162c31588e111da43b4457894713ba0d840c68b3e86c359ec57c8bb916090c7e2f7831f0c02162c31588e111da43b4457894706c210ac4b083d112ee31dc591899b02122762215cb3d07df036421b95510856089447585d302f247bc1304361863e17bc300858b0c562384876894706c2277c39b810316810d8618f85ef0c02162c31588e121da251c47688af06c2268c881934e86c30d8457e934e86c359ec586431f939e03641f78543063e30f40888ca71baa23b445783d1170231dc5918c1506c232e22a1c10f1b92040c39b43efacf608c218fd34f115a228c20f85ef225637542ca8ca7027e326a14fc28500c6021c14f85031976342c471884b29e22b5a14fc28515aa0a140318087053e32f42f786010b1618ac471884b050a2fda14fc5ef053e32f4300858b0c56238447690ed112222bc4a3831f0a86253c52b8a8d154e0b3422f8103087a06a4194891304e60fba2a1c423225610f4637431f8c02162c18f429f853e32f456b84230bde18042c5862b11c6212c10f80bf11c243b44a383711682150c21982cd251e44322a1c5ef0c02162c60e831f887e439c56a429f863e17bc65f86010b1618ac471884b0a861c9447090ed128e1bd49a9829f0a021bfa37aca571bd22c3214fc31f0bde18042c5862b11c6212c2a188e121da251c47688af0c420a7c08191c113fa2c8c8ad86f48e4b268c4ad894e8dff1c6c37acc4112b62b422a1cbe912b62a3218fc5ef087e0c7c26fc6010b161fea18fcc3d1b762b2a142c063050a0c7c03185ef09be2b3c2c589630f2a150c4d485ef0b16353447688af0886))) (q (ReplayFast.packedGroup 6 0x1f74616808701f2098465d858b0bde2c7c4ed8c010a062152130d57f01e9095e3ee890081f3021c01180f501f2095c2c589070fba2c7c0d3942b229611741464257920e322207cc0f500461f74043825703aa0a1450680f90b1609848a5828d8f2218046278b1f1c862164405856a81f317bc5558b1b189618140d28447234e20ac42b8c731096373c5db80f902c23e045fe8717229648047c6830d1efd0a1612b80f52afe0f92130c1a9034e2c3a12bc0f52c02008a0f7c1051a7258c48e98e3b00c24f3a0c6c24704ea3eda08dc8cf040e49fa07ac11b0046021c3ee86210dd632ec2c580f5209a188437584550fba337c31086eb0bde1f0409fc503074e276a07accbb0b1618843758bdb167a069c09f828517b632ec09f8b3d031a31142128b3d1976069c10486210dd61f748a389010876114460d8d1103aa31b416388571b0603d20c6c6210dd61f749628c4310b222546df914708a231aa09fcb3d0c421bac09f818d079e27b20c6d2c52bb62b4a09fc5ef027e2b546228de902c621344228308827f113c5698ea31885046e08d80230fba1884b0986ea8237021c01182310bde18843758b3d1976162c0c68ad3027e06345698b3d1976069c2c5862102361baa0c6cb3d1976069c2c586210dd608c42f7818d09f6140c4ed887f193e2cf465d81a70c421bac60d844b1e52344442e892d18860f3c0ea87b1199a1f7463587952b7a3e9c37e830d061e1d94ad88f9d1a663caa0c6c6b12332113c22387df18dd04fe22982cd0b6a1c6c19789db01d2140c1fa8628823717bc60d844b1a221ac442c8503108a07bc4ed4063868a0d0c4eb40238bde021c011846700c6046cb3c8cbb0b16180431588ed115e188409f818d0ff230b40c98b971835063609f802308ce018c08d84630c4223fc2f780871976162c300862b11da22bc19081d91226310c9a7843f183655844b383cb18d504fe0118063023617bc04396791976162c300862b11da22bc8a88c1b087e31dc0c6934f027d0726210850106a243c208dc0230bde046c5674193932a25c20c6cc6b063e276a09fcb8b02630f44621411b8b16180431588e121da251c59e4109977229ea07bcd5f15e9008e648806301ee187c0118503010e1884567858b0262008c031957f02122b3c300811901c61bdc5ed8503296e046a09bc35317750426648806301ee454401181191182162c03180f70c3e140c0438621021204c64658b4c8213306c56980632afe008c08c88c10b16140c0628109198e0d1c09b806d07b62e2a084c5ef023223042c585030c0218a4471884b2c42310a07bc023192204fc2f780871976162c28186010c52238c44e88e111a203dc03181091672488c0c68b0302624afa0c6d2230c3617bc2c585030c0218a4473880d11c6227447088d108ae0d1c3a986fd0fb604c63c88af7018e13a42e38562821317bc2c585030c0218a4471887b11c2234487693f91a7e069c1fb83ed0212064495f410998320ba45cd40f781ee083c21780630f7e021c08482cd1bea1c9c95f83c325cd04262f781191182162c28186010c52239442288e121da2cf408c88c10b164fe40d38a171e6e0f545ae40f780c6046446080f707b604241e785d8821317bc2c585030c0218a4471884b11c243b459e93f91a7e2a2c1f6896c81ef04646a585ef1182162c28186010c52238c42588e121da387c9fc8ded1aa20632011c063004607240118109010e018c645858b01ee10ac0c940f78bde28b2011c1090046095c031828d0b16021c31080f72afe392437b85b120220e9c6cc40f780c60a342c58601010e03dcabf85ef0c56238c42589490a0204c207bc61f042210b422b87bf2336247c931955301ee0f3c98c92fd22de0c8c130428d810e0e9c4e742578212008c567858b00c6021c31082572afe1bdc1468b39244639242d89010851b095c2c580870c42069c142ce490b623e1c1e781d484af17bc2c586010c5605f6471884b17b6373c569413faafe018a084c02300c6042409f817d039359e44dc41938c4234f41b2417d8bde05f40118109027e018c300858b0c56238446882e5163e4afc0d381918f2215aa0bec023021212dc09fc063010e188409f861f2afe232c37b8a310b624044b3c8d98827f276c03185ef010e188448386f7159e18042c5862b027e1c9c08392bf065a0ef4a3783e71be20adc2d8872d1bba2ce209fc9070bde04fc28090050dd2488c38a8b9a827f17bc59c87151835042601185ef010e04244e786010b1618ac471884b11e61642084c0632cf2008c04381090bde322c300858b0c56238c4258e41155d042601185ef010e018cabf81090b16180431588e31096315c56941098bde2ccc65b86051afa238c4258c571591008e084813f004626e40be8063010e5a440c885ef0c421fe45bd80e70caa484434e865b0de204143b683af033e3224300862b11ca21141f4825922161c120c8c063064205f60318087288e05f207cc7bf08c2502416684331cd650b407c8b65287e53f497e417d8bde0b942f78c4b16365a4477f40238866018c3df80870c42115c0be820f0046273c2c581910c3e247c724955124c6554c2d891d321ea364499782252a3a0bb47e98fbf07b6344c14b8972832317bc4e7858b0c0218ac47090ed03221ae41ed85d883231c544ae402388660dfc16c80870c42) (q (ReplayFast.packedGroup 6 0x5c660d8799030a05c43588c91198e2b4c3d1c5010cc11e660c2879918351e0657a8d5f14a51ac63c086b11a8e008c51a47818f321e0464487a328ea02fc65b8df917a91e8e65a8e491462112c3028345194a17b48d1842117a51e0630287a3010e24c42f785810c5623b4457878108e11e8e31087f9010e27d4a3a8931144e16940408e9f07be2dc43688fef055240823cccb5f1f5a2c7a358cd47010d05c63108cbb0036064c0b841ab835a1ac20afc60521da18c411b818f139a06ac0af4785ab121e0e60887b1003230743ca8bf28eef195caf4475f803231143ca8c20830b0614621437d8eee0df2191c91f0c3e118c8b7832321b23e6a0c2c23d07ba0614648473797b644ec28688dc8d6b0ce41a38bd68b1720544d4433d8b062afa190c503296d062e2c58583146506160c28be5064259e40c541ef88721ad20dbc1050c3a335c69c83fd036206dc5138a63017a55d20c5c185031607bc0c28321067a119c08296832d0234e40d881b70b6259f44048a2714ba2e9454d8a930e6e2a3a19ec32103de06142f88423087e041469c967d036206dc40485b1017e29d442588a708de2ee419e8b448b63335c2048d391a1e50f42d841ef830a008c50e418b8fc631120c2c1ef064206143af83d318222fcc40a9679183906160c580871c7a06142c08c1d23d22a220f7c3212cf207ba3c0c337068a2f622d7d6831969105621083372b2107be0f78321018208f60118a3c83df119c31086eb064207bc20a910928ea0354067823c882b0c8420a81ee830b16bc0c285af0376022c1014415820a5a0cb40841517ba5a54b3e8bd517621cdc5a94415887e2ee445289232076041430e8dd70dfa105427c41ef86421e040c58e490f061bf40c5967b03dd1e0e01185ef087e1e0c5038a0f140a160c5154783804610fc5dc88a51246375c52047818f02357c0118a0a86430c8460d475f80462852190cc4313b6119c310875f0686119c3108171064253ba3c0c02313cd1d7e8f283210dd51d4e3ca8d6b11aa328a39bc33d01911cb62f887e308863212392c9cb1ad6269a38ac6fd24491c3638186f720851ad610887bf08c6039c5bd891f0d6a498a381c43127bd153e04581fb0a9d1bfea3293d90ebd1bd63ee845d28564792370c1ad2b822b6235ec36704ea390c0d695c089eb116c27a46978d561a5a35cc00d0012076a35ac3232cd11aae3558dab05d11aae25384b3096a3b1a352d0111d2e07947b0469d9eba3d440f18e7e8d2f3b14767468d80c2074a042c08f010a0052326c0d722d9172e34e865a8b8f1b1c78145b5999e1c3c35e45afa98227d447d423da606173c2e6823f047a101c07e88fb0b5e056a2d8c08b2605165638d92b48b23398c072915329d511ee1bb8177284d0dbe2cf89f6862f565c66c431387de57aa124c44f21da248c69d95d101d2067ca54950b04910b462e08926855b33143d88c6700310aae1638bb919ea5752140c8a50b8650e2124c4590501082e94b83cc8183082c04580c082070b34081413b82760b3c0808014844f041c8f9420b99ae34e420481b1036e11ec98140c98886596a060cd39020a06c40db943f027501de1a4967e804b108c1054007867a108c30584430f7211bc1f788a5114e22ac1a58e2b21da248c43b80c10192574411b94791ae2052402580250e061c041898317100e001c409883107461dac326836f04920ab415586ab00ed06e616894f6820734d40dc845f020606c40db8227287e28922b1c081002905d60ba91dc859f0b3ca1e45438f2a287a2a0cd39020a0184274d3092c61138e3f392ab286e1c5c8a596310eca04048c544df8202529226ec7ed2c2512264c98488896f1d8c7268764895317e42aa441188662d5a18cc319114a102e21f833d08d10fd630887e708ba359c3ec94530f461ea438687671c0a196a1f7c4431092212c33494d8879710041699348876b45e48ca8766845710d471d8179144e08aa105d2dd2bd5064621f8367041606421d6c33706ce1a321b2c4f909b212649e7436186e20e7a1a5c5f714e90c7e04d926e86131cf480e42e9a13242b42578ed085cb1a6426742b1a3b21902130d123081e20720bec20f086e37d209fc2611bd1047e07095d303a503d609f88488047008c07a817d023d0a7e20f8468850b00d42054191884210fc6f9417d804603d43ee80870d4a28243ee86a51976162c3008b3d128e069c42c880b0322452a07cc4e309ba172a07ac0f901ea270c011413f91a2445a08dc8490236213207cc0f90046236c07c80230bde021c09f8501050a32ec300858b02fa18a209fc0f901ea021c14f8cbb0c02162c2f78bdb159a373c42588e3027e18a214fc0f900460a163ee961281f3008c07a80f9050a270c59e8023010e32ec0d3858b0c0a115c3ee861b185a1f5c60d87910896250c4b48d6319590a1607c80f5004618848f28285010e008c65d87dd17b62cf414f8501185a306c2258d1110ae212c6e78acc853f069c2c587dd0bde0a7c3584285810e008c65d84570fba17bc59e81a7050a1404158885710b2225417283db079e2e2c634861b185a1f5c60b879111750b964258acd1bd230fa158c7dd1a220a7e225828d985a306a142c023167a069c2c587dd0bde1ac4225941f183503e607a80f884c3058c37040f98246008a07ac0230fba03d450480f50046) (ReplayFast.packedGroup 6 0x22044068bdb0672489419d844518d107364c38d9913ae10940e6439b8c4223fc3c88ca31016239468242d7995a064408784f30c4233348a6818505ae32ec6c581bb0df61fcc7e4817f078200dc818433d801a05fc49d83c085af56244ed85030b06180c2f6862711c2248c6b58c6a832306dc087c33d0736043c6c58c7e821f043c0c8833d0736271c65d8abf179a1804a5d841911b60b5a1cdd14d067a043c4e38bcd157e17c44078c0c867b0cf46c58c910736043c211914d030a57ac42588a7075a1d7460d43ad92b6265a1cdc33d1b162ab4087833d1b1645344a58a2308e22f8c453433d89e60cf41cd8cbb0c02160c68294bb11c6212caf58ba2873729f48a6833d0322118c30f810f073608fc8798cbb033e03a468288e111a2328c3c88a8b16f60ce439b439b955a0cf42798cbb0c02160c68288e310960e6caf594bb17450e6e65d8d0511da22bc19e8a7b069e11c219ec10f139e0b4668288e3109613cc8d0419183220cf42f882d11b1645341d6839b0c0610545da94b70a12125463844158c0617c4221872d172a0d0c5fc8509092a2efa1cdc41519050b4619e819105a20e6c65d95890b7a20545d545bda98621244918d6b18b50e6e6538bcf0c020e6ca5d42d1a29a061419e82070322043c4c889cf05a2260220acbcf101e303a1d6c191021e271a19ecabf0323043c0c883ad067a180c4a495eb1096238c682878f197612546c596bc867b13cc19e884b11c6341465d8d8b19250eb60c885ed021e45340c2816b139a0614af5884b114e05ac21183ad0eba30721d6c46722061dcc727433dabd6268c6b08ba6832356240c8833d1b162ab219ec5ed15aa180c19e862b11c2248c65d8d6b1545064630e90fd229a06141d685c30b8a180c53f8aa703222a321d6d14d030a0eb420a8cbb0bda1dd419244158bda18042c18324875b10fc2218a8c864b107c895410facf259ec20a914d021e0e9cb418207030a0c946538c591792302c1d68c78864b081c19285bd19050c9619285b11756357c5f745b19ad6439481b4415a29a06140878ac32cf62a7c20a9683157510566b5892f115e40dc2d84325979e317421e80f2821f17b48a68185082a57ac213884b114e238c1928d050dae043c23646d7a97e10ec2364415874e4534b41967b082a2b1a2ded14d2cf62fec62489672a7916c61d38aa8864b0e9c27985b10b7a1ee436b914d19ae5a0cb3d843b176e2ff41928c4a8daf0614a4c8c268b7b16c4b418c8c8b63081c30085830a26324c3dc894902d659ec69c819f0ea62ea41108849109a212c44588cf11c616f431344159292041469c819f15aa1b5c43c85b1017e1d4c5398a81153a59f452f824708291b5e46886d685a356244e589a705a21c924b3cbb50b8231224b1c6b91cc6455c07249618f2a2a8a39bcad30e6e276a4a4d14d03091f7e0d6875284db238c476884b115e2ee413644f389e6252468a823c89e713cc40e8c1b17b61f7c648494986fe13cc0c28b3d06fe13cc3eb823d1292232c40e837f09e6306c22587d70c0208f431582eb11da06b445783d318a22ee45d7495b977226124a4d46d0bcd23765dc8cf5082921de6ff93f889e722dc43b823d09e63454569487797b6237443b894892b3212c4a8d25114e925262208949129f545c4534949ab520d245c54945ab5239a41a48a669263322c0d68c508b3b212c2ce48eb972218b2446c589156d1f062808b3889e7453459e823d11d61f04279949f22111f063e0887787be08f2279c23d111a453411e894509e60f4c43b8cba89e725144a4894f0b0208f4475914d1262237421085ef223a2e4427949498b0208f447589490735253e2c0823d11d623544a4c93107be1f024a2c23d11d62f6c40e8c9128da24ae22084210c0a44aa481cdcf09a6212c59d88e319d5057e2f882d50882057a475c8eb17b523ce1e9823c91d722dc56988eb047a0f746488ccd01962aca475ce070c0a395219ec33d158d235646a8bd28f831f0446ec81d1921236eabf8ca891ab160c5e648bda9762b4a40ec3dd04791f0645e8e4911aa2d0c46a87c12d3217bc40e48d5916e17bcb7e8bdb08423552465c58319591f06233914d12a2119c3e048bd93b65a5445b82d5113a356245bd14d16792076914881d12e922761aa834f14b11f0623888ad114620fc3e0481d86aa2072446c3dd107d21fe0d68d2490ef0e6c48185832486316a41fc6211c0e34f2415d163129516762ce89da83ef07dc931481d869226120c5c18b1ecd201e4038a34902754b40a14811a67e238a404c4b11fe51f1e75987c72caa423a403c55d0f6200642a1c543147d015602a809e8cb71afc362865a8fb30b3421994fc8faf001465d47c18bde5b542794005800a0f740434563867248920b8c08b0ac5001665d8171183618843eb8c910f821f643758ad30fc600145ed47e38846188437587dd058e0cdc5b786e728911f6604387d917b6388c4ed8d15126251d42d2939f193e412427d8ff08f831f5c6488c1b010e05c42f78c330f821f8c0028ad30412077466680070ff70f7c5c547e397b61f7e6af8ad28f83021c4fa87c10bde30cc4ed47d99a8e23023ebc18516790016002871722961c843b187a128a11f06a3a84a1144d0cd6163833528c51ea628488548f4f17c452a47998a1a20420b8c9c302e11ac645688a31af9)))) (q (q (ReplayFast.packedGroup 6 0x1bf415a832c804314f4729401d9296001e6488021003a04ac003804b0c0a02b42f88c1b1abe1c5c30d88c92c6213e426c87f70c5a18ac27d85811786164409e40ad8096001c0958021003a13cc38b861b1a8a2324b1884f909b22a2453d85ef09e60cdc8789229153207242c082470b222894535404b825602b2003c12b000e026405685ef0096108c60d8d5f17ba0fbc4a8404b80821254118914109e62a2453d85ef0412108419b82c7177243c491488a5039243b44918631046e012c0788ad50f723824a3c88990d1e1584380814b0ed6092c54940ad80821e0458040078256007407b8191015a357c5ee8d5f084617bc104811903ba0fbc53a80bf144a072c27d8007169102b65cc8c1d0bde373c424884b21da248c4718a1b0c6233ac0568c10832317bc5448191083e09b419b8bb921e248a4452888d09f6160456a89f7156909b60c8841f0bde29fc53b825b89f6072e37290f1061e0e320c8c5ef09e62a4453884fb08420cdc87840f7825601040c880f7183506463d38a4f148a291c52b84fb04da2b72095c02123e6165438d8adb001e13643538d76815b389c2b08e09194100860108c8f015a1814010812a82bf1814592412bad9235f2056c041163e00860568bd7004202b45668d5f182d02b60108191015a04ac0af82ab0f462e4a0afc5070cc22e62095c19109a602b612d8a7a8043064401080ad17ae03ce22080f2815b2b34010c1910396007429181dd015a17c401084d30be21814165812b0592141c5e9862d2c1e23b420b8bae82570b2c26983050b022f740af85010be21104302918d0c5a383c1ab88e10dfa27dc09542cb89a61624164cbc3055702642f886051afa256447140218c0a14046be86e511c2238c47690ed109622bc0108630815b1814279825b14e202b46be425b8c0a1ac492f41918082064459b421f80822bd20e5c01d0bde087c302862b11da22bc471884b08820bac9dd852303ba072c010421f808213cc19d81f703222bcc4818dcf1096229c47190371a522c4c92d8b2e8323010457a84d303ed05be5dc8b00815b110447688af206e4d7c0c84021809613cc44390d714ea00840a4816f015a147200ec01d192106beaf58c2a803b0c8c00e8bdb15a608740d78cac82bf40dc0af88a4835f108c39584410c0a04640ee95eb02d621244258e4f21da229c4718337069218c411b90371a0a06bc60d821f171a096c636421f997617fc635421d89e6310a0e4c33711ba139415541af9246012c10487b90f961f2434781c9113206bc1d1836b0f39072616482cb0e0d06be10487b9074622641b481ae803b0c8c30285e70392087410f801d179657ac42588e31a0a402c5e88495178100762118605023235f428088e111c61b9433090ed10960074318421f864607242698ca903920874af5884b114e255210ec4230c0a13cc10e8ba1087235f210ec4f309a630fa0e4c5e70c0a072420f821d14f235f428088ed21e222bc1ab9037032108762f381c9082a2b343028d7c839313cc54a81c914e1007610e801d043d1126211843991da22bca76441591da22bc81b937503210cee5838aeb09a62922084c10915110c96823862a8647010459e41f78082294a0e5c4410c0a0c920c8c44103220f640e58c688323251452c410f8336084c2a6404189e6043c0c883231ab623dc07181f70676061c242809300821124267433b913e0b5a0fbc32305ae0644abf810f1ab6038c0fb85ab137e074420a432385ae118c30f810f042213cc19d8709064625ac2fe90fd123e554ca4b950321b24844085803924421a0c2ef91c686470b5c231833b0e1213cc21c891f022a118ca5f84630f7e084493193d303620c8a19dc19117220644310914d03260cea224c2bd090a155c9f58040882b1bdc6cc9004878b0b0c1f143c1a2fe33a219dc7f921050c8e32a965d2b090b5e16b83231b1632ea191c10f05ae32ec2cf81bb094213cca60810b22a6531c1018f9301220f8a16bc10f05ae356c19d83c1229a5624191818487830f0419d82d7021e356cac485030aba1ec431087f3078a08ec86343c58bde366a1e0c33b05ae0644087822907fa1874ac48949047e067c7fc89a8873708fc1b38dc686772f7416b810f0bde0e6c0c8949704520ffc4bc841d07fa060c6ad84f3229a5624a878039067627142d58c990a2e2d8219dc60119260d3c76d91a486472eec2d88bae85af0cec16b850306450b5e19d850305ad0e6e0c889dc86770e6c19d8601032213cc1e08ba30cbe26121e0c5f109e626245d383ad8c8618b21cdca7b0677180419d85f123750cee0c88ad506761674493433b9ad6562455143238322261216bc19113ba25240c8894b05ae081c0c88d6b124e17048a6899685af56244d441cd89e62a5a0c8d679032259ec6354191821e5a0c4ab82d7039a2b244bd968303222f4a0e6c2d72d0607344c142d785ae0c8c3dc84491ad6249c19d8207229a06141b3842710620e9c60082c717750cee16b810f12ae2282191c88505af07343ca8d6b125222548a6818510ca44920e6c43d039a03cc5ee41cd821e255c56a4191889203ca064c41f0191043e656810f05ae498c0d8819f123e03a49e984631c7a1efc10884f3229a061419181911976306c90e817f073610c4abf911f083602fc1e28f9b0dfa160c30085ed039a140c31388e111ce) (q (ReplayFast.packedGroup 6 0x3642f882532a4231ac81b88ad114609b2129c2530b1232ea129c4410c0a43a406c41b1820606c42c4825b197506c608181b1087e094c12dce3d1679094e06c96791662180487441b1acf22c020d7d6790207327c12d80070c4206c4b0f81af000e06c4081825b01b217c46498cc9167e141c30284490c5906be00381b104b61884b0f8603000e06c4182825b01b217c408c82b30a0e18b447088e311da43b442588af05923f34a56825312aa248c06c800721da3794a5688c706de44fc63f83df035d094eae885f104a6313a164c00702062cf2159c0d90c0617c46478423223a09b627d862c8363096c06c85f103620f5c1368c1d199231b42838445074e2c9c59f426d8362096c06c85f10c42180c1d38c1b0fde0f84368826d1fde408433488e10c5612cc316426d966e23145718341211d06c6666825b01b217c413681b1180220e464741b18c06108c0d88b37163e2ddc580426d8c06096c06c80070042109c136967b05662ddc63485b10b5d0aceb41878284db180c06c85f11802323c1368de684b7096c64f426dad062db212dc00704da001c06080d90be2096c1eb82b318360b241658b3e8593306c22682c916122c5440a81b28567001c1eb80c101b217c41598b3f183a0b2e22582c989f62c9a159c00701822cf427d844f0c0603642f88e37075218b418088e1181a0dbc3c1425b800e030406c8ccd167a32440d8cc1b0be2108c12d414b81d2052cb6f877081fb247c93180fd036250fca4d42aba36e1c7a136c2cd0e36041ca4a967d04631164ae5413b87c2451c20483f881b32b4c00380d9086e08940b98e6d1c3a04ea114c1b50afd087e22386e0843b109c909420d8aba08ea102c287040904f6106813c83ef141433340f1883e03c20e6c4450669072e1c98f228097110402541c981ae1f62002c55d000906ce1bf87d6832305641be418381a20b3a011c1dd004505be2118de082970c14819413d881e0f0a09ac405081901063f2923a8043040c0c2400797b60c8c302813d0642276c010814b0b56001c6ad804107ae04d20afc2b31f79052e00383e1027a057c01084f3029613cc62183230852001c1eb8b8b18d6091c5a38fcb18361fa423a8ccd2b7621246e741698b021aaa0afccc70646057c09e414b84d209ac01d80090c9e27e209ec0070042356c569412b8dd205a2084c503296900865ed8cad021212540958007008232ec0108431167a4a941eb814a8043008465d82d1197618042c188bc818f1ba406382e68257331c2798007027a04ac62183e1000e10c427993df0a1a380c5c5413d864618140958ad30832331a084cc9f0256001c08485ed09e6163c28483230f5204f42f686050c4e23842188c43084a306c22992a507ae3334add8c6a827b001c21884f31886331c1f093df0da22e2c12386ad1f8104ae01089da821304ac64f813d0bda142431781f70212073209ec021008213cc4a5842912ba267c2f6816b0279047608e893905be3c3a08ed04f1a86421a010c00709e6060c0108099028a0f5c1f0913f245630d40b78b788043001c08e818309e60f8464b8c350b0200845bc82471f7a129c25a92c91f76230c7444183800e0474279858f193e02640a283d707c244fc9158c43171605be1238e891f6e0a747dc4135813247cc0a280b301ca00d410184950d7104ae2c78c9e823b0874003812b023a0f8400383d709e61c0c5c58135193e02642d2913f022d04d61238134827b1814408862a8257010459e810900822cf4279813c823b001c08e83230256241c1eb8cbb195a052e66687df18d504ae0958322823b331c003811d07c20874374800709e62e2c123834d0e19047602084f302960474095c12b15a50476b468a550bde1f0408e8b2c82972c2c09eca99025718142f78324823b225c11041098c0a179c5698cad297257aa003c007192103de33c878881e702640c18229253216ac1fe8401040606f41f186c7099e3634a729495229100866c6933927b21aaa003cbdb000e0c8c2f784210c0a53b445688a3233e18b2003ccbb01e6001c191811d13b61084220860110fe31ac010818308424a640de8a270102080c2c085ef225503ce65d85ef0646232c49540f1887a11aa003c0071921012e227844b180500762f78c32800f012c00e8605000e03a4220823721da22944aa404b8082012c00e80e301e2254c0628e5281e3010400e804b01c6257c0618db68097001c025860501d2110411b90ed114a041c5ed8bb91835012e10f8041003a001c083894f02dd00860d9847a803b001c074801d03ee1814220823721da22944158a7a803b001c0fb860501d2110411b90ed114a041c0844007808213cc003801d004217c40258aef12fa2e7c30280ad8a060eb2025c041000e00740108b210c0a0c844db4021955a0076020800709e600742f8842300420b5429e8a751096229c471875d015a2bac57485030cbe40dc316804b15f102b62f882d5008214f453a884f10fa038c21184f3069e32141fb82e316163bec3cb82472d760274323404b95da1804b078cba8043001c4c2802101e60072010c041000e257200ec041000e13cc071801d00421104025811d14e2107c2f78503186635641d48a6f113a5bfc15a83308097001c020801d01c6008422084f3023a29c453f841f0bde140c6198d59071a0ea4537889d2dfe) (ReplayFast.packedGroup 6 0x44601180a9147a04441f083d70bb10606300800511d5048e46080068223008c11e8c1b000a0444abf802127a60f84a8e812303020d1c5c5910118d50606002802127a625cc79789a88247275463492bd1709044651e8c1b0bde0014abf81110246001400e8b3882471e6459e4111800a03b601089da81cf00140d840a9800a001c51e400581ce02a407680051679039e09189c2800b0014054c1230d6d00163ee8c2d000a02a44ed8c1b0a0602a44ed8cd31182039c621823d03022b4c2f788550b060f7c0d980bf022232b20d9c0a90246276c7258e35067e2dc20c0c857109602a409189db29e23242002c0e70246310c41f8004827b04f419940058152276c28180a913b6039c60d8cd321da23846218005047a18140d98ad3030210d40df80bf022208b42f586291c4623520dfc0a90246276c8978e4b177506ce05489db01ce306c62181b310ee2f6a091c81d01ce310a076c0e70fba535c0c240e781da039c09140bd837e05cc41180bd001e369a0dfce6d2a06101c21b8225100a11ca05ec61d02fe05cc411921d017906363008603146d052e0618f0a81db039c31086eb031a095c076821d2c660632076c0e70c421bac0a58cbb010e2b4c65d85ef0152276c5ed94ab0186213c416849501da327ca5883e11715052e56985ef0152038c0a5818d06fe1f745ed94c30186212c47181bf193e1c6c3b295b127b23c2c5c5421d81ce1ada0e6d4c11f9206ec19e418d81ce1adc60d818d00460f8451e418d804628f41bf821d086207343ee961327be0f5c5c58bdb18d60a2c0c6421d839a1f74b0985ef02962e2c5698bdb067e091c213957d29550736011814b17162cf451e8cd301de216c441821d17b607341eb8c6a843b02a446083d7048506fe30085090b1218a20dac6af13b9052e05489da81db02a432340eba1be3a9a073c14b0c4247943ee8c2d0fba06d48268ad30152276c07386fd183606fc63580eb2c762f6a075c44506ce109c10394c301860b1c19c8849109e4fd4440887d0b921eec3de856306360b8c07480eb01da09dc1d7824b033e581a0dfc1b527a608f20dac23d015206d446087dd185a306c1f083d704d906d659e87dd17b60a3405489db0fba334c077844b10b6220ca738562829755fc3ee8a090152276c3ee8621167a50ac616914b0dea10ec60d8791036a06fc64f85090296006c7118bba829732ec5b6814b10a906fe05489db167a188437a87dd185a306c0da860504be216444a914b0f22313c61c8b710d8e548a0dac41f0e31067620f835508d1052e2dd8931033903ce20f95ce815306d405483e101e62b3a09dc7b9199902a605481b501e61f74621946b036502a61bf80a902760f9c3ee8123235206fa09dc1b507ae02a41bf87dd02462e2c635845706ce58ec8a38bdb15a6091c0df821d195a167c01d82a0815306fc04381b5037e362c59e86050fba0f5c635844706ce2e2c1bf85ef02762b4c213814b056609148ba821d044e32b40ae859f0076155ca0f86812cde02a413386570d9e0a42159c1b50fba0f5c5c582b317b610bca0f961108120bec8a495d70d290ace0da83d718d604ec56983671716091c10e8cad0b3e0a867df86251f7904ee0da87dd17160dfc09d843112024f7c5ed8b47183506fe0798cba836b1884375862123ca32443ee80f3197606fc60d80870e2e50ac8a587210942101c1fe84090f4206d456987e305422f6a0daca63036a033ca1e41b5836a520c00a42a1a8a21d8a113c3851af103ce0798123232208f411380f30245089e11383d7044e0f7462182272cf20f8460d826d97162cf4121c24318d5089e4e180f3804603cc129822704b731ac40a8ccc84a70f5c51e424388961af2113d57f01e508361508c1c83df083464941ab82d611f467c822081e7188407986ea81fb245c2ca40f3847a1f7461680f315a607bc21187dd0c42306c07e8b3d0dea452c63587912866390c62190ed114a102c3fd40fd8c3e118c5bd93d3035603f4879879118d62e2c074831883df1f74616855d0fba188460d9593167a1bd438b914b189e1e440d68e4310b2225440581ef16da56c445d8b7083df18042b541ab830a0dfc0f740f381e6048c3ee9327138603ce11387dd0c4203cc375904d228e008c59e8451147a0f741f08c6b1ab604ec6218703171606b46568bdb048e160c0d581f91ef906ae7cb946703ea045a079c23d120e089c60d87dd0c42090c21f81ab193e03cc656858304a62cf437a914b18d61e448c44253830a498c5bd93d3033e1e446358ca3227244920d5c227183610fc2f786210b1213ec37a81b718d606ac59e4243920e3242079d1591a2a03ca113c7dd185a089a11bc595020e47cc48b42278fba240435b41b1804208f20d7d1df23fd03661218c03088a314a010c021044e03620b7c6c72bed03660d78c1b0896181406c80210be205bc1ee814b188505be64881af1836112c010809902de03620d7c00701822cf20a5c09923e6051407480bf046e49b475341038376080a010cc9f0206001ca238103000e00846a583e10da258ec60d913b17161ab498e4021992203640a580211836331c28386608297040cb3c8b3c8043040c06c800702960dfc0d980211c4e23848768b3d1c8610ac635414b820603642f881b1180206bc58f844b0e2e13ec0a583a88363310c08181b10c0a))) (q (ReplayFast.packedGroup 6 0x110474e8025195906c60c28cc709c633320c6c0990da1062e3389312830b32ec0c587c50e561fc45698bdb01821f840c283d91fde0d5c5c5418b800a330c6218bdb198e5054060818b0fba397c31f83b515a632b4824816b03fe3d620c5c23715a6107c59e8c1b062632b20c2cb3d13ca31aa0b4d43f028901060648cbb29820104a5f4137a0ba006a063c0c7026e323a09ec69702d2202417484ab2149048e2d1801a8223402474d812d1fd5042600d85fb01e30324a0b8cba80c7018c4cc40c9819203b6a44801a81cf02a481440c9803a310a05ed1c50035007600e87dd015b518400d40a9998e33343f08c90803b006c00e8d21255202a459e8c6b1d623332054c3d7003b006c00e80a9015a02f40648e11199a2cf4635861308be0e6a064c41f0c1221fc63540bd815a006c054801d1c2207bc2ae8862815b006c0548c91281e0074708855d167a276c6668609088202b45ed9163114a43b44918e57046a1f2ca2780e9033e1bf43c891c511e902b622c80ad1a9102a605480bc818f0d6c1a78bd6817b00746488c6b13b6331c1ad8307116d02a66638c91015233343f8964313b502a64ed801b281e00742ae8c91083e331c59e835b088211bc453887b07b22e2c0638bdb041e10dc6a48e6d1bea004409e4087800a0ab2022c55d0f621d7a00ec01b29120074621404187fa4bfa00ecc1b003a276c00d80410686503c0228c6b268a0322022c0451999010600d8045003a503c2ae87b11a420102022c9db003a006c043834324c6247c40b80e9033e503c0228c6b087e03c44528881112244943c88f9b0e2a2f6a043cd21192101163ee87fc808307bc00c401d98362cf400e801b13b6107c30493451ab90076648801d0047504400d401d98362cf44ed801d192203bc1eb8cc7047231aa010c00513a50076648801b2552333200dc0051985001e1fe823e800b00748a680e7047a021c0038005030a23cc00d4005803608f4043800500420f7492183d3189e108c16a8224800f039c003802314aa001400d823d010e490c279801d0042001c65984111545008e0038a5501ce001400d84f3047a00741ee80070c42021c05492430fea523c552401b988600140d880050036039c32f89da80372b4c003c023147a03b400d8111017a00740028007008a021c2f780410a06110c002812315050106020801d000a001c02283d31615010605e8087003a001400380450bde18042d88b15003a042485d804082471e5458a40418886007400280411c1e0eac37e83552c5e2b8205ec0bd003a00140038045010e048c0c2c8151629048e00280070212007205ec01d000a001c02280bd1641044600d801d000a001c02281b2803703b42f7801b01ce021c002924318d5006e0028007003a042404380e7000a490c635801b01ce04645c8801d08b2001400382cd071a45a4372401b810e039c00292430232001c00d801d022231a42868fcd0d8208ea088c3d71921042621b820f021102c616684591bc61c440584109978a1c6c05840e781523332058c2cd08b2378c89682890162514417d40bd800a001c05483f0815b0a1c7604087800a001c01088c0803b008c056801d0152001407380bd074e230404382d71425039e056855d142a02b4091801c817b02f4056801d01520014073811911820b5c0888a1881cf039c08440bd804602f2091c0a90f090446054800505ae27fc4f0872d142104260568005024624ca075c87504fd02b601180eb021202f4056801d030a001432f89e681d703ac0028007003a362c08480bd015a0614ac48119118202a400287b10032197c4b0410981d600741d3893d01d600741d380ad000a001cac4858b118103ae07680bd000a02b400e818501d63be411340eb823200740df8184817b00741028a3c815b008c05e801d030a00140d885ef015a001c460860101d60424281818a821300140d8811081d700740c280bd01d602b62f78005015206c404389e9127e063405640eb800a02a40d88007118218042f7801d030a18744ee810908aa43cc074801d07c206140548ad7171e140c062833f01d5042600280a903622ac43e885f102123a9a05ec0bd043a08b20c5c005087e135a05ec0050362021c65d86010bde00740c28243083e02f421f80a9000a24fc0c58ab884871874054800504861154ac6823f021629049818e6d000d090e0548c94843b001410e422d815228fa113c41f0eb906ce0548b3e822302a44ee4041883e0102054c111015200140d984f3047a10cc010801b044e1c8c0c2422783660444703801c844b001427988c10c0221fc4d4401d983603b459e8005003903b600280ed0479073e0e7857e827b4b3409e4181934253c454c4111830204443d2413da57e1c9c09e418181ce008c0c041b38152310a0c0c0a9030a2cf405481b31836089446082270bde0602113cc1b044a230447090ed27f2276a112c605000a13cc0038a011c8a24d210ed159000d081600280bd817a001a0dfc087197618042f78005155a02b44db417d82a60662043c005010e006c00340a9804602a451e80050042006c65d81b302fa276c0df9151183506fe20f80050eba22b44518d05195a456400287b482fb06cc20f80050042006c65d860113b62cf443f8c6b0bde11740028d5d18360b54569817d088201046638727178a081489641b39922) (q (ReplayFast.packedGroup 6 0xf5c2d18c1b171607e41008c6b197609d4842814306ce2cf4074821e803b006c3f68c430232007410e8ad2803b17ec00e94191975087600d87ed1cbe310c2fa95eb02d62134467863f0b02168c65d8513209214d2105c3c101c63bb20e5ce39029907263f68e5e832301740ba870480932d940244189a4c6016448f4159809a43dc19c40ffa2620e2203ac34d0fda114c21782cd039201d417c82af043a0caa03ac1c9069a1f7403a831f029901d6229812b069a1fb421781c907b60f84a128075032e03fc0c886530dce0004166841b2cd60044937809b056103fe0e483e1147a035ca12807507b6065c166842f069a4fcc095845305f646d415d82af06560ca4278827701fe062420d916102b2072a0c8ca3d27e61b9c37880010f861b7c36e91db06f204e40c881cb9a1a07920e4c2cd039501d61a687dd0256114c11082cd00ea12940a693250b52082c1f3940903920624409420b84420b34229820a85632d94166842f05624fb4733407584420b34169807483171914973407584425094166842f069a1fac3f68453025601d4919818a80eb17e42d3878b060a176c2ee841b00ea154c1c88dfa80eb120c24288bf00ea15520c5d3f303aa201c5888c9d1f023e143a4874f0e7a3e2c7c4818b1f1908861109415025628ea110c22106ad0dbe458854286d70b0436843698e7a1cc480243618e5e3f82122c08104890d5e229820b03950d46664940b18d10a8681382a10e621cbc840434d88a611e4134840105a70f840e5428d82d62b4a134c45302560a3422984790802082e08385e524dd072e0958453020e204a095c453039604ac3ee820b08f1094e0cb8f2d27e104ae00d8b7300364fcc0e5879102562cf465d8ccd1ae224b442e92c504a50886169810715b5082e20083bd289904ae0958ad304d2114c0e58791199a35c4493884b04160ef4760420b8416006c5ed8221246632b2134c01b27e62cf2123cd71267e249a095c01b1696331c1ea83cf0255082e1e78c428397006c0e5820b198e2d2c569420b879e0f541eb93f308a620a40e58b8b042e2cf46638c43147a333440187ed02c6182c227826917b618fc12385811ea625a40cb81a7246632ea0e5c82927e6082c39583d5079e114c59e8b8b199a072ca0f842f0fba3b045b282cd026a0eda0e5cb8b188609a432c8bda82572e2c621872b0862072c9ef86f702562f6a105c0ff15fe082a1a4c165186909a6134922b006205121a2c7772489082e1eb83cf28de03fc10543419e6a2e1a105c45904150cf634c94a6867746544dd4333866621ca19cc69125b10cde07183c11df50cd60b18167157d0cce942803d1de90ab661f816305590c9e2fc9208864b3d5c0968f5a8647550c9a341cd8246073400d8e3d1b16206a0e6c325092a0ccc00d8327293252fc20483fd039a0c8cb418334864b125419994bf080e53040dd820329020c9219ac63f0fba46e42f5815d03f60cd409e82bd0eb60bec0718a20866b302488789db06422ada199c01b0666530471e940f2d0606ec6c582b30da6450c19a968f07c50cd6a5f83fd080e503c0dd8d8b04063bac1cf83e28667186474e43279b163242192c09124390c8e71e81bb21c6530490e8495093e531c67d928919f625e43698490864338bc3ae426188661934131826105f10c6e65d93ef19590c665308a5b148623bc53642e58d960b9436843139f663b940ef8f7a86233ef466896531d550c3e3df80a902990c1e8098e9903c63e32182c5cf26990c061f582eb88660d82171cf8b05c63a5a174c4a1093216ca173cdcd04fd0b8e0ef8f6085af3e240ef8f5e85ab3e340ef8f6285a30b447e3866b1f750b46337866d1ff5099e33d8266846f08dc8ba41e58d3a0b440ef81e51f0d0b4674981e11d0d0b3e5c68b7d102a2da2165c5d126350b260128c90858f174498742b3a1f6505a10cc42304310ab661f816715790a9e308879e854b10d49ea80b9123e1c2c931423ba122599c84741ef847607bc646417f9a62184c2fd853f02fe23ec41942a1a1261d24862428d99be0f9a145d17923050a262c3828885030694079828106210a260b3897e850f112c4a141a9834e06a4589427f9ada33840ef8d8084ef041c10982150086000437380091b7201a2136cd2100350126219841b25fa012406b824a84cf00f4249425fa236491212bd0b9227a1cf43a790cc84970ffcaa2424583ea153a02ac2b500a90016002850e848700142cc423d800a330211cc239054a0a9c677423999fe0a8c70a42378b4e4e6a11ace9f03be3da2116d1c109ee58ba113c6110c7e0c9c31e4225816604e4b0c421d859a58f489341cf8aea34e203cc7ab039d003e00784d900f108160b28f5b1ade03e60b285f50b0e144c3048209023603e497a41bf89e21f6a0d9c81724c506c6246939f006639da0d5c1190211061648b80c189de4e1a05cc5fb1c7500960028cc30172009465d8ad318860304663835105b21bdc3748fe68183184495587e7286e3a742f58e5f0b0232b40608c9e817332ec66680b91886184c0c287dd1cbe150431e4185a81e34e40cf8ff918d502e60128ad3188602e411b80a90fe22cf431f85a9195a331caf5912124bd02e68c78c1b066e02e2060c513035500960028cc3004a03045ed4025830a310c0d88ad317b6333459e8611004a511c60d4025868a) (ReplayFast.packedGroup 6 0x10965b487951719108621083b5071a3ad2210ceb707ee41ba209c09d0049090e2958db11172235c1214411883e20821f9d631245907ee1e5895c83eb2e2c1ea8c6a835b1db42e5404586aa2e2a012c1f5003600941eb908507ba024c0e4816b008a30fc65a8b3718d250cc3c8882906a1011600d82010c7e05ac0498099004a0f7400d81f5210a0f5c0ee87dd0fd632ec0fd8045210a2cf463581ad1d6227741ac8f8083f745145b18ae31d622da20b5c4950127009400d80930da2104420c8b8b07e60f740fd820103ea104c9fd8c4302d62b4a209c5f91dea1454209807c82d732b40b58f5e8833024c663441784ae331a208c0250126006c0fa83d7040210543f59343082105c60b889d4882332ec368801917160d441f98410882b0804205c63f0035033620495fd21fd024e012801b0402521a040c0cd003500960498b3d082e009400d860f1d3a1542012c081004a105c36840818102105c0fa82012496006465d8317082102060fd801b082e080404080250da209140fd801b082e08040408317862e126c1f79000862f3fcc1d48ff0848b403c7fa838d200505c61f98972810300cc0d040259922091400d81f5040207ec22084150c1e46e42e785eb0c7e102c3ee87e7004a43ec3c8808102e203ec0c1969508da050445280bf1b12063c56a4081862e2532012c01b0402105412281f513b602040124415848a006c10094450829105e122801b0132397c3ee8c9113b6105656984411ad1104680785611f110c5e4db831713b9103e3f38e5e881b17e44784081810202648dc83052db605c407d84e888175b6c98883e2848b006c08481fb0bf611cc1ff91d50402033c1828244812707ec10081f50036102c0fd820103ea006c309823f26160734018809307fa101c028840d073e46e42fc911b0945103600d940f07c5102e309823f080e46e4b51955e868b0d148df4401894a1aca002c4a500090fe625284808487129412143f7895e327a1f9c6ad193d0fc62588c9e87df12b464f407180e2327a1e5c4ff193d0f1e2858c9e878712ac64f43bd88fe327a1dac4b5193d0ece2c68c9e875b161464f43ab8972327a1d4c4b3193d0ace2d182b280f3185c03c43a3859a0f2a0d7cf95035d0a2e9cf828a82ff05cc0bf439b88ce009219cc26d19210136026833881b33b6c06c411b8be6046a1c9c54b23e90e462fd91d5005e237a1c6c4a7193d0e262c98c9e80df01bc64f4385a5660f921bec4f70ec90de634c83578182128a195cb5b15be25ca194c08d01060052029c0532a66486c0e9432182a6055c16ac20301e50b1616a8e988503003400880a484170a04162820a85cb0b9409e431f83c60a8c6ef8fa8827b04f42678c9e8613088464442f989fa327a169cca902ca2b32162c74f1c8d0ac63a49022855f3f9c1b08fe884af095c89e83c71fcd0a363a087431fc10a067f28309200509de04091ec84eb14642ac421b8bee13ac10d42698012003470681d284a319ec8e54249888226f2120c7ed04d108862c38c7e836b06d44e7421f9bd2058c9f3407380e6327a10ec47d193d02ee2b585bf0ad1010e05d804281eb03d4ab8420b9fc21cd47f44209ac5258d20ddc1bb0e8e1cfc7f241bb9fde1d0c81041118c1a18da079c1e51479021ea12810880bf017c97281430776041c8a4405f810e017c0dd92e501e6464c1dd82090036183474e913f07c20f7c40d89db0df607444f8813d099e2ca403381108413017c07991930776006c89f914907c24bdc40d405f810e125402f419d8e9e434202fc01b25ca464c64f8087027a0eec02f819d247a457c0d0c48f0cfe12320cec05f0d4e0eec8a68292831722cc00d40f387764524043857d257d021e8c983bb25964e3c9729149122e133c04392bf230a4844079914d063e067435c8cbb019200844d791f703a103ce61692bf0c3611843df805f077645f40ea915d031655b496a4087810e18fc9729193122e133c04380f307764524965914d03aa0f843f8419d8c1e1e2c0ce40f38c1e0eec8a4919325ee19ec0798e9d033b453435c849281e70eec8a492cb03aa4aec8ad837501e5021e1dd80868317084402f83e108ee56341d9916682971184a2a40f388be094494a40ef885e57ec9918671031502be2fb88cd109655c40b285870a260fcc162883480d717ec8ea84732a860144120401d80ce2cf4621801b04da00740ee8197195a09b408c81670415019e08c8c430036019c3f6801d195a504456984272ae22124876806b18363844666951f18d60f5434d871b17162f6c07186ff029501ae92a81a0803b32b400e8a3c80cf0464621801b1922107c2208067195a28f4084828d15a617d4af58849109643b4453819d171601ac60d834327f20c8492a80f319761f748368ccc80d757ac42588a7109243b420f8e110e3633343058d3b049203a463596312d0a244c65d87dd2831019e6568c911886110420f820900361dec3be816701de306c708813b199a182c10e8c6b06ce547c81f81a52ca230c442b88590a4a14a440f806700d61e4c4188835015e1b6470d421d9886006c64880ef1836384466681dd0882087c10e8d3a843f43b44528d65033a2f6c41b8b8a81df11041a180ef053e0a044528c6b21da34ec6d48ccc843b03a438d94a907d5082e26e820a803b006c3f68c43003a276c31f834d07c2))))) (q (q (q (ReplayFast.packedGroup 6 0x2064423909d09ee3d1c6e993cb0d260e2485092b7063d064e10482630cea19c436186c505c21b140ff83630ce2098c198830f03250d8e2b88f3c866346d41b18bda861f098c6d642e183fe15142db90050c6a40343a384671955064e0ff8263058219d410486710d861b141958193028640144d782e113aa1cc484e42e18582050c4d7807b004108261318fe0832713b48f3838e822314cc0ef83b080fb0b8473a4063868e018c4db407b87361b1410e83bd0582098c33b86750ce219cc361865d052a3ef403d807d061e21bc8b9831d04aa0b640af837f1b72038cae981090bf6243c1f28111250a064c15b923f2316479cb028771181901f614a86c50d86098c16082b70736087403d807d0ce2082491f833120fa41547cf84e707f63c4484080df23150cc6361840284131b1410e839b00f60b0433a86c30327100c18b4111861e183c33a84f70bc24ae4b6c832b0af6044418b87f1232e25bc0c98f251c0901f6187860f041e17ec03e8639065626ba03ec5fb041e0c3c307807d00ba0de431c407d8bf6183c31e87f1066232440318fe080f7183c15b82c104c619d433886730d861b14328864f07c20f6c1ea807d1c0a10bc03d8209255209b439489b509de1dc41b9c9af1331082651e80df0412243c94289c700de0fbc741407d947a19dc33a867100fa038c0af837300de261203ed3d725524fec13680e12ba61b4c01a915f121e01f40cc4403884e276a1cdc01b04c6100c36282c10ce20e6c0a1847d89ee401c39882ae87370b041cd907d0e7622d4860439b85823b4c1fb847c83eb07d46668e7b19750c2e1ef839a849f0c5c767906105ba093c3bf830b216213dc7a4447d9b6a053416090c3215e18d40a184df06f1098e13184038d86331a1fac3c31d2d098e36282f880a30dc4219845d0c22100c0a281412096512c02883f504ca098c12c898b1f2a47bc38e932b0a3e4e621fac43302820fd4a238fed07a2363c66d447b84162e12238cf5b0ea23d5a0b9c52702e64654864444d88421134747846d89363a52226c527089911ae7ad8f5f0a4e39fa16bc57505ad11a613f80c081d7192434980eb1231119e10e8ff0889b3fd41e1844c88c717ec115417387860ed4853410f80ba03ec2778175002a05cc087402b9f7a1e1c0158ec288c31ec400c8dcb08ad11661a8886288af10945be444789764e0c0d084a28843113474843ef9582058c1dfcc3702ca2a621aad0cb0a4e42d20c3c3d3147a04941aa89db0796061a130c2611ffd0d561e880a6868b0f2c4ed4261a0320fdc74f41c7a01a0f0c74f4125838e006c31a91a9079e0f4c1e8834500ae4fb495880a5005a050427b84b7020e02a41b582611a36049437b834120510d161e881c7003617e41a9863523520f3c0a184f7096e02a436882479ffe408424d900c838f04641e9801b0bf20cfc31f8247038e0d4c12283451fc640047f983c31d26566415f849f1eba3efc01483d107760dac67891051fa61cac8089013061a0a5c1274353a73e15440a24345803617e41e98a3d06770e24656424780360f3ca6383d30bf20cfc2e685cf0afe1e443d5881b068a13dc19d80e9079e206c31f87dd147a17e42f5824506a61d6c123815d03ca04e413e4247947a32442118355048e33321aacb2b071208747f9435395aa37ac5294345879e206c31f85f921c2050c3ac855104890c5e210907120f20f0c75c4245862e091219fc5fb003507b61d9806f03d90cae02e8378833b1d240ce424d859a1164428824c80cf2cf403389da830f01bc7484177907a0d5419f8c00824f3c7c73b83ab1e41048678c8f2107de3c7a01dc3e1003610c4a43803b023237dc19540ef84b632ea01dc01b08a60f741f080250076200c077913f00870a445c5403b87c2009400d83dd0862010c10181210bf200ec15381270eee4e9c919801b07ba1ddcb04801907c232ec223842503920d12093c5f9054e3bd425484470bae1fb431d412187c200940d583dd0df60d4c08c8e9b024e038c782404387c200940d583dd0232115c02186fb1d36048409395ff1e09010e0f983e1004a006c1ee84310bf205dc0c39487054e111c306807d0da60efc9108dbd0086048222bc3e1003610c41a985f9054e521c919844799761ec4223801886a70f841ee835317162cf41ac8067198d10c6218844f8b5a006a218c4310035112e1058cc6888f10941ac8350886304642d180c9089616a41a9820108621fac223443187ba0f841eb8cbb06a64d0c00c842506b201c437d8e9b0862331a064c0c919750bfeb08842f08120bfa225c01b0b460804227844a857b0adc15e444f8bc226ba15ec2bd0ffd112e22584270036168c222820107be245c1618e2103de074413892f6889b400c1f88ff088970f64222444982320744ac789ae888f04640e889af185a55da222cb8b06aa324221cc60f26123e62218c067167910ae8e7900888534534b4b914d1802453419f883c86a70d4c00d940f0c2645342d18f0d08aa118c0f7435386a6006ca07914d08161f9c3f681cd03df1ec43c18019068607ba1a9c353084d0d1e8fc8c01068e323a021c5f90a2a010c2f44353a29a10a435a8c1706a62e62214c01b210a067c08c8d8b197611541ee940f229a0f84217920708f21f74214832b06b2305a214c33f068e30fc5b38ff91711109e663835b1921) (q (ReplayFast.packedGroup 6 0xe2484b409da5f617840a14093873e034a048c3e10125003e287816b013a02440d0848d060611fc3ee800e861f00b413e42a39d1e3f3c14c8fba852f0c3c15182971d5d003e25484af07f2128424a9153029a003c19945158d320d8a206c423126d093e2068405049e143e091802508260b0412243c584520f12206c40d080a45dc0f489f114411036091840b027a1d6c3388147105d0c8695380b3028506ce35c81db091a0c84206408b874a022a00dc1b300350846108801a888f111c00d405180a2006a0ebc1d70035118e231801a82ff05fc00d440f881e006a0e4c1c900351036206801a87e70fcc00d44398872006a153c2a7003514366e1801a8483090400d407580ea006a0d0c1a100350cce199801a84a7094c00d4327864e006a035c06b00350c6e18d801a846f08dc00d450ba8ae006a284cd730035141e3db801a8a0737f400d42cb8596006a182c30500350b1e163801a8a03206c00d42a5854a006a27fce9d003502e605c801a89fb36a400d4227844e006a27dce5f003513ce6ca801a89d74aa400d44dd89ba006a274c69b0035139e401801a89c72dcc00d44dfa90e006a26bc8170035134e71c801a899f248400d44b99c22006a25ac829003512ce66a801a89634cec00d44afa50a006a256d207003512ae449801a89533bd400d44a7a7f6006a252cd1700351246681801a890b505c00d4483a7aa006a240d3d7003511fe9f7801a88e74a7c00d446fa86e006a233d43b0035114ea01801a8863509400d4427a1c2006a212d1d500351016919801a88071e2c00d43fba33a006a1fcc60d00350fde319801a87df166c00d43bd8b52006a1d8c5a700350eb62d0801a874b183c00d439f8bf2006a1cec7e700350e6e308801a84531fb400d41c18fd6006a0c6c63d0035026631c801a812f18d400d408b80360264045809707364bec34c863f03820c140c694370eb21b3c87086d301f608a20c6c18d0737006c04c8e9d06a609121c8c2030477025c012419d847606742b390be8297052c00d438f876a43221b3cfe7051a3f92155d1c7055509e613c83671dae126c771436787e20f0c85e4279a1523b2c29390a0825b1a146664053803600d4385814f00a648cc71c85fb235d00a600d8fe7200a406c3a78ff702ba00a480883050a5a165c654402980363fdc014815d1fce401480d874f0cc6126c0ee85a104f20b8c74b812d073a27547eb92bb028509e6261849a804306d4010417d8bd23cb40be41e7803605343ee933a81a746e400d40558036509408480d300aa0f920e5d42f003504d6916801a81e351c400d40dba26a0fe2069c22d0036509408483eb00ab006c21b82cd041e4fec9eb8453283e034c06d87dd00aa136c09a962d121643d427880f125ae0f341bb92cc826b006c5a58437059a01541ea820f076e04d45c540558036219c02a8b3c81e3006ca1281090bf6083c3068665039617a202ac01b071e03c4a0f942502120f9c3ee845327f6057451e92a9059a01547608c4703ce31ba02ac01b27ae036c069845327f650940848437059a015413c8ce310d5079e0d2836703ce580c420438f803650944ed43798e6a42521b1c6d100561b2219cc42d073d063604b818c863f051c978430f9d4a0a7481c42e1a37e339435042df921e002479f42b391a607a601981e885071c6c779400b8016002401688d883c70f2c7484129825204b478981e31de107d600d80f1823217ec0fa80f1147907d62fd806f1c720a0c03685fb25521ec400c922d0fba32ec21283db03ea310a141c06d07aa2e2a13cc77905060052131cf9f0e963e82127c67b239108f69cd82fd0cf64b0a0d9c1b3123d08ce17c83cb13a9070600d923307b20702103d1b113b5070600d85a303820094101880104320f5c10383168433006c2d1861503823a7415983d906a61eac1088d1b004a0c5c09e868b04322e2c4c683b5071a3a8414b8ea8843308cc5c54211858e04aca2c881a84131d6c1224207888a276a0f4c039028906de3d881b5003104be16f8e728187006c22d91f10186045460d40c38036503c51e81b7025e2b4c5ed80c3192210fc10c8c42825f006ca07861308b608442fd852f23e2531caa9823f083a10140748cbb033e070c70b94612372042c3ee83390b0210fc23788a5115622a4468882d108a081c05f812f00de1e2c95c85111886159430381e902ce32c2103c8d9072207420dbc26d15a6046407190da815f181c10392c510ae212c05792f482ff16b451e40dd828a050c101805d0a7d033e1e18e92810f441401593128083161c4e340219b320372003c2090042021c30985fb008205fc8ea847301aa033c9818006804308240d581b70041082600d823d1ae6082211ec26d07d5082613683e8838b037cb1481d2832708049a5414980ae156a075c3ad195901ee3748ba2808f0e94075402b8056064c33b82631f7a082415b82c10cea19c433986c50cba0a5491f807b21363b0c82f909f1ee63ea416e8149038a011c0ef883b214210c429185730b6501ee03d801a805719dc13182c10cea00ac7de8209056e19c436186c50ca60a54170824f1da60e6c03d823d00421cc476a84f7135d093e17083f720c242bc6bf886121ee211c85884f71e92577413c8dd3049e0e843498747216647f413042e1a12e426c761905f1afe0b74430886921ee) (ReplayFast.packedGroup 6 0xfdc01a920f197640140d38d931f4605f439e84f11f6905661d38e97089e28f40a18145089e0564afb8b8b07ce04ac699829720b20a647dc415988ee11d46da83b10df60eb422781c1012e0fdc01586bf07aa152c0ea87b105c600d40cc817d10d61c7c371865a809b041c8e14009801201341fa8ed2809b00241e19004801305640048e611c6219d46bd40099fee0e9400481591b6a01340fc83271002465485b83b502e60b5c0f741f99b6a217c16f839f216e17a41da8537219101368ba800902b213bc27681f9122e217c16f90b7062a0ed48648547270641447a790cd20d6433c7bc804d21f21b320fcc4ef0012056424f81f91c7e0fbc9c181ef232a3de40ef8fae83f307e41c790b683f3033c8ba8f3f00720bf43cb8985023a0ed40af400982b23b2477086750916123c1cf8009121e0fbc069415983f23b240ac8edd07523b4a0acc1590aea4e0c17181ee82b31aa448b8eaf1a0236d48ba938310be3a9418a8e85073e151c29b83a525723ba42f48e7d0d9a13b443081591dcd07e6293900483df28f40f6c3bd0246217a0f0c6f7147a065c17190051ec23e2c0f0825d202213342648028838b13242a8413f80ae00cc09f41a187ee133a0c2c4231a4906061f58e0107d1033e1d280cf09560d4a0bdc73d10d903661cf939e819f091428a824508161d6411487dd08de027406985eb067e58c408380cf147a143c10c81451922036405f818f15a5033e049833b08161d6c0bd9001019e3fca0bdc2c708161d6402b86991aee03c411296e8829f01943cd85270625038601a80e101c604240cc40fd8a2a03f209fd307088d03f6008841681ef07a479f40c185ce28f2055c2ad093e4ae428c85b280230044001c0c10dce00040018209012e1f740a692410aea018405592a10ade003495c891c8157082404b800300c238fc4c980c10aea16cc35392b724821b9c0008757073a1f740a680ab01fa060c13481ef249a00540a7815704ea4ae407b83d1021e3ab4608410f825a0062055c209012e000c0308e3f132603042ba85b3027e1a9c3ab839d0eb608a41fb87dd1976043c055413f8ed205ec88c40ab81560e12087ce3f0d4e264cb168a3d0dce00040cf8581029a043c22d81c321e6543c95c8511030a01bc09f962508523a3209fca3d014e0f440f68841108623442b285b90c0e2b5c425813f030230ba0c2ca3d030a029c1e8894b0bee04fc4d04185852258944b9410f8aea16cc71f86a7132601849208c7b038a1a3490b936903a2055cb30855905223ab407b928312c9030600181f90411000e1048003147a080406040d7a0ee420424d908c818300440018a3d0182081c127875b122e0e7406b83df07a61ec413c829108ad035e127875b122e0e7406b87b1078a09e413881d10369035e1ec8042818308240018a3d077a0044127822907ee025c3ee814d04ee128c4c9911b086208040a2814302d2035c17b82f5021e5c141644003830a004411487dd0412025c103800307de1b9c0008581029a4e1c26884d90942030424f8d390282050c0d080bf065207ec218945106f60574824821b15a507ee0a18065028200b407286bb19222cf46218cad08821042001c7dd029a082404b801104521d6c1ce8757040e07740c285b302321b9c000872b122e03f40f7924900ae4ba4343899305b2060c0fd92b902823ab417a8783237e000c1d0823f04f63f447ea849b1f9d08fe437887122e6222418e835f1fbd07ee00c85390a3214ec00a8329006246fc180845683df1b9c000814302024ae4156851902d2264a0c2c1dd040e00443ab839d0412025c0c281ef122e3ab4196878306e616cc053924900ae232432b81fd07a203dc2ac41ef8942077469589da830b1f740a68209012e1b9c00080c100221d6c103820900ba1f740a6809707ee08a41ce87570dce00040c281dd19764ae42518d4f132600648d981ef1f0a10841b780a72c5e54da0f7c1dd03de3e0c0d381fa83df126c1e18e951f12029ca9b828306dd0616829823f05d6061422f845b036e1e0c0f792311fca126c7ef42eba0a6127c15642078dce0044000839d0eb608241fb80970fba05349c1823722f219ec888920d066610941de83ef0a8e14dc0e88a3d0bd21b7437c846b036e0bac4a58163133d00460a380110ded018e11983368023081c00882330412025c3ee814d0fe236b403182ad80ba0d5a031c23300c63f82103c01106c6082404b86e70fba053400087f1040e511c0a192490ada34dc8f3849d2292082c7568c1880230d8c0e0801100ea214c225425d85f20ab2103c10106ad068602b92490a1e02940609304802300440d0920d2492143c05341a184660d8c10481a107de45e421041a1802208cc0e0836304120fdc48b84a300ba242c42984f90dba1bc433e83110ee226bc4b24011a7c210bc1b18209012e1b9c3ee814d07aa000410381a1122e128c161801105de11d491c41a18dce000406091e7034219048a4825c840f1b9c0008209012e1f740a6920d00ae492428780c12a86081a104c2090a2a119a031caf100c5119e233824484130824233d1750cf6444490684a908ce11dc89186f688cf48342549179073e119a254c75b0951145e63d91bc895f448c23b843307c512a609e809322f103ce1c880f2866707a495043039e36126c79341a18de24b0c719416b843a))) (q (ReplayFast.packedGroup 6 0xe4c37b406b958e37bc1844021845212d4010402f80d600bc0f8905720a5015635d805483df16cc06741ed93e20ec488841c981ca398c8c0412d8aea16ca090c27100b2048208ec003147904261d880d281b711bc1ce8717131d02064588ce71661011633780db2069000e001840f0392000c0f680810356011456987dd0212110422780c5069621248768e5d27f203a408e8c1a808b07b404081ab15a607b4022808102121104a7a410982122cf2022c10903da01141ec83df167a04b46359433188501160f680450101043e220835c8213000c20781092b12043c0f6c109197502064ed80810006113c1e9810908de043e3d8810e8393000c0e48c90839b113c0458f308103000c0e4810901020cfc1644121a73604f2040c0810005047638d84a481930bf408e408799d225344af8c910bee2702001c0030816042439580870192106492486570c9e1a7c19e80110b69021e20585e1010e109a064c109000604f4049c09310bd00b6090830307520e3478e4003821200b40018057028a03240ee81ee81bf1e5c4ed400381be00b40e6800304f907360849309121e1d920dfc2290ec9037e08483bd005a077425f8145019207ba016c02d0212027448780c901bd00b6016810903da113402b81be805b042406780c9019e037c251890f0c9e4a4409e8225005a10e2084c123092a033c08481cc823b04744c241cd892a048c06789db049e125400181cd080a15448ca939f0ec213dc3cb424f88fe073424a8123019e093c14583c0849f12540e6939f232a154409183cb024d073609181cd001e04f20e6c1230816048c24a80cf001e276c1278137039a08a404381d1084e0c5c79280e3057a111212ec39d229507be0f7844d121e178422683a501be09f40088755059613e208dc587023507f619f82290a1506ee289816525ea17d467c41a99d9a149c85541a59f1e07f20cec1a918be0694597417d833a05b60b6874b0e8a05f20b6c1bb02d9091622a81d4846f3ddc7ba874d1ee1088e1ee95f2843319c411481470d9505c603985b2816f01cc2ba84d480e708641de83b100e60ef41d88219014e02dc7478171099e08a474886d108d905c61d883bd0432029c05b83a51d1e0fac72481710da2088a0b8c3bd0762086405380b71d1e05c4111ce95093610820b8c0b7076208641f7839f031a243c3ad80df04f901ce0398223127902de1d88219077a28f403983bd076208640538ce1043214dc2a484cf07ee0ec43ee814d048202dc1d884cf04320ef405381710006002411b84e51ce109061cf820f25321da42f480392b3d08fe29b839f19c24ae43cb80b7807202da11bc3bd076208640538e9082e30ec41de8219014e28f41198e910da201bc0b89002844701c44fd40b78a6e0e7c05b85e880e701cc037897284330ef41f783b1099e004404e82190437050c0a08057070d086627b82098ec203f2103c76509121d8a0fdc6dd0df107e618780a4837f4c240df80110ec107ae22782010286048c1f083dd07ae07ac114809d06f907ae1de844f06a6050c09186d100ba13dc25183fb028e1a8c0ac835104f106fe97d93090ec905fe19f818c82b305640bf88b504ad06ee39f874720f506661ec948482b31cac02c815903760dac6da825702da015c9848199218506ee0ac8db500b205fc12b8057261206640ce874b02f906663ee8097029a479a0bfc72b00b214520bed0890ea206720b6d07d0e9a42da0acc05902b2095c0b687490e8a1d0470a819d1c26025c0b7416d80b20564198816d0e86400a0b7c05723ce4c220b6c25720f6382c39f80572612067404b91e682b31cac28a40598b02113c1d883ad00b202d4047809b099a056412b86fd147a01945c58c4307d60e9c0b68b3d02de1f746668cbb195a51e40d3816703d624a20b7c2570e560d340ce91e3242a1d14137829a82db07040dd4159816a13341d68cc70ece1d843ee839d04521bf46218cbb1922333420f816c816b02d40b78159198d05ce7c081df1ead05be05a8059198e050c3a4847c82b3050c27b82ae816b12ec0bf8159016a01641d8844f02e605f42708143028a0fac1f3822908a21d8c3b384e708f2451c869816f00fe066415189f283333db414e8b8a82fb050c0a283eb04521d8c3b390d302de1f320b9c5c70285056602c83b1089e05140a1817f03320904114960b0ece0f9cafb8d33098e0bfc2288479228e01fc5c5898d09c23a040a9c335077d039e27082a2816b02d422783b101ce065a05ac059016a3dc427084bb1edd02d602c80b50ece131cb4f40b59d1a05fc114844f03be3f847c084e107d60f941dd8fdf046e0e5a02cc3b1089e01640cb833f026a01640b9844f07623e3c0cb84c3028a289c0a98223028610c419f8db507ee05643f887bf0bd20f9422e886b0dc6041c05a4173889e0ec40cb84c301cf050c056822902f901660bf84c3028a05cc0fd81f9098636d4227814305c602cc1f292d500b200541dc815701ce025c3f883f714ca06fc2f440e7a942039a0fdc1f909860eb42278159074e129c0a182e3016607545aa80e483f3130c0fc8229094e582c3b3814305fe02cc07241f989860666227814302fb171c1f5417389860eb42278f3118f60b8a0acc3b1089e28f41d68e97074e331c59e817305c63f9c0ac81d520360f541548b8a82e7050c0a28db5012e) (q (ReplayFast.packedGroup 6 0x11c267834d07aa0f6c16584b10b6609441fc817f04a645c40a393e10dee0be42568fbd046e214c3d7802700f20e0a023c12f081605cc0ad808d02da01c415a8a3d02ea1f1408b9679099e16cc128855d25d215d406b80dd167a0be40d1804720a9045e08b812e811b020c046819282eb02a4097415b82e604bc3688b8502da102c039807102e60a0409183f902fe56643c686f702b6015c018943f04964a8a0b9c4c3081501e63a6807882b701c41f583e708a211e421786f6829f15f4946412f8816130c02780710aea056a022c52b0089013e027814f025e102c91b8246809f053c7c88119019e05cc27b813902ea1cac3b287630d320afc338936f052a0ae47f7902d1fba3c247e5804f05b627420bac12f02e905ce097817302eb14541234173848e0fcc3aa8fff201a1384814412f829e05cc097847f0aa104be09780ce82e7053c20a8827029d05c611a8f90829f05cc0b88e9f0d520fc429390a300c6053a0b8c1751dca05c40e38ecc82eb40340ba817107863ffa0bac3c302e6018c0d4814f947a4e0c0a7417384c205c40b98175217e0ed4772417587560ea476c417384c205c41aa8ede82e3465423f82de807b0cfc1078437049a1da2019c033007a31ec0f2415f851a0d9c3a4900281231b6c048412f80c6249203ec12f05ba01f2097c12f1f71036e06d839d044d056e26781ee82b332a45669115191d052e1698a38826f05cc74641238146033c0534101995a45ec56940e781ce3e8439a8fa481cf1cf43a78fb0816b5a5464840a58fe202a43e3407f877209141f4403180ae00c403f40a380c605c203fc0a500e2028a02dc23907023ee41548dd8809b331c026890d13b501366638021052a0f9c0cb8143131a0a449ed831f016a062c352804d0e920aba01cc03907fe101c23c403980b604d419f8225073e02cc073842d085e01fc07180e5007200dc0808f691cfe3d547a9810308e20a6466383971715040609a839f067e00840a98a3c81cf016c09a833f044a0e7c2058021147a02cc08080e301ca0a141a68039006e11e42298451247a039c27b86f70af212dc1cb8339058a040c0918f831f0a0f0c743412383be407c746830d1d15040e7ac81031cfd039e0108451247a102c07383db02b2331c27b876281cf28f41718135073e0f9cb8495ad2236048c3b3825f092a006422b80e71319048e1a091870521040602d8135067e08941cf840b283e55dc080943f08f2102409181ed27360bea091c47908a212b409a833f0baa173c2058021074a04dc1f384f7096e048c0ad83951a460c7c2308503089904de20582cb096200841ed825302b6048e2ba81d480b704d419f805b0c465844071834d0d4e0a4c1ea828e822f1d443a6900282070f0c7ad40ed8fba133a075c21b09ee12da06ec2630ea21d347d540bd90be04f2049c1291aa5024633c81ac8117018c205407980f2022c1bc908e81171ce43a5908a80f341ec83f8733210501c6031808b019e4a9c0388b6101e20c84182840b0042000c3f88091012601e4164409380c6000c0108091011601c409e824f2736102c3f880cf254e27c43ee83e329ca5bcc13981990296095c3c88c3f01264c34634409380423242048c063019e4a9c045814300e204f45b0824f01e20c840728cfd273627c40c8407180c6022c0678321028601c41c8809100ba05d2048c27100c6022c03880dd00420b22038c0630116033c0a192a700421c2c0388103090a04dc2f58c9100c6102c3ee80cf254e02fc59e89c115a501c6001807101221a648c3409180c602441e980ed00e2033c953808b02861c2c00181cd063e258c38286771aad02460388063019e4a9c01083e3037a0b22038c063004201c41cd850706163242038c0630042000c2804063889e0ef40318003232a08040124063889e08041de812310be113201dc413007501861ac8505018a4374683403b800608ec10082332002003c1d28cbb09fe03aa012c515089900861eb80250042452403140218042113c04883d707c20f74030803b04de000c9a18655242212b4379826b0466038c08b40638042000c22783e10da202441eb806104de12d400c81b506a2115c03883c7205501860f58020807700ec01040258042009401dc1ff094d0096010844f000600941a683dd0022056466340258042113c1378003046600941eb84ad036e00ec7f04025800600842278062804300941eb802102be09bc3d8921103820a9c27d839f091500860af80210406438c05e83dd096a0e94137800301a6024c27f833f04ce07740cd402182be0f841ee888f04de000c0f984a700c20e9c47b80390816024c0108487095d01860f984a700c2057c05e84b5074a09bc00181db0d7206cc27f917703bb077427b825706a209da0eec3a509fe13ec0af826f000647cc2139629047a00820afc0bd0279045e0e8815f130902f61378275017a062c9a184b504ea102c25e869904de000c1f083d719e2088c172913f0cee045c27b91c323e6242c0104117896a09bc00c800303ba0d4422b898d1ba2045c13c872f0e9241d41218ebc84f30a5c83982431d7509de1508cc68043008407181d084eb1a64001836284df09bc00184950a2909be007826e804b0f84012426f84de276c138c123092a033a137c3d70076048c7468fe31fca12541d5424f873e0ef406941f1828e) (ReplayFast.packedGroup 6 0x100c038801908ba017c04c80f30baa065c14284f706e2278c1c940198002005c0098145003200d426080f28033004c0a181070002058400b86bf052600ac14a8145017e03ec025803f03821f740418071147a0e94201804f002a0394249821305b2130427b809901e60c1c2f5819702a209641cc801f27c207c43d9843b003200a40228b2b009231e40c78aba8093157c1108561030a2afa014c2d902323f8c8008fd302f63a4a00fc071010600041d28403002603cc0cb837f147a0c1c00f80292001007e0098143020e012c01f81c10fba020c0388a3d00020e94201804f003e0114654836906c101162c38309231e01aa00fcff7204a3f0c74b801f008900a6025803f0382020c0388a3d00020e94201804f16a201fc39e82b0802f004c0a1810701f60514025803f010600041d28403002e0174014914907a200041d28403010605140a180fb00ba041c3df8071147a065c046827f0dee0bdc99483b6805300040b0804f00e2075490b81d302ae2e0a00bc0130286041c07d8145009600fc0e080830f7e01c400083a5080605840278d8f002e075463d921703a6072422e821302aa01a414883eb005201249cd8cfd2ad9005e025803f0026050c0838d8f038201c400b845d03021f3c148847a802f01c41f44013809600fc0e080710002026c48a804d009600fc00b80010136041c6c781390026070403883a508060fa41f5818100a21f3c37b825704fa2e149cd91be809b005c000809b0272132c18f827c802f004c000809b009600fc0e08071002e1c9c3e987cf23c60602009c0010136012c01f81c101061efc03883a50806058402781d5242e074c22e83770026084c0268141002e2b6c39391e300d20fac35092a312224a6c170802980e228f45c2815f00523d82026c04b007e013c03881d509ee053c1e4404b892a000201fc071147a00041d28403009e0134013817f0286051407d80390152012c03a803f050a03941348170807f00041d28403004e05fc0a2814301f6017408381350baa12c4165840b00e228f4027932104a601640b882f7265200fc0ea405d80020b0c01b805d024101d6026840b00bf1304000404b809a009c2058143020e013c0a2803900be02a405f83a502fe2e145718319009639945b8405f80020a5468d84c1014901363f8807100020584027807503aa074c0aa84510256084c02686f7028e0bcc1ea828f25e2336a026c001074a100c027807100ea07541e7816103a6084c228815518f6020c51e80590132174c02f8143028a072495d847707aa106c176804d1715017e027807103aa0f3c000805900f2026c1d280990ba605840e9821308a205542018b8b00be4e6c99c827d085e4e1202fc05f237d01e6262800080eb020c0388001074a100c04e809b00ea02440cb8059060a0f9c1089311010a060c0f083412672131403c40758002027404d8071147a013c37b814727c20c7c03a91e10f5a214c00b813901560f3c0408f850032039c1a840ab885e000404d8071019a57d41f3824b079902760418001074a100c0388143198e027427b820b0982086407983db032d02760468091879e03ba046c001074a100c038819700b203ca041c00102c20e9419f84310a0e08ac37b805880ff06740ac4069a6524bca032c00109820df202ed28301c9013e03880011e6234e466b8495013601fa018c3750ec1005e0a180010986109a000c017004e1f740a6800100620ca410980cf0022025c0b780fd05821d82018c017004e1f740a680cf012e00c410a80fb09b205bc27c4047820228f200bc0cf00e2005c107833f03ce05140a180b301aa01740558014802f005c0a184f7008e04d40088208808f050c082801709ee05140678071073e025c2d9812d0072013c1be85730faa02a200bc143028a079c0678105008e0cac04b8039002d011e04e814300ba033c1f7814500e22d9414280c0802f01c404e814300ba033c28a84f723160fbc34c923f000200ac0a282b7002e05a4667837b25161c7a000c1e7019e000436880a3006201c434c821b26de017427b867101f613bc3b1809721d60cac00a80690bc600d40604001819e011c000809703ce028c038821b0ada178c95c4047889a033c023807306a5011e023813f019d011e067835307de45d407b8917058500c6067807107f206840f7401780e2033c01884cf0b660fe40bf80b301ca00dc00b8285147a142c06c82cb004e15d42b9804f026e46ac054872b06fa1d8c10386710df215e414a94590daa040c162801905a20cd48d6890522e6306c12a830d1f6d00c60a180278002009c0b9803100e2133c159805703f100c61608000804f0004160800102e619c49ac400180e228f401880270ece1d9404886790dce000402381730816015c984871b0d3e13dc23f854b039e097437d816f024a15e40a0846505e20344024403180ca01c40b9802700621d92032c40b25d2009c0b98765010602b4984856d08fe157434f8767008e1604032808d2732514405a8100811b2b4c621864b0635011e0138173081616040388065099e16cc0fe850b147a17ac02383db15a6087c6214047881601c40b980eb004d00c627b821a804f05cc01382950da2011c1a6803100f3346c8df404780e205cc0138295024604bc05491a907d1009e663815b00e205cc205812f011a05b437382bb0002)))) (q (q (ReplayFast.packedGroup 6 0x1bbc0098003004e02c421983ea804f000c1f4402380060064014801300321c6c01181bf00060fa41f58027022a00ac51e8b8b006a32ec148800101c6000c51e83bb03a226144ae894b034e032c7774035875a113405b81e7030e4e0c234402b867e004c0138113021a1c6c01181bf00061aec1f5402780261c6c00c83a5000658c40148027031900a600084c3014d009e000801300061c6c1d284f909b2008c0df80272662038c05c83ea804f0004009914d0e3658c401181bf004e120c1d183fd065d009e00087dd0f2e021a011c0030032008c51e8073098249f40144023800248d200cc0190046000401380030026102c97b801109321254aa5802a80470004001802700261c6c00c81bf0816008c16692f70022126424a802b013e55a41f5402381e200040018a3d004e0e94009871b003206fc20587dd09720f042558efd0676125465d83090b0e043c55f8b7900ee2f3200cc00100261c6c01a8023045213a44ed87630032038c33886cf098a074201ac00100261c6c001840b0eb600d407880e3059a00cc213403588161d6c93e827c806725041f5402b80261c6c1d280030ec204f451e84ab006645da013d14d0027000400989da803f2b4c0b28cac8027007c0018a3d171601b40bb8012802b03145694013800200543ee840b0026001c0018fe11d1a0d1426495290edd007e00080150fba004c00384dd09221154071839f19be1bec4ed83c1003a10ac78a40158026001c00a84dd092208a422a839f19be000437d80e30452276c1e0801d08563c5a00ac031002a005e60d963f19210056009800715a5004e00b801f00261c5c0158027002a0e2c114936f0cee49ca00ac02700e6005c00a80350516113201ac001002613dc68d8027075a007c00b802b04521d9ca288717196610bc0018a3d002a00c43cb8cdd05e240bc26d82ce806300044ed402b802e000c00a802700e60fac2198013003e00c4147804300021c5c1c59547005500c600182e8805726bc4ed40278026005420587591a36010a009c001000600541d28027005612540698403084e0cfc8209661032a004a015cb8b002a00ac68d829080571304013c0010056009c00f8017074a102c36780110cee0bf416389b48057009c00f8003147a0054039927b005300044ed834500de41247614027802e0054013844d00e606fc001857707d5009e00a83a5027a009c255848c804f00048208426803f00541d284970d32127c05184ab0179005e00b871306790066389822913261d8a00bc0170452137c00c81bf19da1d8a00cc001002a005c01180e309ee037a00bc001002a0e9400b801f003200443ad8757004e04f433d81fb0926410427c40278002000c51e8909002a025c1f583ad1976009c22489c912ba36947f080f91295009e00083a5017210d497f83648033000400a8909002e007c00187dd074a009c04b8d412ba6038c9ee828f07d61aec26c89b50eb226bc1488018804f00044848015004e00ac0148449010d00a60008003147a4d9c014817919761a346a98395006201042c38129179a01f475d403180023ae404980c88057000c1f54029a6ce12544008316804f000407880e2803f0e9403984aa803300044b940178002242400a80ad01c611246748ef6802b000400180a70986000400180a7104e1264aa5840b2a76109c3ab827c80271a3416a400d86460282002c09501120052000c01300021f74002400180260004002c027081601940a140018096004c000833f009e08a459e8c9100e228f4569842321de32ea000c3a50132000426083a5013200a4009800109a6005c0388a3d0806058400c800d011e09a40b48145116a007c0188037006a1d84290827f0af217a402d8db305a20012014c00101f6315200cc3a50132000400c84c3003f13bc0a140198002058400a8013074a026426980190ec2130c24b8145003e03941158cbb074a004c0c682290fba01c451e804f19222cf40ec90ee800b004c00b872b00e228f40008119058a1a2420088f9113600147de8ff11eb63a4480481111f09007e10994510dde1bb41554019874a004ca2c800102c200540c6809909a6005c3ab805908c622d404d8d1b0032039413e40198eae084c11483a500e246d42f481570a3e40f438782651a46060200bc01303d200041d28403092619d433d8761002e13dc9ce40178002004c0f483a50806124c33a867b25ee4e6c68d8cda80270e94025803f0026009c0a1801709ee4c7a00bc013004e050c025803f002e051c9f084f70f6646aa00bc04f00020e942018071147a012c0418013081616040138143028a00e403f8019002e131c0be401980024014260815e802f004c00b90290ea22d4200bc7450e923fba009c04b007e01c40e0801907d2012c01f80830026005c00c831f003e02340a181071b1e0e9422e8e012a921f3c33a8029170a3afc1b497028053005c1d2804b007e006422e95490cea19dc0098143020e363c18f898d16a20a8c2708296803f012c01f80130032005c0a281c1010601c400083a502c2013c0ea8c7b242e074c0e4845d02aa5524339867725460faa00cc0170026050c0838145009600fc04187bf00020e942018161009e01c4015801903aa31ec0e9815703921174109815507a201a437d81b9035d006600080170d7e00ac00981450286012c01f8083074a) (q (ReplayFast.packedGroup 5 0x6e018800100de08bc0d38e930a2e3e1a003c0d3026a007401d803f000b000c01887f1000a2c7c1ad85051fc100161d28001000600c40d5891f24c6062400d82a5000e042c37b80c703ae1bec0e184f5000a074407080371fce3ee41b6807a807f000c663403b84da2cf200ec0030062160465d803b007e069c02081f509d6129c2408cc90a0a3e1400e8e90808332ec01f8c91128e43b4452800300623424663403f806206ac51e403b806206ac51e86090a26069c96288591016159201cc001023d00d60018458804b000c0124033867e23a200ec03b00a5004e0098b848023000c054400d80023ce2001c003001a3242001c3a500620044009800304520f541ed818d0962102c16585d50bd60cfc2c08253147a2a9400e8c22802b4114748400d874a00540188403023a01bc01a800d074a12ac2018032801b0e9400a803108060474037839f001a063201ac3a5080612ac1f781e7073e083c01480350a7600040f38003257205244d78030806b00040018769084a574cb24890f089900a61d280010a6e15241204015800628f400a8039074a00c401f8029006a531c00a84fd031a026426987dd0b0201bc0208043083a10dc022842503c6000401a84d300065922022c58102ba092459e404380021beca638003039606940338e9a80832b5c5608a990886104201fc02907a2004a01cc33f15a500d601480351976004c6568b3d051204c201ac015005200c4569850d0a122f6c1a780c2802b00a427e8014806700041d281e7027e08fa00ac3a5000200c42118217000604ec01987dd147a0634205839f0b0200544b6884921da00d40718efb0796140c65d8cad0376251c08d84e1167a181c8a6820d17b900d6211803112da212c4538029002608b460d843f06860a7c0984033999a17dc22180130052000c51e8dbb026100ae1e5803080530044635401d82c60c9410f4011874a000c0088229031a28f4009839f22e212c42ea833f07b60b2c12985eb006200740148abf152e059c7b240299eca03fc1a440118002276c6488003147a00a4202802b067e134c1d2806f067e0634279800d80220032015c029092a000401484050aba01bc01587dd068a005418d821d03623fc2015c06f2dce10f4001802b0712011a015cd69157d00a61d08cbb0052096a006c00100060f2c13e8e912c92015c00640298006036a006c0010019009e1bf81530042065c66385051eb5008e03680608033018c2d9401380261c6c01180190462453a00cc0010026008c16684e9000604340898027005200643ad80328033004c00c871b096d00a6009833f00a9009e0008013021a008c65984e925ee) (ReplayFast.packedGroup 4 0xac0138551001e00640168a3d002605ac55f402781da0012001c003004e00c2011d1d700610086001814a803f000c28a40018002411200ec03100060d1a00dc06f006100660009542802f07dc0184015800214c2009c0c5006100362828030801704cc0184007800630fa002c00300620014003803f067e0e7c0108a3d004e002c1ed8c428017008451e803115a6007c0118b8a800f000c66380051922001c220843f167a453460d400780620d6c19f94f515a500160008031000a002c0108007018a28f400680d30762004c77d8531003e3d6a009c03100061414663400d800600c4000800b004228f400380c5000a08cc03780151df5002e0028ad300163244018963f29e2212c4538b3d000600c447e936b222610340098c1718d208b4063400b800a453456980170061001e5698005800a04240038001006206ac002800b1049001e01881ab147a00142028cbb076601bc74981e700520092002c3a5013200c4000800509a613cc0d580070906109421a81a50049001e01884f3035600340124005800600c40038cbb035628f400c8ca9026a14140028b2b034e36bc7c281d518f600cc01c803d09ae146c6064005800632a4117826d000900660188001035628f465d801900de0ecc00d801d1655001e1d280070032026200ec02f1d25))) (q (ReplayFast.packedGroup 3 0x49d40074007806a0f3c0034019801e2b4c0008cbb167a02bc666400f804e32b2004ca3d0012003a00bc1a70c12250c1f680f4801f000465d84e3096a1e44007803f167a000465d8609002e306a007c02715122afc1438a52801300143ee891b09ee51a2000c0050fba000419f850a8003003c1d68063147a006c004802722f200ac7488ff10002087477d8013157d002600783ad00c600143ee8135067e002413e80010049002600783ad00c628f400d802b004e00140e28801232a00247418ed10e7e0082007c0050fba140c00f80050fba00ac0138473067e003c09e939f024e004c569400f800a1f74239833f0942) (q (ReplayFast.packedGroup 2 0x2b40008005147a32ec01387dd00062b4c0088cad000e2cf40d380170f22528c009820503aa00547774007807e00143ee800300222dec3c88c2d003a000451e8cbb004e32b42c38ad30026008c0068849109e2344416800b01d20ebc0cf80ba8007000451e802700120064001800715a600340098efb0966) (ReplayFast.packedGroup 0 0xa1f7404580050fba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39401 : (runProg 6 (evenMask 217) (s39401,get4 s39401 0) p39401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h16 h60 h62 h80 h88 h92 h99 h102 h103 h104 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4721 u60 60) u62 62) u124 124) u126 126)
  have u81 := (R (R (R (R Z4722 u60 60) u62 62) u124 124) u126 126)
  have u33 := (R (R (R (R Z4723 u60 60) u62 62) u124 124) u126 126)
  have u97 := (R (R (R (R Z4724 u60 60) u62 62) u124 124) u126 126)
  have u38 := (R (R (R (R (R Z5814 u60 60) u62 62) u102 102) u124 124) u126 126)
  have good : Claims4 f s39401 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3320,(R (R (R Z7461 u16 16) u80 80) u104 104),(R u1 Z3 1)⟩,⟨(R u92 Z611 92),Z4953,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u93 Z1486 93),(R (R Z5539 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2383 45),Z6438,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z172,Z3536,(R (R Z7665 u88 88) u104 104),Z172⟩,⟨Z967,Z5103,Z967,Z967⟩,⟨(R Z1736 u33 33),(R (R Z5736 u62 62) u126 126),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2557 113),Z6754,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3811,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1146,(R (R Z5232 u60 60) u124 124),Z1146,Z1146⟩,⟨(R u38 Z2044 38),Z6012,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2802,(R (R Z6941 u16 16) u80 80),Z2802,Z2802⟩⟩,⟨⟨Z497,Z4806,Z497,Z497⟩,⟨Z1316,Z5407,Z1316,Z1316⟩,⟨Z2242,(R (R Z6234 u16 16) u80 80),Z2242,Z2242⟩,⟨(R Z2970 u60 60),(R (R (R Z7295 u16 16) u80 80) u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3373,(R (R Z7478 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z696,Z5001,Z696,Z696⟩,⟨(R u29 Z1502 29),(R (R Z5595 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2435,(R Z6486 u88 88),Z2435,Z2435⟩⟩,⟨⟨Z189,Z3602,(R Z7746 u104 104),Z189⟩,⟨Z999,Z5132,Z999,Z999⟩,⟨(R u103 (R u99 Z1809 99) 103),(R (R Z5787 u60 60) u124 124),(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u113 Z2614 113),Z6796,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z359,Z3875,Z359,Z359⟩,⟨Z1187,(R (R Z5266 u62 62) u126 126),Z1187,Z1187⟩,⟨(R Z2133 u97 97),Z6052,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u103 Z2830 103),(R Z7010 u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z515,(R (R Z4836 u62 62) u126 126),Z515,Z515⟩,⟨Z1360,Z5439,Z1360,Z1360⟩,⟨Z2273,(R (R Z6300 u16 16) u80 80),Z2273,Z2273⟩,⟨Z3037,(R Z7337 u88 88),Z3037,Z3037⟩⟩⟩,⟨⟨⟨Z87,Z3432,(R Z7506 u88 88),Z87⟩,⟨(R Z774 u80 80),(R (R Z5056 u62 62) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1556 29),Z5649,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6604 u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨(R u38 Z256 38),Z3675,(R Z7808 u104 104),(R u38 Z256 38)⟩,⟨(R u92 Z1035 92),(R (R Z5176 u62 62) u126 126),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u99 Z1852 99),(R (R Z5863 u60 60) u124 124),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2666,(R Z6828 u88 88),Z2666,Z2666⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4751,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1208,(R (R Z5312 u62 62) u126 126),Z1208,Z1208⟩,⟨Z2173,Z6106,Z2173,Z2173⟩,⟨Z2852,Z7089,Z2852,Z2852⟩⟩,⟨⟨Z548,(R (R Z4865 u60 60) u124 124),Z548,Z548⟩,⟨Z1400,Z5469,Z1400,Z1400⟩,⟨(R u45 Z2303 45),(R (R Z6342 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7405 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3488,(R Z7605 u104 104),(R u99 (R u65 Z129 65) 99)⟩,⟨Z924,Z5077,Z924,Z924⟩,⟨(R u93 Z1594 93),(R (R Z5695 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2524 49),Z6656,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z296 u102 102),Z3758,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1114,Z5204,Z1114,Z1114⟩,⟨(R u38 Z1936 38),(R (R Z5970 u16 16) u80 80),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u113 Z2720 113),Z6869,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z465,Z4783,Z465,Z465⟩,⟨Z1226,Z5345,Z1226,Z1226⟩,⟨Z2199,Z6154,Z2199,Z2199⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z7197 u16 16) u80 80),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z569,Z4907,Z569,Z569⟩,⟨(R u92 Z1456 92),Z5515,(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R u109 Z2323 109),Z6388,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3273,(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),Z3273,Z3273⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3328,(R (R (R Z7465 u16 16) u80 80) u104 104),(R u65 Z19 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4962,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1490 93),(R (R Z5549 u62 62) u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2395 45),(R Z6456 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z177,Z3547,(R Z7673 u88 88),Z177⟩,⟨Z980,(R (R Z5112 u60 60) u124 124),Z980,Z980⟩,⟨Z1758,(R (R Z5740 u60 60) u124 124),Z1758,Z1758⟩,⟨(R u49 Z2576 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z340,Z3823,Z340,Z340⟩,⟨Z1153,(R (R Z5244 u60 60) u124 124),Z1153,Z1153⟩,⟨Z2048,Z6020,Z2048,Z2048⟩,⟨(R Z2811 u39 39),(R (R Z6945 u16 16) u80 80),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z501,Z4812,Z501,Z501⟩,⟨(R Z1330 u28 28),Z5414,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2247,Z6242,Z2247,Z2247⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7301 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3390,(R (R Z7482 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R Z720 u80 80),(R (R Z5009 u60 60) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1508 29),Z5604,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2457 u16 16),Z6542,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z193,Z3616,Z7757,Z193⟩,⟨Z1008,Z5141,Z1008,Z1008⟩,⟨Z1830,(R (R Z5847 u60 60) u124 124),Z1830,Z1830⟩,⟨Z2628,Z6808,Z2628,Z2628⟩⟩,⟨⟨Z366,Z3883,Z366,Z366⟩,⟨(R Z1195 u88 88),(R (R Z5275 u62 62) u126 126),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2148,(R Z6070 u104 104),Z2148,Z2148⟩,⟨Z2835,Z7017,Z2835,Z2835⟩⟩,⟨⟨Z522,(R (R Z4846 u60 60) u124 124),Z522,Z522⟩,⟨(R Z1382 u28 28),Z5443,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2281,(R (R Z6310 u16 16) u80 80),Z2281,Z2281⟩,⟨Z3043,(R Z7354 u104 104),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3451,(R Z7510 u88 88),(R u1 Z91 1)⟩,⟨Z898,Z5060,Z898,Z898⟩,⟨(R u29 Z1566 29),Z5656,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2496 49),(R Z6614 u104 104),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u38 Z265 38),Z3694,Z7818,(R u38 Z265 38)⟩,⟨(R u29 Z1050 29),(R (R Z5181 u62 62) u126 126),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1859,(R (R Z5870 u60 60) u124 124),Z1859,Z1859⟩,⟨(R Z2675 u124 124),Z6843,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4764,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1212,Z5317,Z1212,Z1212⟩,⟨Z2177,Z6118,Z2177,Z2177⟩,⟨Z2856,(R Z7145 u104 104),Z2856,Z2856⟩⟩,⟨⟨Z555,(R (R Z4887 u62 62) u126 126),Z555,Z555⟩,⟨Z1404,Z5488,Z1404,Z1404⟩,⟨(R u45 Z2307 45),Z6350,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3234,(R (R Z7409 u16 16) u80 80),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z150,Z3495,Z7612,Z150⟩,⟨(R Z930 u81 81),(R (R Z5085 u60 60) u124 124),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R Z1627 u16 16) u28 28),(R (R Z5702 u60 60) u124 124),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u49 Z2529 49),Z6690,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z300,Z3762,Z300,Z300⟩,⟨Z1119,Z5208,Z1119,Z1119⟩,⟨(R u38 Z1948 38),Z5978,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u38 Z2750 38),Z6875,(R u38 Z2750 38),(R u38 Z2750 38)⟩⟩,⟨⟨Z476,Z4788,Z476,Z476⟩,⟨(R u29 Z1260 29),(R (R Z5360 u60 60) u124 124),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2213 u35 35),Z6164,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R u49 Z2895 49),(R (R Z7201 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4920,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R (R u92 Z1464 92) u124 124),Z5520,(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,⟨(R u109 Z2328 109),Z6398,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3299,(R (R (R Z7430 u16 16) u80 80) u88 88),Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3339,(R (R Z7469 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4968,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1494 93),(R (R Z5574 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2411 109),(R Z6468 u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z181,Z3572,(R Z7681 u88 88),Z181⟩,⟨(R Z986 u81 81),Z5117,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1762 u97 97),(R (R (R (R Z5750 u60 60) u62 62) u124 124) u126 126),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2588 49),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3843,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1160,Z5248,Z1160,Z1160⟩,⟨Z2083,Z6030,Z2083,Z2083⟩,⟨Z2817,(R (R Z6974 u88 88) u104 104),Z2817,Z2817⟩⟩,⟨⟨Z505,Z4819,Z505,Z505⟩,⟨Z1343,Z5420,Z1343,Z1343⟩,⟨Z2255,Z6270,Z2255,Z2255⟩,⟨Z2999,(R (R Z7306 u16 16) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3401,(R (R Z7487 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R Z745 u16 16),(R (R Z5039 u60 60) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1529 93),Z5610,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2461 u16 16),Z6552,(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨Z218,Z3620,(R Z7799 u104 104),Z218⟩,⟨Z1018,Z5147,Z1018,Z1018⟩,⟨Z1834,(R (R Z5852 u62 62) u126 126),Z1834,Z1834⟩,⟨(R Z2650 u60 60),Z6815,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R Z375 u16 16),Z4735,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1199 u88 88),(R (R Z5300 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2153,Z6080,Z2153,Z2153⟩,⟨Z2844,(R (R (R Z7070 u16 16) u80 80) u88 88),Z2844,Z2844⟩⟩,⟨⟨Z539,Z4852,Z539,Z539⟩,⟨(R u92 Z1388 92),(R (R Z5452 u62 62) u126 126),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R Z2291 u124 124),(R (R Z6326 u16 16) u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R Z3048 u124 124),Z7384,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3456,Z7552,(R u65 Z115 65)⟩,⟨(R Z905 u17 17),Z5069,(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R u93 Z1580 93),(R (R Z5661 u62 62) u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2507 113),(R Z6622 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z276,Z3716,Z7836,Z276⟩,⟨(R u93 Z1077 93),Z5189,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1871,(R Z5907 u88 88),Z1871,Z1871⟩,⟨(R Z2679 u124 124),(R Z6857 u104 104),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4768,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1216,(R (R Z5324 u60 60) u124 124),Z1216,Z1216⟩,⟨Z2183,Z6132,Z2183,Z2183⟩,⟨Z2860,(R (R Z7173 u16 16) u80 80),Z2860,Z2860⟩⟩,⟨⟨Z559,Z4893,Z559,Z559⟩,⟨(R u92 Z1441 92),Z5495,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u109 Z2315 109),Z6364,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3244,(R (R (R Z7415 u16 16) u80 80) u104 104),Z3244,Z3244⟩⟩⟩,⟨⟨⟨Z160,Z3501,(R Z7645 u88 88),Z160⟩,⟨(R Z934 u81 81),Z5089,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1631 u16 16) u28 28),Z5710,(R (R Z1631 u16 16) u28 28),(R (R Z1631 u16 16) u28 28)⟩,⟨(R u113 Z2549 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z314,Z3767,Z314,Z314⟩,⟨Z1131,Z5212,Z1131,Z1131⟩,⟨(R u103 Z2019 103),Z5990,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R (R Z2781 u102 102) u126 126),(R Z6920 u88 88),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨Z485,Z4795,Z485,Z485⟩,⟨(R u93 Z1281 93),(R (R Z5370 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u99 Z2220 99),Z6178,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R u113 Z2928 113),(R (R Z7230 u88 88) u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z593,Z4938,Z593,Z593⟩,⟨(R u29 Z1470 29),Z5526,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2333 45),(R Z6418 u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R Z3312 u124 124) u126 126),(R (R (R Z7445 u16 16) u80 80) u104 104),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3357,(R (R Z7473 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z692 u16 16),Z4978,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1498 93),(R (R Z5582 u62 62) u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2421 109),(R Z6478 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z185,Z3589,(R Z7742 u104 104),Z185⟩,⟨Z992,(R (R Z5125 u62 62) u126 126),Z992,Z992⟩,⟨(R u103 (R u99 Z1798 99) 103),(R (R Z5776 u60 60) u124 124),(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u113 (R u99 Z2604 99) 113),(R (R Z6789 u16 16) u80 80),(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨Z353,Z3857,Z353,Z353⟩,⟨Z1169,Z5257,Z1169,Z1169⟩,⟨(R u109 Z2116 109),(R (R Z6044 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2822,(R Z6993 u104 104),Z2822,Z2822⟩⟩,⟨⟨Z509,(R (R Z4824 u62 62) u126 126),Z509,Z509⟩,⟨(R u92 Z1349 92),(R (R Z5428 u60 60) u124 124),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R Z2268 u60 60),Z6282,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R Z3021 u60 60),Z7314,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3413,Z7496,(R u65 Z68 65)⟩,⟨Z750,(R (R Z5051 u60 60) u124 124),Z750,Z750⟩,⟨(R Z1552 u126 126),Z5639,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6560,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨(R u65 Z232 65),Z3637,(R Z7804 u104 104),(R u65 Z232 65)⟩,⟨Z1025,(R (R Z5155 u62 62) u126 126),Z1025,Z1025⟩,⟨Z1838,Z5859,Z1838,Z1838⟩,⟨(R Z2654 u60 60),(R Z6822 u88 88),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z380,Z4741,Z380,Z380⟩,⟨Z1204,(R (R Z5308 u62 62) u126 126),Z1204,Z1204⟩,⟨Z2165,Z6088,Z2165,Z2165⟩,⟨Z2848,(R (R Z7079 u16 16) u80 80),Z2848,Z2848⟩⟩,⟨⟨Z544,(R (R Z4857 u62 62) u126 126),Z544,Z544⟩,⟨(R u92 Z1392 92),Z5460,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u45 Z2297 45),(R (R Z6334 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3463,(R Z7573 u88 88),(R u65 Z125 65)⟩,⟨Z920,Z5073,Z920,Z920⟩,⟨(R u93 Z1590 93),Z5687,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2515 113),Z6632,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z287,Z3733,Z287,Z287⟩,⟨Z1095,Z5193,Z1095,Z1095⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5960,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2700 49),(R Z6862 u104 104),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u65 Z452 65),Z4773,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1220,Z5330,Z1220,Z1220⟩,⟨Z2187,Z6144,Z2187,Z2187⟩,⟨Z2871,(R (R Z7192 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨Z563,Z4900,Z563,Z563⟩,⟨(R u92 Z1447 92),(R (R Z5504 u62 62) u126 126),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u109 Z2319 109),Z6380,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3261,(R (R Z7419 u16 16) u80 80),Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z164,Z3527,(R (R Z7660 u88 88) u104 104),Z164⟩,⟨(R Z957 u17 17),Z5098,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5732,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2553 113),Z6730,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z329,Z3795,Z329,Z329⟩,⟨(R Z1142 u88 88),Z5221,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6002,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z6936 u16 16) u80 80),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z491,Z4799,Z491,Z491⟩,⟨(R u93 Z1293 93),(R (R Z5400 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u99 Z2229 99),(R Z6202 u104 104),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z2942,Z7278,Z2942,Z2942⟩⟩,⟨⟨(R u92 Z601 92),Z4948,(R u92 Z601 92),(R u92 Z601 92)⟩,⟨(R u29 Z1477 29),Z5532,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2356 109),Z6426,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R Z7449 u16 16) u80 80),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3321,(R (R (R Z7462 u16 16) u80 80) u104 104),(R u1 Z4 1)⟩,⟨(R Z613 u80 80),Z4955,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1487 93),Z5541,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2385 45),Z6442,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z173,Z3540,(R (R Z7666 u88 88) u104 104),Z173⟩,⟨Z968,Z5104,Z968,Z968⟩,⟨Z1752,Z5737,Z1752,Z1752⟩,⟨(R u113 Z2558 113),(R Z6756 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z334,Z3818,Z334,Z334⟩,⟨(R Z1147 u88 88),(R (R Z5233 u62 62) u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u38 Z2045 38),Z6014,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2805,(R (R Z6942 u16 16) u80 80),Z2805,Z2805⟩⟩,⟨⟨Z498,Z4809,Z498,Z498⟩,⟨Z1327,Z5411,Z1327,Z1327⟩,⟨Z2243,(R (R Z6235 u16 16) u80 80),Z2243,Z2243⟩,⟨Z2982,(R (R Z7297 u16 16) u80 80),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3382,(R (R Z7479 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z714,Z5005,Z714,Z714⟩,⟨(R u29 Z1503 29),(R (R Z5596 u62 62) u126 126),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2440,(R Z6490 u88 88),Z2440,Z2440⟩⟩,⟨⟨Z190,Z3613,(R Z7747 u104 104),Z190⟩,⟨Z1001,(R (R Z5135 u60 60) u124 124),Z1001,Z1001⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5838,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z6799,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨Z360,Z3880,Z360,Z360⟩,⟨Z1190,Z5267,Z1190,Z1190⟩,⟨Z2136,(R Z6054 u88 88),Z2136,Z2136⟩,⟨Z2831,(R Z7011 u104 104),Z2831,Z2831⟩⟩,⟨⟨Z517,Z4837,Z517,Z517⟩,⟨Z1376,(R (R Z5440 u60 60) u124 124),Z1376,Z1376⟩,⟨Z2275,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2275,Z2275⟩,⟨Z3038,(R Z7338 u88 88),Z3038,Z3038⟩⟩⟩,⟨⟨⟨Z88,Z3433,(R Z7507 u88 88),Z88⟩,⟨Z776,Z5057,Z776,Z776⟩,⟨(R u29 Z1557 29),(R (R (R (R Z5650 u60 60) u62 62) u124 124) u126 126),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2490 49),(R Z6606 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z261,Z3677,(R Z7811 u104 104),Z261⟩,⟨(R Z1038 u88 88),Z5177,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u99 Z1853 99),(R (R (R (R Z5866 u60 60) u62 62) u124 124) u126 126),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2667,(R Z6840 u104 104),Z2667,Z2667⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4752,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1209,Z5313,Z1209,Z1209⟩,⟨Z2174,Z6108,Z2174,Z2174⟩,⟨Z2853,(R Z7099 u104 104),Z2853,Z2853⟩⟩,⟨⟨Z550,(R (R Z4866 u62 62) u126 126),Z550,Z550⟩,⟨Z1401,(R (R Z5470 u60 60) u124 124),Z1401,Z1401⟩,⟨(R u45 Z2304 45),(R (R Z6344 u16 16) u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7406 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3489,(R Z7606 u104 104),(R u99 (R u65 Z130 65) 99)⟩,⟨Z926,Z5078,Z926,Z926⟩,⟨(R u93 Z1595 93),(R (R Z5696 u62 62) u126 126),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2525 49),Z6658,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z297 u102 102),Z3759,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1116,(R (R Z5205 u60 60) u124 124),Z1116,Z1116⟩,⟨(R u38 Z1937 38),(R (R Z5972 u16 16) u80 80),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2726 113),Z6872,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z471,Z4784,Z471,Z471⟩,⟨Z1227,(R (R Z5349 u60 60) u124 124),Z1227,Z1227⟩,⟨(R Z2210 u35 35),Z6156,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z7198 u16 16) u80 80),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z574,Z4911,Z574,Z574⟩,⟨(R (R u92 Z1461 92) u124 124),Z5517,(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨(R u109 Z2324 109),Z6390,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3274,(R (R (R Z7427 u16 16) u80 80) u88 88),Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3333,(R (R (R Z7466 u16 16) u80 80) u104 104),(R u65 Z20 65)⟩,⟨(R u45 (R u29 Z637 29) 45),(R (R Z4963 u60 60) u124 124),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1491 93),Z5566,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2398 45),(R (R Z6462 u88 88) u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z178,Z3559,(R Z7674 u88 88),Z178⟩,⟨(R Z983 u81 81),(R (R Z5113 u62 62) u126 126),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R Z1759 u97 97) u102 102),(R (R Z5741 u62 62) u126 126),(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨(R u49 Z2577 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3825,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1154,(R (R Z5245 u62 62) u126 126),Z1154,Z1154⟩,⟨Z2049,Z6022,Z2049,Z2049⟩,⟨(R Z2812 u39 39),(R Z6947 u88 88),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z502,Z4814,Z502,Z502⟩,⟨(R u92 Z1335 92),(R (R (R (R Z5415 u60 60) u62 62) u124 124) u126 126),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2249,(R Z6246 u88 88),Z2249,Z2249⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R Z7302 u16 16) u80 80),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3393,(R (R Z7484 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R Z721 u80 80),(R (R Z5010 u62 62) u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1526 u62 62),(R (R Z5605 u60 60) u124 124),(R Z1526 u62 62),(R Z1526 u62 62)⟩,⟨(R Z2458 u16 16),Z6544,(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨Z194,Z3617,Z7758,Z194⟩,⟨(R Z1010 u28 28),Z5142,(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1831,(R (R Z5848 u62 62) u126 126),Z1831,Z1831⟩,⟨Z2644,(R Z6810 u104 104),Z2644,Z2644⟩⟩,⟨⟨Z369,Z3884,Z369,Z369⟩,⟨(R Z1196 u88 88),(R (R Z5295 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2150,(R Z6072 u104 104),Z2150,Z2150⟩,⟨Z2840,Z7066,Z2840,Z2840⟩⟩,⟨⟨Z524,(R (R Z4847 u62 62) u126 126),Z524,Z524⟩,⟨(R Z1383 u28 28),Z5447,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2283,(R (R Z6312 u16 16) u80 80),Z2283,Z2283⟩,⟨Z3044,(R Z7371 u104 104),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3452,(R Z7511 u88 88),(R u1 Z99 1)⟩,⟨Z900,Z5061,Z900,Z900⟩,⟨(R u29 Z1567 29),Z5657,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2499 49),(R Z6616 u104 104),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u38 Z267 38),Z3696,Z7822,(R u38 Z267 38)⟩,⟨(R u29 Z1051 29),Z5182,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1860,(R (R Z5871 u62 62) u126 126),Z1860,Z1860⟩,⟨(R Z2676 u124 124),Z6846,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4765 u60 60) u124 124),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1213,Z5320,Z1213,Z1213⟩,⟨Z2179,Z6120,Z2179,Z2179⟩,⟨Z2857,(R Z7148 u104 104),Z2857,Z2857⟩⟩,⟨⟨Z556,Z4888,Z556,Z556⟩,⟨Z1406,Z5490,Z1406,Z1406⟩,⟨(R u45 Z2312 45),Z6352,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3235,(R (R Z7410 u16 16) u80 80),Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z152,Z3496,Z7618,Z152⟩,⟨(R Z931 u81 81),(R (R Z5086 u62 62) u126 126),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z1628 u28 28),(R (R (R (R Z5705 u60 60) u62 62) u124 124) u126 126),(R Z1628 u28 28),(R Z1628 u28 28)⟩,⟨(R u49 Z2530 49),Z6692,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z303,Z3763,Z303,Z303⟩,⟨Z1121,Z5209,Z1121,Z1121⟩,⟨(R u38 Z1949 38),Z5980,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R Z2756 u62 62),(R (R Z6886 u16 16) u80 80),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z478,Z4789,Z478,Z478⟩,⟨(R u29 Z1261 29),(R (R Z5361 u62 62) u126 126),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2214 u35 35),Z6170,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R u49 Z2908 49),(R Z7203 u88 88),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z589 u28 28),(R (R Z4934 u60 60) u124 124),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R (R u92 Z1465 92) u124 124),Z5521,(R (R u92 Z1465 92) u124 124),(R (R u92 Z1465 92) u124 124)⟩,⟨Z2329,(R Z6402 u88 88),Z2329,Z2329⟩,⟨Z3300,(R (R (R Z7431 u16 16) u80 80) u88 88),Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3351,(R (R Z7470 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4973,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1495 93),(R (R Z5575 u62 62) u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2412 109),(R Z6470 u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z182,Z3574,(R Z7683 u88 88),Z182⟩,⟨(R Z988 u81 81),Z5121,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z1763 u97 97) u102 102),(R (R Z5751 u60 60) u124 124),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u49 Z2590 49),(R (R Z6786 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3847,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1164,Z5254,Z1164,Z1164⟩,⟨(R u45 Z2084 45),Z6034,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2819 103),(R Z6975 u88 88),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z506,Z4820,Z506,Z506⟩,⟨(R u92 Z1344 92),Z5421,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2257,Z6276,Z2257,Z2257⟩,⟨Z3017,Z7307,Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3403,(R (R Z7488 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R Z746 u16 16),Z5041,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1531 93),(R (R Z5615 u62 62) u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2467,Z6554,Z2467,Z2467⟩⟩,⟨⟨(R u65 Z221 65),Z3632,(R Z7801 u104 104),(R u65 Z221 65)⟩,⟨Z1019,Z5150,Z1019,Z1019⟩,⟨Z1835,(R (R Z5854 u60 60) u124 124),Z1835,Z1835⟩,⟨Z2651,Z6817,Z2651,Z2651⟩⟩,⟨⟨(R Z377 u16 16),Z4737,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1200,(R (R Z5301 u62 62) u126 126),Z1200,Z1200⟩,⟨Z2156,Z6082,Z2156,Z2156⟩,⟨Z2845,(R (R (R Z7074 u16 16) u80 80) u104 104),Z2845,Z2845⟩⟩,⟨⟨Z541,Z4853,Z541,Z541⟩,⟨(R u92 Z1389 92),Z5453,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R Z2292 u124 124),(R (R Z6328 u16 16) u80 80),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R Z3049 u124 124),Z7387,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3458,Z7553,(R u65 Z116 65)⟩,⟨(R Z906 u17 17),(R (R Z5070 u60 60) u124 124),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u93 Z1581 93),Z5662,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2508 113),(R Z6624 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z281,Z3719,Z281,Z281⟩,⟨(R u93 Z1082 93),(R (R (R (R Z5190 u60 60) u62 62) u124 124) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 (R u38 Z1879 38) 45),Z5954,(R u45 (R u38 Z1879 38) 45),(R u45 (R u38 Z1879 38) 45)⟩,⟨(R Z2680 u124 124),(R Z6858 u104 104),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4769,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1217,(R (R Z5325 u62 62) u126 126),Z1217,Z1217⟩,⟨Z2184,(R Z6138 u104 104),Z2184,Z2184⟩,⟨Z2864,(R (R Z7188 u16 16) u80 80),Z2864,Z2864⟩⟩,⟨⟨Z560,(R (R Z4895 u60 60) u124 124),Z560,Z560⟩,⟨(R u92 Z1442 92),(R (R Z5496 u60 60) u124 124),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u109 Z2316 109),Z6374,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3246,(R (R Z7416 u16 16) u80 80),Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z161,Z3505,(R Z7647 u88 88),Z161⟩,⟨Z936,Z5090,Z936,Z936⟩,⟨(R (R Z1632 u16 16) u28 28),Z5711,(R (R Z1632 u16 16) u28 28),(R (R Z1632 u16 16) u28 28)⟩,⟨(R u113 Z2550 113),Z6717,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z321,Z3773,Z321,Z321⟩,⟨Z1139,Z5218,Z1139,Z1139⟩,⟨(R u103 (R u99 Z2020 99) 103),Z5992,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨(R Z2782 u126 126),(R (R Z6932 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z486,(R (R Z4796 u60 60) u124 124),Z486,Z486⟩,⟨(R u93 Z1286 93),(R (R Z5371 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u99 Z2223 99),Z6182,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u113 Z2933 113),(R Z7249 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u92 Z594 92),Z4939,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u29 Z1472 29),(R (R Z5529 u60 60) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 (R u38 Z2334 38) 45),(R Z6420 u104 104),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,⟨(R (R Z3313 u124 124) u126 126),(R (R Z7446 u16 16) u80 80),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3359,(R (R Z7474 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R Z693 u16 16),Z4981,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1499 93),(R (R (R (R Z5584 u60 60) u62 62) u124 124) u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6480 u88 88),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z186,Z3591,(R Z7743 u104 104),Z186⟩,⟨Z993,Z5126,Z993,Z993⟩,⟨(R u99 Z1799 99),Z5778,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u113 Z2605 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z354,Z3861,Z354,Z354⟩,⟨Z1170,Z5262,Z1170,Z1170⟩,⟨(R u109 Z2121 109),Z6046,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2823 103),Z6994,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z510,Z4825,Z510,Z510⟩,⟨Z1352,(R (R Z5429 u62 62) u126 126),Z1352,Z1352⟩,⟨Z2269,(R (R Z6294 u16 16) u80 80),Z2269,Z2269⟩,⟨(R Z3022 u60 60),Z7316,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3417,Z7498,(R u65 Z69 65)⟩,⟨(R Z771 u80 80),(R (R Z5052 u62 62) u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1553,(R (R Z5640 u60 60) u124 124),Z1553,Z1553⟩,⟨(R Z2484 u80 80),Z6562,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u65 Z233 65),Z3639,(R Z7805 u104 104),(R u65 Z233 65)⟩,⟨(R u92 Z1029 92),Z5172,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R u99 Z1846 99),(R (R (R (R Z5860 u60 60) u62 62) u124 124) u126 126),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2660,(R Z6824 u88 88),Z2660,Z2660⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4744,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1205,Z5309,Z1205,Z1205⟩,⟨Z2166,Z6090,Z2166,Z2166⟩,⟨Z2849,(R (R Z7080 u16 16) u80 80),Z2849,Z2849⟩⟩,⟨⟨Z545,Z4858,Z545,Z545⟩,⟨(R u92 Z1394 92),(R (R Z5461 u60 60) u124 124),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u45 Z2298 45),(R (R Z6336 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7401 u16 16) u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3464,(R Z7575 u88 88),(R u65 Z126 65)⟩,⟨Z921,Z5074,Z921,Z921⟩,⟨(R u93 Z1591 93),(R (R Z5690 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6636,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z290,Z3735,Z290,Z290⟩,⟨Z1107,Z5194,Z1107,Z1107⟩,⟨(R u38 Z1925 38),Z5962,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2708 113),Z6863,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z455,Z4777,Z455,Z455⟩,⟨Z1221,(R (R Z5337 u60 60) u124 124),Z1221,Z1221⟩,⟨Z2188,Z6146,Z2188,Z2188⟩,⟨Z2877,(R (R (R Z7194 u16 16) u80 80) u104 104),Z2877,Z2877⟩⟩,⟨⟨Z564,(R (R (R (R Z4901 u60 60) u62 62) u124 124) u126 126),Z564,Z564⟩,⟨(R u92 Z1450 92),(R (R (R (R Z5506 u60 60) u62 62) u124 124) u126 126),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u109 Z2320 109),Z6382,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3263,(R (R Z7421 u16 16) u80 80),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z165,Z3528,(R (R Z7661 u88 88) u104 104),Z165⟩,⟨(R Z958 u17 17),(R (R Z5099 u60 60) u124 124),(R Z958 u17 17),(R Z958 u17 17)⟩,⟨Z1712,Z5733,Z1712,Z1712⟩,⟨(R u113 Z2554 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3797,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1143 u88 88),Z5223,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u38 Z2041 38),Z6004,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R (R Z2786 u102 102) u126 126),(R (R (R Z6938 u16 16) u80 80) u104 104),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨Z492,Z4800,Z492,Z492⟩,⟨(R u93 Z1299 93),Z5402,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u99 Z2230 99),Z6210,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z2956,Z7282,Z2956,Z2956⟩⟩,⟨⟨(R u92 Z605 92),(R (R Z4949 u60 60) u124 124),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u29 Z1483 29),Z5535,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2359 109),Z6428,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3317,(R (R Z7450 u16 16) u80 80),Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3323,(R (R (R Z7463 u16 16) u80 80) u104 104),(R u1 Z5 1)⟩,⟨Z618,Z4959,Z618,Z618⟩,⟨(R u93 Z1488 93),Z5544,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2386 45),Z6446,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z174,Z3545,(R Z7667 u88 88),Z174⟩,⟨Z969,Z5109,Z969,Z969⟩,⟨Z1753,Z5738,Z1753,Z1753⟩,⟨Z2574,Z6759,Z2574,Z2574⟩⟩,⟨⟨(R u103 Z335 103),Z3820,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1148,Z5234,Z1148,Z1148⟩,⟨(R u38 Z2046 38),Z6016,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R Z2808 u39 39),(R (R Z6943 u16 16) u80 80),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z499,(R (R Z4810 u60 60) u124 124),Z499,Z499⟩,⟨(R Z1328 u28 28),(R (R Z5412 u60 60) u124 124),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2244,(R (R Z6236 u16 16) u80 80),Z2244,Z2244⟩,⟨Z2992,(R (R (R Z7299 u16 16) u80 80) u104 104),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3384,(R (R Z7480 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R Z718 u80 80),Z5006,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1505 29),Z5597,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2452,(R Z6538 u104 104),Z2452,Z2452⟩⟩,⟨⟨Z191,Z3614,Z7748,Z191⟩,⟨Z1002,(R (R Z5136 u62 62) u126 126),Z1002,Z1002⟩,⟨Z1818,(R (R Z5840 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u113 Z2616 113),Z6801,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z363,Z3881,Z363,Z363⟩,⟨Z1192,Z5271,Z1192,Z1192⟩,⟨Z2139,Z6062,Z2139,Z2139⟩,⟨(R u103 Z2832 103),(R Z7015 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z518,Z4838,Z518,Z518⟩,⟨Z1380,(R (R Z5441 u62 62) u126 126),Z1380,Z1380⟩,⟨Z2277,(R (R (R Z6303 u16 16) u80 80) u88 88),Z2277,Z2277⟩,⟨Z3041,(R Z7339 u88 88),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3434,(R Z7508 u88 88),(R u1 Z89 1)⟩,⟨Z883,Z5058,Z883,Z883⟩,⟨(R u29 Z1564 29),(R (R Z5651 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2491 49),(R Z6608 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u38 Z262 38),Z3679,(R Z7813 u104 104),(R u38 Z262 38)⟩,⟨Z1042,Z5179,Z1042,Z1042⟩,⟨(R u99 Z1854 99),(R (R Z5867 u60 60) u124 124),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2670,Z6841,Z2670,Z2670⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4753,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1210,Z5314,Z1210,Z1210⟩,⟨Z2175,(R (R Z6110 u16 16) u80 80),Z2175,Z2175⟩,⟨Z2854,(R (R Z7110 u88 88) u104 104),Z2854,Z2854⟩⟩,⟨⟨Z551,Z4867,Z551,Z551⟩,⟨Z1402,(R (R Z5471 u62 62) u126 126),Z1402,Z1402⟩,⟨(R u45 Z2305 45),(R (R Z6346 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3211,(R (R Z7407 u16 16) u80 80),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z141,Z3491,(R Z7608 u104 104),Z141⟩,⟨Z927,Z5081,Z927,Z927⟩,⟨Z1604,Z5697,Z1604,Z1604⟩,⟨(R u49 Z2526 49),Z6660,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z298 u102 102),Z3760,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1117,(R (R Z5206 u62 62) u126 126),Z1117,Z1117⟩,⟨(R u38 Z1940 38),Z5974,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2731,Z6873,Z2731,Z2731⟩⟩,⟨⟨Z472,Z4785,Z472,Z472⟩,⟨Z1254,Z5351,Z1254,Z1254⟩,⟨(R Z2211 u35 35),Z6158,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z7199 u16 16) u80 80),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z580,Z4917,Z580,Z580⟩,⟨(R (R u92 Z1462 92) u124 124),(R (R Z5518 u60 60) u124 124),(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨(R u109 Z2325 109),Z6392,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3284,(R (R (R Z7428 u16 16) u80 80) u88 88),Z3284,Z3284⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3335,(R (R (R Z7467 u16 16) u80 80) u104 104),(R u65 Z21 65)⟩,⟨(R u45 (R u29 Z638 29) 45),(R (R Z4964 u62 62) u126 126),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1492 93),(R (R Z5569 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2409 109),(R (R Z6464 u88 88) u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z179,Z3564,(R Z7676 u88 88),Z179⟩,⟨(R Z984 u81 81),Z5114,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R Z1760 u97 97) u102 102),Z5742,(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨(R u49 Z2579 49),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3829,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1155,Z5246,Z1155,Z1155⟩,⟨Z2050,Z6024,Z2050,Z2050⟩,⟨Z2815,(R Z6951 u104 104),Z2815,Z2815⟩⟩,⟨⟨Z503,Z4815,Z503,Z503⟩,⟨(R u92 Z1336 92),(R (R Z5416 u60 60) u124 124),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2251,Z6254,Z2251,Z2251⟩,⟨(R Z2996 u124 124),(R (R Z7303 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3395,(R (R Z7485 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z722,Z5014,Z722,Z722⟩,⟨(R u93 Z1527 93),(R (R Z5606 u62 62) u126 126),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2459 u16 16),Z6546,(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨(R u1 Z195 1),Z3618,(R Z7797 u104 104),(R u1 Z195 1)⟩,⟨(R Z1011 u28 28),(R (R Z5145 u60 60) u124 124),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1832,(R (R (R (R Z5850 u60 60) u62 62) u124 124) u126 126),Z1832,Z1832⟩,⟨Z2647,Z6811,Z2647,Z2647⟩⟩,⟨⟨Z372,Z3885,Z372,Z372⟩,⟨(R Z1197 u88 88),(R (R Z5296 u62 62) u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2151,Z6074,Z2151,Z2151⟩,⟨Z2841,(R (R Z7068 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z531,Z4848,Z531,Z531⟩,⟨(R Z1384 u28 28),Z5448,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2286,(R (R (R Z6318 u16 16) u80 80) u104 104),Z2286,Z2286⟩,⟨(R Z3046 u124 124),(R Z7376 u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3454,Z7546,(R u1 Z100 1)⟩,⟨Z901,Z5062,Z901,Z901⟩,⟨(R u29 Z1568 29),Z5659,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z6618 u104 104),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z268,Z3708,Z7833,Z268⟩,⟨(R u93 Z1070 93),(R (R Z5187 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1864,(R (R (R (R Z5872 u60 60) u62 62) u124 124) u126 126),Z1864,Z1864⟩,⟨Z2677,Z6847,Z2677,Z2677⟩⟩,⟨⟨Z429,(R (R Z4766 u62 62) u126 126),Z429,Z429⟩,⟨Z1214,Z5321,Z1214,Z1214⟩,⟨Z2180,(R Z6122 u88 88),Z2180,Z2180⟩,⟨Z2858,(R Z7151 u104 104),Z2858,Z2858⟩⟩,⟨⟨Z557,Z4890,Z557,Z557⟩,⟨Z1412,(R (R Z5491 u60 60) u124 124),Z1412,Z1412⟩,⟨(R u109 Z2313 109),(R Z6354 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3237,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z158,Z3498,Z7622,Z158⟩,⟨(R Z932 u81 81),Z5087,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1629 u16 16) u28 28),(R (R Z5706 u60 60) u124 124),(R (R Z1629 u16 16) u28 28),(R (R Z1629 u16 16) u28 28)⟩,⟨(R u49 Z2531 49),Z6694,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z306,Z3764,Z306,Z306⟩,⟨Z1127,Z5210,Z1127,Z1127⟩,⟨(R u103 (R u99 Z2015 99) 103),(R Z5982 u88 88),(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨Z2764,(R (R Z6902 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z482,Z4792,Z482,Z482⟩,⟨(R u29 Z1267 29),Z5363,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u99 Z2217 99),(R (R Z6174 u16 16) u80 80),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u113 Z2921 113),Z7217,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z4935 u62 62) u126 126),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u29 Z1468 29),Z5522,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2330 45),Z6410,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3310,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3352,(R (R Z7471 u16 16) u80 80),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z4976 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1496 93),Z5576,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6472 u88 88),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z183,Z3575,(R Z7684 u88 88),Z183⟩,⟨Z989,Z5123,Z989,Z989⟩,⟨(R u103 (R u99 Z1796 99) 103),(R (R Z5752 u62 62) u126 126),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u113 Z2602 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3850,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1165,(R (R Z5255 u60 60) u124 124),Z1165,Z1165⟩,⟨(R u109 Z2110 109),Z6038,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2820,(R Z6979 u88 88),Z2820,Z2820⟩⟩,⟨⟨Z507,Z4822,Z507,Z507⟩,⟨(R u92 Z1347 92),Z5424,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2260,Z6278,Z2260,Z2260⟩,⟨Z3018,(R Z7308 u88 88),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3405,(R Z7489 u88 88),(R u65 Z66 65)⟩,⟨(R Z747 u16 16),(R (R Z5044 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1532 93),(R (R Z5635 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2473,Z6556,Z2473,Z2473⟩⟩,⟨⟨(R u65 Z226 65),Z3633,(R Z7802 u104 104),(R u65 Z226 65)⟩,⟨(R u92 Z1023 92),Z5151,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1836,(R (R Z5857 u60 60) u124 124),Z1836,Z1836⟩,⟨(R Z2652 u60 60),(R Z6819 u88 88),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z378 u16 16),Z4738,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1202,Z5302,Z1202,Z1202⟩,⟨Z2158,Z6084,Z2158,Z2158⟩,⟨Z2846,(R (R Z7075 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨Z542,Z4855,Z542,Z542⟩,⟨(R u92 Z1390 92),Z5457,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R Z2293 u124 124),(R (R Z6330 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R Z3050 u124 124),Z7388,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3460,(R (R Z7570 u88 88) u104 104),(R u65 Z117 65)⟩,⟨(R Z907 u17 17),(R (R Z5071 u62 62) u126 126),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u93 Z1582 93),Z5666,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2511 113),(R Z6626 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z284,Z3722,Z284,Z284⟩,⟨(R u93 Z1083 93),(R (R Z5191 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 (R u38 Z1880 38) 45),Z5956,(R u45 (R u38 Z1880 38) 45),(R u45 (R u38 Z1880 38) 45)⟩,⟨Z2681,(R Z6859 u104 104),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z446 65),Z4770,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1218,Z5328,Z1218,Z1218⟩,⟨Z2185,(R Z6140 u104 104),Z2185,Z2185⟩,⟨Z2867,(R (R Z7189 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z561,(R (R Z4898 u60 60) u124 124),Z561,Z561⟩,⟨(R u92 Z1444 92),(R (R Z5497 u62 62) u126 126),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u109 Z2317 109),Z6376,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3258,(R (R Z7417 u16 16) u80 80),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z162,Z3506,(R Z7648 u88 88),Z162⟩,⟨Z941,Z5091,Z941,Z941⟩,⟨(R u92 Z1639 92),(R (R Z5714 u60 60) u124 124),(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R u113 Z2551 113),(R Z6719 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3793,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1140,(R (R Z5219 u60 60) u124 124),Z1140,Z1140⟩,⟨(R u103 (R u99 Z2021 99) 103),(R Z5998 u104 104),(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨(R Z2783 u102 102),(R (R Z6933 u16 16) u80 80),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z488,(R (R Z4797 u62 62) u126 126),Z488,Z488⟩,⟨(R u93 Z1287 93),Z5378,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u99 Z2224 99),(R Z6186 u88 88),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u113 Z2934 113),(R Z7266 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u92 Z599 92),Z4941,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u29 Z1473 29),(R (R Z5530 u62 62) u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2336 45),Z6422,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3314 u126 126),(R (R Z7447 u16 16) u80 80),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3361,(R (R Z7475 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R Z694 u16 16),(R (R Z4988 u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1500,(R (R Z5585 u60 60) u124 124),Z1500,Z1500⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6482 u88 88),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z187,Z3594,(R Z7744 u104 104),Z187⟩,⟨Z995,Z5127,Z995,Z995⟩,⟨(R u99 Z1800 99),(R (R Z5783 u60 60) u124 124),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u113 Z2612 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z356,Z3866,Z356,Z356⟩,⟨Z1172,Z5264,Z1172,Z1172⟩,⟨(R u109 Z2122 109),Z6048,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2827 103),Z6995,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z511,Z4827,Z511,Z511⟩,⟨Z1353,Z5431,Z1353,Z1353⟩,⟨Z2270,(R (R Z6296 u16 16) u80 80),Z2270,Z2270⟩,⟨(R Z3023 u60 60),Z7330,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3422,(R Z7502 u88 88),(R u65 Z70 65)⟩,⟨(R Z772 u80 80),(R (R (R (R Z5054 u60 60) u62 62) u124 124) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1554 29),Z5642,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6566,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨Z244,Z3641,(R Z7806 u104 104),Z244⟩,⟨(R u92 Z1030 92),Z5174,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u99 Z1847 99),(R (R Z5861 u60 60) u124 124),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2661,(R Z6825 u88 88),Z2661,Z2661⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4748 u60 60) u124 124),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1206,(R (R (R (R Z5310 u60 60) u62 62) u124 124) u126 126),Z1206,Z1206⟩,⟨Z2170,Z6094,Z2170,Z2170⟩,⟨Z2850,(R Z7083 u88 88),Z2850,Z2850⟩⟩,⟨⟨Z546,Z4861,Z546,Z546⟩,⟨(R u92 Z1395 92),(R (R Z5462 u62 62) u126 126),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u45 Z2299 45),(R (R Z6338 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3465,(R Z7577 u88 88),(R u99 (R u65 Z127 65) 99)⟩,⟨Z922,Z5075,Z922,Z922⟩,⟨(R u93 Z1592 93),Z5692,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2522,Z6638,Z2522,Z2522⟩⟩,⟨⟨Z294,Z3737,Z294,Z294⟩,⟨Z1108,Z5197,Z1108,Z1108⟩,⟨(R u38 Z1928 38),Z5966,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2713 113),Z6864,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z459,(R (R Z4781 u60 60) u124 124),Z459,Z459⟩,⟨Z1223,(R (R Z5338 u62 62) u126 126),Z1223,Z1223⟩,⟨Z2189,Z6148,Z2189,Z2189⟩,⟨(R Z2887 u104 104),(R (R Z7195 u16 16) u80 80),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z565,(R (R Z4902 u60 60) u124 124),Z565,Z565⟩,⟨(R u92 Z1451 92),(R (R Z5507 u60 60) u124 124),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u109 Z2321 109),Z6384,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3264,(R (R Z7422 u16 16) u80 80),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z166,Z3531,(R (R Z7662 u88 88) u104 104),Z166⟩,⟨(R Z959 u17 17),(R (R Z5100 u62 62) u126 126),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u38 Z1723 38),Z5734,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2555 113),Z6743,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z331,Z3799,Z331,Z331⟩,⟨(R Z1144 u88 88),Z5224,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u38 Z2042 38),Z6006,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2787,(R (R Z6939 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z495,Z4802,Z495,Z495⟩,⟨(R Z1304 u81 81),(R (R Z5405 u60 60) u124 124),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u99 Z2235 99),Z6218,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z2966,(R (R Z7293 u16 16) u80 80),Z2966,Z2966⟩⟩,⟨⟨Z606,Z4951,Z606,Z606⟩,⟨(R u93 Z1484 93),Z5536,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2362 109),Z6432,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3318,(R (R Z7451 u16 16) u80 80),Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3325,(R (R (R Z7464 u16 16) u80 80) u104 104),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4960,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1489 93),(R (R Z5548 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2394 45),(R Z6454 u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z175,Z3546,(R Z7668 u88 88),Z175⟩,⟨Z979,Z5111,Z979,Z979⟩,⟨Z1754,Z5739,Z1754,Z1754⟩,⟨Z2575,(R (R Z6764 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u103 Z336 103),Z3821,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1149,Z5243,Z1149,Z1149⟩,⟨Z2047,Z6018,Z2047,Z2047⟩,⟨(R Z2810 u39 39),(R (R Z6944 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z500,(R (R Z4811 u62 62) u126 126),Z500,Z500⟩,⟨(R Z1329 u28 28),(R (R Z5413 u62 62) u126 126),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2246,Z6238,Z2246,Z2246⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7300 u16 16) u80 80),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3385,(R (R Z7481 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R Z719 u80 80),Z5007,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1506 29),Z5602,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2456,(R Z6540 u104 104),Z2456,Z2456⟩⟩,⟨⟨Z192,Z3615,Z7749,Z192⟩,⟨Z1005,Z5137,Z1005,Z1005⟩,⟨Z1829,Z5842,Z1829,Z1829⟩,⟨(R u113 (R u99 Z2617 99) 113),Z6803,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨Z365,Z3882,Z365,Z365⟩,⟨Z1193,(R (R Z5274 u60 60) u124 124),Z1193,Z1193⟩,⟨Z2144,Z6064,Z2144,Z2144⟩,⟨(R u103 Z2833 103),Z7016,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z519,Z4842,Z519,Z519⟩,⟨(R Z1381 u28 28),Z5442,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2279,(R (R (R Z6304 u16 16) u80 80) u88 88),Z2279,Z2279⟩,⟨Z3042,(R Z7341 u88 88),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3437,(R Z7509 u88 88),(R u1 Z90 1)⟩,⟨Z894,Z5059,Z894,Z894⟩,⟨(R u29 Z1565 29),(R (R Z5652 u62 62) u126 126),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2495 49),(R Z6612 u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u38 Z263 38),Z3691,(R Z7817 u104 104),(R u38 Z263 38)⟩,⟨(R u29 Z1044 29),(R (R Z5180 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1858,(R (R (R (R Z5869 u60 60) u62 62) u124 124) u126 126),Z1858,Z1858⟩,⟨Z2673,Z6842,Z2673,Z2673⟩⟩,⟨⟨Z406,Z4758,Z406,Z406⟩,⟨Z1211,Z5316,Z1211,Z1211⟩,⟨Z2176,Z6114,Z2176,Z2176⟩,⟨Z2855,(R Z7129 u104 104),Z2855,Z2855⟩⟩,⟨⟨Z554,(R (R Z4886 u60 60) u124 124),Z554,Z554⟩,⟨Z1403,Z5472,Z1403,Z1403⟩,⟨(R u45 Z2306 45),(R (R Z6348 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3216,(R (R Z7408 u16 16) u80 80),Z3216,Z3216⟩⟩⟩,⟨⟨⟨Z146,Z3493,(R Z7611 u104 104),Z146⟩,⟨Z929,Z5084,Z929,Z929⟩,⟨Z1606,(R (R Z5699 u60 60) u124 124),Z1606,Z1606⟩,⟨(R u49 Z2528 49),Z6676,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z299 u102 102),Z3761,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1118,Z5207,Z1118,Z1118⟩,⟨(R u38 Z1943 38),Z5976,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2734,Z6874,Z2734,Z2734⟩⟩,⟨⟨Z475,Z4786,Z475,Z475⟩,⟨(R u29 Z1255 29),Z5359,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2212,Z6162,Z2212,Z2212⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z7200 u16 16) u80 80),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z4918 u60 60) u124 124),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R (R u92 Z1463 92) u124 124),(R (R Z5519 u62 62) u126 126),(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,⟨(R u109 Z2326 109),Z6394,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3298,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3337,(R (R Z7468 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4965,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1493 93),Z5571,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6466 u88 88),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z180,Z3566,(R Z7677 u88 88),Z180⟩,⟨(R Z985 u81 81),Z5115,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R Z1761 u97 97) u102 102),(R (R Z5747 u60 60) u124 124),(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨(R u49 Z2586 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z343,Z3830,Z343,Z343⟩,⟨Z1158,Z5247,Z1158,Z1158⟩,⟨(R Z2055 u39 39),Z6026,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u103 Z2816 103),Z6952,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z504,Z4816,Z504,Z504⟩,⟨(R u92 Z1337 92),(R (R Z5417 u62 62) u126 126),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2253,(R Z6262 u104 104),Z2253,Z2253⟩,⟨(R (R Z2998 u124 124) u126 126),(R (R Z7305 u16 16) u80 80),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3399,(R (R Z7486 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z724,(R (R Z5018 u60 60) u124 124),Z724,Z724⟩,⟨(R u93 Z1528 93),Z5607,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2460 u16 16),Z6548,(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨(R u1 Z213 1),Z3619,(R Z7798 u104 104),(R u1 Z213 1)⟩,⟨(R u92 Z1017 92),(R (R Z5146 u62 62) u126 126),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1833,(R (R Z5851 u60 60) u124 124),Z1833,Z1833⟩,⟨(R Z2649 u60 60),Z6813,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z374 u16 16),Z3886,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R Z1198 u88 88),Z5299,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2152,Z6078,Z2152,Z2152⟩,⟨Z2843,(R (R Z7069 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z536,Z4849,Z536,Z536⟩,⟨(R Z1385 u28 28),(R (R Z5451 u60 60) u124 124),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R Z2289 u124 124),(R (R (R Z6320 u16 16) u80 80) u104 104),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R Z3047 u124 124),Z7383,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3455,Z7547,(R u1 Z102 1)⟩,⟨(R Z904 u17 17),Z5063,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u29 Z1569 29),(R (R Z5660 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2506 113),(R Z6620 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z275,Z3710,Z7834,Z275⟩,⟨(R u93 Z1076 93),(R (R Z5188 u62 62) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1870 u104 104),Z5879,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2678 u124 124),(R Z6856 u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4767,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1215,Z5323,Z1215,Z1215⟩,⟨Z2182,Z6130,Z2182,Z2182⟩,⟨Z2859,Z7158,Z2859,Z2859⟩⟩,⟨⟨Z558,(R (R Z4891 u60 60) u124 124),Z558,Z558⟩,⟨(R u92 Z1440 92),Z5493,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u109 Z2314 109),Z6362,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3242,(R (R Z7413 u16 16) u80 80),Z3242,Z3242⟩⟩⟩,⟨⟨⟨Z159,Z3500,(R (R Z7644 u88 88) u104 104),Z159⟩,⟨(R Z933 u81 81),Z5088,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R Z1630 u16 16),(R (R Z5707 u62 62) u126 126),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2532 49),Z6696,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z308,Z3765,Z308,Z308⟩,⟨Z1128,Z5211,Z1128,Z1128⟩,⟨(R u103 (R u99 Z2016 99) 103),(R Z5984 u88 88),(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨Z2773,(R (R Z6917 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z483,Z4793,Z483,Z483⟩,⟨(R Z1278 u17 17),Z5367,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2219,(R (R Z6175 u16 16) u80 80),Z2219,Z2219⟩,⟨(R u113 Z2927 113),(R Z7228 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4936,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u29 Z1469 29),Z5525,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 (R u38 Z2331 38) 45),Z6412,(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,⟨(R (R Z3311 u124 124) u126 126),(R (R (R Z7433 u16 16) u80 80) u88 88),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3353,(R (R Z7472 u16 16) u80 80),Z35⟩,⟨Z671,(R (R Z4977 u62 62) u126 126),Z671,Z671⟩,⟨(R u93 Z1497 93),(R (R Z5581 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2420 109),(R Z6476 u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z184,Z3578,(R Z7741 u104 104),Z184⟩,⟨Z990,(R (R Z5124 u60 60) u124 124),Z990,Z990⟩,⟨(R u103 (R u99 Z1797 99) 103),(R (R Z5771 u60 60) u124 124),(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u113 Z2603 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z347,Z3854,Z347,Z347⟩,⟨Z1167,(R (R Z5256 u62 62) u126 126),Z1167,Z1167⟩,⟨(R u109 Z2115 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u103 Z2821 103),(R Z6981 u88 88),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z508,(R (R Z4823 u60 60) u124 124),Z508,Z508⟩,⟨(R u92 Z1348 92),Z5427,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R Z2263 u60 60),Z6280,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R Z3020 u60 60),Z7313,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3412,Z7494,(R u65 Z67 65)⟩,⟨(R Z748 u16 16),Z5046,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1534 93),(R (R Z5636 u62 62) u126 126),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2482 u104 104),Z6558,(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨(R u65 Z227 65),Z3635,(R Z7803 u104 104),(R u65 Z227 65)⟩,⟨(R u92 Z1024 92),(R (R Z5154 u60 60) u124 124),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1837,(R (R Z5858 u62 62) u126 126),Z1837,Z1837⟩,⟨(R Z2653 u60 60),(R (R Z6821 u88 88) u104 104),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R Z379 u16 16),Z4740,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1203,(R (R Z5307 u60 60) u124 124),Z1203,Z1203⟩,⟨Z2164,Z6086,Z2164,Z2164⟩,⟨Z2847,(R (R Z7078 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨Z543,(R (R Z4856 u60 60) u124 124),Z543,Z543⟩,⟨(R u92 Z1391 92),Z5458,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R Z2294 u124 124),(R (R Z6332 u16 16) u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3105,(R (R Z7398 u16 16) u80 80),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3462,(R Z7571 u88 88),(R u99 (R u65 Z118 65) 99)⟩,⟨(R Z908 u17 17),Z5072,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u93 Z1583 93),(R (R Z5669 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2512 113),Z6630,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z285,Z3729,Z285,Z285⟩,⟨(R Z1091 u81 81),(R (R Z5192 u62 62) u126 126),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5958,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2682 49),(R Z6861 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4772,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1219,Z5329,Z1219,Z1219⟩,⟨Z2186,Z6142,Z2186,Z2186⟩,⟨Z2868,(R (R (R Z7190 u16 16) u80 80) u88 88),Z2868,Z2868⟩⟩,⟨⟨Z562,(R (R Z4899 u62 62) u126 126),Z562,Z562⟩,⟨(R u92 Z1445 92),(R (R Z5503 u60 60) u124 124),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u109 Z2318 109),Z6378,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3260,(R (R Z7418 u16 16) u80 80),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z163,Z3512,(R Z7650 u88 88),Z163⟩,⟨Z954,Z5092,Z954,Z954⟩,⟨(R u92 Z1645 92),(R (R Z5715 u62 62) u126 126),(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u113 Z2552 113),(R Z6723 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z328,Z3794,Z328,Z328⟩,⟨Z1141,(R (R Z5220 u62 62) u126 126),Z1141,Z1141⟩,⟨(R u103 (R u99 Z2022 99) 103),(R Z6000 u104 104),(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨(R (R Z2784 u102 102) u126 126),(R (R (R Z6934 u16 16) u80 80) u88 88),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨Z489,Z4798,Z489,Z489⟩,⟨(R u93 Z1292 93),(R (R Z5379 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2225,Z6194,Z2225,Z2225⟩,⟨(R u113 Z2939 113),(R Z7271 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z600,Z4945,Z600,Z600⟩,⟨(R u29 Z1474 29),Z5531,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 (R u38 Z2338 38) 45),Z6424,(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,⟨(R Z3315 u124 124),(R (R Z7448 u16 16) u80 80),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3368,(R (R Z7477 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R Z695 u16 16),(R (R Z4999 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z5586 u62 62) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2424 109),(R Z6484 u88 88),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z188,Z3595,(R Z7745 u104 104),Z188⟩,⟨Z996,Z5131,Z996,Z996⟩,⟨(R u103 (R u99 Z1808 99) 103),(R (R (R (R Z5786 u60 60) u62 62) u124 124) u126 126),(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u113 (R u99 Z2613 99) 113),(R (R Z6792 u16 16) u80 80),(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨Z357,Z3868,Z357,Z357⟩,⟨Z1186,(R (R Z5265 u60 60) u124 124),Z1186,Z1186⟩,⟨(R u109 Z2128 109),Z6050,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2829 103),(R Z7009 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z512,(R (R Z4835 u60 60) u124 124),Z512,Z512⟩,⟨Z1358,Z5432,Z1358,Z1358⟩,⟨Z2272,(R (R Z6298 u16 16) u80 80),Z2272,Z2272⟩,⟨(R Z3024 u60 60),(R (R Z7335 u88 88) u104 104),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3430,(R Z7505 u88 88),(R u65 Z71 65)⟩,⟨(R Z773 u80 80),(R (R Z5055 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1555 29),(R (R Z5647 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6602 u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨Z247,Z3672,(R Z7807 u104 104),Z247⟩,⟨Z1031,(R (R Z5175 u60 60) u124 124),Z1031,Z1031⟩,⟨(R u99 Z1848 99),(R (R Z5862 u62 62) u126 126),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2664,(R Z6826 u88 88),Z2664,Z2664⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4750,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1207,(R (R Z5311 u60 60) u124 124),Z1207,Z1207⟩,⟨Z2171,Z6098,Z2171,Z2171⟩,⟨Z2851,Z7085,Z2851,Z2851⟩⟩,⟨⟨Z547,Z4864,Z547,Z547⟩,⟨(R u92 Z1396 92),Z5466,(R u92 Z1396 92),(R u92 Z1396 92)⟩,⟨(R u45 Z2302 45),(R (R Z6340 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7404 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3467,(R Z7589 u104 104),(R u65 Z128 65)⟩,⟨Z923,Z5076,Z923,Z923⟩,⟨(R u93 Z1593 93),Z5694,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2523 49),Z6640,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3756,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1111,Z5198,Z1111,Z1111⟩,⟨(R u38 Z1931 38),Z5968,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2714 113),Z6868,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z460,(R (R Z4782 u62 62) u126 126),Z460,Z460⟩,⟨Z1224,Z5339,Z1224,Z1224⟩,⟨Z2195,Z6152,Z2195,Z2195⟩,⟨(R Z2888 u88 88),(R (R Z7196 u16 16) u80 80),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z567,(R (R Z4903 u62 62) u126 126),Z567,Z567⟩,⟨(R u92 Z1453 92),(R (R Z5508 u62 62) u126 126),(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u109 Z2322 109),Z6386,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3272,(R (R (R Z7424 u16 16) u80 80) u88 88),Z3272,Z3272⟩⟩⟩,⟨⟨⟨Z167,Z3533,(R (R Z7663 u88 88) u104 104),Z167⟩,⟨(R Z960 u17 17),Z5101,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u38 Z1725 38),(R (R Z5735 u60 60) u124 124),(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R u113 Z2556 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z332,Z3800,Z332,Z332⟩,⟨(R Z1145 u88 88),Z5225,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u38 Z2043 38),Z6008,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2796,(R (R Z6940 u16 16) u80 80),Z2796,Z2796⟩⟩,⟨⟨Z496,Z4803,Z496,Z496⟩,⟨Z1307,(R (R Z5406 u62 62) u126 126),Z1307,Z1307⟩,⟨Z2238,Z6220,Z2238,Z2238⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R Z7294 u16 16) u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨(R u92 Z607 92),Z4952,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u93 Z1485 93),Z5538,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2381 u102 102) u126 126),Z6434,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3319,(R (R Z7452 u16 16) u80 80),Z3319,Z3319⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39401 ok39401)
