import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s11225 : Store4 := (node (node (node (node (node (lf 57349) (lf 1564843) (lf 3391821) (lf 135253084110880)) (node (lf 9887797121270128132100) (lf 8117504253868195217548) (lf 1008901984243531800) (lf 9887797121270128132100)) (node (lf 13745439023113) (lf 17114587351) (lf 15033794604) (lf 13745439023113)) (node (lf 12684992677) (lf 140204310421687) (lf 85222217744406) (lf 12684992677))) (node (node (lf 872488965) (lf 4228309023) (lf 3285391) (lf 129756332064804)) (node (lf 1712271) (lf 134704738771093) (lf 138548666286104) (lf 1712271)) (node (lf 1269907) (lf 1990887) (lf 1638478) (lf 1269907)) (node (lf 131403384938639) (lf 1148555360443678910) (lf 972858892499451912) (lf 131403384938639))) (node (node (lf 1006706695) (lf 1663171) (lf 1835203) (lf 16510714072)) (node (lf 46731190542357) (lf 123709622395033) (lf 1008900885000323100) (lf 46731190542357)) (node (lf 855771350710796430) (lf 16040911047) (lf 139653010522156) (lf 855771350710796430)) (node (lf 101716973625493) (lf 3162391) (lf 114358739009550) (lf 101716973625493))) (node (node (lf 13356032135) (lf 1035945575395639430) (lf 1008893188150378520) (lf 13356032135)) (node (lf 7822230220957885309060) (lf 6241755165) (lf 16912728094) (lf 7822230220957885309060)) (node (lf 1026919682161262724) (lf 1135037413527748780) (lf 138552827969622) (lf 1026919682161262724)) (node (lf 135802102669479) (lf 3506477) (lf 101165136347158) (lf 135802102669479)))) (node (node (node (lf 1106053) (lf 4094074909) (lf 3457359) (lf 16510484512)) (node (lf 11611119757) (lf 15101206733) (lf 918839887301017624) (lf 11611119757)) (node (lf 101715094462613) (lf 123709890961617) (lf 15033810990) (lf 101715094462613)) (node (lf 15906218125) (lf 1112522164304265398) (lf 129753379201060) (lf 15906218125))) (node (node (lf 4630618117) (lf 17114341567) (lf 3187075) (lf 135255769251876)) (node (lf 114358739894408) (lf 1761367) (lf 1144031963297529880) (lf 114358739894408)) (node (lf 85837127663781805736280076) (lf 1925315) (lf 15034056780) (lf 85837127663781805736280076)) (node (lf 12886327468) (lf 3195139) (lf 114358336356360) (lf 12886327468))) (node (node (lf 1543626759) (lf 8412670172896167502018) (lf 16913031360) (lf 1543626759)) (node (lf 117108257235091) (lf 104576584825608356753915930) (lf 918839887569453084) (lf 117108257235091)) (node (lf 18144022470681) (lf 15503777959) (lf 954868686199095348) (lf 18144022470681)) (node (lf 9002857885867424759972) (lf 3522841) (lf 135255903289358) (lf 9002857885867424759972))) (node (node (lf 145137145552902) (lf 119310502109321) (lf 100065759117336) (lf 145137145552902)) (node (lf 84023517438318590189256710) (lf 15101304989) (lf 1008901984646184990) (lf 84023517438318590189256710)) (node (lf 1035927981531652258) (lf 139654017630382) (lf 17047716032) (lf 1035927981531652258)) (node (lf 106115288719541) (lf 3506487) (lf 936838892513165334) (lf 106115288719541)))) (node (node (node (lf 1204359) (lf 16980123837) (lf 3408215) (lf 16510713888)) (node (lf 43433863536651) (lf 8929188018558074372242) (lf 138551351246872) (lf 43433863536651)) (node (lf 119309428007061) (lf 123709958062288) (lf 17047126068) (lf 119309428007061)) (node (lf 34637770711055) (lf 2056435) (lf 15839395995) (lf 34637770711055))) (node (node (lf 11074084997) (lf 17114325167) (lf 107215269855256) (lf 16510714040)) (node (lf 5570207763) (lf 135804250415303) (lf 864778000342958108) (lf 5570207763)) (node (lf 990895282651873428) (lf 8929278100447367282850) (lf 2080846) (lf 990895282651873428)) (node (lf 16308953267) (lf 3383707) (lf 936838891573641224) (lf 16308953267))) (node (node (lf 10134560903) (lf 8412670172895966150788) (lf 864776900562878488) (lf 10134560903)) (node (lf 99516339626117) (lf 1810587) (lf 138551351279644) (lf 99516339626117)) (node (lf 1368227) (lf 16040943787) (lf 963882483328925772) (lf 1368227)) (node (lf 1499191) (lf 3440927) (lf 114359141662740) (lf 1499191))) (node (node (lf 9597722763) (lf 972891882211803272) (lf 17046896664) (lf 9597722763)) (node (lf 100615985488007) (lf 14832738461) (lf 963875883977457694) (lf 100615985488007)) (node (lf 8633859947400709554314) (lf 139104664576213) (lf 15838961787) (lf 8633859947400709554314)) (node (lf 101717040857240) (lf 3178821) (lf 114360215437344) (lf 101717040857240)))) (node (node (node (lf 1335443) (lf 12684992669) (lf 3359067) (lf 114361558663204)) (node (lf 11745353871) (lf 134704738771155) (lf 1008918476918194200) (lf 11745353871)) (node (lf 237595) (lf 1990885) (lf 1835200) (lf 237595)) (node (lf 12819226791) (lf 1139548161054572732) (lf 16510714011) (lf 12819226791))) (node (node (lf 13221601413) (lf 565315) (lf 139648916766750) (lf 15973679312)) (node (lf 7748434236364146507923) (lf 123709622509781) (lf 116558702215196) (lf 7748434236364146507923)) (node (lf 18144022421519) (lf 16443547845) (lf 2080992) (lf 18144022421519)) (node (lf 134702591025331) (lf 3326217) (lf 114358604791820) (lf 134702591025331))) (node (node (lf 11208351879) (lf 1035945575462789314) (lf 1144000077459849240) (lf 11208351879)) (node (lf 7822122132367603810436) (lf 1826971) (lf 139653010391068) (lf 7822122132367603810436)) (node (lf 1315079680977813508) (lf 1135037413930598604) (lf 16913006670) (lf 1315079680977813508)) (node (lf 135802102669491) (lf 3162407) (lf 118759605043220) (lf 135802102669491))) (node (node (lf 1155085) (lf 1679437) (lf 1135001674298261528) (lf 1155085)) (node (lf 7896026202252887867526) (lf 6375989279) (lf 918844285750181918) (lf 7896026202252887867526)) (node (lf 1351112876580225036) (lf 139104664330421) (lf 129752775065608) (lf 1351112876580225036)) (node (lf 1564861) (lf 3342661) (lf 14497021984) (lf 1564861))))) (node (node (node (node (lf 90119) (lf 1466539) (lf 3457357) (lf 135253218344992)) (node (lf 10537246859) (lf 8707854109071898132620) (lf 1135002773809905688) (lf 10537246859)) (node (lf 18143619768329) (lf 14967038111) (lf 16912842796) (lf 18143619768329)) (node (lf 11611185293) (lf 140204310323383) (lf 129752775180310) (lf 11611185293))) (node (node (lf 1409359877) (lf 4228243487) (lf 3482023) (lf 130855843692580)) (node (lf 1155209) (lf 134704470204565) (lf 139648177913880) (lf 1155209)) (node (lf 1269899) (lf 1892547) (lf 1835208) (lf 1269899)) (node (lf 1433773) (lf 1148555360443547838) (lf 828744803935240200) (lf 1433773))) (node (node (lf 1543577607) (lf 1728707) (lf 2064547) (lf 16510730476)) (node (lf 46732801155093) (lf 1008925627905638552) (lf 864786796436111388) (lf 46732801155093)) (node (lf 999886538786652302) (lf 16040911015) (lf 918844286823923758) (lf 999886538786652302)) (node (lf 134702591025317) (lf 3277079) (lf 130851413426190) (lf 134702591025317))) (node (node (lf 1188963496369373188) (lf 119311039013063) (lf 1134993977716752408) (lf 1188963496369373188)) (node (lf 1237015) (lf 15101305045) (lf 17046945822) (lf 1237015)) (node (lf 1324083581831888902) (lf 139654017663206) (lf 139652339597398) (lf 1324083581831888902)) (node (lf 135802102669463) (lf 3408175) (lf 114359275880470) (lf 135802102669463)))) (node (node (node (lf 1138821) (lf 4094009373) (lf 3539279) (lf 15973679136)) (node (lf 13758603405) (lf 15101206729) (lf 105563317452824) (lf 13758603405)) (node (lf 119307280507017) (lf 1013431976714764496) (lf 16912859182) (lf 119307280507017)) (node (lf 103915460010125) (lf 1144050110474928310) (lf 15839199387) (lf 103915460010125))) (node (node (lf 4630683653) (lf 12819292319) (lf 3219847) (lf 130855843708966)) (node (lf 1204243) (lf 12617996332616565440534) (lf 138553498730520) (lf 1204243)) (node (lf 85837127663780156267462668) (lf 1925283) (lf 16913104972) (lf 85837127663780156267462668)) (node (lf 3691421747) (lf 3219847) (lf 118756382867464) (lf 3691421747))) (node (node (lf 2617434119) (lf 7822338331541218279556) (lf 17047224483) (lf 2617434119)) (node (lf 99516339626131) (lf 1827037) (lf 105563585888284) (lf 99516339626131)) (node (lf 303139) (lf 16040960235) (lf 139650863104052) (lf 303139)) (node (lf 9002839869819446395028) (lf 3375389) (lf 828744804740546580) (lf 9002839869819446395028))) (node (node (lf 145137145552900) (lf 119311039013001) (lf 12886147096) (lf 145137145552900)) (node (lf 100615985504407) (lf 16980353237) (lf 864790095105261598) (lf 100615985504407)) (node (lf 1035923583015338118) (lf 16577896691) (lf 112163608445004) (lf 1035923583015338118)) (node (lf 106115288719513) (lf 3391803) (lf 118759605059606) (lf 106115288719513)))) (node (node (node (lf 1335431) (lf 12685058221) (lf 3473751) (lf 16510730272)) (node (lf 43433863667727) (lf 1744981) (lf 139650862874648) (lf 43433863667727)) (node (lf 119309428007049) (lf 123709823844560) (lf 15033876534) (lf 119309428007049)) (node (lf 1360121175480811534) (lf 2056427) (lf 15839461531) (lf 1360121175480811534))) (node (node (lf 13221568645) (lf 17114325151) (lf 107215269888028) (lf 130855843954756)) (node (lf 10134659219) (lf 119311441649815) (lf 1008893188418813980) (lf 10134659219)) (node (lf 990895282651873420) (lf 16443613413) (lf 15034138710) (lf 990895282651873420)) (node (lf 8929043885775664726162) (lf 3178761) (lf 118759604944904) (lf 8929043885775664726162))) (node (node (lf 11208302727) (lf 1630279) (lf 7895909108658213191704) (lf 11208302727)) (node (lf 117108525670533) (lf 1827027) (lf 139650862907420) (lf 117108525670533)) (node (lf 1400995) (lf 139104127639757) (lf 138552156880972) (lf 1400995)) (node (lf 1396149973036711958) (lf 3473695) (lf 118757188173844) (lf 1396149973036711958))) (node (node (lf 11476770955) (lf 5302231115) (lf 864785696656031768) (lf 11476770955)) (node (lf 118209782210711) (lf 16980353181) (lf 123158188507166) (lf 118209782210711)) (node (lf 1417261) (lf 139104664576181) (lf 698139315229851656) (lf 1417261)) (node (lf 105565532897432) (lf 3195205) (lf 130852889853984) (lf 105565532897432)))) (node (node (node (lf 1597587) (lf 16980091053) (lf 3473755) (lf 936856485638996004)) (node (lf 783713206178758790) (lf 134705007239381) (lf 1135019266484568088) (lf 783713206178758790)) (node (lf 253979) (lf 1876163) (lf 2064576) (lf 253979)) (node (lf 16040452263) (lf 1139548160517701820) (lf 16510713979) (lf 16040452263))) (node (node (lf 11074183301) (lf 581699) (lf 12080021539) (lf 15973843152)) (node (lf 46731190509587) (lf 123709622509769) (lf 15033663516) (lf 46731190509587)) (node (lf 86441664369572614550798358) (lf 16443547813) (lf 963875884916981804) (lf 86441664369572614550798358)) (node (lf 99517816152213) (lf 3195149) (lf 936838891842076684) (lf 99517816152213))) (node (node (lf 13355835527) (lf 963880284776317062) (lf 86871619387416) (lf 13355835527)) (node (lf 7822230220957885309074) (lf 9224371956932425629850) (lf 12886196254) (lf 7822230220957885309074)) (node (lf 810742502000967812) (lf 1135037413930598572) (lf 17047224398) (lf 810742502000967812)) (node (lf 105015777091751) (lf 3211559) (lf 134152767832084) (lf 105015777091751))) (node (node (lf 42334217674763) (lf 1495245658989871116) (lf 1144008873553002520) (lf 42334217674763)) (node (lf 7896026205551489900678) (lf 15101321431) (lf 1008918477320847390) (lf 7896026205551489900678)) (node (lf 11611234445) (lf 1135041812513980628) (lf 698140415546802196) (lf 11611234445)) (node (lf 1548467) (lf 3162439) (lf 15973416992) (lf 1548467))))) (node (node (node (node (lf 155659) (lf 9224227824150015983770) (lf 3490125) (lf 15839395872)) (node (lf 10537246853) (lf 52232104501263) (lf 1144009973064646680) (lf 10537246853)) (node (lf 18143619751945) (lf 17114587295) (lf 17047060524) (lf 18143619751945)) (node (lf 15906218149) (lf 1144050111280365782) (lf 114360216412196) (lf 15906218149))) (node (node (lf 2483101701) (lf 12953575607) (lf 3252619) (lf 134154378575908)) (node (lf 1712269) (lf 9003002018649834406084) (lf 1135023664531144728) (lf 1712269)) (node (lf 18143888187405) (lf 1892515) (lf 2064584) (lf 18143888187405)) (node (lf 1581231) (lf 1148555359906676926) (lf 972859992011096072) (lf 1581231))) (node (node (lf 2617319431) (lf 1459208065340948484) (lf 139649655005230) (lf 16510779628)) (node (lf 46732801187861) (lf 977398781112287384) (lf 1008901984511967260) (lf 46732801187861)) (node (lf 999903581552459926) (lf 16577781959) (lf 139653010538542) (lf 999903581552459926)) (node (lf 134702591025301) (lf 3375385) (lf 936838891976294414) (lf 134702591025301))) (node (node (lf 145136138895364) (lf 119310502125705) (lf 1144001176971493400) (lf 145136138895364)) (node (lf 47830836387863) (lf 15101305037) (lf 864785697058684958) (lf 47830836387863)) (node (lf 1324087979878400006) (lf 131407344877742) (lf 16913268928) (lf 1324087979878400006)) (node (lf 7010591510958326464662) (lf 3506479) (lf 118757322391574) (lf 7010591510958326464662)))) (node (node (node (lf 1204357) (lf 12953559221) (lf 3375445) (lf 16510550048)) (node (lf 13758734477) (lf 5839167571) (lf 954868684320047128) (lf 13758734477)) (node (lf 119309428007063) (lf 123709958095064) (lf 17047076910) (lf 119309428007063)) (node (lf 8707709974640019669132) (lf 2072827) (lf 129755526684740) (lf 8707709974640019669132))) (node (node (lf 4630814725) (lf 17114325175) (lf 3416479) (lf 135255769268262)) (node (lf 1543675923) (lf 1540282755446358038) (lf 139653010358296) (lf 1543675923)) (node (lf 846763051944411276) (lf 1990851) (lf 1835086) (lf 846763051944411276)) (node (lf 12282405043) (lf 3482023) (lf 130851010773000) (lf 12282405043))) (node (node (lf 4764917767) (lf 8412634141899923931268) (lf 17046986830) (lf 4764917767)) (node (lf 117108525670547) (lf 1810635) (lf 954868684588482588) (lf 117108525670547)) (node (lf 319523) (lf 15906726059) (lf 139653010587700) (lf 319523)) (node (lf 9002857884217955877012) (lf 3440925) (lf 972859992816402452) (lf 9002857884217955877012))) (node (node (lf 900803497552822404) (lf 7969930299079227113608) (lf 15033630744) (lf 900803497552822404)) (node (lf 118208171548823) (lf 14832803997) (lf 918839887703670814) (lf 118208171548823)) (node (lf 1035927981061849222) (lf 16443662515) (lf 139653010784332) (lf 1035927981061849222)) (node (lf 106115288703129) (lf 3350935) (lf 130855843577878) (lf 106115288703129)))) (node (node (node (lf 1204363) (lf 12685058205) (lf 3490135) (lf 16510779424)) (node (lf 10671480971) (lf 1531274456545771540) (lf 138551888117784) (lf 10671480971)) (node (lf 828746454143238280) (lf 1892581) (lf 17047142454) (lf 828746454143238280)) (node (lf 11745452199) (lf 1139548161054703836) (lf 16376496283) (lf 11745452199))) (node (node (lf 10000375941) (lf 12953559225) (lf 105564056305694) (lf 135255769514052)) (node (lf 12013707411) (lf 135804250415255) (lf 98966515908636) (lf 12013707411)) (node (lf 8117414155484147122316) (lf 15906676933) (lf 17047404630) (lf 8117414155484147122316)) (node (lf 1482805) (lf 3211529) (lf 130855843463176) (lf 1482805))) (node (node (lf 13355786375) (lf 1468216364241534982) (lf 1008892088638734360) (lf 13355786375)) (node (lf 117110136348821) (lf 1827019) (lf 1008918477186629660) (lf 117110136348821)) (node (lf 1466531) (lf 139104127639725) (lf 139651668508748) (lf 1466531)) (node (lf 101717107957927) (lf 3490079) (lf 130851816079380) (lf 101717107957927))) (node (node (lf 11476787339) (lf 5302214667) (lf 7527046284777389129752) (lf 11476787339)) (node (lf 7895918115861830975622) (lf 6376054863) (lf 138551351296030) (lf 7895918115861830975622)) (node (lf 24741897609229) (lf 139104664461525) (lf 698140414741495816) (lf 24741897609229)) (node (lf 105565532881048) (lf 3227973) (lf 135250936365088) (lf 105565532881048)))) (node (node (node (lf 7158066364012550996100) (lf 16980091037) (lf 3318163) (lf 936857585150640164)) (node (lf 1171597) (lf 134704738771141) (lf 1144026465739309080) (lf 1171597)) (node (lf 1286299) (lf 1876131) (lf 2080960) (lf 1286299)) (node (lf 16040452239) (lf 9335178535360133824700) (lf 16846340332) (lf 16040452239))) (node (node (lf 13221666949) (lf 1614019) (lf 1573027) (lf 16510714064)) (node (lf 46732801122323) (lf 123709622493385) (lf 16912711708) (lf 46732801122323)) (node (lf 86441664369572614550798350) (lf 15369543845) (lf 123158188621868) (lf 86441664369572614550798350)) (node (lf 134702322573461) (lf 3244301) (lf 135255769055244) (lf 134702322573461))) (node (node (lf 11208417415) (lf 1035937878814244998) (lf 864778000074522648) (lf 11208417415)) (node (lf 7822230218758660702340) (lf 6241820749) (lf 13423067166) (lf 7822230218758660702340)) (node (lf 1026919682631049378) (lf 1067481769849749676) (lf 138552693751892) (lf 1026919682631049378)) (node (lf 135802505339063) (lf 3309863) (lf 130855843561492) (lf 135802505339063))) (node (node (lf 42334217805837) (lf 130306155323589) (lf 864786796167675928) (lf 42334217805837)) (node (lf 1253401) (lf 17114603743) (lf 123155906150430) (lf 1253401)) (node (lf 15906218155) (lf 1135041812513849524) (lf 85222083526676) (lf 15906218155)) (node (lf 1548459) (lf 3260743) (lf 16376070176) (lf 1548459))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1548349) (lf 3359055) (lf 15973613600)) (node (lf 11610988677) (lf 1504253957890457614) (lf 864790094702608408) (lf 11610988677)) (node (lf 1261025489527685140) (lf 123710025179345) (lf 13423198254) (lf 1261025489527685140)) (node (lf 15906349229) (lf 1144050111280234678) (lf 138002669273124) (lf 15906349229))) (node (node (lf 4630585349) (lf 12953575583) (lf 3449251) (lf 135253890203684)) (node (lf 1712265) (lf 9003002018649834406036) (lf 1135024764042788888) (lf 1712265)) (node (lf 85837127663781805736280084) (lf 1990891) (lf 2080968) (lf 85837127663781805736280084)) (node (lf 1581229) (lf 9408965512754617893054) (lf 101164196823048) (lf 1581229))) (node (node (lf 4764803079) (lf 1459212463387459588) (lf 13423370432) (lf 4764803079)) (node (lf 83418980840614172431630340) (lf 761939) (lf 864790094971043868) (lf 83418980840614172431630340)) (node (lf 999903581552459918) (lf 16577781927) (lf 139654889586734) (lf 999903581552459918)) (node (lf 134702322458773) (lf 3424537) (lf 135255769071630) (lf 134702322458773))) (node (node (lf 1188963496369373188) (lf 119311039013061) (lf 98966247473176) (lf 1188963496369373188)) (node (lf 47832447049751) (lf 16980386013) (lf 1008900885134540830) (lf 47832447049751)) (node (lf 819750800901554310) (lf 139654017663150) (lf 17047486656) (lf 819750800901554310)) (node (lf 9076653869361651925142) (lf 3522863) (lf 130851950297110) (lf 9076653869361651925142)))) (node (node (node (lf 1138823) (lf 12953559197) (lf 3359063) (lf 15973842976)) (node (lf 1171471) (lf 14295916691) (lf 123158188458008) (lf 1171471)) (node (lf 119307280490633) (lf 123709958095056) (lf 116560312827956) (lf 119307280490633)) (node (lf 1433647) (lf 2089211) (lf 129755660902470) (lf 1433647))) (node (node (lf 10000343173) (lf 12819226783) (lf 3383707) (lf 15973613752)) (node (lf 3422724115) (lf 135804250415315) (lf 139654889406488) (lf 3422724115)) (node (lf 990878240020267148) (lf 1990819) (lf 2064462) (lf 990878240020267148)) (node (lf 12282388627) (lf 3547567) (lf 135249057284104) (lf 12282388627))) (node (node (lf 4765048839) (lf 8412670170696942895236) (lf 17047716035) (lf 4765048839)) (node (lf 117108257235077) (lf 2056413) (lf 963875883843239964) (lf 117108257235077)) (node (lf 1351843) (lf 16040943819) (lf 16913072320) (lf 1351843)) (node (lf 9002857885867424645268) (lf 3473693) (lf 101165002129428) (lf 9002857885867424645268))) (node (node (lf 1006739467) (lf 936859236700815496) (lf 16912678936) (lf 1006739467)) (node (lf 100615985488019) (lf 16980353229) (lf 105563720106014) (lf 100615985488019)) (node (lf 3154485291) (lf 16577880243) (lf 17047486542) (lf 3154485291)) (node (lf 864792845495992472) (lf 3547567) (lf 135255769137174) (lf 864792845495992472)))) (node (node (node (lf 1335435) (lf 16980091061) (lf 3539287) (lf 936839992964333604)) (node (lf 10671480967) (lf 119311307530437) (lf 918817892102406168) (lf 10671480967)) (node (lf 1269787) (lf 1925349) (lf 1638592) (lf 1269787)) (node (lf 11745452175) (lf 1139548161054703804) (lf 16510713883) (lf 11745452175))) (node (node (lf 11074117765) (lf 106115624304824) (lf 107215269904414) (lf 135255769530438)) (node (lf 12013723795) (lf 135804116066455) (lf 12886179868) (lf 12013723795)) (node (lf 1302559) (lf 15906676901) (lf 2064608) (lf 1302559)) (node (lf 101716973740197) (lf 3293449) (lf 135255769022472) (lf 101716973740197))) (node (node (lf 10134610055) (lf 1468220762288046086) (lf 1134992878205108248) (lf 10134610055)) (node (lf 6641530511650192507012) (lf 2056415) (lf 123155771932700) (lf 6641530511650192507012)) (node (lf 1315075282931302404) (lf 139104127393965) (lf 117660629778510) (lf 1315075282931302404)) (node (lf 101717107957911) (lf 3195173) (lf 936838892378947604) (lf 101717107957911))) (node (node (lf 7453250302387237781643) (lf 1053954476615417994) (lf 1008900884731887640) (lf 7453250302387237781643)) (node (lf 7896026205551489900690) (lf 6376054815) (lf 139650862923806) (lf 7896026205551489900690)) (node (lf 33538124849165) (lf 139104664461493) (lf 85221278220296) (lf 33538124849165)) (node (lf 94905178124558540946620442) (lf 3260741) (lf 135251070599200) (lf 94905178124558540946620442)))) (node (node (node (lf 1089541) (lf 4228309039) (lf 3514795) (lf 118761215787044)) (node (lf 1171593) (lf 119311307415701) (lf 123155503497240) (lf 1171593)) (node (lf 1302683) (lf 1925351) (lf 13691846732) (lf 1302683)) (node (lf 131403384971407) (lf 1148555360443678942) (lf 828743704423596040) (lf 131403384971407))) (node (node (lf 13221798021) (lf 1630403) (lf 1835171) (lf 16510730448)) (node (lf 29139004497941) (lf 123709622493337) (lf 17046929436) (lf 29139004497941)) (node (lf 86441664369572064459407374) (lf 16577847527) (lf 139650863038508) (lf 86441664369572064459407374)) (node (lf 103916265447589) (lf 3277077) (lf 882783596853854222) (lf 103916265447589))) (node (node (lf 13355901063) (lf 8486466154191170060422) (lf 7526983234382605828120) (lf 13355901063)) (node (lf 7822230220957683957892) (lf 6241820701) (lf 15033679902) (lf 7822230220957683957892)) (node (lf 1026915284114751620) (lf 1135037413930401964) (lf 139652205379668) (lf 1026915284114751620)) (node (lf 101717107859607) (lf 3457325) (lf 135255769120788) (lf 101717107859607))) (node (node (lf 9887652997285959254020) (lf 130305886822541) (lf 7527055291976643887128) (lf 9887652997285959254020)) (node (lf 18143619768341) (lf 15101321375) (lf 139653010407454) (lf 18143619768341)) (node (lf 130303739125901) (lf 1103514964915290292) (lf 129752775163924) (lf 130303739125901)) (node (lf 1548443) (lf 3375437) (lf 114362363183136) (lf 1548443))))))
set_option maxRecDepth 524288 in
private def p11225 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xe341d5413d85f204f20b5c23d075105a602f81988173048405c415382a605c20b3c38f073d05961c783a282c30e3c1d2415182a205aa0afc15102d105761208276826b047409a414f829e05820adc14f02b905560a7815e828705440b34141847a092a096c23d04a104961c6839882270e341cb410f871a0e52085c155036503a6121829081a7053c0ad40c7823e050a055c11f0281014e1c6839c809b08f4126404b847a0922021c15302f900ae1c783e6803708f421240018002187400d804f0086185a000c0010056014411f861f04ca0acc12d402b8156000430f802b00a617a4026804b0c3902ae000861f0056014c00d804b86920994069402b8bd2185c30f8001009600aa02ac34101a500ae00d862704ca08fc15880548037187c30c802b003603f43138587056a078c33f831303e60c1434783c6805f0d2c1ac402b803617a4340861f003603f430c862700560a84312402b8b0e18941b581c50cfa07d41be80db066608d4179839a8037187c01586190c4e1894000810f005e0a840e2836b07fa036c1be867d0036006410e82f3062a0c5c070406d845607ca015c6190c3e010c30b85d70c3a01b42f486250002097c30d802b015a044c2c38627015617c406380e902721712063c1d10552039c12e831308b60cfc1f340ab8c4e0004089823b061611a41ed842b0c420fcc199866d03d211aa036c6250bae000430f81130b0a02ac03681d103e207cc10685f1014616ec0968627024a0ad4229406d80da000408984688157000430f806b0c3600ac028811304760aa408581d103e207cc07c8627036a02ac1b583d905860a4c063410b8002187c089846900db078c313406b806609a403640438c320004029804280c305440b6816b03aa0652021c62702a219ca000c61f0002101c1fd400187f616c430c80430c4e01841fd810b0bd2017c30c85b103c601ac000406187f60edc030841d0c2e0f740a681e102c9091e11c8246821716c41a2810b00010d161fd83b7083a0f7403086170616078631381d1068a1a22030c61907f6054403081e10c4d000600085b087f7188c1fd82b50c4d0fee2f485b10c3a188c154810b07f505f61a6817c87f708ec2d8804707f6095a311c6270c32188c0f1868f0c3219fc0f18313060a08cc2c383a480d7195403546238c3a186434686170bd216c408585e90c4618642d8804700ce009c01186750c35188e1db841d07ba0c2c0e886230d1f0cfc344468d82a207841a381690336188a345c33f0ce1010e022804302a2185a203c2b10c4d010e02280430c2e17a40ef806080b7016c20346758bae18941b583390ce919ce1a386728d13097431245c5813e171233fc10d0cfd1a1e17e830e8d0b0c9c1b2468385fe0c3a340c5d701fe17c2127c23d049d04be176812e88530c5c1b243c188520f0233fc2b503c603da33ec1c505420dfa0cbc36f040905f60cb817d00ea05c21fdc3fb000119ee1728679850619de16a830e8ceb0a8c0e2837e80d7175c08285f080d30d2c1ae400180d20004035467383c205b2338c34b06c9195608486548cdb0dac1bf8293053a19b2337c14d02c919b6123861a884308cc1828144881f0a7c06c43fd8542071406e43d986260e2419f865e84bf0ce414e85ca839f08f41ec410b820617c2074c23b04ae03a40e783fc80db042c028806c80ab0d1402a825e8093012409c80e88617053418543c3801203d2185c04b02c9096611f8258839f10841e141cb839e07ec0e540fb85c60bec185406180c2103a07bc0fb002203da335c14f006e056a06bc0b301ad0d8617182bd06150d7e1b0831706bd0f7e21183de83bb05bc0c9414783fe07e417f814683b307740ec8204871702cc07a4387844e08da189c38706420e2a188c31305960c42099c11d02651996023866484ab08ec12a4669835a0812333c03d01b10f5e03283d708560ed2332c23b04aa01941fdc3fb08520eca2e5c23d04d200cc1274245847209122bdc42907f5055e0a581568aeb041408185ca8ae715ec2ba80ff0ae515ee08281030af5198e0dc820486f30de41cc43e7860a08cc1d2437584560f9a09ec11b0446024c09e437186ea0dc41984145823e0512330c38f04520bf41d1833f04220b9c1cd834b01c1197e17e8427871e0f1e11483a487570bbc1cd40e1871a0e641cd836b06660cc206dc0db001a03821d4c03d0495001e00383ab0751098602f8260856f109c1e34261847e0adc1a28260833308fc0cc465d85420b0a0d8c1b10409196e00a80f48cab02cc07c43a7871e0e9a212c33d007e09321e9c42b07ad09761b5838883330acc131825e824702d41024077824601da0cac199032a0812063c0c7048d034e11f825c819f0eb41e940cd81a6033400e40c98192033c00e4407847e09821fbc11d0ca90ef621283bc877f10bc20340c7818e0fdc21083be8cb30b941404657871a0e6a20ac42b07e5103e1a4816c881310bc20743ad875a10221f4c415083e0fa2329c11d0ca51956178820f0265194e179865287430e3c1d04653843a04ca328c15302aa0812327c24104860b6a1bec36b06f9193614682ac87630ec420782ac87cf047c075814487b30ce4127436988520f621b3c367063e0da21d7c3af07cd192e059801c8c93047c0a343d5883e0f52323c327063e047c0a280ed01d60e22098c11d0261) (ReplayFast.packedGroup 6 0x58e076816282d308240b440b7816e075a0dbc20b0251064e108819281ab0bb406a417585ce05d20bec22704ad01fe0de807e817b0ce405e416d842206da0b1c305005600dc1ba833f071103b611380ec82530b840944157826204cc03880cc82770bdc072813a829703ac11581e4827f0bc4099411786ae05b203fc0b500fd03d60228162817b00f4151407b866a0a62031c057013500b60168156808f026c0544031807a0aca00fc33f06c9001e0e8859104d60a3c2c6801f0b1200b40a582390ae2045c018858f008e018c1da83b3082a0f4c2bd8247048a0b74332824d028604fc17a8273051a05f40df840d00f60a5405e800680c700c42c78047051e163400f8589005a0192018c1d104c6164200fc1d10b220cf4185801f051e16340ff82d10062091c2ca829306760d0a018c30b006215e4023803b0afe007c0048121023e0fc41fc857b047e0a1c154806301fa040407a8582868716641b5865706f509ae2bc826b0b250cf62c7826384c6164a185c58b0b2a0cec185428f8b220744133859283bf0ce41474143805a0f5c0ab405d80ba077c0a143218012026a159c121023a103a156c3410ce10a3e133828e8533099c13e828f853a012a06bc03d01ad0a1e023824c850b011c032415985d6085c0ac412980fa04a2141c393069e0b6a13dc653006a086213ac37306ee0cc2079c22b060603cc0a24259845603ac0554251875a104a076c30301da0512127c22b01e202aa10cc2f3043108ee179821d024906661798198816309cc058423585d20c3a0e8c1d10a2d08be0458652843f0b9c3434219843a04c20e9c2110cad074629181d10a4a069417386570a4e08a432f82fd0d1605920bcc16f00fa05e20e8c2110a49073e1448310832708a411b410b84460be413980930215034e049819301a60a1a0e1c1250cae02be19980af06b904ae174812b0d0d07061b78022836b064c0d9c3d507c9044617181108357022c1fb41a182de05e20ccc21d0cad0656139827a83230bec18740678512019a0c5c2d5050505de1408335049d018610c806081730a3c05c417585fa0c32030c2e900c10226044865282e309cc143414d845e0532085c10b050d05a605f811881ab0354098415b844e028412b414f85320b6a088c2fb0221053604c825682570ba410780a5026502b6056812a82230ae4186410b819e046a069c3af081502c613d80ad83ee0f3a033c15d05b50186044813280ab00f412e404f85d204ca024c22503d608da012c0570c95008e05a810a800b01240478643056616dc2cb859b00c218b402280050c52009403283b507660f4c1b4809d0b7a055c0b1866f027e05dc0ba81ab043e008a01bc233060a0592011c17107c6064a010c2fd02c9001605880050c6e190c02a864104c618f2002c005029a177a002c63102b6190c02480610c5a08ec15985b7008a008c03383b5076615ec027824d02220bd415985b7004610540698643009201843168045011e165c2cd814f007e00dc31a85bd048e008414680050159056e0a681950bbd05360c58644816318c4058811183861912058c00901a6053a056c415008a05340138007048e091413a82dd050e0eb40cc406180b20682024c0490c620184088864080c318c415985b70b8e01040568635004e01941d9836900c218b433781d103e218c415985b70b8e01040568635004e01941da83d3009206d40e08250815f0c9c1bf40ad809200f405681cf0c8902b632082670c79024619086848093177c32080610c5a0acc2db8023029a171c020806507660da41e081630cde06440488637009218f2048c023008201941d9857b076a08ec332824d050a024400380ad016202bc0e983e90559012632182b30b6e0d04131816904b217bc15480ad0202012205dc3030c9101fe1b6810a8043105415985b70042034c0d9815b029e05cc01f807f0c6a08e412380c5017610ec00341d5807205020c0c33d007e04b20afc153040905561a8815280c3171c0aa82b30b6e01041a285bd00c218a4012806480c316742cc803700c10556321819b068616742cc81d50c5205440af800906ce0d94116831706a205540a781810cd107560ea863083b70c9c18b837e83ab0ed41e982b30b6e00940ab81730c86066c1a1859d0b32057c0ed81d506ca06a41a8823504090d16010804100c9071e05981c101b9062e01d81c703150c2e0e1814e832b0acc0ca85b680c3018431842c9853e05aa0dfc247048a0b74146827b03ee06620dbc2e70cad0656082861081a70cec322406181a6060c0aa866b062a0c5c0db8061032a003c0af815303b60812069c1bf01a5062e19d814e81a7062c069404980921842159c0a70c79094609f862883430684128417f82fe0d3403942a3854604b2039c07302a50ac61168204852307f409941d783ae03e213bc233060a1922132c2270155073e15181ce84bb0cd4026425b8106007212bc2ff0c9109561748215026509461a1815082b30e341bc41278cc2197a08cc119024d04fe0a5815882530464094412b823204aa08dc11b027d04ee08d813a849b08ec12b4163829a058a125c3ef0791092620f8404847f0fb41dc41f78846100a0b8c42d02e10786216840082fb10bc0be41b388560eea0ccc41b059105f620c82c882e30fac0fb412f823a04ba07dc2b901f5013e027825482db)) (q (ReplayFast.packedGroup 6 0x4d401e80bd025a0cd407c41ff844a0ada0aac22502a907960ab81df021d078617e803883af0b9c10e8133014a087a0e1c23100e106fe145831e83370c4c002418f85ce0c3a0b3c22d00e10576106866880a70b9c0294077829e0a4403b415784fa0932064c0eb04b2045404a80970191004e114821105de004a00cc089045e0c2c0cc401380260062003c013000d01c60098070809f004c027414f8026090a068c01301a10076009801c824f004c0f2411b8026055a064c013019104260098274819b004c06640f580260a3a03dc013024d01a617182c4805b085408d40138026110a013c213037d001608485af01ea0f4c03d8601004e105412282790c2a0014309833300d201ec3008173030a00b42fa40f587b60ed403d8601021216bc01380050c2603d415682850c0503d60c7819b01ea17da09bc32706b90426053860880f71824306861500f6001207cc21d03ad0036006800901f103a623584db01c3052425b403b821200ea06cc211038500fe126803e81a30854068406784360a0a00cc0e1084d005e0f08194802710fc009801708960b7c21c401781d20b9c1c6832b002e0bf410f817501b200e40b38067086a05741578019059d004e1c6832b063a005c17380e900260bf410f81750072059c033815d055e006409282d7021d004e195831d00260bec01c844b02da069c1ae40e985ce0cac18e82d903fe00e432b835d034e10f2009c32f064a0e1413581370026005c225844d034a026c22280930b910366195832501b1006600c832f061a053c07442df823e0e3416f432381420c4218fc2bb062104d6179813486370a2c1b042df844e084432842db8b6604142ec40ff81fe040c08285cc81ff168407f85a482cf0cac192816502ce08c41b240678656005c183806685af086c1ae4237844e0bfc0a882b102fa047c1c6821102da08dc02180b682630bfc01c40e181c20592027c20f05d2013c09882b1000e05f2152c2fd0452059206bc2a701ae0a92125c2e7061901c617e82e702ca03840b0403585160c42003c071006a001a070c33f0cae0d2c070403985ca0a2418740258072092c096833900a5001e003802481a3001c068401d800e00720f2c00703c9055e00381568193001c0644275800e09d2066c00701990a3e0038370824f001c09340e1800e038212dc28f0981090e003808504b5090612085e10b4e04042e742418aea167c07f85a2838f0b7c16b4099801a0f0a045c09904b1001e1208447000e1104015c2c10675001e120844704821124003844106760a2c15d8323065a087c18f400788820a2c194831b038e001c08e82e900c2022c327835d033200aa003c241000e0b6a015c2fd089d001e003802b0486113a086c10d070d0cf61828426816f02dc102429384520e82120c44105260b9c1204293800e197c14982fb06460cb41c283310c7d0c7e1c2860885270cc41874241800e197c227423d811a0a02045c241047a022a003c293068a0d1c1a1800708820cf416d82f185820742003c34d05e20a4c1a28441000e0b9c18f81ff0cad0d36178832906360d6c1ae844105260a2410f400786520c6c1ad838f05fa001c1848604800f0ca418d835b000e193a1a4c23b054208621a1c34305250c7e173831e85e30ca419181a306c904a6105812881170bc4045434786520c8c0d2836486870ca41918342868b0cec2204343833a0d92045c08b050104d610e813485b710dc21881490865090e173838d0482090c16d433d823a0ba418f42db823e0b6a06cc0d900550cee18883318516074205dc22701750b6e17f82da863f0e3c17e864e86170c5418f835c85bf030c05f84b885af143c25a80c108cd0b3e17382de838f0b5c167830e807700ec0e342df84220492159c0c1033e04620f3c09303cd0ac617f8227028903660a683648023004406c429b8422044a0dac0930369039e11080e683870b9c0e1427f867204b2125c27f049500fe01f814083af0bcc029413f823e075a068c0d1026100fe01f813e829f0a6c0a7424d866a012a125c335049906fe1c781ad056104fe1098039007a06fa08dc08b027d003e007824a81cf0bdc073811a825301f409442a383e208da147c4e7029211da09dc0e5054604ea13dc233023a0e3c10e86510565037610c827b01b90a0e119838f023e19441478656803f0a0c00f428f86aa0a3a135c32506560d8a08bc21b022d04a60d0826b02510a661088386833f0a641e64075833e01d20a5c02b006e191c00f405984b203ac02c814a85a3085c14a823681b3002406c419d84ee067401542b7841a05560f4823681e30c9c18f8388803b03c4077801c80eb01d40aa42b385e604740cc828f069600aa151c3d105330adc08341d7835a075a0f3c16f0369016602c81e682330b7c08c42958432071411d411981820462147c38d006e00ac182833f051d0a4e191832906c505460a280570c9101661a3805902a103a607482da80a3014407c428f8c9e0382143c20103190436086814483170b2c0c5426b87be0f3a068c0cb01a20072131c315085107f610181fd039106d609e8223036907961c181e4837f06fc0e6424d807204b2125c01501f1091e1258416847300dc00f802a84130c1411983a683cb0e04198415785da055a0ebc22b0409035610a80d4837f080c0c641bb837606320dec2150261) (ReplayFast.packedGroup 6 0x23e2b2828b05fe0c3c2b28561006a0af42ae82e50aa615a413b8421011e038c0688558812f159404b80b385fa15a204bc2350ac900d601a8564811700ac2b240858bfa0a742fc408385ca08f203bc22101cd018e062816300bf02fc06184cc80b303fc2e9401983aa006202bc26703c901460038536806f027c13b400b80ae196c031400980160024023402380160c8200ec0b30ccd00661268108800f001c009c1a70a31003e05f8076800f14640d285010a1214e428c800f000e07ac09a84df0a2614b411080e7022614cc0098528801f04bc28c40078a32069428c8019004602dc00382ef044e047c108838d0532074c09283530372081402181530176003c1324007800e1464011805901161502003c51900460064179822f000e035410c8653003a020c06580250586025c132805f00a2148c052826c804714640d280370046006414a8653014a146404283670c5d02de28c821102aa006628c8019006e02dc02c8538816f06ac011c02308d9006628c81a50031008e26f81490975006600c85410032146405b80c90116146405b8227023e08441c682190ca6008c102817f01f202f406e80a5014609c429140c9803a022e2a284d90ada022c2b740b7803213fc00c8541003215142b781130ad900660668519006e021402c825b016e006427484fb09fa022e04582e100fa0f841248194816f0524262811b09a9022e10581788093028413b4037824200dc29e8211011603b409a80490335022e01b81210a7a150402cc11f033a02dc13b80f302c900de09080590116089c01b80ed026a07b40d2813d033500de0458059024214e408f819d016e00dc0b282768117159c090819d035101660908129026603b4113813503360964075837503d60544050809f013a045416582d50192022c0938059050206bc06f4135828a09da099c121025204cc0ce8566826704840698566825314640d28519025206ac1778121026a089c1b3813304220a8a099c0f30a9a12b410884d9017e1754305865d024904a628c81a5024214640998137046204a209bc27b000e066a099c1210a3203cc00e80b7025104860908500825f064c29c412189be04840d285188253151426c81290ad904ae0e28124824f142425d81290a51041e05f80e500ef01dc08382c707620f1200cc4f3003212ca055c0910155039e04980e703660772090c50903ce14b208dc4c10226135a069c3050466052a068c2f502e20944326406780ce049c08d80d1034e034c0a6817d06be04841b380a10c7504860be82b1054a043615a832281a70bec17381c7061d03460d380d3034a0344250847908c6044c24140d1834a01ec232847b02421212033c127034e049c08d8067021a11ba033c1270236019c06880d3893a01ec24d40d181a204ac0698464825701ec17e8457094e11e423184a105c201f417b819507fe0efc204817102721254326828b06c21292068c12b01a21274069c4a908f60bdc25180d3034a1212093c11b023b12442498331043d03761c6811d04320a8406e81db02bd048608984a280e3085c038411b891e069c066c0cd034a123a066c4770902126408d845505c2082c03e81a107c20924066411b891e12b404284aa82270be406940d1809e04ac2324083842a06f4065814f0265019e04180d100ce1264089849f0236115405881a708ed046e13d84ac81630b8403e80b1036d044e033846101a2126424f80cf034a1202068c067091d02260d681cc80cf020c03381a700f612740d2807b0112121422c812908f5022602781a5011211fc22f849703ce11d2044c08908c9019e04180670226122423e847302521144249827b01a1044e24484730226114417081b700fa0f3c0fb81950915044e10e81c30925019e0338488821306040c6406780ce124a062c451091a031424340678106086c0e182e708fa019c068c19708b9020e04184aa819b065424f408381061242044c2030909020e257849b0256115c17081a708f206dc03e83cf03ee0654250407780ee05a201bc38f042e04fc19e81e9006e0d441c181270212044c19b81fc803b0bcc3298089003a08340d28083024205fc03980d1026d025604a83ca817301040a1409588121932042c22905a2006203bc0bf033d00761068077012a046c09780cd03f602140a7801d0171054604e86528033083c114811d071e066410c8653034a064c00c867102fe0a4c10281d9038102de182823302a2108413b811f071e084419e819300ea02da0b2c22906020e3c1088193084e069c0b2868b00ea07c4331829a81a705bc111827301a5048610c838d041e0474112815d02420372118c1f10325080e06784a2838f028405d41bb85b617e203fc21300fd0576112815c836303f40e34197819e122a089c21706ee044a0b1c0c10a91048e112816282430484091403f80960ce401f40df807a037a09bc1db01f101fe10181ba804701fc01180f9063204da0afc015016a057a0b1c39103610516119838d023e084419e816300ea065c01b413d835a0162067c2f9012604f40678170821b0bfc1138211046e043412540f585d603d408740ef848e041a055c22d07020e9a003c3030176089c3298219000e0512009c301002501de106822b05da02ac32480ef05aa053c03b812e841b025c1274135860a004a097c0cd025d009610e82f3004a))) (q (q (ReplayFast.packedGroup 6 0x52004c0090032006c028800109c2140c01084bd003e11bc01585248043006427081ab0a5e044c295401f82de05240da852e80130144198801f00a201ec1738019003600040c88009004e03640ff8020804f01441888023857a0742004c05106220b9c0c8807b0032006c0d5802302b20afc23884e30a6a12fc28882230011008e028818f05b20c4417381910036007c03d816d059e084400c80230043138c28a853100ee14d200fc05100f6000428240098292002200dc051034a006c010801e804701440488333034a00040ff837f00e6048c32c80430b9602a2010c051034a01ec286401f80a20694000835f03c2151a00ec33b00a1006e0b6850a8033013c028400780e2001a00ac0010351000e07e800280270534028401184de0742005c0950231002605f813a800b13c40a484ce8007018c02f84c68003004c0028061018a069c004800100160744145800304ee03a2005c1d1000200240028061018a069c14580e9006e1084104826104dd000e04f826f04e20d0415d805a8003002400281a3000217fc05082890516012400585be800300240088015043e068c1318173000216e40148019048a0fd41fc83bd047e0204001806f0b82027c03285a8803309e40178604800305cc0518183013a16a400080b90b810056144828b0a3e0a2c004804903460052005c00b002b02ec29080cf09b9004630380a7014216b42e1804102e6183c0c281430be5002e2a1856b012613e2004c00501be068c1b3800905aa0bec17f80110016181c183860a801701840d3800b019613b2008c2890105002e0d38061034613dc0a484cf0986132c072810a8013068c1b3800500120cc4319400980160022006c2bb03a1002e05381a701820c3a004c1a306ce002c0d180df06ce00240068173066216d404b862b020a177431c804503a20af401d814300010036005805d0662025a005c3310c5d00260d183670bf600240d18367018a069c30383670142002c305867f0c25002e03682568013068c1b385fb03460d9c06f80c5034e0024053860b0b5a0c2406681f50ad2084c0954009834e039c1874005800a0c4406f8061018a069c0058009057a09a400680db03ea0902006c00904d20af4002800d00c203140d1801b0032199c00880bd002a0234023401980320024134800b0482037a00dc019001209a415e800b000a003406f80610482084c06281a30cce004400a80b5013607240c180a88033084c0048269057a00140068061018a068c0d380190062199c0e28011002a026c054817b0312009c0298568803303140d3800903e60af400281a300320ce400d821f05fa02ac1bd401b8032002415e81a3001a001413480c5034e07cc00d80a90046037413f401980120af406281a703e6006c0028019030a19ec0c0401b811a021c0c1827f00310026002800d00c203140d380090146097c00e82e3053e007c0f981f50032061433c801a803f03a4042401d801200cc0518005011e0502005c01f018a018400e806b000a003406f81a3034e0af415d80f701320084046800b015100860c0827f0032022a00fc06b0013001400680c50346069c00f80c902820754004401f85c603ec14e8069003e061c0928568803f043c2b4401984260222002c00d018a068c0d380a505120a2c00d80050612077c183801900420ae404c825d009a034c087801e80430014183828906120a2c00d80a50346069c0ab804b00ae034c00fc26302c215a200cc005060e0a2c14481df06120294053800d01be018406281a3034e006401f808a80330b2405b801b052e00640c3833501a2072c0e681ad03e50066069810f0ad2008400f8160800b0a2414580a701be069c0028059007a05ac02a804d062a0c5c17180f501660c32002c2890516006c05280a7001a037c03080c5034e006412e8141009a0b8c19c830d02220b4c07b80e9054e035c03f8213000a072200cc03d013206ec088803f03e9003606282ff01c6029405082890516095c063814700360804069822b00320974088800c81c7069c071868301cf0b9c2b440e3834e087c28d401d853e0072013c1f3004e07d206fc0c500ce07840628067034e037608b856881a707e4143408b81b6022a068c1f500ce034415e82bb01b604b404c824081a307d403382c90096013412082b9013103362f381010ba9032e0a484c880b303fc02c85ab02021792062c0c500260b040d3851681930a2404681310152008c04740c580a2069c28e8175006900160f1800481230b3433b408f85ca00e40c582d502ed01d617b8106809f0534027807506ce03240ad808e80eb05f415882a5021a032a027c0c9009e05f4158814d023e0a2c06280cd071e197c15281a7047204c418f80d3012201d418b80f100ce05741bd81e301b606c42ed40cd851603240a68367011f069c098808e81970534069804900d103260be82ff0142063a062c2ff0635030e0ba821f05160b12060c2e7006901ce1938073024502ee283828b0a1102de2b9857d0aee04042c040978b6a040c2f6408f86be18ea027c04f00a1022e0fa81b101d2173a034c2fd062201a418740358a9e15940df808b092215941458561006a0af404784f501ca02dc04b84d1002205241c585e2812f15941458096816f022c24880350aca0af42ae808f09ea0a2c05b809709a102de0a480c10ba1) (ReplayFast.packedGroup 3 0x5640f780230bd5001e004801d0069000e0048035002a039417b801100a208b40b38007040e003c005800301ca0bdc26680ef0c99003e02882fd06360742005c00f0016152200ec2a90037005407e80c300a1005e0288001002d004600880510012000401a8017845e194c0cc823b014a02bc1a48310802301440098009002200640eb84f68023014412a80a505d2002400886870ad1004600a805101aa075c004855f005a155416e828d004a039417b82550146029403c801104a60aac2ad801708210056028801b05e2005200dc009023a014200ac051039e019c00a801c8033002428d401585e20142009c0090026)) (q (ReplayFast.packedGroup 2 0x1e00680508007005400980090002014400880030962139427b820b006a0bf400e815909d602fc01c84ef09da01f417080ad0329000e00a80e5002200240008035000614fc269820b0292001c2a581590566157a003c14900e9000e0048011002a03841548013002a03f400180f7001200d40728051000e) (q (ReplayFast.packedGroup 1 0x56400b8003000e00242678013002a0014000853b00a2158c17e8557007202c42a8400b800e002400180350036158a003c05105f6001c18682e70031) (ReplayFast.packedGroup 0 0xb0032)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11225 : (runProg 5 (evenMask 217) (s11225,get4 s11225 0) p11225).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h52 h56 h60 h64 h72 h80 h84 h88 h103 h120 h124
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u52 Z2628 52)
  have u51 := (R u60 (R u56 (R u52 Z2633 52) 56) 60)
  have u50 := (R u60 (R u56 (R u52 Z2639 52) 56) 60)
  have u36 := (R u60 (R u56 (R u52 Z2645 52) 56) 60)
  have u20 := (R u60 (R u56 (R u52 Z2646 52) 56) 60)
  have u55 := (R u64 (R u56 (R u52 Z2845 52) 56) 64)
  have u54 := (R u64 (R u56 (R u52 Z2851 52) 56) 64)
  have u40 := (R u64 (R u56 (R u52 Z2857 52) 56) 64)
  have u59 := (R u64 (R u60 (R u52 Z3057 52) 60) 64)
  have u58 := (R u64 (R u60 (R u52 Z3063 52) 60) 64)
  have u44 := (R u64 (R u60 (R u52 Z3069 52) 60) 64)
  have u28 := (R u64 (R u60 (R u52 Z3070 52) 60) 64)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u60 (R u56 Z3269 56) 60) 64)
  have u62 := (R u64 (R u60 (R u56 Z3275 56) 60) 64)
  have u48 := (R u64 (R u60 (R u56 Z3281 56) 60) 64)
  have u32 := (R u64 (R u60 (R u56 Z3282 56) 60) 64)
  have good : Claims4 f s11225 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u93 Z1490 93),Z3672,(R (R Z7451 u59 59) u80 80)⟩,⟨(R Z270 u8 8),Z1972,(R Z4974 u48 48),(R Z270 u8 8)⟩,⟨Z567,(R u109 Z2420 109),(R (R (R Z5322 u20 20) u48 48) u84 84),Z567⟩,⟨(R u88 Z1132 88),Z3038,(R Z6234 u80 80),(R u88 Z1132 88)⟩⟩,⟨⟨(R u1 Z36 1),(R u29 Z1565 29),Z3823,(R (R Z7541 u40 40) u54 54)⟩,⟨(R u88 (R u72 Z389 72) 88),Z2178,(R (R Z5034 u62 62) u103 103),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u109 (R u93 Z663 93) 109),(R u113 Z2512 113),(R (R (R (R Z5374 u20 20) u36 36) u84 84) u103 103),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1193,(R Z3259 u128 128),(R Z6757 u44 44),Z1193⟩⟩,⟨⟨(R u1 Z89 1),(R u113 (R u65 Z1704 65) 113),(R (R (R Z4296 u20 20) u48 48) u84 84),(R (R (R Z7825 u44 44) u54 54) u59 59)⟩,⟨Z472,Z2286,(R Z5097 u48 48),Z472⟩,⟨(R Z771 u80 80),(R u113 Z2613 113),(R (R Z5502 u48 48) u63 63),(R Z771 u80 80)⟩,⟨Z1347,Z3422,(R (R Z7074 u40 40) u80 80),Z1347⟩⟩,⟨⟨(R u65 Z130 65),(R Z1817 u103 103),(R Z4932 u48 48),(R u65 Z130 65)⟩,⟨Z511,(R u45 Z2338 45),(R (R (R Z5206 u20 20) u62 62) u84 84),Z511⟩,⟨(R Z933 u84 84),(R Z2786 u120 120),(R (R Z5741 u32 32) u62 62),(R Z933 u84 84)⟩,⟨Z1395,Z3533,(R (R Z7296 u28 28) u80 80),Z1395⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u29 Z1506 29),Z3684,(R (R (R Z7466 u40 40) u59 59) u80 80)⟩,⟨(R u72 Z287 72),(R u72 Z2071 72),(R Z5003 u32 32),(R u72 Z287 72)⟩,⟨Z594,Z2472,(R (R (R Z5335 u20 20) u48 48) u84 84),Z594⟩,⟨(R u88 Z1137 88),(R Z3049 u124 124),(R Z6382 u54 54),(R u88 Z1137 88)⟩⟩,⟨⟨(R u1 Z42 1),(R u93 Z1583 93),Z3866,(R (R Z7559 u54 54) u59 59)⟩,⟨(R (R u72 Z401 72) u80 80),Z2189,(R Z5046 u63 63),(R (R u72 Z401 72) u80 80)⟩,⟨Z695,(R u113 Z2516 113),(R (R (R Z5385 u20 20) u48 48) u84 84),Z695⟩,⟨(R (R u88 (R Z1249 u84 84) 88) u120 120),Z3319,(R (R Z6785 u40 40) u80 80),(R (R u88 (R Z1249 u84 84) 88) u120 120)⟩⟩,⟨⟨(R u1 Z99 1),Z1759,(R (R Z4548 u32 32) u62 62),(R u1 Z99 1)⟩,⟨Z489,(R u45 Z2312 45),(R Z5139 u32 32),Z489⟩,⟨Z778,(R u113 Z2617 113),(R Z5601 u32 32),Z778⟩,⟨Z1355,Z3439,(R (R Z7168 u55 55) u59 59),Z1355⟩⟩,⟨⟨(R (R (R Z166 u8 8) u20 20) u36 36),Z1859,(R (R Z4940 u20 20) u84 84),(R (R (R Z166 u8 8) u20 20) u36 36)⟩,⟨Z534,(R u109 Z2359 109),(R Z5230 u48 48),Z534⟩,⟨(R Z984 u84 84),(R (R Z2838 u103 103) u120 120),(R (R (R Z5752 u32 32) u62 62) u63 63),(R Z984 u84 84)⟩,⟨Z1440,Z3578,(R Z7312 u40 40),Z1440⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u93 Z1530 93),Z3718,(R (R (R Z7481 u54 54) u59 59) u80 80)⟩,⟨Z316,Z2133,(R (R Z5010 u32 32) u62 62),Z316⟩,⟨Z607,(R (R Z2486 u80 80) u128 128),(R (R (R Z5351 u20 20) u63 63) u84 84),Z607⟩,⟨Z1165,(R u109 (R u93 Z3150 93) 109),(R (R Z6610 u40 40) u54 54),Z1165⟩⟩,⟨⟨(R u65 Z64 65),(R u93 Z1594 93),(R Z4080 u32 32),(R (R (R Z7725 u28 28) u54 54) u59 59)⟩,⟨(R u1 Z415 1),Z2223,(R Z5062 u32 32),(R u1 Z415 1)⟩,⟨(R Z720 u80 80),(R u113 Z2521 113),(R (R (R (R Z5396 u20 20) u63 63) u84 84) u103 103),(R Z720 u80 80)⟩,⟨(R u93 Z1293 93),Z3341,(R Z6798 u40 40),(R u93 Z1293 93)⟩⟩,⟨⟨(R u65 Z116 65),Z1763,(R Z4910 u32 32),(R u65 Z116 65)⟩,⟨Z502,(R u109 Z2317 109),(R (R Z5146 u32 32) u62 62),Z502⟩,⟨(R u113 (R u65 Z872 65) 113),(R u113 Z2720 113),(R Z5719 u32 32),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1360,Z3463,(R (R Z7194 u40 40) u80 80),Z1360⟩⟩,⟨⟨(R u65 Z221 65),(R Z1870 u116 116),(R (R (R Z4951 u20 20) u63 63) u84 84),(R u65 Z221 65)⟩,⟨Z555,(R u109 Z2364 109),(R Z5262 u32 32),Z555⟩,⟨Z1091,Z2978,(R Z5935 u54 54),Z1091⟩,⟨(R (R Z1463 u84 84) u124 124),Z3632,(R (R Z7403 u40 40) u80 80),(R (R Z1463 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u93 Z1534 93),Z3733,(R (R Z7514 u28 28) u40 40)⟩,⟨(R u72 Z334 72),Z2165,(R Z5024 u48 48),(R u72 Z334 72)⟩,⟨(R u45 (R u29 Z628 29) 45),(R u113 Z2508 113),(R (R (R (R Z5368 u20 20) u32 32) u48 48) u84 84),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u88 Z1179 88),(R Z3207 u128 128),(R (R Z6682 u54 54) u59 59),(R u88 Z1179 88)⟩⟩,⟨⟨(R u65 Z68 65),(R u49 (R u1 Z1669 1) 49),(R Z4250 u63 63),(R (R (R Z7799 u40 40) u44 44) u55 55)⟩,⟨Z455,Z2269,(R (R Z5081 u20 20) u84 84),Z455⟩,⟨Z729,(R u113 Z2556 113),(R (R (R (R Z5411 u20 20) u48 48) u63 63) u84 84),Z729⟩,⟨Z1337,Z3359,(R (R Z6938 u40 40) u80 80),Z1337⟩⟩,⟨⟨(R u65 Z126 65),(R Z1812 u103 103),(R Z4920 u63 63),(R u65 Z126 65)⟩,⟨Z507,(R u109 Z2321 109),(R (R Z5186 u48 48) u63 63),Z507⟩,⟨(R (R Z907 u20 20) u50 50),(R Z2781 u120 120),(R (R (R Z5730 u32 32) u62 62) u103 103),(R (R Z907 u20 20) u50 50)⟩,⟨Z1390,Z3498,(R (R Z7241 u28 28) u44 44),Z1390⟩⟩,⟨⟨Z247,Z1924,(R Z4964 u62 62),Z247⟩,⟨Z562,(R u45 Z2397 45),(R Z5268 u36 36),Z562⟩,⟨(R (R Z1119 u24 24) u54 54),Z2991,(R Z6010 u54 54),(R (R Z1119 u24 24) u54 54)⟩,⟨(R u93 Z1484 93),Z3641,(R (R (R Z7437 u28 28) u44 44) u80 80),(R u93 Z1484 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u93 Z1493 93),Z3675,(R (R Z7459 u59 59) u80 80)⟩,⟨(R u72 Z275 72),Z1974,(R Z4977 u62 62),(R u72 Z275 72)⟩,⟨Z570,(R u109 Z2421 109),(R (R (R Z5325 u20 20) u62 62) u84 84),Z570⟩,⟨(R u88 Z1133 88),Z3043,(R Z6274 u54 54),(R u88 Z1133 88)⟩⟩,⟨⟨(R u1 Z37 1),(R u29 Z1567 29),Z3830,(R (R Z7542 u40 40) u55 55)⟩,⟨(R u88 (R u72 Z391 72) 88),Z2182,(R (R Z5035 u63 63) u103 103),(R u88 (R u72 Z391 72) 88)⟩,⟨(R u109 (R u93 Z664 93) 109),(R u113 Z2513 113),(R (R (R (R Z5377 u20 20) u36 36) u48 48) u84 84),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u88 (R u72 Z1230 72) 88),(R Z3260 u128 128),(R Z6768 u28 28),(R u88 (R u72 Z1230 72) 88)⟩⟩,⟨⟨(R u1 Z90 1),(R u113 (R u65 Z1705 65) 113),(R (R (R Z4306 u20 20) u62 62) u84 84),(R (R (R Z7844 u54 54) u55 55) u59 59)⟩,⟨Z475,(R Z2291 u124 124),(R Z5104 u32 32),Z475⟩,⟨(R Z772 u80 80),(R u113 Z2614 113),(R Z5542 u36 36),(R Z772 u80 80)⟩,⟨Z1348,Z3427,(R (R Z7078 u55 55) u80 80),Z1348⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),Z1849,(R Z4935 u62 62),(R (R Z163 u8 8) u36 36)⟩,⟨Z512,(R u109 Z2356 109),(R (R (R Z5207 u20 20) u63 63) u84 84),Z512⟩,⟨(R (R Z959 u20 20) u51 51),(R (R Z2834 u103 103) u120 120),(R (R Z5742 u32 32) u63 63),(R (R Z959 u20 20) u51 51)⟩,⟨Z1396,Z3538,(R (R Z7299 u40 40) u80 80),Z1396⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R u29 Z1508 29),Z3688,(R (R (R Z7470 u44 44) u55 55) u80 80)⟩,⟨(R u72 Z288 72),(R u72 Z2074 72),(R (R Z5004 u32 32) u103 103),(R u72 Z288 72)⟩,⟨Z600,(R Z2483 u80 80),(R (R (R Z5338 u20 20) u62 62) u84 84),Z600⟩,⟨Z1138,(R Z3050 u124 124),(R (R Z6514 u28 28) u54 54),Z1138⟩⟩,⟨⟨(R u1 Z44 1),(R u93 Z1591 93),Z3868,(R (R Z7608 u40 40) u55 55)⟩,⟨Z406,(R Z2211 u44 44),(R (R Z5049 u48 48) u62 62),Z406⟩,⟨Z696,(R u113 Z2517 113),(R (R (R Z5388 u20 20) u62 62) u84 84),Z696⟩,⟨(R u29 Z1255 29),Z3320,(R (R Z6786 u44 44) u80 80),(R u29 Z1255 29)⟩⟩,⟨⟨(R u1 Z102 1),Z1760,(R (R Z4550 u32 32) u63 63),(R u1 Z102 1)⟩,⟨Z491,(R u109 Z2313 109),(R (R Z5140 u32 32) u103 103),Z491⟩,⟨(R u49 (R u1 Z840 1) 49),(R u113 Z2708 113),(R (R Z5607 u32 32) u63 63),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1357,Z3451,(R Z7177 u28 28),Z1357⟩⟩,⟨⟨(R (R (R Z167 u8 8) u20 20) u36 36),Z1862,(R (R (R Z4941 u20 20) u32 32) u84 84),(R (R (R Z167 u8 8) u20 20) u36 36)⟩,⟨Z544,(R u109 Z2361 109),(R Z5236 u32 32),Z544⟩,⟨(R Z985 u84 84),(R u113 Z2921 113),(R (R Z5753 u36 36) u103 103),(R Z985 u84 84)⟩,⟨Z1445,Z3591,(R (R Z7346 u28 28) u44 44),Z1445⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u93 Z1531 93),Z3721,(R (R (R Z7484 u55 55) u59 59) u80 80)⟩,⟨Z320,Z2136,(R (R Z5011 u32 32) u63 63),Z320⟩,⟨Z611,(R (R Z2487 u80 80) u128 128),(R (R (R Z5358 u20 20) u48 48) u84 84),Z611⟩,⟨(R (R Z1172 u24 24) u55 55),(R u109 (R u93 Z3151 93) 109),(R (R Z6634 u44 44) u54 54),(R (R Z1172 u24 24) u55 55)⟩⟩,⟨⟨(R u65 Z65 65),(R u93 Z1595 93),(R Z4148 u32 32),(R (R Z7744 u40 40) u55 55)⟩,⟨(R u65 Z434 65),Z2224,(R Z5068 u48 48),(R u65 Z434 65)⟩,⟨(R Z721 u80 80),(R u113 Z2553 113),(R (R (R Z5403 u20 20) u48 48) u84 84),(R Z721 u80 80)⟩,⟨Z1304,Z3351,(R (R Z6832 u28 28) u44 44),Z1304⟩⟩,⟨⟨(R u65 Z117 65),Z1765,Z4915,(R u65 Z117 65)⟩,⟨Z503,(R u109 Z2318 109),(R (R Z5147 u32 32) u63 63),Z503⟩,⟨(R u113 (R u65 Z875 65) 113),Z2768,(R (R Z5723 u32 32) u62 62),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1383 u28 28) u59 59),Z3464,(R (R Z7195 u44 44) u80 80),(R (R Z1383 u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z226 65),(R u45 Z1873 45),(R Z4955 u32 32),(R u65 Z226 65)⟩,⟨Z557,(R u109 Z2365 109),(R (R Z5263 u32 32) u48 48),Z557⟩,⟨Z1095,Z2979,Z5962,Z1095⟩,⟨(R (R Z1464 u84 84) u124 124),Z3633,(R (R Z7407 u55 55) u80 80),(R (R Z1464 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u93 Z1535 93),Z3738,(R Z7523 u40 40)⟩,⟨(R Z352 u103 103),Z2174,(R Z5027 u62 62),(R Z352 u103 103)⟩,⟨(R u45 (R u29 Z634 29) 45),(R u113 Z2509 113),(R (R (R (R Z5371 u20 20) u32 32) u62 62) u84 84),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u88 Z1181 88),(R Z3208 u128 128),(R (R Z6683 u54 54) u59 59),(R u88 Z1181 88)⟩⟩,⟨⟨(R u65 Z69 65),(R u49 (R u1 Z1675 1) 49),(R (R Z4261 u20 20) u84 84),(R (R (R Z7808 u40 40) u54 54) u55 55)⟩,⟨Z466,Z2273,(R (R (R Z5083 u20 20) u48 48) u84 84),Z466⟩,⟨Z747,(R u113 Z2557 113),(R Z5458 u32 32),Z747⟩,⟨Z1341,Z3373,(R Z6951 u40 40),Z1341⟩⟩,⟨⟨(R u65 Z127 65),(R Z1813 u103 103),(R (R Z4921 u20 20) u84 84),(R u65 Z127 65)⟩,⟨Z508,(R u109 Z2328 109),(R (R (R Z5197 u20 20) u32 32) u84 84),Z508⟩,⟨(R Z930 u84 84),(R Z2782 u120 120),(R (R (R Z5731 u32 32) u63 63) u103 103),(R Z930 u84 84)⟩,⟨Z1391,Z3500,(R (R Z7245 u28 28) u58 58),Z1391⟩⟩,⟨⟨Z257,(R (R Z1948 u40 40) u54 54),(R Z4965 u63 63),Z257⟩,⟨Z563,(R u109 Z2409 109),(R Z5280 u48 48),Z563⟩,⟨(R u88 Z1124 88),(R Z2993 u124 124),Z6170,(R u88 Z1124 88)⟩,⟨(R u93 Z1485 93),Z3642,(R (R (R Z7440 u28 28) u55 55) u80 80),(R u93 Z1485 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u93 Z1499 93),Z3677,(R (R (R Z7463 u40 40) u54 54) u80 80)⟩,⟨(R u72 Z284 72),Z1995,(R Z4978 u63 63),(R u72 Z284 72)⟩,⟨Z576,(R u109 Z2424 109),(R (R (R Z5326 u20 20) u63 63) u84 84),Z576⟩,⟨(R u88 Z1134 88),(R Z3046 u124 124),(R Z6370 u40 40),(R u88 Z1134 88)⟩⟩,⟨⟨(R u1 Z38 1),(R u93 Z1580 93),Z3854,(R (R Z7543 u40 40) u58 58)⟩,⟨(R u88 (R u72 Z395 72) 88),Z2183,(R Z5040 u62 62),(R u88 (R u72 Z395 72) 88)⟩,⟨Z682,(R u113 Z2514 113),(R (R (R (R Z5380 u20 20) u36 36) u62 62) u84 84),Z682⟩,⟨(R u88 (R u72 Z1235 72) 88),(R Z3261 u128 128),(R Z6772 u44 44),(R u88 (R u72 Z1235 72) 88)⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1735 u36 36) u50 50),(R Z4418 u63 63),(R (R (R Z7846 u54 54) u58 58) u59 59)⟩,⟨Z478,(R Z2292 u124 124),(R Z5110 u48 48),Z478⟩,⟨(R Z773 u80 80),(R u113 Z2615 113),(R (R Z5580 u48 48) u63 63),(R Z773 u80 80)⟩,⟨Z1349,Z3432,(R Z7087 u40 40),Z1349⟩⟩,⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),Z1853,(R Z4936 u63 63),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨Z519,(R u109 Z2357 109),(R Z5211 u32 32),Z519⟩,⟨(R (R Z960 u20 20) u51 51),(R (R Z2836 u103 103) u120 120),(R (R (R Z5745 u32 32) u48 48) u62 62),(R (R Z960 u20 20) u51 51)⟩,⟨Z1407,Z3542,(R (R Z7300 u44 44) u80 80),Z1407⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u93 Z1527 93),Z3707,(R (R (R Z7472 u44 44) u59 59) u80 80)⟩,⟨(R u72 Z289 72),(R u45 Z2084 45),(R Z5005 u32 32),(R u72 Z289 72)⟩,⟨Z601,(R (R Z2484 u80 80) u128 128),(R (R (R Z5339 u20 20) u63 63) u84 84),Z601⟩,⟨Z1146,(R u109 (R u93 Z3141 93) 109),(R Z6550 u54 54),Z1146⟩⟩,⟨⟨(R u1 Z45 1),(R u93 Z1592 93),Z3875,(R (R Z7625 u54 54) u59 59)⟩,⟨(R u1 Z408 1),(R (R Z2212 u44 44) u59 59),(R (R Z5050 u48 48) u63 63),(R u1 Z408 1)⟩,⟨(R Z718 u80 80),(R u113 Z2518 113),(R (R (R (R Z5392 u20 20) u48 48) u84 84) u103 103),(R Z718 u80 80)⟩,⟨(R u93 Z1281 93),Z3335,(R (R Z6789 u55 55) u80 80),(R u93 Z1281 93)⟩⟩,⟨⟨(R u1 Z103 1),Z1761,(R (R Z4646 u63 63) u103 103),(R u1 Z103 1)⟩,⟨Z492,(R u109 Z2315 109),(R Z5141 u32 32),Z492⟩,⟨(R u49 (R u1 Z846 1) 49),(R u113 Z2714 113),(R (R Z5646 u48 48) u63 63),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1358,Z3454,(R Z7181 u44 44),Z1358⟩⟩,⟨⟨(R Z191 u84 84),Z1866,(R (R (R Z4947 u20 20) u48 48) u84 84),(R Z191 u84 84)⟩,⟨Z545,(R u109 Z2362 109),(R Z5259 u32 32),Z545⟩,⟨(R Z986 u84 84),(R u113 Z2928 113),(R (R Z5810 u48 48) u63 63),(R Z986 u84 84)⟩,⟨Z1451,Z3613,(R (R Z7373 u40 40) u55 55),Z1451⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u93 Z1532 93),Z3722,(R (R (R Z7486 u58 58) u59 59) u80 80)⟩,⟨(R u72 Z328 72),(R (R Z2159 u44 44) u58 58),(R (R Z5019 u36 36) u62 62),(R u72 Z328 72)⟩,⟨(R Z612 u80 80),(R u113 Z2506 113),(R (R (R Z5362 u20 20) u63 63) u84 84),(R Z612 u80 80)⟩,⟨(R u88 Z1175 88),(R Z3205 u128 128),(R (R Z6678 u54 54) u58 58),(R u88 Z1175 88)⟩⟩,⟨⟨(R u65 Z66 65),(R u88 Z1643 88),(R Z4210 u32 32),(R (R Z7761 u54 54) u59 59)⟩,⟨(R u65 Z440 65),Z2225,(R (R Z5075 u20 20) u84 84),(R u65 Z440 65)⟩,⟨Z722,(R u113 Z2554 113),(R (R (R Z5407 u20 20) u63 63) u84 84),Z722⟩,⟨Z1307,Z3352,(R (R Z6859 u40 40) u55 55),Z1307⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1788 u36 36) u51 51),(R Z4916 u48 48),(R u65 Z118 65)⟩,⟨Z504,(R u109 Z2319 109),(R Z5160 u48 48),Z504⟩,⟨(R u113 (R u65 Z876 65) 113),Z2769,(R (R Z5724 u32 32) u63 63),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1388,Z3465,(R (R Z7198 u55 55) u80 80),Z1388⟩⟩,⟨⟨(R u65 Z232 65),(R u45 Z1886 45),Z4957,(R u65 Z232 65)⟩,⟨Z560,(R u45 Z2393 45),(R (R Z5266 u32 32) u62 62),Z560⟩,⟨Z1101,Z2989,Z5966,Z1101⟩,⟨(R (R Z1465 u84 84) u124 124),Z3635,(R (R Z7409 u59 59) u80 80),(R (R Z1465 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u93 Z1536 93),Z3756,(R Z7531 u40 40)⟩,⟨(R u88 (R u72 Z382 72) 88),Z2176,(R Z5028 u63 63),(R u88 (R u72 Z382 72) 88)⟩,⟨(R u109 (R u93 Z654 93) 109),(R u113 Z2510 113),(R (R (R (R Z5372 u20 20) u32 32) u63 63) u84 84),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u88 Z1184 88),Z3209,(R (R Z6684 u54 54) u59 59),(R u88 Z1184 88)⟩⟩,⟨⟨(R u65 Z70 65),(R u113 (R u65 Z1695 65) 113),(R (R (R Z4270 u20 20) u32 32) u84 84),(R (R (R Z7810 u40 40) u54 54) u59 59)⟩,⟨Z469,Z2279,(R (R (R Z5086 u20 20) u62 62) u84 84),Z469⟩,⟨Z748,(R u113 Z2558 113),(R (R Z5459 u32 32) u48 48),Z748⟩,⟨Z1343,Z3375,(R (R Z7029 u54 54) u59 59),Z1343⟩⟩,⟨⟨(R u65 Z128 65),(R Z1814 u103 103),(R Z4926 u32 32),(R u65 Z128 65)⟩,⟨Z509,(R u45 Z2334 45),(R (R (R Z5198 u20 20) u36 36) u84 84),Z509⟩,⟨(R Z931 u84 84),(R Z2783 u120 120),(R (R Z5736 u32 32) u62 62),(R Z931 u84 84)⟩,⟨Z1393,Z3505,(R (R Z7268 u40 40) u55 55),Z1393⟩⟩,⟨⟨Z267,Z1962,(R Z4968 u32 32),Z267⟩,⟨Z565,(R u109 Z2411 109),(R (R Z5287 u48 48) u103 103),Z565⟩,⟨(R u88 Z1125 88),(R Z2995 u124 124),(R Z6174 u80 80),(R u88 Z1125 88)⟩,⟨(R u93 Z1486 93),Z3647,(R (R (R Z7441 u28 28) u58 58) u80 80),(R u93 Z1486 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z1500,Z3680,(R (R (R Z7464 u40 40) u55 55) u80 80)⟩,⟨(R u72 Z285 72),(R (R Z2001 u40 40) u55 55),(R Z4980 u32 32),(R u72 Z285 72)⟩,⟨(R (R Z588 u28 28) u44 44),Z2466,(R (R (R Z5330 u20 20) u36 36) u84 84),(R (R Z588 u28 28) u44 44)⟩,⟨(R u88 Z1136 88),(R Z3048 u124 124),(R Z6372 u40 40),(R u88 Z1136 88)⟩⟩,⟨⟨(R u1 Z39 1),(R u93 Z1582 93),Z3861,(R (R Z7544 u40 40) u59 59)⟩,⟨(R u88 (R u72 Z398 72) 88),Z2185,(R Z5045 u62 62),(R u88 (R u72 Z398 72) 88)⟩,⟨Z694,(R u113 Z2515 113),(R (R (R (R Z5381 u20 20) u36 36) u63 63) u84 84),Z694⟩,⟨(R u88 (R u72 Z1241 72) 88),Z3263,(R (R Z6782 u28 28) u80 80),(R u88 (R u72 Z1241 72) 88)⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1736 u36 36) u50 50),(R (R Z4516 u32 32) u36 36),(R u1 Z92 1)⟩,⟨Z483,(R u45 Z2298 45),(R Z5116 u32 32),Z483⟩,⟨(R Z774 u80 80),(R u113 Z2616 113),(R (R Z5586 u62 62) u63 63),(R Z774 u80 80)⟩,⟨Z1353,Z3434,(R (R Z7165 u54 54) u59 59),Z1353⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z1855,(R (R Z4939 u20 20) u84 84),(R (R Z165 u20 20) u36 36)⟩,⟨Z531,(R u109 Z2358 109),(R Z5217 u48 48),Z531⟩,⟨(R Z983 u84 84),(R (R Z2837 u103 103) u120 120),(R (R (R Z5746 u32 32) u48 48) u63 63),(R Z983 u84 84)⟩,⟨Z1409,Z3543,(R (R Z7303 u55 55) u80 80),Z1409⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u93 Z1529 93),Z3716,(R (R (R Z7479 u54 54) u55 55) u80 80)⟩,⟨Z300,(R u109 Z2116 109),(R (R Z5007 u32 32) u48 48),Z300⟩,⟨Z606,(R (R Z2485 u80 80) u128 128),(R (R Z5345 u20 20) u84 84),Z606⟩,⟨Z1148,(R u109 (R u93 Z3147 93) 109),(R Z6582 u54 54),Z1148⟩⟩,⟨⟨(R u65 Z63 65),(R u93 Z1593 93),Z3881,(R (R (R Z7708 u28 28) u40 40) u55 55)⟩,⟨(R u1 Z414 1),Z2218,(R (R Z5056 u62 62) u63 63),(R u1 Z414 1)⟩,⟨(R Z719 u80 80),(R u113 Z2519 113),(R (R (R (R Z5395 u20 20) u62 62) u84 84) u103 103),(R Z719 u80 80)⟩,⟨(R u93 Z1292 93),Z3339,(R (R Z6791 u59 59) u80 80),(R u93 Z1292 93)⟩⟩,⟨⟨(R u1 Z104 1),Z1762,(R (R Z4732 u62 62) u63 63),(R u1 Z104 1)⟩,⟨Z500,(R u109 Z2316 109),(R Z5142 u32 32),Z500⟩,⟨(R u113 (R u65 Z866 65) 113),(R u113 Z2719 113),(R (R (R Z5715 u32 32) u36 36) u62 62),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1359,Z3455,(R (R Z7191 u28 28) u80 80),Z1359⟩⟩,⟨⟨(R u1 Z195 1),(R Z1867 u116 116),(R (R (R Z4950 u20 20) u62 62) u84 84),(R u1 Z195 1)⟩,⟨Z550,(R u109 Z2363 109),(R (R Z5260 u32 32) u103 103),Z550⟩,⟨(R u29 Z1044 29),(R u113 Z2934 113),(R (R (R Z5831 u48 48) u63 63) u103 103),(R u29 Z1044 29)⟩,⟨(R Z1462 u124 124),Z3620,(R (R Z7390 u54 54) u59 59),(R Z1462 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u93 Z1533 93),Z3724,(R Z7493 u40 40)⟩,⟨(R u72 Z331 72),Z2164,(R Z5021 u103 103),(R u72 Z331 72)⟩,⟨Z618,(R u113 Z2507 113),(R (R (R (R Z5363 u20 20) u32 32) u36 36) u84 84),Z618⟩,⟨(R u88 Z1177 88),(R Z3206 u128 128),(R (R Z6681 u54 54) u59 59),(R u88 Z1177 88)⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1655 u80 80) u128 128),(R Z4212 u32 32),(R (R Z7789 u54 54) u59 59)⟩,⟨(R u65 Z446 65),Z2235,(R (R (R Z5077 u20 20) u32 32) u84 84),(R u65 Z446 65)⟩,⟨Z724,(R u113 Z2555 113),(R (R (R (R Z5410 u20 20) u48 48) u62 62) u84 84),Z724⟩,⟨Z1335,Z3357,(R (R Z6876 u54 54) u59 59),Z1335⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1789 u36 36) u51 51),(R Z4919 u62 62),(R u65 Z125 65)⟩,⟨Z506,(R u109 Z2320 109),(R (R Z5167 u48 48) u103 103),Z506⟩,⟨(R (R Z906 u20 20) u50 50),Z2780,(R (R Z5726 u32 32) u103 103),(R (R Z906 u20 20) u50 50)⟩,⟨Z1389,Z3489,(R Z7207 u40 40),Z1389⟩⟩,⟨⟨Z244,(R Z1920 u103 103),(R Z4961 u48 48),Z244⟩,⟨Z561,(R u45 Z2395 45),(R (R Z5267 u32 32) u63 63),Z561⟩,⟨Z1112,Z2990,(R Z5970 u80 80),Z1112⟩,⟨(R u29 Z1483 29),Z3637,(R (R Z7421 u59 59) u80 80),(R u29 Z1483 29)⟩⟩⟩,⟨⟨⟨Z35,(R u29 Z1564 29),Z3763,(R (R Z7539 u40 40) u44 44)⟩,⟨(R u88 (R u72 Z385 72) 88),Z2177,(R (R Z5031 u48 48) u103 103),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u109 (R u93 Z660 93) 109),(R u113 Z2511 113),(R (R (R Z5373 u20 20) u36 36) u84 84),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1190,(R Z3258 u128 128),(R Z6753 u28 28),Z1190⟩⟩,⟨⟨(R u65 Z71 65),(R u113 (R u65 Z1701 65) 113),(R (R (R Z4294 u20 20) u48 48) u84 84),(R (R (R Z7813 u40 40) u55 55) u59 59)⟩,⟨Z471,Z2281,(R (R (R Z5087 u20 20) u63 63) u84 84),Z471⟩,⟨Z750,(R u113 Z2612 113),(R (R Z5463 u32 32) u63 63),Z750⟩,⟨Z1344,Z3417,(R Z7072 u80 80),Z1344⟩⟩,⟨⟨(R u65 Z129 65),Z1815,Z4928,(R u65 Z129 65)⟩,⟨Z510,(R u45 Z2336 45),(R (R (R Z5203 u20 20) u48 48) u84 84),Z510⟩,⟨(R Z932 u84 84),(R Z2784 u120 120),(R (R Z5737 u32 32) u63 63),(R Z932 u84 84)⟩,⟨Z1394,Z3531,(R (R Z7285 u54 54) u59 59),Z1394⟩⟩,⟨⟨(R Z268 u8 8),Z1969,Z4970,(R Z268 u8 8)⟩,⟨Z566,(R u109 Z2412 109),(R (R Z5306 u48 48) u63 63),Z566⟩,⟨Z1131,(R Z2996 u124 124),(R Z6214 u54 54),Z1131⟩,⟨(R u93 Z1487 93),Z3671,(R (R Z7445 u40 40) u80 80),(R u93 Z1487 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11225 ok11225)
