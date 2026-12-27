import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s25398 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94567664025616) (lf 57349) (lf 57349)) (node (lf 8781505959783715618958) (lf 130852286480392) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 120960574963908) (lf 140751447654408) (lf 120960574963908) (lf 120960574963908)) (node (lf 16443662515) (lf 9076870070726705397868) (lf 16443662515) (lf 16443662515))) (node (node (lf 24740152582149) (lf 9298122870339612098590) (lf 24740152582149) (lf 24740152582149)) (node (lf 1482921) (lf 138001863180310) (lf 1482921) (lf 1482921)) (node (lf 8523620447) (lf 140749300678670) (lf 8523620447) (lf 8523620447)) (lf 9445872513899808129212)) (node (node (lf 10256777031044682629126) (lf 123156845821996) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 175926223028284) (lf 138004682637422) (lf 175926223028284) (lf 175926223028284)) (node (lf 7986815079) (lf 1107982276363206692) (lf 7986815079) (lf 7986815079)) (lf 3195157)) (node (node (lf 11342766245) (lf 131954818023496) (lf 11342766245) (lf 11342766245)) (node (lf 114912455614661) (lf 1130534364192292972) (lf 114912455614661) (lf 114912455614661)) (node (lf 1080994218402152620) (lf 134152230699096) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3211601))) (node (node (node (lf 1409392645) (lf 105562780467216) (lf 1409392645) (lf 1409392645)) (node (lf 8855301943827497320616) (lf 936833944040112140) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 135804116164807) (lf 96766418665484) (lf 135804116164807) (lf 135804116164807)) (lf 139104664461525)) (node (node (lf 25840603750407) (lf 9371729708147047514152) (lf 25840603750407) (lf 25840603750407)) (node (lf 1466539) (lf 1130512369127571492) (lf 1466539) (lf 1466539)) (node (lf 53332555800657) (lf 114355115524116) (lf 53332555800657) (lf 53332555800657)) (lf 141304359002337)) (node (node (lf 1581215) (lf 138550143057966) (lf 1581215) (lf 1581215)) (node (lf 1459221259681832964) (lf 1071964473856475204) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 16577781959) (lf 1071946878650351652) (lf 16577781959) (lf 16577781959)) (lf 3195173)) (node (node (lf 15772000427) (lf 139652204838996) (lf 15772000427) (lf 15772000427)) (node (lf 14027415695) (lf 1098955282677071880) (lf 14027415695) (lf 14027415695)) (node (lf 140203907735783) (lf 1153035866970128452) (lf 140203907735783) (lf 140203907735783)) (lf 3514795))) (node (node (node (lf 2617368583) (lf 117657408552976) (lf 2617368583) (lf 2617368583)) (node (lf 29140480991253) (lf 1130511268139532302) (lf 29140480991253) (lf 29140480991253)) (node (lf 1549291054346960968) (lf 7674728317161321299980) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 13798700558169410289718)) (node (node (lf 44531361898509) (lf 9298059825442386935848) (lf 44531361898509) (lf 44531361898509)) (node (lf 8389107757) (lf 138000521805862) (lf 8389107757) (lf 8389107757)) (node (lf 1892581) (lf 114361021104150) (lf 1892581) (lf 1892581)) (lf 3195139)) (node (node (lf 125905692565637) (lf 123157382692916) (lf 125905692565637) (lf 125905692565637)) (node (lf 1468229558448218118) (lf 1130537660177088582) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 132506789159081) (lf 1062940778773020710) (lf 132506789159081) (lf 132506789159081)) (lf 3457327)) (node (node (lf 97318390243469) (lf 138552827412566) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071978770662473870) (lf 140748494503944) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129722695761) (lf 9076861042636729712710) (lf 62129722695761) (lf 62129722695761)) (lf 3211631))) (node (node (node (lf 9740205138888510980100) (lf 98966650126366) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11437512784544503578662) (lf 138001997414420) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728667) (lf 882783596853772302) (lf 1728667) (lf 1728667)) (lf 1040507)) (node (node (lf 936845489248256140) (lf 7896017206044386557996) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 8523341879) (lf 1130538757541249062) (lf 8523341879) (lf 8523341879)) (node (lf 7852564517) (lf 140753326931990) (lf 7852564517) (lf 7852564517)) (lf 3227913)) (node (node (lf 100617059377319) (lf 109964048269376) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933703852103) (lf 138004547862616) (lf 48933703852103) (lf 48933703852103)) (node (lf 68727060930667) (lf 108863463030854) (lf 68727060930667) (lf 68727060930667)) (lf 3547567)) (node (node (lf 61026049777679) (lf 91269867290632) (lf 61026049777679) (lf 61026049777679)) (node (lf 1080987069898621072) (lf 17181310984) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 132507057660081) (lf 1153055658985029712) (lf 132507057660081) (lf 132507057660081)) (lf 3441021)))) (node (node (node (node (lf 1161938600137375748) (lf 7822203192758487072784) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 97318524526737) (lf 138005219033096) (lf 97318524526737) (lf 97318524526737)) (node (lf 134155184283844) (lf 17180590088) (lf 134155184283844) (lf 134155184283844)) (lf 9224480056519836713138)) (node (node (lf 95117487743115) (lf 139648580960286) (lf 95117487743115) (lf 95117487743115)) (node (lf 1007677) (lf 129752774836246) (lf 1007677) (lf 1007677)) (node (lf 8523603999) (lf 140747018534926) (lf 8523603999) (lf 8523603999)) (lf 14093884496544902398014)) (node (node (lf 1302683) (lf 7084369475098456277038) (lf 1302683) (lf 1302683)) (node (lf 21475369022) (lf 138005219508342) (lf 21475369022) (lf 21475369022)) (node (lf 7449927751) (lf 7674737337554715590692) (lf 7449927751) (lf 7449927751)) (lf 3277079)) (node (node (lf 11879653541) (lf 8855392028460266979400) (lf 11879653541) (lf 11879653541)) (node (lf 1044949476249747652) (lf 140753327317100) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1957999) (lf 1099005864239333480) (lf 1957999) (lf 1957999)) (lf 3178841))) (node (node (node (lf 4630683653) (lf 109960827043856) (lf 4630683653) (lf 4630683653)) (node (lf 8855301943827363070096) (lf 1130531059214909452) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 135254830145746) (lf 792724803277864972) (lf 135254830145746) (lf 135254830145746)) (lf 1135041812513980628)) (node (node (lf 9731956875) (lf 7379562412976084877352) (lf 9731956875) (lf 9731956875)) (node (lf 2056363) (lf 1044925283906158628) (lf 2056363) (lf 2056363)) (node (lf 1585320401457315920) (lf 129749620555796) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 141304224686305)) (node (node (lf 1843393) (lf 117659421818926) (lf 1843393) (lf 1843393)) (node (lf 117111478853765) (lf 1107993270875504708) (lf 117111478853765) (lf 117111478853765)) (node (lf 1908841) (lf 1153049058962374692) (lf 1908841) (lf 1908841)) (lf 3326245)) (node (node (lf 1053937981860438154) (lf 1835104) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14966988943) (lf 129749619998728) (lf 14966988943) (lf 14966988943)) (node (lf 140203907735727) (lf 8707908145663846449220) (lf 140203907735727) (lf 140203907735727)) (lf 3309923))) (node (node (node (lf 4765048839) (lf 9372080975723843518480) (lf 4765048839) (lf 4765048839)) (node (lf 12148170917) (lf 1130531059349127182) (lf 12148170917) (lf 12148170917)) (node (lf 12765696389844770111562) (lf 9002947933666353479692) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 140204310323415)) (node (node (lf 1225023080250851340) (lf 138549740404776) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 16980123837) (lf 936839992360697894) (lf 16980123837) (lf 16980123837)) (node (lf 1990887) (lf 17181310998) (lf 1990887) (lf 1990887)) (lf 3293443)) (node (node (lf 1026919682362613892) (lf 7822284278442500816950) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 15503794375) (lf 138002668650576) (lf 15503794375) (lf 15503794375)) (node (lf 1049465172316979368) (lf 1153049059096592422) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3359031)) (node (node (lf 103915460010125) (lf 139654083887216) (lf 103915460010125) (lf 103915460010125)) (node (lf 62127843385361) (lf 91265370996744) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192107185) (lf 1062963868517204048) (lf 132507192107185) (lf 132507192107185)) (lf 3482023))) (node (node (node (lf 9740205152083120300036) (lf 100066161770526) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 12819292327) (lf 138004279394324) (lf 12819292327) (lf 12819292327)) (node (lf 1810525) (lf 1044913185855029262) (lf 1810525) (lf 1810525)) (lf 2056427)) (node (node (lf 115460667555987) (lf 9371810775139363586092) (lf 115460667555987) (lf 115460667555987)) (node (lf 12953575607) (lf 138001864065092) (lf 12953575607) (lf 12953575607)) (node (lf 16443580645) (lf 747687704002871332) (lf 16443580645) (lf 16443580645)) (lf 3178765)) (node (node (lf 819750800968704134) (lf 131954281152576) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 48933166964745) (lf 17181139032) (lf 48933166964745) (lf 48933166964745)) (node (lf 13429788193594314407980) (lf 1107994371796418630) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3260741)) (node (node (lf 105015240155303) (lf 107762541953032) (lf 105015240155303) (lf 105015240155303)) (node (lf 14295916691) (lf 1044942872669356040) (lf 14295916691) (lf 14295916691)) (node (lf 141303419117745) (lf 1071986461069115480) (lf 141303419117745) (lf 141303419117745)) (lf 3408255)))) (node (node (node (node (lf 1138823) (lf 9297969740255699828752) (lf 1138823) (lf 1138823)) (node (lf 106114751783057) (lf 1130481581190922252) (lf 106114751783057) (lf 106114751783057)) (node (lf 65427317923927) (lf 1099008059235991560) (lf 65427317923927) (lf 65427317923927)) (lf 68727329300533)) (node (node (lf 94567664820362) (lf 7379472340983537303592) (lf 94567664820362) (lf 94567664820362)) (node (lf 1548467) (lf 17181138966) (lf 1548467) (lf 1548467)) (node (lf 1827031) (lf 96768029392916) (lf 1827031) (lf 1827031)) (lf 141304358953183)) (node (node (lf 156136825651220) (lf 7379562416274619760686) (lf 156136825651220) (lf 156136825651220)) (node (lf 12953559217) (lf 1130512371275055172) (lf 12953559217) (lf 12953559217)) (node (lf 6912794663) (lf 8560226089090658467876) (lf 6912794663) (lf 6912794663)) (lf 3391773)) (node (node (lf 1044931881915957412) (lf 9298122893429356281928) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 127557309112518) (lf 1130538762373087342) (lf 127557309112518) (lf 127557309112518)) (node (lf 69826438291503) (lf 140753327489132) (lf 69826438291503) (lf 69826438291503)) (lf 3359067))) (node (node (node (lf 13221798021) (lf 131951059927056) (lf 13221798021) (lf 13221798021)) (node (lf 12282405043) (lf 1107970729880502284) (lf 12282405043) (lf 12282405043)) (node (lf 53332287348821) (lf 936845488912203788) (lf 53332287348821) (lf 53332287348821)) (lf 9298262528114529304756)) (node (node (lf 10671480971) (lf 105564391079976) (lf 10671480971) (lf 10671480971)) (node (lf 4362575925) (lf 1071946881670430756) (lf 4362575925) (lf 4362575925)) (node (lf 17248821469) (lf 96768029392918) (lf 17248821469) (lf 17248821469)) (lf 1157564759124345056)) (node (node (lf 10773132750418941878276) (lf 105565196386356) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 116561655931012) (lf 1130517868967493702) (lf 116561655931012) (lf 116561655931012)) (node (lf 108807456308923179341512744) (lf 96768164036646) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3260711)) (node (node (lf 11068316684945203691532) (lf 2064508) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 16040681615) (lf 108856348950536) (lf 16040681615) (lf 16040681615)) (node (lf 17114718439) (lf 936857580050448454) (lf 17114718439) (lf 17114718439)) (lf 3211625))) (node (node (node (lf 13356032135) (lf 92369580261406) (lf 13356032135) (lf 13356032135)) (node (lf 16443154597) (lf 1130538755930636302) (lf 16443154597) (lf 16443154597)) (node (lf 2056413) (lf 8707908114877520871436) (lf 2056413) (lf 2056413)) (lf 1144050111280365782)) (node (node (lf 114908697059469) (lf 117659019165736) (lf 114908697059469) (lf 114908697059469)) (node (lf 1135012671898681516) (lf 1044926383417786406) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 7315726437) (lf 114355115524118) (lf 7315726437) (lf 7315726437)) (lf 3449251)) (node (node (lf 25841275035655) (lf 109963377180726) (lf 25841275035655) (lf 25841275035655)) (node (lf 15503909063) (lf 1130533262801600592) (lf 15503909063) (lf 15503909063)) (node (lf 7315742795) (lf 107763951403076) (lf 7315742795) (lf 7315742795)) (lf 3473723)) (node (node (lf 8707655931444491223180) (lf 85221680726024) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396716473473078722576) (lf 107763951239176) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 141303419363537) (lf 140751447720016) (lf 141303419363537) (lf 141303419363537)) (lf 3252619))) (node (node (node (lf 11476770955) (lf 116558836432926) (lf 11476770955) (lf 11476770955)) (node (lf 135802505322663) (lf 134150821412884) (lf 135802505322663) (lf 135802505322663)) (node (lf 8389369941) (lf 792723703900438542) (lf 8389369941) (lf 8389369941)) (lf 141304224719085)) (node (node (lf 5704687637) (lf 116559775957036) (lf 5704687637) (lf 5704687637)) (node (lf 12819292335) (lf 138002669371472) (lf 12819292335) (lf 12819292335)) (node (lf 15906676933) (lf 882802294994272292) (lf 15906676933) (lf 15906676933)) (lf 3244303)) (node (node (lf 1035927981531652230) (lf 117660629778496) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535120437257) (lf 1071984265065775208) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507057873069) (lf 1062963873080770640) (lf 132507057873069) (lf 132507057873069)) (lf 3211591)) (node (node (lf 131403519221903) (lf 114359611817992) (lf 131403519221903) (lf 131403519221903)) (node (lf 1744981) (lf 108857557303304) (lf 1744981) (lf 1744981)) (node (lf 9445818464107209818288) (lf 140753461166168) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 7379409277394614468624)))) (node (node (node (node (lf 872488965) (lf 100065222246416) (lf 872488965) (lf 872488965)) (node (lf 132504104607917) (lf 1130494775330652172) (lf 132504104607917) (lf 132504104607917)) (node (lf 65426781003799) (lf 140753998102536) (lf 65426781003799) (lf 65426781003799)) (lf 13724936101521842143284)) (node (node (lf 17043571204107) (lf 9371720700947792756776) (lf 17043571204107) (lf 17043571204107)) (node (lf 1564851) (lf 96768030367780) (lf 1564851) (lf 1564851)) (node (lf 1826975) (lf 114361021104148) (lf 1826975) (lf 1826975)) (lf 9445881521099733975230)) (node (node (lf 1288081174635470862) (lf 9371846805035894243374) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 17248559281) (lf 1044942876092203076) (lf 17248559281) (lf 17248559281)) (node (lf 15638257831) (lf 9076734923155465437220) (lf 15638257831) (lf 15638257831)) (lf 3440927)) (node (node (lf 7181033515) (lf 9372081006510169096264) (lf 7181033515) (lf 7181033515)) (node (lf 1925323) (lf 96766418583560) (lf 1925323) (lf 1925323)) (node (lf 13503584176538450182190) (lf 1153030369411907652) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3375457))) (node (node (node (lf 1543577607) (lf 116557896908816) (lf 1543577607) (lf 1543577607)) (node (lf 16308953267) (lf 1130494775464869902) (lf 16308953267) (lf 16308953267)) (node (lf 12691792317210438565960) (lf 1071953477733564428) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 69826975260727)) (node (node (lf 11745353871) (lf 7822320299542938452008) (lf 11745353871) (lf 11745353871)) (node (lf 4094074925) (lf 1130538757407031332) (lf 4094074925) (lf 4094074925)) (node (lf 876645) (lf 936839987327189014) (lf 876645) (lf 876645)) (lf 1157564758318907584)) (node (node (lf 99517413531813) (lf 131953475846196) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 1130531063107223622) (lf 1630279) (lf 1630279)) (node (lf 132506789404873) (lf 936839987864404006) (lf 132506789404873) (lf 132506789404873)) (lf 3309867)) (node (node (lf 95119232770189) (lf 123159530176596) (lf 95119232770189) (lf 95119232770189)) (node (lf 999913480043151502) (lf 936838887815544840) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1974385) (lf 1044943972181147718) (lf 1974385) (lf 1974385)) (lf 3195245))) (node (node (node (lf 40134925950983) (lf 94568603549726) (lf 40134925950983) (lf 40134925950983)) (node (lf 65424633258023) (lf 137999849668628) (lf 65424633258023) (lf 65424633258023)) (node (lf 2056415) (lf 78066802130958) (lf 2056415) (lf 2056415)) (lf 1144050110474928310)) (node (node (lf 11879456909) (lf 95669054717996) (lf 11879456909) (lf 11879456909)) (node (lf 4362592287) (lf 1071947981182058534) (lf 4362592287) (lf 4362592287)) (node (lf 7852630117) (lf 17180590102) (lf 7852630117) (lf 7852630117)) (lf 3383707)) (node (node (lf 10847144912193109426215) (lf 7896161326730020814902) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 44535120453701) (lf 140754334384208) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943819) (lf 1098986073030033476) (lf 16040943819) (lf 16040943819)) (lf 3440961)) (node (node (lf 1433647) (lf 10402054152) (lf 1433647) (lf 1433647)) (node (lf 16175079633) (lf 127555160834056) (lf 16175079633) (lf 16175079633)) (node (lf 132507057856721) (lf 9076861048134287851600) (lf 132507057856721) (lf 132507057856721)) (lf 3187075))) (node (node (node (lf 1155085) (lf 139648580960286) (lf 1155085) (lf 1155085)) (node (lf 1581239) (lf 91269867290646) (lf 1581239) (lf 1581239)) (node (lf 16980386013) (lf 936845489046421518) (lf 16980386013) (lf 16980386013)) (lf 141304224653501)) (node (node (lf 47832446984211) (lf 7896161321232462676012) (lf 47832446984211) (lf 47832446984211)) (node (lf 17114325167) (lf 138004279984232) (lf 17114325167) (lf 17114325167)) (node (lf 15369543845) (lf 1044931881579905060) (lf 15369543845) (lf 15369543845)) (lf 3457297)) (node (node (lf 57727112241161) (lf 138551351017536) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333810761) (lf 1108013062084804712) (lf 57730333810761) (lf 57730333810761)) (node (lf 139104396091565) (lf 140751448440912) (lf 139104396091565) (lf 139104396091565)) (lf 3162443)) (node (node (lf 7010555477762724118670) (lf 127553751547912) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 64327135043605) (lf 114355115524104) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986913395) (lf 9003074085033454960744) (lf 7986913395) (lf 7986913395)) (lf 7379454313390888255504))))) (node (node (node (node (node (lf 155653) (lf 7822194185559232315408) (lf 155653) (lf 155653)) (node (lf 8781505959233624260750) (lf 138004682096648) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134155184283858) (lf 127550328864776) (lf 134155184283858) (lf 134155184283858)) (node (lf 16577880275) (lf 9076897092324469669996) (lf 16577880275) (lf 16577880275))) (node (node (lf 3020038157) (lf 9371909846634584522782) (lf 3020038157) (lf 3020038157)) (node (lf 1581225) (lf 10402594838) (lf 1581225) (lf 1581225)) (node (lf 6510338079) (lf 936826793724870670) (lf 6510338079) (lf 6510338079)) (lf 9335178535360133824700)) (node (node (lf 10256777044239291965458) (lf 131952938975276) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 175926223028284) (lf 134152231018612) (lf 175926223028284) (lf 175926223028284)) (node (lf 7047274567) (lf 140749300858916) (lf 7047274567) (lf 7047274567)) (lf 3277077)) (node (node (lf 11879653543) (lf 1638472) (lf 11879653543) (lf 11879653543)) (node (lf 128106595147973) (lf 1130537662727225452) (lf 128106595147973) (lf 128106595147973)) (node (lf 1135039063399415980) (lf 17181311064) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3244369))) (node (node (node (lf 2483134469) (lf 9371810759746200797200) (lf 2483134469) (lf 2483134469)) (node (lf 8855234388183685070992) (lf 1130517865075179532) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 135804653068487) (lf 140746883776524) (lf 135804653068487) (lf 135804653068487)) (lf 139104664461493)) (node (node (lf 81604190059559036492267526) (lf 98967321215016) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1466523) (lf 936838892849070116) (lf 1466523) (lf 1466523)) (node (lf 12986944728738600517712) (lf 1107999865461932052) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141304359002305)) (node (node (lf 1843359) (lf 139649654702126) (lf 1843359) (lf 1843359)) (node (lf 11953940565910847266820) (lf 1130534361507938372) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 16577781927) (lf 140748494929956) (lf 16577781927) (lf 16577781927)) (lf 3227941)) (node (node (lf 11745452171) (lf 1753174) (lf 11745452171) (lf 11745452171)) (node (lf 14966988999) (lf 140746883694600) (lf 14966988999) (lf 14966988999)) (node (lf 16175194343) (lf 1044942872669519940) (lf 16175194343) (lf 16175194343)) (lf 3539297))) (node (node (node (lf 4764852231) (lf 123154966773776) (lf 4764852231) (lf 4764852231)) (node (lf 64324987412501) (lf 936833944174329870) (lf 64324987412501) (lf 64324987412501)) (node (lf 778333) (lf 936825694213242892) (lf 778333) (lf 778333)) (lf 140204310421719)) (node (node (lf 44531361898505) (lf 9371846801737359360040) (lf 44531361898505) (lf 44531361898505)) (node (lf 1024061) (lf 882796796832153638) (lf 1024061) (lf 1024061)) (node (lf 1925349) (lf 11811880982) (lf 1925349) (lf 1925349)) (lf 3219847)) (node (node (lf 810742502202318980) (lf 131953475846196) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12027736550504451858438) (lf 1130538759688732742) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1080992019110461640) (lf 140748629147686) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3195187)) (node (node (lf 130304007577765) (lf 139652339056726) (lf 130304007577765) (lf 130304007577765)) (node (lf 1712209) (lf 96768163627016) (lf 1712209) (lf 1712209)) (node (lf 132507192107241) (lf 1153051260267364422) (lf 132507192107241) (lf 132507192107241)) (lf 3244399))) (node (node (node (lf 79791760605864921497911300) (lf 98966650126366) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11437512784544503578646) (lf 138002668584980) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2056395) (lf 891790796242731022) (lf 2056395) (lf 2056395)) (lf 2072827)) (node (node (lf 1204243) (lf 100067101294636) (lf 1204243) (lf 1204243)) (node (lf 4228243487) (lf 140748629696550) (lf 4228243487) (lf 4228243487)) (node (lf 6778560549) (lf 140753461166102) (lf 6778560549) (lf 6778560549)) (lf 3260681)) (node (node (lf 100616656707719) (lf 109964048269376) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729796874311) (lf 130852286480472) (lf 57729796874311) (lf 57729796874311)) (node (lf 68727060930605) (lf 1044943977013116998) (lf 68727060930605) (lf 68727060930605)) (lf 3178821)) (node (node (lf 11142112669538808283150) (lf 137999849668616) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 5839167571) (lf 891820483057057800) (lf 5839167571) (lf 5839167571)) (node (lf 141303419314385) (lf 1062977062656868440) (lf 141303419314385) (lf 141303419314385)) (lf 3506557)))) (node (node (node (node (lf 1106053) (lf 95667175669776) (lf 1106053) (lf 1106053)) (node (lf 132503030849709) (lf 17181138952) (lf 132503030849709) (lf 132503030849709)) (node (lf 1761367) (lf 1062977062656868360) (lf 1761367) (lf 1761367)) (lf 2007157)) (node (node (lf 95117487743109) (lf 9372080983420424912926) (lf 95117487743109) (lf 95117487743109)) (node (lf 417835) (lf 138004547862550) (lf 417835) (lf 417835)) (node (lf 15101321431) (lf 8707908115977032499214) (lf 15101321431) (lf 15101321431)) (lf 14093884496544365527102)) (node (node (lf 1269907) (lf 7379517380278345973806) (lf 1269907) (lf 1269907)) (node (lf 21475369020) (lf 17181311131) (lf 21475369020) (lf 21475369020)) (node (lf 7449927719) (lf 891802892078989348) (lf 7449927719) (lf 7449927719)) (lf 3293463)) (node (node (lf 128104984289445) (lf 116561655005256) (lf 128104984289445) (lf 128104984289445)) (node (lf 114362699792580) (lf 1099009161364930670) (lf 114362699792580) (lf 114362699792580)) (node (lf 69826572574827) (lf 140753059053672) (lf 69826572574827) (lf 69826572574827)) (lf 3211609))) (node (node (node (lf 4630814725) (lf 116557896908816) (lf 4630814725) (lf 4630814725)) (node (lf 3691421747) (lf 1062934733606715404) (lf 3691421747) (lf 3691421747)) (node (lf 135254360342726) (lf 7674593209172499939340) (lf 135254360342726) (lf 135254360342726)) (lf 1135041812513980596)) (node (node (lf 9731956871) (lf 105564391079976) (lf 9731956871) (lf 9731956871)) (node (lf 2056347) (lf 1130531060825522212) (lf 2056347) (lf 2056347)) (node (lf 1585320401323098192) (lf 1062977062656868372) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 141304224686273)) (node (node (lf 123158188507280) (lf 131953073193006) (lf 123158188507280) (lf 123158188507280)) (node (lf 125907571875973) (lf 1130538759554515012) (lf 125907571875973) (lf 125907571875973)) (node (lf 62129453998121) (lf 9076861023945032040484) (lf 62129453998121) (lf 62129453998121)) (lf 3162407)) (node (node (lf 1417261) (lf 138553498501216) (lf 1417261) (lf 1417261)) (node (lf 16040730767) (lf 17180033032) (lf 16040730767) (lf 16040730767)) (node (lf 16175194287) (lf 1153049061109858372) (lf 16175194287) (lf 16175194287)) (lf 3342691))) (node (node (node (lf 79187223900077411688054791) (lf 6346436652957855711262) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 16443154611) (lf 1062934733740933134) (lf 16443154611) (lf 16443154611)) (node (lf 1827037) (lf 1062926485121859596) (lf 1827037) (lf 1827037)) (lf 140204310323383)) (node (node (lf 1225023080250851336) (lf 139649252048936) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 12685058221) (lf 1130517866820010022) (lf 12685058221) (lf 12685058221)) (node (lf 1990891) (lf 140750642249750) (lf 1990891) (lf 1990891)) (lf 3318163)) (node (node (lf 1026919682631049348) (lf 7896071254737473241142) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 13490512007) (lf 1044949473161969744) (lf 13490512007) (lf 13490512007)) (node (lf 1080992019110232232) (lf 9076861025044543668262) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3424567)) (node (node (lf 130303739076749) (lf 129752774959212) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192721) (lf 1062940778772611080) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419363561) (lf 1071971067906162768) (lf 141303419363561) (lf 141303419363561)) (lf 3228021))) (node (node (node (lf 1138699) (lf 9297978755151535980574) (lf 1138699) (lf 1138699)) (node (lf 16577454263) (lf 129752774836244) (lf 16577454263) (lf 16577454263)) (node (lf 6510321749) (lf 1071934784021905422) (lf 6510321749) (lf 6510321749)) (lf 2072701)) (node (node (lf 3556941843) (lf 109962706092076) (lf 3556941843) (lf 3556941843)) (node (lf 12953575599) (lf 108863463579718) (lf 12953575599) (lf 12953575599)) (node (lf 15638241477) (lf 8707610890496253411364) (lf 15638241477) (lf 15638241477)) (lf 3195149)) (node (node (lf 1035927981531660455) (lf 1572928) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 57729259986953) (lf 17181925464) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429788191944845590572) (lf 140750777352262) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3293509)) (node (node (lf 97318524477583) (lf 138001863180296) (lf 97318524477583) (lf 97318524477583)) (node (lf 16309215443) (lf 1062957271447273480) (lf 16309215443) (lf 16309215443)) (node (lf 9445818464107210014928) (lf 1099008059235991640) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3506559)))) (node (node (node (node (lf 1204363) (lf 9371756716550672252944) (lf 1204363) (lf 1204363)) (node (lf 132504104607919) (lf 85221546557452) (lf 132504104607919) (lf 132504104607919)) (node (lf 65426915254343) (lf 1108015258624950280) (lf 65426915254343) (lf 65426915254343)) (lf 68727329169461)) (node (node (lf 94567463469188) (lf 94569274638376) (lf 94567463469188) (lf 94567463469188)) (node (lf 1548459) (lf 17181925398) (lf 1548459) (lf 1548459)) (node (lf 17114587351) (lf 936838887815544852) (lf 17114587351) (lf 17114587351)) (lf 141304358953151)) (node (node (lf 156136825651212) (lf 105564793733166) (lf 156136825651212) (lf 156136825651212)) (node (lf 1581233) (lf 1130517868833275972) (lf 1581233) (lf 1581233)) (node (lf 16040927463) (lf 8707800041680603316260) (lf 16040927463) (lf 16040927463)) (lf 3490077)) (node (node (lf 1400875) (lf 9298239987019668127816) (lf 1400875) (lf 1400875)) (node (lf 127557309112516) (lf 140754334629998) (lf 127557309112516) (lf 127557309112516)) (node (lf 13503584177088541573222) (lf 140753461706862) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3391835))) (node (node (node (lf 107763146522757) (lf 1179664) (lf 107763146522757) (lf 107763146522757)) (node (lf 12148170899) (lf 85221680775182) (lf 12148170899) (lf 12148170899)) (node (lf 48934106603593) (lf 96766419206156) (lf 48934106603593) (lf 48934106603593)) (lf 1135041811574325428)) (node (node (lf 11745222795) (lf 9298023796645367906344) (lf 11745222795) (lf 11745222795)) (node (lf 4362575917) (lf 1130534359360454692) (lf 4362575917) (lf 4362575917)) (node (lf 17248821457) (lf 936838887815544854) (lf 17248821457) (lf 17248821457)) (lf 1157564759124345024)) (node (node (lf 10773348923201055662084) (lf 105565196386356) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 125357748953220) (lf 108862053744710) (lf 125357748953220) (lf 125357748953220)) (node (lf 13282128667113555558440) (lf 1044931881714122790) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3309863)) (node (node (lf 11068532865973856059404) (lf 2080894) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14966907023) (lf 129749620015112) (lf 14966907023) (lf 14966907023)) (node (lf 16040911023) (lf 8560226107782356140102) (lf 16040911023) (lf 16040911023)) (lf 3309929))) (node (node (node (lf 108862792384647) (lf 8855193846986918133790) (lf 108862792384647) (lf 108862792384647)) (node (lf 1098981675319574692) (lf 10402054164) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1810587) (lf 9003056020057410568204) (lf 1810587) (lf 1810587)) (lf 1144050111280365750)) (node (node (lf 11879456911) (lf 131952670539816) (lf 11879456911) (lf 11879456911)) (node (lf 1564735) (lf 1130531060959739942) (lf 1564735) (lf 1564735)) (node (lf 7852597349) (lf 1062963868517138454) (lf 7852597349) (lf 7852597349)) (lf 3482023)) (node (node (lf 30239724199943) (lf 131953610063926) (lf 30239724199943) (lf 30239724199943)) (node (lf 14430036103) (lf 1130534362313244752) (lf 14430036103) (lf 14430036103)) (node (lf 16040960235) (lf 1044942877501489220) (lf 16040960235) (lf 16040960235)) (lf 3350935)) (node (node (lf 8707709976289488486540) (lf 137998238859272) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15101206729) (lf 108863462883336) (lf 15101206729) (lf 15101206729)) (node (lf 141303419363505) (lf 8707908152260916215888) (lf 141303419363505) (lf 141303419363505)) (lf 3277175))) (node (node (node (lf 11476787339) (lf 131951999451166) (lf 11476787339) (lf 11476787339)) (node (lf 1107989974220161190) (lf 135250333057044) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 761941) (lf 7674584203072756809742) (lf 761941) (lf 761941)) (lf 141304224719069)) (node (node (lf 10182981059645083369476) (lf 1409068) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12819292319) (lf 11812429912) (lf 12819292319) (lf 12819292319)) (node (lf 15906676901) (lf 891809494249029668) (lf 15906676901) (lf 15906676901)) (lf 3260687)) (node (node (lf 1384489) (lf 9298122889031309770816) (lf 1384489) (lf 1384489)) (node (lf 57730333745221) (lf 1130534363923857512) (lf 57730333745221) (lf 57730333745221)) (node (lf 139104127639725) (lf 1071971072335528016) (lf 139104127639725) (lf 139104127639725)) (lf 3260743)) (node (node (lf 96218744414351) (lf 138002668584968) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327403610181) (lf 1044943972181000200) (lf 64327403610181) (lf 64327403610181)) (node (lf 9445818464106941382832) (lf 140753863868504) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 86871082516496)))) (node (node (node (node (lf 1409359877) (lf 9371765723749927010320) (lf 1409359877) (lf 1409359877)) (node (lf 132503030833297) (lf 96767426265100) (lf 132503030833297) (lf 132503030833297)) (node (lf 65426780905495) (lf 792711609138135052) (lf 65426780905495) (lf 65426780905495)) (lf 139104664576213)) (node (node (lf 17043571204103) (lf 7084333443002902364200) (lf 17043571204103) (lf 17043571204103)) (node (lf 1564843) (lf 138000521789476) (lf 1564843) (lf 1564843)) (node (lf 17114587295) (lf 11811880980) (lf 17114587295) (lf 17114587295)) (lf 9445881521099197104318)) (node (node (lf 12819095695) (lf 117659421818926) (lf 12819095695) (lf 12819095695)) (node (lf 1613893) (lf 1130531062973005892) (lf 1613893) (lf 1613893)) (node (lf 16577847527) (lf 1153035864822644772) (lf 16577847527) (lf 16577847527)) (lf 3473695)) (node (node (lf 10994736874783114616842) (lf 131955623329876) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1663115) (lf 936825693675814920) (lf 1663115) (lf 1663115)) (node (lf 140203907735787) (lf 936856480538820676) (lf 140203907735787) (lf 140203907735787)) (lf 3408225))) (node (node (node (lf 2617319431) (lf 9298113855443775946768) (lf 2617319431) (lf 2617319431)) (node (lf 16308920467) (lf 96767426281486) (lf 16308920467) (lf 16308920467)) (node (lf 1549291054346977364) (lf 1098975075497836556) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 69826975162455)) (node (node (lf 6420178585566483398790) (lf 7896107275837910876200) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 499765) (lf 140748495478820) (lf 499765) (lf 499765)) (node (lf 942181) (lf 140748628738070) (lf 942181) (lf 942181)) (lf 1157563658807279808)) (node (node (lf 125905692598437) (lf 1474612) (lf 125905692598437) (lf 125905692598437)) (node (lf 56630687883271) (lf 1062958374113345606) (lf 56630687883271) (lf 56630687883271)) (node (lf 132506789388489) (lf 8560226090190170095654) (lf 132506789388489) (lf 132506789388489)) (lf 3375405)) (node (node (lf 130303739125925) (lf 131955623329876) (lf 130303739125925) (lf 130303739125925)) (node (lf 1071971074081079438) (lf 90165859352584) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 62129856946281) (lf 1062958370959065158) (lf 62129856946281) (lf 62129856946281)) (lf 3244397))) (node (node (node (lf 22541129293829) (lf 94568603549726) (lf 22541129293829) (lf 22541129293829)) (node (lf 65424633258007) (lf 11812429844) (lf 65424633258007) (lf 65424633258007)) (node (lf 1826971) (lf 96766552866830) (lf 1826971) (lf 1826971)) (lf 9372058511608756486326)) (node (node (lf 14026940557) (lf 7822203208151649861676) (lf 14026940557) (lf 14026940557)) (node (lf 8523358271) (lf 1130534359494672422) (lf 8523358271) (lf 8523358271)) (node (lf 7315693637) (lf 1062977062656868374) (lf 7315693637) (lf 7315693637)) (lf 3490055)) (node (node (lf 10847144907794660253702) (lf 116560447045686) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 48933166964805) (lf 127553751547992) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943787) (lf 1107993272284790852) (lf 16040943787) (lf 16040943787)) (lf 3473729)) (node (node (lf 25841409253391) (lf 16844505096) (lf 25841409253391) (lf 25841409253391)) (node (lf 16174948497) (lf 129754184122376) (lf 16174948497) (lf 16174948497)) (node (lf 132507057856689) (lf 1153051260938453072) (lf 132507057856689) (lf 132507057856689)) (lf 3219847))) (node (node (node (lf 1140957195) (lf 7896161313535881281566) (lf 1140957195) (lf 1140957195)) (node (lf 1499305) (lf 137999849668630) (lf 1499305) (lf 1499305)) (node (lf 16980353237) (lf 96766553423886) (lf 16980353237) (lf 16980353237)) (lf 9445872513900345131228)) (node (node (lf 47830836371463) (lf 116559775957036) (lf 47830836371463) (lf 47830836371463)) (node (lf 17114325151) (lf 129754184507500) (lf 17114325151) (lf 17114325151)) (node (lf 9003074085041038983332) (lf 1062946280089419812) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3490065)) (node (node (lf 57727112224777) (lf 139650862661696) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933703852041) (lf 140753058881640) (lf 48933703852041) (lf 48933703852041)) (node (lf 139104127590573) (lf 127555160834136) (lf 139104127590573) (lf 139104127590573)) (lf 3244363)) (node (node (lf 8781505959783715651750) (lf 138004279394312) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 134704470319301) (lf 1044949469739221000) (lf 134704470319301) (lf 134704470319301)) (node (lf 7852679219) (lf 9076861061328427384936) (lf 7852679219) (lf 7852679219)) (lf 92368640737296))))) (node (node (node (node (node (lf 155655) (lf 94567664025616) (lf 155655) (lf 155655)) (node (lf 97318524526761) (lf 138005084798984) (lf 97318524526761) (lf 97318524526761)) (node (lf 134154714497220) (lf 129749620555784) (lf 134154714497220) (lf 134154714497220)) (node (lf 16577880243) (lf 1153056760375722092) (lf 16577880243) (lf 16577880243))) (node (node (lf 3020005381) (lf 131951999451166) (lf 3020005381) (lf 3020005381)) (node (lf 105565331554472) (lf 127553751547926) (lf 105565331554472) (lf 105565331554472)) (node (lf 8523604055) (lf 1062927584633487374) (lf 8523604055) (lf 8523604055)) (lf 2089087)) (node (node (lf 10256777044238822162438) (lf 138550008840236) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 175926223028284) (lf 138005085290612) (lf 175926223028284) (lf 175926223028284)) (node (lf 7047274535) (lf 7674728330355460833316) (lf 7047274535) (lf 7047274535)) (lf 3162391)) (node (node (lf 128104984289447) (lf 138551887888456) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107132035271) (lf 1108015261108060268) (lf 128107132035271) (lf 128107132035271)) (node (lf 1135037413930598572) (lf 1062977067220303976) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3359063))) (node (node (node (lf 4630618117) (lf 109960827043856) (lf 4630618117) (lf 4630618117)) (node (lf 8855301943827497320592) (lf 85221547114508) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1108007568553951430) (lf 792723703766220812) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 139104664330421)) (node (node (lf 9961448974183116652550) (lf 7084369471799921393704) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 2056371) (lf 1130517866685792292) (lf 2056371) (lf 2056371)) (node (lf 1585320401457348696) (lf 140751447654420) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 141304358904033)) (node (node (lf 1581201) (lf 116559910174766) (lf 1581201) (lf 1581201)) (node (lf 1459221260487139332) (lf 1098986071620747332) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 15503777959) (lf 8707908128071660404772) (lf 15503777959) (lf 15503777959)) (lf 3260709)) (node (node (lf 15772016811) (lf 138552827412566) (lf 15772016811) (lf 15772016811)) (node (lf 16040730823) (lf 96766552817672) (lf 16040730823) (lf 16040730823)) (node (lf 132507192058031) (lf 1062957271447437380) (lf 132507192058031) (lf 132507192058031)) (lf 3162467))) (node (node (node (lf 2617434119) (lf 138548129792016) (lf 2617434119) (lf 2617434119)) (node (lf 64324987297813) (lf 85221681332238) (lf 64324987297813) (lf 64324987297813)) (node (lf 1007709) (lf 8560226075896518934540) (lf 1007709) (lf 1007709)) (lf 140204310421687)) (node (node (lf 44531361882121) (lf 131952670539816) (lf 44531361882121) (lf 44531361882121)) (node (lf 12953559221) (lf 1130511269750145062) (lf 12953559221) (lf 12953559221)) (node (lf 1990885) (lf 127555160834070) (lf 1990885) (lf 1990885)) (lf 3227907)) (node (node (lf 1026919682631073957) (lf 138550545711156) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1468229559387742214) (lf 140754334302278) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 1080992019110461608) (lf 8707908129171172032550) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3277107)) (node (node (lf 103915728511117) (lf 138553498501216) (lf 103915728511117) (lf 103915728511117)) (node (lf 62128917192777) (lf 891803990382395400) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419363565) (lf 1153056757825585222) (lf 141303419363565) (lf 141303419363565)) (lf 3285391))) (node (node (node (lf 9740205152082650513412) (lf 100066161770526) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12282388647) (lf 10402594836) (lf 12282388647) (lf 12282388647)) (node (lf 1663131) (lf 936826793187524622) (lf 1663131) (lf 1663131)) (lf 2089211)) (node (node (lf 1543675923) (lf 7896071249239915102252) (lf 1543675923) (lf 1543675923)) (node (lf 8523341871) (lf 140754334040102) (lf 8523341871) (lf 8523341871)) (node (lf 107598678076773038304034852) (lf 792724804888477732) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3293449)) (node (node (lf 100617059360903) (lf 9371846814931498893376) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120453641) (lf 138004682096728) (lf 44535120453641) (lf 44535120453641)) (node (lf 110016824881924623630630956) (lf 1062958375522631750) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3195205)) (node (node (lf 11142328850567594852366) (lf 11812429832) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14430150867) (lf 936856480001851400) (lf 14430150867) (lf 14430150867)) (node (lf 141303419314353) (lf 1099005860212703320) (lf 141303419314353) (lf 141303419314353)) (lf 3359103)))) (node (node (node (node (lf 1138821) (lf 98965710602256) (lf 1138821) (lf 1138821)) (node (lf 106114751783081) (lf 17181925384) (lf 106114751783081) (lf 106114751783081)) (node (lf 65426915254355) (lf 1099005860212703240) (lf 65426915254355) (lf 65426915254355)) (lf 68727329415221)) (node (node (lf 79174300680324) (lf 6715389554328785485864) (lf 79174300680324) (lf 79174300680324)) (node (lf 11585104751533025017898) (lf 134150821412886) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1843423) (lf 9076861011850404134926) (lf 1843423) (lf 1843423)) (lf 115457101795695841518534718)) (node (node (lf 1269899) (lf 100067235512366) (lf 1269899) (lf 1269899)) (node (lf 12953575601) (lf 17181925552) (lf 12953575601) (lf 12953575601)) (node (lf 7986798663) (lf 1153030367264423972) (lf 7986798663) (lf 7986798663)) (lf 3326231)) (node (node (lf 15637749925) (lf 9371900862525073948744) (lf 15637749925) (lf 15637749925)) (node (lf 1044949476249747652) (lf 1130537662861443182) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 69826572574767) (lf 1071986465498316908) (lf 69826572574767) (lf 69826572574767)) (lf 3277145))) (node (node (node (lf 11074117765) (lf 117657408552976) (lf 11074117765) (lf 11074117765)) (node (lf 7717969971) (lf 1071941932861472780) (lf 7717969971) (lf 7717969971)) (node (lf 135254830145734) (lf 882802293383659532) (lf 135254830145734) (lf 135254830145734)) (lf 1135041812513849524)) (node (node (lf 10671497359) (lf 7822284270745919422504) (lf 10671497359) (lf 10671497359)) (node (lf 9224227824150015983770) (lf 1062939682415673380) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17248821471) (lf 140753058463764) (lf 17248821471) (lf 17248821471)) (lf 141304224555201)) (node (node (lf 1351717) (lf 138550143057966) (lf 1351717) (lf 1351717)) (node (lf 125908377182341) (lf 140754334285892) (lf 125908377182341) (lf 125908377182341)) (node (lf 13282160193960349040712) (lf 882802295128490022) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3211559)) (node (node (lf 59926403915789) (lf 1966192) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040681671) (lf 91262015422472) (lf 16040681671) (lf 16040681671)) (node (lf 17114718443) (lf 9076861041537218084932) (lf 17114718443) (lf 17114718443)) (lf 3539301))) (node (node (node (lf 11208351879) (lf 6420223629252828135454) (lf 11208351879) (lf 11208351879)) (node (lf 12685058213) (lf 1098963530759962638) (lf 12685058213) (lf 12685058213)) (node (lf 1810643) (lf 1098955282677694476) (lf 1810643) (lf 1810643)) (lf 140204310192311)) (node (node (lf 9731956877) (lf 7896161319033439420456) (lf 9731956877) (lf 9731956877)) (node (lf 16980091061) (lf 91269867700262) (lf 16980091061) (lf 16980091061)) (node (lf 133056612319460) (lf 936857579513495574) (lf 133056612319460) (lf 133056612319460)) (lf 3326211)) (node (node (lf 1368103) (lf 105565330604086) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 1130531063778312272) (lf 127008023060679) (lf 127008023060679)) (node (lf 1080992018976014504) (lf 891820490170613828) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3359035)) (node (node (lf 6936768500368374268044) (lf 85221546491912) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1513262256791027728) (lf 1098969576328445960) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 132507192074449) (lf 1098992666073038928) (lf 132507192074449) (lf 132507192074449)) (lf 3277173))) (node (node (node (lf 1006739467) (lf 105563719991326) (lf 1006739467) (lf 1006739467)) (node (lf 16577388711) (lf 130852286480404) (lf 16577388711) (lf 16577388711)) (node (lf 8389402717) (lf 1107963581577740302) (lf 8389402717) (lf 8389402717)) (lf 14020088513050675216444)) (node (node (lf 5704425491) (lf 109962706092076) (lf 5704425491) (lf 5704425491)) (node (lf 12953575583) (lf 138001998282822) (lf 12953575583) (lf 12953575583)) (node (lf 15638241445) (lf 9002758795676143108132) (lf 15638241445) (lf 15638241445)) (lf 3244301)) (node (node (lf 1035923583082487942) (lf 139650862661696) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 48933703852101) (lf 1062977065811017832) (lf 48933703852101) (lf 48933703852101)) (node (lf 13429788193594314358828) (lf 114361021169744) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3342661)) (node (node (lf 131403519221927) (lf 108862053597192) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430134419) (lf 140750642249736) (lf 14430134419) (lf 14430134419)) (node (lf 9445818464107210014896) (lf 1108015258624950360) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 3539327)))) (node (node (node (node (lf 80273610948740) (lf 7084369458605781860368) (lf 80273610948740) (lf 80273610948740)) (node (lf 132503030849681) (lf 738675560435449868) (lf 132503030849681) (lf 132503030849681)) (node (lf 48934106488855) (lf 140753326931976) (lf 48934106488855) (lf 48934106488855)) (lf 13724936101522781667380)) (node (node (lf 94567664820356) (lf 7895981175048344272936) (lf 94567664820356) (lf 94567664820356)) (node (lf 1548443) (lf 747687708499165220) (lf 1548443) (lf 1548443)) (node (lf 14967038111) (lf 96768163627028) (lf 14967038111) (lf 14967038111)) (lf 9445881521099734106334)) (node (node (lf 1302559) (lf 9371810776238875213870) (lf 1302559) (lf 1302559)) (node (lf 17248559281) (lf 107762542116932) (lf 17248559281) (lf 17248559281)) (node (lf 16577798375) (lf 8781587017975575740452) (lf 16577798375) (lf 16577798375)) (lf 3359007)) (node (node (lf 3154485291) (lf 138551887888456) (lf 3154485291) (lf 3154485291)) (node (lf 1663051) (lf 140754334679156) (lf 1663051) (lf 1663051)) (node (lf 110621361578709332567834670) (lf 7674737355146901635140) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3539291))) (node (node (node (lf 1105927) (lf 138548129792016) (lf 1105927) (lf 1105927)) (node (lf 16308936883) (lf 738675560569667598) (lf 16308936883) (lf 16308936883)) (node (lf 53332287348809) (lf 1044931879969292300) (lf 53332287348809) (lf 53332287348809)) (lf 2023543)) (node (node (lf 10671480967) (lf 9371810772940340330536) (lf 10671480967) (lf 10671480967)) (node (lf 532541) (lf 1130537657895387172) (lf 532541) (lf 532541)) (node (lf 1153045214564942032) (lf 140748494503958) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 1157564759124213952)) (node (node (lf 10773348927599102173188) (lf 109963242962996) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1026937276696404100) (lf 138001997561926) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 13282160193960348811304) (lf 1098975077242667046) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3326247)) (node (node (lf 97318390292645) (lf 139654889193596) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040648847) (lf 17180049416) (lf 16040648847) (lf 16040648847)) (node (lf 17114718383) (lf 8707800060372300988486) (lf 17114718383) (lf 17114718383)) (lf 3342697))) (node (node (node (lf 22541129293831) (lf 92369580261406) (lf 22541129293831) (lf 22541129293831)) (node (lf 1499191) (lf 90170355646484) (lf 1499191) (lf 1499191)) (node (lf 1827027) (lf 1153049057351761932) (lf 1827027) (lf 1827027)) (lf 1144050111280234678)) (node (node (lf 14026940559) (lf 138549740404776) (lf 14026940559) (lf 14026940559)) (node (lf 4362592311) (lf 1062940781927301158) (lf 4362592311) (lf 4362592311)) (node (lf 7047258181) (lf 1107999865461932054) (lf 7047258181) (lf 7047258181)) (lf 3514795)) (node (node (lf 56628003266567) (lf 1490998) (lf 56628003266567) (lf 56628003266567)) (node (lf 1035945575462789254) (lf 1130537660848177232) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15906726091) (lf 1062957276011003972) (lf 15906726091) (lf 15906726091)) (lf 3375425)) (node (node (lf 8707709974640019669132) (lf 10402037768) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16174948553) (lf 114361021104136) (lf 16174948553) (lf 16174948553)) (node (lf 132507191877809) (lf 9003056057440805912656) (lf 132507191877809) (lf 132507191877809)) (lf 3342711))) (node (node (node (lf 13624270987) (lf 1294366) (lf 13624270987) (lf 13624270987)) (node (lf 12953510069) (lf 17181925396) (lf 12953510069) (lf 12953510069)) (node (lf 1024093) (lf 792724803412082702) (lf 1024093) (lf 1024093)) (lf 141304224719037)) (node (node (lf 30238650327059) (lf 138550008840236) (lf 30238650327059) (lf 30238650327059)) (node (lf 17114325175) (lf 16845766744) (lf 17114325175) (lf 17114325175)) (node (lf 16443547845) (lf 936845490522816548) (lf 16443547845) (lf 16443547845)) (lf 3293455)) (node (node (lf 22542605918217) (lf 9371909865326282195008) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166948361) (lf 1099005862830047336) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104396091621) (lf 1098992670099800144) (lf 139104396091621) (lf 139104396091621)) (lf 3293511)) (node (node (lf 131403384971407) (lf 10402594824) (lf 131403384971407) (lf 131403384971407)) (node (lf 48933972254741) (lf 1062958370958917640) (lf 48933972254741) (lf 48933972254741)) (node (lf 9445818463007429755056) (lf 140753998102616) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 86871082516496)))) (node (node (node (node (lf 2483101701) (lf 7379562399781945344016) (lf 2483101701) (lf 2483101701)) (node (lf 132503030800529) (lf 882790748511567884) (lf 132503030800529) (lf 132503030800529)) (node (lf 103367511432038939215151174) (lf 96766418649100) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 139104664576181)) (node (node (lf 25840603766799) (lf 7379481348182792060968) (lf 25840603766799) (lf 25840603766799)) (node (lf 1564827) (lf 882795697320525860) (lf 1564827) (lf 1564827)) (node (lf 1843297) (lf 134152230699028) (lf 1843297) (lf 1843297)) (lf 9408965512754617893054)) (node (node (lf 999903581552459918) (lf 123156980039726) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1459221260487163973) (lf 1062957274601717828) (lf 1459221260487163973) (lf 1459221260487163973)) (node (lf 16040911047) (lf 1044925280483475492) (lf 16040911047) (lf 16040911047)) (lf 3490079)) (node (node (lf 11745468587) (lf 1736788) (lf 11745468587) (lf 11745468587)) (node (lf 15772246155) (lf 76971719622664) (lf 15772246155) (lf 15772246155)) (node (lf 16175194347) (lf 8560226106682844512324) (lf 16175194347) (lf 16175194347)) (lf 3473761))) (node (node (node (lf 4764803079) (lf 9371900831738748370960) (lf 4764803079) (lf 4764803079)) (node (lf 1089971177462849682) (lf 138000521609230) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1549287205854937160) (lf 1107982274752593932) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 69826975031351)) (node (node (lf 1187857) (lf 8855337967672552390696) (lf 1187857) (lf 1187857)) (node (lf 8389107765) (lf 140754334023716) (lf 8389107765) (lf 8389107765)) (node (lf 942183) (lf 107763951239190) (lf 942183) (lf 942183)) (lf 3162371)) (node (node (lf 99517413499013) (lf 139650057355316) (lf 99517413499013) (lf 99517413499013)) (node (lf 1468229559387750471) (lf 1130533262130511942) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 132506789388457) (lf 1153035864956862502) (lf 132506789388457) (lf 132506789388457)) (lf 3391789)) (node (node (lf 130303739125901) (lf 139652204838996) (lf 130303739125901) (lf 130303739125901)) (node (lf 1071978771065159822) (lf 1062939679260966920) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 62129856946257) (lf 140750776631366) (lf 62129856946257) (lf 62129856946257)) (lf 3309933))) (node (node (node (lf 40134926016521) (lf 95668115193886) (lf 40134926016521) (lf 40134926016521)) (node (lf 65425170161703) (lf 16845766676) (lf 65425170161703) (lf 65425170161703)) (node (lf 1728715) (lf 747675606019391502) (lf 1728715) (lf 1728715)) (lf 2056315)) (node (node (lf 114910844559501) (lf 95669054717996) (lf 114910844559501) (lf 114910844559501)) (node (lf 4228309039) (lf 1098969578946330662) (lf 4228309039) (lf 4228309039)) (node (lf 7315693605) (lf 140753058463766) (lf 7315693605) (lf 7315693605)) (lf 3178761)) (node (node (lf 10847144912192706764806) (lf 138550679928886) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 57729259987013) (lf 138004279394392) (lf 57729259987013) (lf 57729259987013)) (node (lf 9224444023324234301610) (lf 140750643134532) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3506497)) (node (node (lf 61026049810471) (lf 90170355646472) (lf 61026049810471) (lf 61026049810471)) (node (lf 132506252353737) (lf 130853695766536) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419347153) (lf 1153052360450097232) (lf 141303419347153) (lf 141303419347153)) (lf 3391869))) (node (node (node (lf 3020005387) (lf 116558836432926) (lf 3020005387) (lf 3020005387)) (node (lf 12953493673) (lf 11812429846) (lf 12953493673) (lf 12953493673)) (node (lf 138553499295956) (lf 1044931880103510030) (lf 138553499295956) (lf 138553499295956)) (lf 9445872513900345131196)) (node (node (lf 47832447049751) (lf 9371900847131911159852) (lf 47832447049751) (lf 47832447049751)) (node (lf 9371810785588483047582) (lf 138004548419692) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1892455) (lf 1071953479344177188) (lf 1892455) (lf 1892455)) (lf 3522833)) (node (node (lf 1333122667058069512) (lf 116561655005256) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 57729796874249) (lf 140754334580840) (lf 57729796874249) (lf 57729796874249)) (node (lf 1135039063399416036) (lf 129754184122456) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3293515)) (node (node (lf 8781442908838841073806) (lf 129752774836232) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 134705007206597) (lf 1062963868517138440) (lf 134705007206597) (lf 134705007206597)) (node (lf 7718199347) (lf 1153055660595642472) (lf 7718199347) (lf 7718199347)) (lf 92368640737296))))) (node (node (node (node (node (lf 155659) (lf 7084333429808762830864) (lf 155659) (lf 155659)) (node (lf 106114751783085) (lf 135250333057032) (lf 106114751783085) (lf 106114751783085)) (node (lf 1098999269653364932) (lf 134148203937800) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16309182643)) (node (node (lf 9887652990688889487364) (lf 138549069316126) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 516157) (lf 138004279394326) (lf 516157) (lf 516157)) (node (lf 6376054815) (lf 1098956382189322254) (lf 6376054815) (lf 6376054815)) (lf 14093884496544902529086)) (node (node (lf 10256777044239291965446) (lf 139649520484396) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 175926223028284) (lf 135251742646390) (lf 175926223028284) (lf 175926223028284)) (node (lf 7986864231) (lf 882795692824231972) (lf 7986864231) (lf 7986864231)) (lf 3211543)) (node (node (lf 15637749927) (lf 139651399532616) (lf 15637749927) (lf 15637749927)) (node (lf 128107132035269) (lf 1130538762238869612) (lf 128107132035269) (lf 128107132035269)) (node (lf 1135039063399366828) (lf 1071984266475061352) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3424599))) (node (node (node (lf 2483200005) (lf 7896107262643771342864) (lf 2483200005) (lf 2483200005)) (node (lf 8855301943827497287824) (lf 1044920335097200652) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 122060220809414) (lf 7674584201973245181964) (lf 122060220809414) (lf 122060220809414)) (lf 134705544077493)) (node (node (lf 96216999387275) (lf 7822239234749645635624) (lf 96216999387275) (lf 96216999387275)) (node (lf 1400987) (lf 90170356072484) (lf 1400987) (lf 1400987)) (node (lf 1585320401457348688) (lf 127550328864788) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 141304358904001)) (node (node (lf 1843345) (lf 9371900848231422787630) (lf 1843345) (lf 1843345)) (node (lf 125908377215173) (lf 1130537660042870852) (lf 125908377215173) (lf 125908377215173)) (node (lf 9076870068535266164902) (lf 9003056033251550101540) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309861)) (node (node (lf 15771984011) (lf 139652339056726) (lf 15771984011) (lf 15771984011)) (node (lf 14027382927) (lf 11811323912) (lf 14027382927) (lf 14027382927)) (node (lf 17114734831) (lf 140750642413636) (lf 17114734831) (lf 17114734831)) (lf 3195235))) (node (node (node (lf 4764917767) (lf 139647641436176) (lf 4764917767) (lf 4764917767)) (node (lf 11363716799950764785684) (lf 1044920335231418382) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1007711) (lf 8781587004781436207116) (lf 1007711) (lf 1007711)) (lf 135805995245751)) (node (node (lf 1224988445433233416) (lf 1376296) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12953559213) (lf 1130512369261789222) (lf 12953559213) (lf 12953559213)) (node (lf 1925351) (lf 130853695766550) (lf 1925351) (lf 1925351)) (lf 3260675)) (node (node (lf 1026915284316102788) (lf 105565330604086) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 14430052551) (lf 114359611883600) (lf 14430052551) (lf 14430052551)) (node (lf 8855486620552901755048) (lf 9003056034351061729318) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3424565)) (node (node (lf 130304007577741) (lf 138554572243056) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750363153) (lf 936839987327189000) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192107217) (lf 1044949469739286608) (lf 132507192107217) (lf 132507192107217)) (lf 3309935))) (node (node (node (lf 9740205152083120300038) (lf 7896026205547059920926) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 16577388723) (lf 127553751547924) (lf 16577388723) (lf 16577388723)) (node (lf 9224371956932425629850) (lf 78071231332366) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2056435)) (node (node (lf 3422740499) (lf 105564659515436) (lf 3422740499) (lf 3422740499)) (node (lf 8523341855) (lf 107763951951940) (lf 8523341855) (lf 8523341855)) (node (lf 15906709733) (lf 7674593222366639472676) (lf 15906709733) (lf 15906709733)) (lf 3326217)) (node (node (lf 127005875364007) (lf 116561118134336) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745223) (lf 134150821412952) (lf 57730333745223) (lf 57730333745223)) (node (lf 13429734148749317144620) (lf 1098987172541661254) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3227973)) (node (node (lf 97318524510375) (lf 16845766664) (lf 97318524510375) (lf 97318524510375)) (node (lf 16309199059) (lf 107758045659144) (lf 16309199059) (lf 16309199059)) (node (lf 132506789224625) (lf 140753058463832) (lf 132506789224625) (lf 132506789224625)) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 98965710602256) (lf 1204357) (lf 1204357)) (node (lf 132503030849705) (lf 698136016963354636) (lf 132503030849705) (lf 132503030849705)) (node (lf 48934106587159) (lf 140753058463752) (lf 48934106587159) (lf 48934106587159)) (lf 64329148440629)) (node (node (lf 774698310208405636) (lf 7084324435803647606824) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1564861) (lf 135250333057046) (lf 1564861) (lf 1564861)) (node (lf 17114603743) (lf 17180049428) (lf 17114603743) (lf 17114603743)) (lf 141304358953199)) (node (node (lf 156134677839884) (lf 9371765740242601426990) (lf 156134677839884) (lf 156134677839884)) (node (lf 1581247) (lf 891820488761327684) (lf 1581247) (lf 1581247)) (node (lf 7986798631) (lf 936838888352776228) (lf 7986798631) (lf 7986798631)) (lf 3375389)) (node (node (lf 15637815465) (lf 117661166649416) (lf 15637815465) (lf 15637815465)) (node (lf 127556839325892) (lf 1108016360619688046) (lf 127556839325892) (lf 127556839325892)) (node (lf 69826438324271) (lf 1108015262517346412) (lf 69826438324271) (lf 69826438324271)) (lf 3342681))) (node (node (node (lf 13221601413) (lf 123154966773776) (lf 13221601413) (lf 13221601413)) (node (lf 11289920813158069854226) (lf 1098963530625744908) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1108007568553951430) (lf 891809492638416908) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1103514964915290292)) (node (node (lf 11745239183) (lf 7896071247040891846696) (lf 11745239183) (lf 11745239183)) (node (lf 1548349) (lf 1130533259848810532) (lf 1548349) (lf 1548349)) (node (lf 15101305041) (lf 1108015258624950292) (lf 15101305041) (lf 15101305041)) (lf 141303419248833)) (node (node (lf 29140078370853) (lf 139649654702126) (lf 29140078370853) (lf 29140078370853)) (node (lf 125358554284229) (lf 936857584546742342) (lf 125358554284229) (lf 125358554284229)) (node (lf 13282160193960349040680) (lf 936845490657034278) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3227943)) (node (node (lf 59927477723149) (lf 139654083887216) (lf 59927477723149) (lf 59927477723149)) (node (lf 13624729743) (lf 11811340296) (lf 13624729743) (lf 13624729743)) (node (lf 16040943791) (lf 1153051260133146692) (lf 16040943791) (lf 16040943791)) (lf 3178857))) (node (node (node (lf 13355835527) (lf 7379454321087469649950) (lf 13355835527) (lf 13355835527)) (node (lf 16443220149) (lf 1130537656418992142) (lf 16443220149) (lf 16443220149)) (node (lf 1810635) (lf 140746884317196) (lf 1810635) (lf 1810635)) (lf 135805189939383)) (node (node (lf 97316511015053) (lf 116559507521576) (lf 97316511015053) (lf 97316511015053)) (node (lf 16980091053) (lf 137999850078246) (lf 16980091053) (lf 16980091053)) (node (lf 1876069) (lf 140750776483862) (lf 1876069) (lf 1876069)) (lf 3350935)) (node (node (lf 30239724216359) (lf 7896107283534492270646) (lf 30239724216359) (lf 30239724216359)) (node (lf 118210990497927) (lf 1062963871671484496) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449976939) (lf 936856486444400708) (lf 7449976939) (lf 7449976939)) (lf 3391803)) (node (node (lf 8707709976289488486564) (lf 137998104625160) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1513271052884049936) (lf 140748628738056) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 132507192074417) (lf 1107999865461997648) (lf 132507192074417) (lf 132507192074417)) (lf 3309941))) (node (node (node (lf 9597722763) (lf 105563719991326) (lf 9597722763) (lf 9597722763)) (node (lf 135801968418983) (lf 138004682096660) (lf 135801968418983) (lf 135801968418983)) (node (lf 794717) (lf 140747017994254) (lf 794717) (lf 794717)) (lf 14020088513050138345532)) (node (node (lf 3556941829) (lf 9371846803936382615596) (lf 3556941829) (lf 3556941829)) (node (lf 17114341567) (lf 114361021718608) (lf 17114341567) (lf 17114341567)) (node (lf 16443613413) (lf 1153012775078117412) (lf 16443613413) (lf 16443613413)) (lf 3162383)) (node (node (lf 1035927981128999046) (lf 116561118134336) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 57729796874309) (lf 1130533264412213352) (lf 57729796874309) (lf 57729796874309)) (node (lf 139104396091627) (lf 1044949474571255888) (lf 139104396091627) (lf 139104396091627)) (lf 3162439)) (node (node (lf 105015240155279) (lf 138001997414408) (lf 105015240155279) (lf 105015240155279)) (node (lf 1089988771796639890) (lf 936857579513495560) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 8892402629997261095088) (lf 140753326932056) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 6198817656675055681552)))) (node (node (node (node (lf 1089541) (lf 7822239221555506102288) (lf 1089541) (lf 1089541)) (node (lf 132503030833321) (lf 747682759690207244) (lf 132503030833321) (lf 132503030833321)) (node (lf 65426915254295) (lf 140753863868424) (lf 65426915254295) (lf 65426915254295)) (lf 13724904574675183108148)) (node (node (lf 1171471) (lf 94569274638376) (lf 1171471) (lf 1171471)) (node (lf 2056381) (lf 1130494776941264932) (lf 2056381) (lf 2056381)) (node (lf 2089183) (lf 108863462883348) (lf 2089183) (lf 2089183)) (lf 9445881521099734106302)) (node (node (lf 1288081174635470870) (lf 109962840309806) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 2105537) (lf 138001863344196) (lf 2105537) (lf 2105537)) (node (lf 15638257863) (lf 9002947946860493013028) (lf 15638257863) (lf 15638257863)) (lf 3408159)) (node (node (lf 7181017131) (lf 139651399532616) (lf 7181017131) (lf 7181017131)) (node (lf 181426532737034) (lf 140754334695542) (lf 181426532737034) (lf 181426532737034)) (node (lf 13503521126143666995246) (lf 891820484265033796) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3318163))) (node (node (node (lf 1006706695) (lf 139647641436176) (lf 1006706695) (lf 1006706695)) (node (lf 12282388627) (lf 747682759824424974) (lf 12282388627) (lf 12282388627)) (node (lf 53332287332425) (lf 1062946278478807052) (lf 53332287332425) (lf 53332287332425)) (lf 69826975260759)) (node (node (lf 11745222791) (lf 109962437656616) (lf 11745222791) (lf 11745222791)) (node (lf 8389140541) (lf 1107975678689460260) (lf 8389140541) (lf 8389140541)) (node (lf 843877) (lf 891803990382395414) (lf 843877) (lf 843877)) (lf 9482770506746634698944)) (node (node (lf 10773348927599370608644) (lf 9371846808334429126708) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 125358554259588) (lf 1044943975603830854) (lf 125358554259588) (lf 125358554259588)) (node (lf 13282160193960214593576) (lf 140749300875302) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3457321)) (node (node (lf 97318390292621) (lf 117661971955796) (lf 97318390292621) (lf 97318390292621)) (node (lf 1071978771065159878) (lf 96768029392904) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 9372026984762366017710) (lf 1153035867104346182) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3178861))) (node (node (node (lf 40133315338247) (lf 9371702681051725103134) (lf 40133315338247) (lf 40133315338247)) (node (lf 30239992635415) (lf 91269867290644) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827019) (lf 9076861010750892507148) (lf 1827019) (lf 1827019)) (lf 1112522164304265398)) (node (node (lf 114910844559503) (lf 139649252048936) (lf 114910844559503) (lf 114910844559503)) (node (lf 4362592303) (lf 1130533259983028262) (lf 4362592303) (lf 4362592303)) (node (lf 7047258149) (lf 140751447654422) (lf 7047258149) (lf 7047258149)) (lf 3547567)) (node (node (lf 10846928735012546469894) (lf 139650191573046) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1646665) (lf 140751448268880) (lf 1646665) (lf 1646665)) (node (lf 15906726059) (lf 1071964475265761348) (lf 15906726059) (lf 15906726059)) (lf 3408193)) (node (node (lf 8707709976289488437388) (lf 16844488712) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027399313) (lf 11811880968) (lf 14027399313) (lf 14027399313)) (node (lf 141303419347177) (lf 1153049061915164752) (lf 141303419347177) (lf 141303419347177)) (lf 3449251))) (node (node (node (lf 7453250302387237781643) (lf 138549069316126) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1499317) (lf 90170355646486) (lf 1499317) (lf 1499317)) (node (lf 15101305045) (lf 882802293517877262) (lf 15101305045) (lf 15101305045)) (lf 141304224653533)) (node (node (lf 47830836371475) (lf 139649520484396) (lf 47830836371475) (lf 47830836371475)) (node (lf 12819226783) (lf 127555161251944) (lf 12819226783) (lf 12819226783)) (node (lf 16443547813) (lf 96768029818916) (lf 16443547813) (lf 16443547813)) (lf 3408145)) (node (node (lf 57727112241189) (lf 131954281152576) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259970569) (lf 1130537662458789992) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507057823917) (lf 1107999869354557520) (lf 132507057823917) (lf 132507057823917)) (lf 3342663)) (node (node (lf 131403384938639) (lf 16845045768) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327403610133) (lf 140750776483848) (lf 64327403610133) (lf 64327403610133)) (node (lf 1990771) (lf 8781713156148537688168) (lf 1990771) (lf 1990771)) (lf 7084306408210998558736)))) (node (node (node (node (lf 4630585349) (lf 105562780467216) (lf 4630585349) (lf 4630585349)) (node (lf 7084346957107568115856) (lf 1130512367516958732) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 103367511432038939215151126) (lf 936825693675880460) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 134706483601589)) (node (node (lf 25840603750411) (lf 95668786282536) (lf 25840603750411) (lf 25840603750411)) (node (lf 2056383) (lf 891802896575283236) (lf 2056383) (lf 2056383)) (node (lf 53332690018385) (lf 140750776483860) (lf 53332690018385) (lf 53332690018385)) (lf 141304359002353)) (node (node (lf 1302673) (lf 1425454) (lf 1302673) (lf 1302673)) (node (lf 1459212463588810756) (lf 1130533261996294212) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 16040911015) (lf 1062939679261392932) (lf 16040911015) (lf 16040911015)) (lf 3178789)) (node (node (lf 11611234443) (lf 138552693194836) (lf 11611234443) (lf 11611234443)) (node (lf 14027415751) (lf 1044912086343319560) (lf 14027415751) (lf 14027415751)) (node (lf 132507192090799) (lf 8707800059272789360708) (lf 132507192090799) (lf 132507192090799)) (lf 3490145))) (node (node (node (lf 1543626759) (lf 8855401004873196158992) (lf 1543626759) (lf 1543626759)) (node (lf 1482805) (lf 882790748645785614) (lf 1482805) (lf 1482805)) (node (lf 1549291054346977352) (lf 140749300662284) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 13798732086116386390070)) (node (node (lf 9346855575561) (lf 109962437656616) (lf 9346855575561) (lf 9346855575561)) (node (lf 499757) (lf 96768164585510) (lf 499757) (lf 499757)) (node (lf 1594336947366314084) (lf 108863462883350) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3187075)) (node (node (lf 125906229502117) (lf 116560312827956) (lf 125906229502117) (lf 125906229502117)) (node (lf 1468220762355195910) (lf 1130534361642156102) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 128108474212521) (lf 1044926379995103270) (lf 128108474212521) (lf 128108474212521)) (lf 3359023)) (node (node (lf 103915728511141) (lf 123159664394326) (lf 103915728511141) (lf 103915728511141)) (node (lf 1071978771065127054) (lf 1098968476816801800) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 62129856913489) (lf 1153049061244076102) (lf 62129856913489) (lf 62129856913489)) (lf 3162479))) (node (node (node (lf 9740061023700435124228) (lf 95668115193886) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 65424633159703) (lf 107762541953044) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056403) (lf 96766552883214) (lf 2056403) (lf 2056403)) (lf 1024123)) (node (node (lf 14027202705) (lf 98967589650476) (lf 14027202705) (lf 14027202705)) (node (lf 4228309023) (lf 1130537658029604902) (lf 4228309023) (lf 4228309023)) (node (lf 7852564549) (lf 1108015258624950294) (lf 7852564549) (lf 7852564549)) (lf 3211529)) (node (node (lf 10847144912193109417990) (lf 9372080996614564446262) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 40136939708425) (lf 129752774836312) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 936857585956028486) (lf 1941613) (lf 1941613)) (lf 3522881)) (node (node (lf 34637770711055) (lf 137999715434504) (lf 34637770711055) (lf 34637770711055)) (node (lf 132505178546321) (lf 135251742343176) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419347121) (lf 9076897076931306881104) (lf 141303419347121) (lf 141303419347121)) (lf 3416479))) (node (node (node (lf 1140957189) (lf 117658348077086) (lf 1140957189) (lf 1140957189)) (node (lf 1581237) (lf 107762541953046) (lf 1581237) (lf 1581237)) (node (lf 6510338135) (lf 1098975075632054286) (lf 6510338135) (lf 6510338135)) (lf 9445872513900345000124)) (node (node (lf 10256632915856606773254) (lf 117659287601196) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1581121) (lf 130853696135278) (lf 1581121) (lf 1581121)) (node (lf 7449944167) (lf 1098975077108449316) (lf 7449944167) (lf 7449944167)) (lf 3178773)) (node (node (lf 97318121824421) (lf 117661166649416) (lf 97318121824421) (lf 97318121824421)) (node (lf 57730333745161) (lf 1071986464089030764) (lf 57730333745161) (lf 57730333745161)) (node (lf 9298240007368016167084) (lf 130853695766616) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3178833)) (node (node (lf 8781505959783715651726) (lf 138004547862536) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1098999269653364932) (lf 1098992666072973320) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577896691) (lf 1153056760107286632) (lf 16577896691) (lf 16577896691)) (lf 9371702673355143708688))))))
set_option maxRecDepth 524288 in
private def p25398 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x339c1898f4300a234242818cb3006a343c20a83430eea1e5c3d9852c9e8716e42dd822703da345279acf351e830dfc6874f359a2600d47a0805119ce32cc2828c930036019437386e50ea61e5c3da87330a6216e42dd8d151e6a346a7a0cf3b1a12140c01a8f3f9e42019279ec7d90dba019279dc01b192506de0e281b705593ce66878c93082a0fd41a183231c9a1dc279bc7970e653cd60ae8f1302b6095468c81d91e67146c3478ec91e63132c2db4f2f801600442688d13011f071c0474f2d89a214ca795c5331e533a643d74f278afe132c3144f2589be0fcc1914f23830a33d2790c6e71e3f1d4c3bb8340885b1dcc19f442b885611542164f1d87ca10a278dc5ff09ea133278cc3f506453c5e01c81050006019278ac01f00c93c4e12f8ef89e23007400c8c269e1f0d0c0808f0d9de61dca785c50d08360d0a772cee5007a3c263d980651e0f1e5c3724f0589d21522781c03f00da0022780c629046a161a77fc72f0de31f443784efd9d6a019277dc40507ee256277cc505008a057277bc5ff0cad3bd63988ef38f8a1c22778ce17022d3bbe24883470849392e0288e4a9ddb12542144eeb892e169c34a4e5b85f2396a774c38709d6150a773c45108960bd434c4633805a050a316c2d909063a2a2c3c633098a18b22c1c5870986160a772c5030a653b8e0ca81e4829713e40a54ee18bfe18aa76fc5ff09ea18aa76ec2f305ee05c276dc4c11db3130c2db4ed789e2161a76ac7530f693b4e3ec876f06813b4601181ad026501be03780ba9d9f01bc0474ecd8cca198c35a46598bfe18ba32ac65509921962765cd711ae616ec6b7471985d61c623ebc477066d1d2e3eb874a9d93146c34786529d8f073c0eb819f01193b16037808c9d8704340464ec187ce182275fc19f00293ab601e8eac9d7b14441a04ebb80920d0a75cc7250f9b1f143e64eb78a3e133275ac72b0db93ace03187218e423ac63ed86de9d5f1cac3d74ead86823aae0318ea98ede1f6436e4ea786fa0d8c4f74ea5833a07e2751c4cd0cce180c2334ea18a26151274fc28d0eaa1f9c3a64e9d85ae0c0a74dc2b506093a663ec876e9d2f13541b783209d2b13541b985329d27067403980ba9d23189433f4e8f892a0472746c49b05f61a6a048c091001a0252745ccbf094939fe33284930c9a1a6273ec2d71cfd399e310861b0999399615b846d08fe33362538cbf860e32e63cf87a10eb91c660ce820703fd1b46177869a883f107c368871898db12941fb81108d03198c33f86810bfe13bc26646c380121b0c3604c6b894e1a2c634c7e50f31319617c869c98c71e343714c5d89ae04ca02bc03900ae00f401d8cb7197e00dc63181eb018a333405e8c5d18ca333a633c2f50d2d319618c85e9044d317601c8057007a00ec65b8183197d015e0628039007600dc01a8057198232e4632852518cd015e01c803b006e317402b8039006e0e9c1d28c6a80af149401a8e6700ae319e0c1816c98c3193435c4c598bce0e142a540579cce07ac02a8057007200dc73e816118ce09b46368c59117e141c1c2838118d231841fa8e649ccf00e401e80371ccd3a261fd83fd08cd3a1e24e812a9d0b14640c2816c9d07190425d85329ccb00047324e8184720ab273fc2b7060d1a76332869c9cfb00e401e8037006a14940b781831ccd39ee01880149cf313ac1974e7789e20cba3e7c4f1066d1c063ed87008f7f1f643df46cb8d961f3a73ac4f900620cca739c7970ed538962f38e2498bb0e9c62e4e71896604aa737c78b0e531f6c39046cf8d9e1ca2736c01500ef043403b41e983d2079c1564e579cae0c8a732c4d50a663854191478d8f8a1e32632cc6503d632e272fc3a71cc91c5672f87149cd716240ff46d98e2a1b64734c799094d399e65f83a718bd39961d281fe9cc719940b8851f0a461a72730c0b903fd397e3f387989cbb2bbc1d38aea9cb7199424b85b50d35396629281708ddb1d9c3e886ec9c6b38d43df4e5781e639563b48e538f8a1c0a3ddc7d10f7539462ff86289c9f198c3404e4d8fb61d92725c52502dd39263dd87d10ecd1e163f387848f0f1c443cd473d8fbe1cf2368c6d10f0d391e3b587970e4d391609088789c870b1c71b4e418eca1f6c3c5496d824225b234bc6650d2d38563b287db0f61244616d82e512211f8625f8e150f6d1d1e3a387d70fc138fe0ce81fa9c7b14542a147e389d218ac26485428a9b1304329454b8a9613042a647138e261f8a71dc0790abe38da71cc51b0ca538b615f8e2c9c6f06740e94e358fb21d8a719c2930405389e32f8e2684c70b5413146d38da61be40644e318eae1c463ef87108df738a418146d58daa1bea717c60b080538b623a85630cdd38ae23a81109c531f743ab490b85ae0b5448542638456098a713c4750cd938960c782268f4b1c7c395c7d90e551d7e70882868daf1b5c3af46bf8d7e1e9425f47418f921d0239fc7e70e7d388e1f284028fbb1f7c3ee4e2185b2387e1838e1d8232386e3aa8e198fce1c5270bc7eb0e3b1e8438e47e58fce1f9270ac7d90f49384e1838e118fca1f9c3aa4e0f85ae0ad418380831c1b1d7408987138daa1c4a37bc08302260324185c7110fbe1bda184c8f3010620ca143c30b050e0c22705c46f056a0442255c48305b2045a254c4ab088612a2704c55d054e119a703c399076d) (q (ReplayFast.packedGroup 6 0x1102001c0bd000605cc02a805b00de309c05f8f8b19ea31cc67383130e063e1c6828d0f1cae09547a78d190a1e3d240ec815f0e5a3d7e3ed876506413d2611385db1a260c847248f489e9f05cc7be8f611a261dac3cb87bd0e663d240ec81f102be142c68a4f49844e087c2dc85cf035634543d3c54f0acd1c0e0378c2700063e2c673805b00aa342428881e79a1e324c659841501ca0d0c3b887db0d8201ec004406f8006016c02a8173017a079c67a87a700de343c6738d190a1e3e1c68283131cae095438181d902be1cb43ed87651ebd395e142823f1a1e324c65980e507ea395a381cf6b044d01be00181730f4e3e1c682851703ce339c67a805b00aa02f45528aa31efa344c6878f610ed61da43cb87c50f521ccc3e3870300de31cc18985950a8a08a42748d1707e63d24142823f19263d3c6594f4984ce09ac0db45958b72173c68a850b03c2153c7a4815f0b2a09547c9406f817a01ba7c9c6850ca501be6878f871a0a2a94551831300de07640f88d150a16057c12a8285047e324c65980e507ea03ca037c3130a2e01bc113821f02360ed42f281b71d1a099c30286528f4f000c0f3805b00aa02f43d38d089e7313ac2a247a799ce144467a81731a1e324c65980e5082a3ce41a18d050ee21dd43b984eb005e1f6c3cb87c50f4e1b043e3870900120414035825504be023c68c8d130a2a3d242a28f790ca53e0e07281049e9f039407941e7800605cc05e851902da05bc1788cf503ce2a94551831304ca0ab40e28f6b04513c467a18d150a3205cc0b681d91a123e0c7a785091f2e344a286c7c70b2d000e001803b006e3c446734095831e3dac2a54003812a34240018d190a1a339c6598f930a1e097c7cdcefd02b9143604a8d091f263e2c61380951a1202f42864f9987d2119a7c5c0bf1e2333d41378c728a1b33d403281851f0e341474285170dbe1f6c68787651e4a345c274854504160242137c1eb1d09025605e850d04de005c7888cf5038e0252286c03d00063464689850d19ce32cc12f8f0b1ea63cde79b877484df000c68c803d04de3e2a286c0031a32143401e83390a3233d474281851e8607647a78d151f2f1dd42a787970f8e165c2dc8f958a8a152c275838a9f1714341a04f5989ce00bc7c54f4b80720192001c00319ce3d2c6848f591f27005c00f8d051f2313ac7c5c38306653d66687803b1eb13dbe2758f6e9ecb10842334f599eca01927a5c00319ce00ec7a5803b1eab3cec0324f3d8922119a216c7090f8a10b2791cebd04df3cf43b740038a2a2a9455180031a12343c791816d02de3e1c1378d051966007c01c80650dbe1f6c3b28f591e4a0c8c68b83f119ea13a42ff8629059a07a2001c515007a3c8c0b7825519663e2c03280031a1e105408287090f8a1dcc7aa4f8b807a1b9c3a987771eab33d47a7cf431a2a3d16284834080d334447a28f4f02e6133c67a80690a2e3e1c2a28d050bb6136c689406980d23d3c7aa8ce719ea05cc7c58d089e3f3c7c39a4f8b9a3200ec26784b71ee2144c68a8d0f1e8e1dd43cb87331f223dac7c54f919a32097c65940699e9e3d54673803b02e6133c25b85151efa152468984d909b6345c68283831a1e34240348ef708163d767ae83429eab3d3c28c8f551a1d3e3601e8f469e9f3e340338f4e84e309bc13882ac9ef71b947bd85929f1f12dc7564f8d9a26136c6828f4f1f0b3d8c7c34f4f9a1200f46878001096e1b9c3a98777068610546594f459a223d3c7a24f758706151a7b4c0391f093d3e7a784e702e63dd428b8f689eeb3d3c7be8d191eea34227c5c15f03b20784639831301a6089a7c4c7db0f4e12fa7c1c4e702e63da27bec4e702e614547b446cb8d961daa7a7cf4f0a2e05cc6878f871a0a007c7c48ce700763df42a284e91f06345a7c4cf4f1a1e145c7aa4f878a2e0e0c27585489eab05cc0b68cf503d631cc01b8f5509d613a46828d171f0b007c7c1cf251f033ac40304f559eaa346a7bfc54b1efb3dac67a4f7b8f2e1f1a7a7cd091e9e145468c8f75807a343c7a38f5d8ede1f6436e8f7a9e9f344c687817319ea00f47ba8f5d19ce1444034803d1e9e3dee79d80609ef31a142dc85cf1a2a3dde2a785929e9f1b7c37387db0ea61e9c3bb8f491e9e0d0a034c25500d232ca7bacd191e8e1dbc3ec86dd00c2007c68284eb1ee101a601e841500d20d0a7b9c7711d793dc62a28f6b8bca346a7a4c4c50bee151425f85cf1e913d7601e851902de32cc12a826d1a323c2c20d80698ede1dcc3ec87c50dba1c2403080030209019e7ae851709ce3daa000c067000201a27b7c3830a853db6136816e9ed73d8c2a24f699eba15127b3c5ff0ce218a27aec5d71a353d166888f451a1e3d74673803b00ce3d9636f87db0eca3d941c18f611a093d9628b8f611a0a13ac2a48f63831e33d27b0c01f1ebf0c8c1fa8c929ebb343c28b8187196605bc01c825504da019c68c86dd082e1f64382810501ca324a758ceb10ec93d6e00f8f249eb3007c1918f2507e2345c27486589eaf143c12f815c9eab14640c285e50a893d4e288815c9ea314440ae834304aa3d3e20586569e9b1dd479b815a9e971b9c3a987771d793d262a78d149e8b342401e8d0f00ce1b9c3a987771e8a32ca7a3c50d08260d0a7a2c415067d3d0e0f68e849e6b2ee468980bd1e6a05cc0bc805d19ea) (ReplayFast.packedGroup 6 0x1e4e2848f7c8f2319a470447838cc63a42343c6610d0d1a36330868c8d131984344477d8cbe38b2336c65f0cd919be32f866e8d171984345476186e62a8a37ec7610df9012e3d0804a8ea71e843cf46cd8ea61b32373c7530dcd1ce63cb87388d931e5c36447758f2e1dd2385c7970e151bd63cb86f48e6f1f2439b46f98f921be23a2c7df0e891b6e3ef86da8e9f1f9c3a747498fce1d22363c7c50d8d1dee3e287d2872f1f441cb47798fa21e0a117c7db045d1bae3ed86ea8e871f643a146bd8fb21af2272c7ad09c912fe3d584be8ea31ea425f44498f2a11223a7c79108911d163c98448872f1dec1cb47438ef20e5a39cc77d072d0a363a8828c8db71d3c146422f8e8608ba363c745045d066e39c819a80971b6c02540098d8e0022362c6c500111af635e80088d931b2400446cd8d9a002273fc67109de3c9a72cc0431e89389e0248f529a370da47c64d198cce3b0268bc4dd1da1344e3328eea9a1f012475e4d0982123a3a368c6650da103a608580e88c13199c30446958cca1a5234cc6650d311a6e332869a8abb19a42ae467f8cc619fa33ec6630cf919ee331867a823b042408e46838cc61a0a682c2c31c4d1f0624b87c084df01341374cf585ea39fa673c6651d1932ce0288e58867b140c795833c8ceb0f9421241d786e619d20e8c1d10526075a649c44f077931ce2d585ee984f16ec2964bb9808a3e0c77a8ef8954b0dcc76b4aa380523b5a3eac5530af91ed6278806e8e6b1d4c39a470d84ca0ab2360c025064103fe08a83411e1a03fa33ac0291d2a385476b45f79e5214c2204c6c30ee1000e5dc8f4f192610240b98bb9000605e467386c100a23b5468c8d0f1966105c1bf8cf50a4a1404725825515462a943728f831e761c3468287530f1e1f54286843d0c82345c1f885f709ea093c31886751a351dbe0ec80a48e1309b4382c52302d51b0665986c119251b960b7816d04ca07a2360c00317723424204817919ce05cc67a86c1009a1b9468c826d0a463e140b546e580062ee4204817919ce0134639800b06d6106c7bc80bf1e5e309a360cbb901ca000c684836b081205e4673817319ea3b5468c8f0b08361dcc3e28709020a09547bf816e88132ee40018f4117723a0c673803b192632cc67a8bb91a1e3db43b78e8319ce000c2828f951a0a3d9437387530f6a14d42dc840b0f1e143468b8f2d1a26102461386e50f2e1ccc0ad81d90dba1f6438286df0fb61b0400d80e500120404781806b022a31cc7cbc04f1ecf034c05d4e838ede3db42058d0f19ea2ee40c18e829eab13d47b3867107e23b7c11f80f29daf135478c476f9eda102c5dc80031a12140c01e83430ede1f6436e8f548813102476b4f6d99663db46738bb91a1e00e47cb8f549f3b38c41804f978006141437386e50ea61e5c3da87330a663c4c2698d191f2e345a7b6cd0f19ea000c29481831eda34241c8841511753e5e0018f9719ce141437386e50ea61e5c3bb87331df2095477b85211ec634227cbc52304da3bda7cac01f1e123a5276bc1c71dad3e4e0f0815a9f170fe41914f8583da0eea7bfc1690a3e07ac1dd4f7d9e8a07847a64f718a063c8279ac0bf00c53cbe05e8cf500060044797808f1e693dbe2778f669e2f140c1a04e8380060dfc72582551d0632cc3a986e70e1a3c5a741c7d50f6a000c12a826d1a3214047414f6d9c9609b468c841711a13d9600d8064816702cc00a4f63882a0d0a7b0c26d1c953d3e01c8cb29dab148c7b64d118aaa119a635c6710af91f0e3738ed50a611f062da8c648f733ac4032442388463d923b5c735097e1d4c3d54003800634443b583571efd1dae7b18d108ecb0ecc2334007800e02923a6c48118d50efe3ed87b887770eec22b83be8ddf137c1fc86168b2b0294135c7d90ddd099e3e887c2812b1f9c3a6828c80a71c243e286e2800734440018053009e31cc5dc8cb300a2339c28b80351a1e33d40c78f871a0a02541a782671a32097c20b8f71099e019c6494267831e099c2ed8d1309b63d843b587650fb61e5c39687c10f521652133c18f154a2a8c2a284c51e9e195c05e80bf04ce09ac61381b71ebb0c4c1144f0f8a2e3dba68ac0e507ea00a4079450d87ee10f2029cd1100a6000a0f3c48d0969014e2868ce7006a002c65980531a2a02f45dc8d090a22324c00d81e71d8a309a68acbb91a12144468784151eb9143601a804d18e632cc0c385191a12343c7ca84150b723df467a85cf0bb634546898c930a123d142a780e50eea3c3c3cb809d0a193df66598bb91a1e10546498f7980363da67b480609ee7154c2e185809ed712dc1a04f698dce1d4c3bb833e9e9f13ac2748d051ed2345a001c003177110263388d1a880b101422684089e931b2c30b4f3b81ca0fd4082843d0e1a1d4c3c74f118a2a151272bc45d08ae1092034c7650fb601247b9406780520fd40728323020a1d8c02dc7d90e09000e688806900b6000c0338d1309b63e14682406f805e0cca02dc05b00de339c684803d1a1e395c68c8f4708261dcc6498cb30f8a039412f87090209395e67a8173007a000c26784b70a2a3df42a28d1309b2345c2ff8cb3082a0d0c3ba87730f2e1f143e38709196614547bc8c930ca6039412a81048e0707642cb406f9a12016c67a803d1e21016e6848f3b007a000c25b8f3e80ab1d941fa87db0f16))) (q (ReplayFast.packedGroup 6 0x304c6ec86f3010e0704695801d03560164700803b0a160194609803b003a1b7c36e87290e5604c40ae823f04aa0a120dfc51707063c12043c1bf010e38947db83111a9538966098017003a051c69540878de606fc02c8e0118262e1c5c284c109da34ac00e80871b821b946a581ef191a033c7dd46e580a21b92379cc1306e20c34375c4eb1b5906fe60981bf028634ac00e83111f7a352a188c0591c02304c01d850b03de3234067821f03b23bf40ad41ef8a1600ec06181e983c2018c75a815a837f01646098017005e00b46d68d2b195e138c0df8d4b00761bac03241bf89c6304c1378c8d006e01947af86de810f01647008c13007a14247568341017a030c3bb821f191a1cd40ec826f02b6352a02cce0118262e1c5c2817300b2002c00b80871bf607a40df8c57005e00b46d68d2b195e05d42718d4b1b1e146413786e5191a0c440e2803703de376406180610dd71b7c7268f191bd907be06e85e7045107a66c781ef03d236b20f7c17309d60c320f4cc1306ea37b20dfcd8f010e37ec00b800b182603fc6a581750a1634ac0188dad195e07a46e081bf01fe352c0f48dc10a16304c01d8fbe837f304c0ba8d2b09da00ec0078173170e2e1405e80c5017e376464683130bce389411481d903de067409e81bf055a1514264823d04aa3c7c0af41e9982607a406280bf1bb216561d38c8c83d3304c01d80610dbe39347978dec81ff304c1378e85191a076401b806d017e01842ca86dc810f005c005800d02e6304c0bc84ff02f6352c6c78d2b006200b46d68caf18ae0ddc0438dc119be304c01e80e51f823f0c6ec8c8d03d6035c0b480bb04aa03fa043c4d518260ddc0bd8d2b1b1e05e46a58173170e2e147e68525191a1b9401b80bf037e093403081450dbe13dc7268f8b1c0501660b98e0118262e1c5c281e918ae021c02c8d2b0dd637ec0bc836b1a96363c7e78dc08dd7016469584ed02e6363c186cded06ae304c1b4837b1b82376428b8fa280b3304c02c805d06ae315c0b98b87170a05ec0ba8dfb1a96363c28c826f191a337c036830d1b82014472586e502da1ea412a829303b2102c24880a50de63bcc082842901c61174736430d98260da46f64087982600640b98b87170a3f246e0830d191a00dc05f80610dbe1b74375826b010e37ec0bc817b1a96363c6958fcf80a214943728143837e09340a14087982602fc0368037010e34ac0ba8d4b1b1e01443b78e84810f304c00c817309da051c0d58086861b304c00c81731f9a37ec1868d8f1bb209bc0628d4b02ea00ec695806109da1b7c0a48e4d04a2380c7c38dad1e4a37b27e6c04f02e6304c0bc8d4b1b1e07ac7e5c52502d93f260b98c13170e2e147e08dd91f8632341868dfb02f205ec6a58d8f1a5601340f5816902da099413484c11f8f05240a3824d1f8b06d4156430d82e6304c5c38b851b1e035c1378d4b02ea34ac2768149028e06fc0da8249055a07bc1868e249f87006405f8fb49f83142401e8019018a3efe7d9834083d305cc7008c13170e2e140f48d2b02f605d400e8dfb1a96363c1378519191a3efc0d581c50dca01446e08fa71cb21dc43948fb5017a030c6ec85e70626089c0b28545050a133c11f81369f4f304c1ab835f1f4d3ed601b8fb49f7f304c0f48d2b02ea352c6c7817b1bf605cc7decfb7062203647ddc2291f7317947024fb78a322e1c5c286e504de01441dd80dd0bce3d720f4c173182607a46a581791b1e37ec0e08fa883d305cc5c38b851b1e07260e481c1028e18cc26084c304921b940f4801102d606a413482ac9f6b39647d9cea900c1072612681c89f631af4374c6e9010d3ebe1908e150a613eb627b81489f57112c2144fa989da051a79ec3e51e791b3e3b686cf026907260e481429f4f3a346d645378a2614da7d2c4f902913e8e2f385469f4313e40a34f9f882a37b27cac1c1028d3e36072806d00421026204877e9f0b00a407287ad1a291c9672987248ddb1bb40434f7f8a0a05e40ad4f63807605e47b24f2f80523cba704c525015e05b23e2c841108607de218883882e307dc28f81708f0307dc3e2477f808e3d8a320c5f91e4a19043bd87688aaf1e6425240718aae01c2012c025079e1e043bf8e4d1d32382267ec5bf19f93df6291816c847308e468c4f7988aa11741de4edd9dba3d3a7b6c0e900293dae3d8852c9ea7116c23283b89ea3131c2be4f4f893204727a6c55b00e301c40d44f459c2a14b27a0c51309ce170c2a24f3b89ce151279bc3f508793cbe1fa831e9e5b13a47884f2b862a174c1134f27862a08a2786c4790cf53c2e399815e9e071c447054eff89a21704296405580aa1d8277ac47708013bae07b86c28bef0d042df85f69dcb1ebc74c8d0e9daf009474b4ed189be0c8a760ccf7082e340275ec49905e60472748c28f04e514d629a80a49d1f14542a446f1846603a229bc5cb0a8514d637886c4896f14dc25b8534931f01b43614951931e03f44a84e8d89d60cca741c49b023938b654f8aa108cd38267b5832098db1d541824aa389aa14c23f3c51d06a91f7e79b8e268fb73d3468747d989e20cca3e9c45508ba0ee23e8c0a51dfe056a3e4c1ed0f8b147c0b647a188961e823d6ce5300111eae29283548f53145c1aa47a1889e0ee23cfc0491ea11e5e2378c6c8dcb060c372479586d63b9237bc2bf0ded) (q (ReplayFast.packedGroup 6 0x317409a8f7f057206541464087810e0192146c50500763dfc0ae822b05ba07943a0828c995f123c34c4c8d876a3702552c01b1eca3ac4552478187f23b420efc14300b2304c0b9873b1a9605d40ef8d2a8e7701343c041df82e6016460981791bf6363c2768c5683b7132c31741b389ae007428280370dbe1b74394872b18ba04d47bf815d04560ae40ed81df012a1cec0d9459580360dd478c4143995e16546fd8d8f0286352c6f68c1306fe3d8c00d86df1c9a2a946d68c8d0b2a37ec0a18d4b182637b41bf8f631e0e1ecc28281790a65323626784d709a634ac70180311cd92e1e27c8e048de7173477445958286352c6098cdf1a5605d400d8c8d006e16540328d8f031e1bca2cac595031e363a2cacd8f0b2a1bce3798dec8b2b01642e786df1c9a37b4609801b0b2a133c2758b8699bf0164276818d1b1e315e2e78ea0970f3c646d64601855a180411e4b859e0e017a3dcc02f0661050e0a18d8e8edf13e4376c031066d1bae13d8cb28ab7135c3dc44c380323ab20c2c1a90559050e02c851f191a304c5c38b8503da06140b9816d02d6004400584c30b9e37ec0bd8d2b04d209940a182ad036a151e2ad81a8898701640f6851f02e605b40288dc102d6304c5c38b850dd6130c2db849705ea1a643b78dfb0a8e13b42758d2b1b5a007413283151e56088405e81ab036e315c03686ed1d091dbe02c81ed0a3e05cc0b6800b02d6304c5c38b8502f634ac132831502863f1411046eb80b207b428f817302da002c0b58c13170e2e143758dfb02f634ac13482651f8d1bae0b985959d4201620c2c0590a3e32342ca8dfb1e8606142e780511b82337c2a3876f0dba3a646e08c13191a00dc7cf833e8a8f304c1ab835f0dd6151a2cac059191a304c2ca876f06fa0dac6ec83a51b811dbe60980370392315c3b78d2b1c030074032476f982605fc0e0802d028e13e478a8dac8b2b304c646803718261b7474c805903da147c0c1816d00a237041b58f1680b3016466f41c9803200dc79a40dd81a60c64113408780ae000202cc1c91826037462b801900b200e403285951a56021c6fd86df1c9a037462b876f1bb23b5c6d680311826380402c81c900721f0c2698e03099e09440a481891b1d3b4e1c08e749cdb062412881488edf1dbc6c74e0580620cd23b7c6dd04d63a6439585951a56304c01c81c901ba315c02c8e011c0a323472c806d017e03fc6e08d4b1cda14940bf876f02d9381636e8e99039238040438dfb09fe0e9c1a08dc08b2b304c01c81c901ba315c70080871bf613fc02c84d70f8637642ca8dc11e4201640e48c1301ba315c01c801900c91f0e00c84ff018a16fc3dcc7c300c5165660980dd18ae16540438dfb09ae304c01c81c901ba315c00c8e0109fe016403186df0dba3c1c394826b0f66317429881ab1b1e16e470283a7191a01b405281d901be1ee20e4cc13010e07246fd4e6d810e37ec7008c1300a2013c6a58f3f1919165605f859481bb021c6fd8c1301ba07261bf8dec826304c409a40dd9826037401c8cde81bb021c6fd81c91a56135c7368e0109fe016460980650dbe1b7478387290e561ecc62e8531035616e42df8d8f1bb2381406e8f5f1a960c547694f5f810e37ec6098f7f03b21ee618a8224839339b402c8c130f72323401b80650f7232340e48d8e8f73033401687b88393304c01b802d010e37ec70086dd0e5607246a58f3f83c23dfa78fc38100dd3b4e0c1822883932e1c5c2817f039139b66098c59803632ba3dccecf0382363a2fbc4ff0bed021e0438d8e8ecb3b4c38f472589d60e1c03746e1875e1d92111c7790dc107a6274854281ff142c00c80bf03d1021e0c78059010e315c60980ff1bb2088c6f6837b0e4a13ac7008fc11b82145c7dc85468e4b37646098dad06e222da07fc0ff1bd90c461af834081ff304c1888c13010e315c00c872500b203fc6d684eb18b213f428b8f3f1b8103fe609808718ae006439280590f7203fc69584e3010e1b0462b422381fe34ac73682231bb139b61ab8c13010e315c00c872500b2380406280630dbe39347428e6d1b593a16271832084470d5c07f8d2b010e315c3928e01070e0e146d68dc109c6142476987630d8103fe609808718ae006402c822301fe13f428b8dc10e4a3cfc60940ff89da03fc6ec85e70a8e03fc6ec82231826021c62b80190e4a016470083851b82142479f40ff81fe13b4609808718ae016406287fb04361512736c3831b820c36284830c98b3179c1c38546861b00640628eac844713b418640ff89da304c0438c570032051c00582231a960c3407f422389da051c0188e010a1636b40438c570e4a01646098c590dba1cac0ad81d903c232341118dd9018a389606987fa8447179c06b822298b3304c00c806500be0dc41af80bf1bb216546e04725982600ec01b8d4b04de3232379cc1306230c341ba86ea810f32bc66f8c130036021c6f641318e4a03ca043cc130072021c09885e700b2380462c854b1b820d5c28480651d521dfa098ce01030a352c2858c130076062c695801d010e0164188815b03c232341d38dc102623c8a188cc13003a1ccc783806506ae37b41ba8dad038b00bc746413198263e9c1af802f1b59021e0c783131bb21bcc7008c13170e2e1404381c1038a34ac00e81311a96146413786e5191a37040618fb48263) (ReplayFast.packedGroup 6 0x171c80ec087009e05ba80dc475058619ba80cce1b0609404e57b836b15d52cce59981092026405e1ec812aa0270f6c599501186ee0dfc58a4fcb80a23f2a5b8cab102f62dc2521ca43202202fc06089f0a02327340618a209487274450780c514852cce2e390108b93042409545c7966617242e285c708b6114c08484b501c204aa599c5c90812021c2e185c7009e01344f2901507222ccc80987f8a02b2afc0bc8af6a027171c8078086a023119422d83bca01f02ac070500d93da0d9c4fa500b941639c60848e70a0131eb40795007882a077a802c01b142510260438a1b081228ec05f89e4881300d4027804d13ca2bac55f8a7d00321444579836900f610240728a5aa007175c2a25001854e0a74086810901760ed40fd4fff964229b43c08fe917153ece01c83cf044601823a3c4890e8d29963c08f5b14c93d563d2815a9e6f007400c8a149d5700f47558d1a8e031b7c02f416f88ca116c1db40879fda2bcc0b78af71436224422d84611f662afc3808b0714fa10a4043835706ce1eac5754087882e021c4f28b85021604340bd8a991cf62b9c52d85951c823cda043cb85010e3d1a380cb85002e148c4f2837f1eaa2b9c3808a7c9fef1f645734fb39f660dfc4f24fb39f6614145c28a1b0a66021e00b87b31e0e021c4f24fb382f227927aaced502e606040438a990dbe39343948f25064604d458183f1047e13bc32c470180720dfc5c2801708b60a740188a9914b605ec0728f650dbe3c1c38087290f6604d41228b031e8e2c1c2ff826d1eaa3c6c32985530d353d1e2808532970b135426b8ae700622a6247cc03914f905be085810d002a224450d82a7053a005c0b78ae711f205cc4f28af306ea3d1c7fb85130a32145c28a8abf03f62bac583803b170a3ecc68d4ff78bb23cea7a3c8f902e622447a38f7389ce238647085449e8f119422d85130a2e0eda704c03d06ea1b7c36e8e4d1d323d6c7a38b030bfe2c1a47cc16f15ce2bcc4f28375002e286c52d80870dbe3934797416f9122286c15382950062073454c89e514b605bc47c4b85821a042405e80bf017628ea47cc9e5002e2bcc5c288f90a32145c28a8abf15d62c1c20981de970b27942738357070e0e0c5778aeb1f823dcc57f48f989ce2c2c2eb854291c3175c585416f88b611840b98175157e3b5428c816f160e29f412a803915e610a420b8f831de61dcc68d8aeb07061ea2448c2a7052a074c7f68afb1436382457389e500622a6400b82a7053a2bcc448836906f60dfc5758aef15ee0e9c28b8e5f147600dc05f8b8502e605d40b68abe9123279452d8af300622a640d6801708b611847fa817302f605d44488af7157e3b5428c8b07085229f40b7841711f203c413b88e09feb3fd468b489193ca00c454c845308c20ca4201889102f605d457b8abf0a323c12704ca1b15f63fb400b845308c20c6c26d8ff713ca296c579840106ea16541fa876d0dce020c0438061105605cc01e803b006e2bac55f8e0914753fde14a82a703a6296c18d845308c23fdc5794ffd86ea2bca7fdc03900bd3fe61ab80009fef10041fa88f0970b345c5c287269feb1c9c783808696673fd4597837b16653fd61b28369168d27a64f4803113b91f1e3ba87c69fe7120c7e94ff180723e0a7f7c2d906093fb6085810d00293fae2f485e514420df4513478388f60b343c14fe984a20512414c43710513f9e27884ef07fd3f962368e048eb30c143a5c74b0eb13f8e33485598ab2119a7f0c4810cc211bc3a241a3834607fa7efc5750ade13327eec61d0c4613324bac47f090225d27edc46f1f913f662378fc90f0e12927ebc46f1f921e1c25346fd8952032437e87a29fab117422b84289fa7046438ac71509493f463f28e1905ce3e7c08c8589012e0f027e7c3e51f9b12441a384269f930afc04181129f8f0bb417d86b89f8b02ac1a983ba9f7f13042638ceb8b0a17ba100cbbd1a4a05e467541fd84020a6c0fe4fbd815e16ac10a81fe9f771a942d482f90d353ee61818e119c221a227dbc3ed01d13ed61648e4e9f4f11342144169809a05a27d1ce4b07753e7e17384890d153e2e24986d09eeb13cc0a341db9c9e13bc0ed85809e6313247984e6b812e39aa123c613048d3d7e1ed85ab015e0ef203bc39b015201da7a1c6450c963cd62bb857109993cae16d86889e470af4309866c9b8311e4167848f0d420bd472786990d3615cc6e04ea981163aa2768c19d041202bc2da82f903fd3ac62c6868a9d53022400a46fb8df619b2702c3031c5219ba701c4790cfd091e15e82470cd937ee0b58cb30b620eea6f6c51f02d537667c487709b83146c3404dad87d203a2699c1751a65363e1f284269a970d442664d2b8af2393a3a3c2e70d12385c08c42478e8e091a66fc2530542073a65bc3e507fd323631e868898b313dc0a24c13839a06842be4bc589da05125d8c6f90e352eb66098bb10092011c5d64bb198262f140228bb0982700e401d803d196d077e01d83690a2201947548342828713ac7ba40599826316402c8143076a370460983ab1bb20d946c78cdf028609bc6a58c8d03be016460983b51e463702646c059028632346094cdf828601646098cdf191b00f46464cdf828601646468c1318b2304c6fd836b0a063c8466f4171809a05c266fc1df00ca304a3a0c4d7003a1b7c36e87290e56)))) (q (q (ReplayFast.packedGroup 6 0x25c05e8a430626402a047c00b00a2023c4f6900d139a140c7c689d4800f1bbc448810b000e002c02688930ec202f405f808f144d1d86377889102162d6c0038051166e10541b48aa9003a00e47b4400782e61bbc448810b155200745ad803908b6118476a8b7908521d8400386dd00c20d5c1b487ab166d001e20b803902e63a64135805b1a362cdc7e58e4b03b207ac12a8893000e04123b0c6ef1122042c05e85cf112602fc51381c70121042e0bd8aa70dde1d841bf817308ca116c230810b001600bc76a87c9142a10a45b889dd153e3f2c3d581eb07020ef24eecfc11f86000c51a80d781ae173a085c03902f62a9c3778a5500360dfc232810b08b6114c230810d0e820054716804d0a06224c3bf87770dce018405e80bf011e28523b0c17b154e1bbc54e8a5506fe05ec0b9846508b6114c230876107ea1d8c3b48e990f1a277455b8ed50e12014402681ed1c5a224c72c8b7093bb0dfc21e841714ed272e2ef8f26811f0434047482f95b205d455847c3957605d457146ef905e1f0c4fc46cb8d961bba449ca4702f628d2448ca8502f629da417c82f15a205d4554482f82f205ec54a47c393c205dc4ee45cf821a04240f580ba8b2f13cc0e5814686870a5422985830b0213bc33f41b383863dd2098c4e1048a04c2051cafb01462d3c06f83131ce22e220d7c7a5026505fe0178ec2829b0a9c14a810d011a024401681ce828700f43b18e990621028e4fe88930686028c515802f0b2e1d0456a89fd035e2bec0bf8a4b006e030c0a68aad003a272c03181ef03662dfc5b6851d0b9e063c0a1474182160434028801486870d0c2cbc17f08b611941e183b8868705345568b1d09c600ac0bf8a4b068602f44fe8371006e06bc03186df1c9a29ac2ca8b5e835f05cc0bf814d155a0f0c232845b02ea2bec56a8051035d0d0e1e18465163a05fc525814d155a028c51582a7052a116c0488ec30356073c00589fd01860dc401b818b02e605d456a81af8f920ef20c5c4e300563acc099417f829a2ab40518a2b021a042457d80cf012206ac0c5804f02fe02ec58e81d903e207ac01584e316fe2b5428589fd02ea00ec7aa81328317028c5158afb019e053455683c3031627f40268ad502ea2cec4fe814d155a0074544900716bd062e232845b021a042405d81f1076d05fe0518a2b005e042c086804f0029055e04b83b8829b028c515814d03822bea0a6c02d021a024a051c3c300f2028c5258597105e053456a804d112205fc3e8414d93fa05342cb80a31496062c0b98f9709da2bec0d7804f16763f040ab41af8b2e13b40518a4b00f20f0c232845b021a04240698313017606bc0f883b70a2e15120c5c59713fa03140518a4b00f21d045b683431122062c7124343803200ec03186dd1d321cac084804f16762a242888e270686063407e88508e8327f406280190076018c36f8e4d0b2e028c52583c3021604342948ed7163a39ec73a804f0721165e4fe8019018a028c4e58aad0b2e2db41be817b09ae285c56a803b0f861d040314a178146292c03c810d0212013444881eb1ecd1f460f5804d0f92407a2cbc0a3149601e42cb8ad504de01340434597955a165c58e882f13fa05d43e8482f912627f23e8c9fd007613ac00c80c50146292c03c80630dba3a643e88333104a002c06988908fa30e0c6878b3a8b2f27f400c80c50146292c1b88e8515f61db413786e715aa00ec0ba80628ab720bc3fd40a393fa025c1e1846500f2116c051855b010e01441dc455b8146025c1e1846508b60ef40c180970786119422d81ed1f960ee2051c019006e03040368ad51512028c7cb817515f62ab42768a6b0b2e039429a40a39126072475a806d018200dc56a87d116fe2a2400c81c90dbe1b747268e990146343c59d8afb0ab63be450b8b6c8ab7076400c825504be016450b8b6d1dae2c745108aad0ab616e47998b889443114c230803109f21dbc7368402942f14742e7818f0286151458e84cf0641224e1bd8b5e8fa3078428587d08b2f05cc0f0815798ae2dfa051c26b0e56055c05180f50d79156e0ba837d0a0a156a0d7cb33054e0a540d7808703a601345878aee835f2cbc0ec81eb035e288456490170bca2d2c5a389f106fe006401d81791dfa3dfa0d7c1af0bca405a0d7cb2f03d6085410581f103b2025c59985b90bd63b940278a17035e27344fc89e113fa20bc282817700fe3fb450089e90a9e3a5c71a8596905f020c44941af966627344fe81091002207c3f981af05b20c143aa8e190232120c244882f0d4a20da50bcb33142e031480e4a178b7228ac5168a171fd6289c285803b1efe3abc810501d8212207c3f982d902560ad418286a50eba20dc38e8fa9891204627cbcad502f22db2772cb2f03e205ba597cb33054e0a547cb8b2f1f52074a597cf97076a1cec59985b9203a2d3c4f88b2f1dca173c5774ee5959214445a5836b1dca408280ecf970e762ccc5878fa98ba6405a587c087009e286c4f28087001640745878afb035a2a647d48fa1202a0e3445b501d93ca021c0058afb157e408c4498a991f5240527cbd01d021a04247cb816ea04706b40ba8892a04313440bc8530961f0d5c1be837106ca2cdc7468b0ea03f119422d8fcb076d2cce2e385e10bbe2ccc80bc45b08a6042406984b50255171e59981090b8e035480b45c79666) (q (ReplayFast.packedGroup 6 0x62c579801f15d600f422d8461010e10240318eab0dba3824583872b1d3214543cf8545157e058c213865681bf0e1c3ec40d186ae0d7c7fb4001811e028c0008af306f60dd4577850d15cd000657980d1009e28ec047874114fa2afc01d80070212037c2048a1b0002006403680ff0dbe2bfc1d280e106a60d2c4138eeb0fe1037e068808f0e82013c55f803b006a145c051800705463d640328ae70dbe1b74726872b1e4a07245818aff0b860d2c0f440d19fda023e0058087005e2b9c7fe8035014607ec0688aeb0016021c00b8035000e028c0478abf15de037c57f81ef038e28ea06fc517054e0a7406f83b503f1034600580a3006a001c01e81fb157e034428980df03b205ba068cabf06722bfc0688793147507ee28c81871ee505be28887da81a30a9c14e81fb010e0434084816f01a202ea0e3c0cd2001037e273829508a6154c2e184cd0b6e037c2be408f8a2e139c2ec83850a8500d60518035011e0d5c3da834e811f2bdc01a81c7011e0d0c0518ae715de13c478f418b9d86024c05e81ab0396062a1a1c343000e2afc01d859714b5062e0c58a988687071c0478343074a2bba1a1c2a7053a0d0c0ff86eb1f950d0e19c8e5c811f00d40e38343011e00bc0038ae714b6130c51d80370b2f2a9457944c3819a001c1da8aff09fe16fc55187b10e52165c048408f838e1d041a18035000e04340498ec3035602f40478c5d0e4e3c1c031803b006e033451b408f814604340474343806a0a8c05141c7806a028c0e38553000e028c0868aeb007a140c26182a300c61b7c7838e4d0e521ecc2cb8093005e2e145738a5b0a620c8c3c085b907e22c0c73f83428b2f001c05181ab0396317454c42a3821a0a8a261c03d021a02f426180170119130e05e810d011a02f426141c7806a071c05e8aeb007a3b0c00b84c38a06001c0168a99012206ac3b28c5c838f00d400380a3021a071c151c017003a023e54c81cb012500d60438035009a2afc047901315ee0a8c2828409000e3ab457542a38032286a01ac08f006a2baa06fc0df09be1a0206fc45b053a0a8c23086090ce21a6201ac087006a10240038af706d6140c261850306d6001c5078f2101bd137e2a9868f0b8a16da0e3d01315d62bdc57f84ff1d59023e047808700a2071c027800b000e028c1d2850d09be2afa286c3810fb1137e57f8f37010e00d420481c90e663c1c031834f95ee0ddc57341c98a16056c0f08a3a838f021c0278051006a001c04783a51da62bfc5738abf14762bdc50d837701fd037e03181c92009023e14e8087009e0a9c02881f9000e028c55f8a3b15ee286c53e8aef0a0a00641be81ef03922bfc36f86dd1e0e154c28e8e4d0e561ecc76b8f1315ce2c1c78d8b0309a614c42dc85b70d1e2c2a003c0a302e6001c04789e5202a071c085808700a2037a0e3caf702f62a6206fc9e5011e05cc8098aeb15ee23e40bd850315320d0408587770812286c373801900c1023e06f851502e6139c047810b010e002c0a4845b053a11847a08f111d1e06cc2e3869b04ea19541a7842681bf037c14e845b0a261a74047817309ce042c043800b02920944230851708a6100c58585d70a960c5c35c876f09660e2a085c02d0b2d023e085808e8367139c801410b8a32037e273817311c1023e55f8a9902ea2792003c0a3011e001a06cc67101af0c54359408f81ae036408587c301be116c0e38517011e162423283b70bb60a7422d80df011e162434e81b2838f176c27381730a89042e2ed84e702e6070c08541b389660c5435c410b8216051626385808217139c2ed8544811f05cc7a080d901ae139c0b9882f16c62e3c0d981c3011e29b400b814516423fa411f83751716042c7ff40df82e6139c2ed8f1081b305cc27385db01b1035e2ed84e702e6035c06cc5190a89035e2ed84e713b2275407289f513c20114294817308b60a74151846102123c442148273140e143c12f8417020a219c383870b06261ccc4a5815f056a0b6418081d90eb6089c39b80d301b205f44e889cd004e263a047c0310365001e0518173000e04b427981b303863fa400b8031028a08fc04780d713d227e44fa89d509aa0dcc78c87691ca634544ec40d781be035c542817914f1037e5ad81791599035e06b8a6716ea2c6426f850c81af05e48088a5715ba071c561408f8146001c27981730386051411f8fe9036600c400b800b005a04b422d846101ae3b54214808f0b9e037c5238a451466293451f9011038f071c7ad45cf950a29fc5298a83151e2a3426a859507ea17e47a440df806e037c5ad8b15144a2d9c80880bf1f02299206fc0df082e2de45948a7309aa14362ca81c79caa345206fc1c714e6037c51841c7806e101408481c714ce29c452f8a13202214047ad83f30c8201b43b6887b01ea1b320e3c0df144e28bc50e90111eb6042e2fc86ca81bf00dc05f806d1f0a2c6459290110a1a318c030408f802e27a44fa89d5139a27644e88d1501ca01b401f87ac800f05cc232845b0dde001c4fc810b01ae023c0e387c901be0ef20e3c6ef000e27e4085808f02e6035c02880df1ea5023e0b989d901ae274401f89f5011e05cc4fa89d908b6118476a87c9140e10a4500841714160c4c2ef8e71107e16fc4f840d78fa2013406b410b817a042c4e8804d0b9d042e05e81730216071c4e58a0a8217) (ReplayFast.packedGroup 6 0x67462b87e90e2e29c23acc4911e39098e3ac826298f313ac2024c63857611cc0788110848f11d4078824698af0b0c23a87110fba315a538c2e714e1272e16f89ca98af0c3471d866e80230044005808c984f00c47d24c1b9a6a05a463f4bcf89d218aa3a4c1d3039e18660168fac8c2b1d243aa44bb8c3212ec30a4bb187820d1c1f04b8f9906310c05f8bf897171224173811697130b34312847b0d052e161738fa896ff38c43754b798a8e13325bac34d07212dc61a38ab189222ac25b6c589012e07f25b3cfa303f92d8e26584c70cad289e2918656816702cc5134aef87323cf22bfc4f30afd07fe3f28b0f0cc20b7c70c87e51f52096c04b8095032607fa513c1fd0346059400a425b85c21224393825b022d151e3338a2680e701cc2a34aeb95d62bbc05f80c3186121ee2a0887a96bf09fc0954b4f877a0eec1cc8d4a967718d421749d1808e0d12118c23113a1031e5d880c68e931f9439342dd85b60c1a145c2dd0fca1d241458094966f14843294b338a46194a185c08306152c961778b24830b2804156407588c601d41cc8184965f13bc27485ea9653117c2288400964b1a9c5334ae78a262b9a58ecb1d19f234cc5ec4b1d963a05e40bd8ce49643198c16589ed039e114c128868295e72f8469b81751a050926165824915e52c765db817717852c6619b876f005e073228fc51f0b6d2c5624b869b0d3216b44ec4b0f8b123e7a585c2c31c552c1e1a483ba96073cd4523ca4709992bfe35d8ce695f70ed42154af7829e2f0a579c1bb05591a4632b86911b1d2bbe5d28c1b018a31e2575cba5173203045ea4ae78a2a1a72571c34715bb12441db4aa995522f3a56cc491146d2b56291804d02d91a5e2a28ea10a2a1a5a568c5150ca52b361f7846686170c3418580c689bf0fdc26f4ac9890e0b9c37780fd1de128961718a249587293411982ac957f0684523411d8932293408e468d8c6a1a3255dcc3317ae02fc63d4a258b1a289470b8f9e8d0f0fdc33642f78416067417b8686956f124417a864d15392ac63e98426955b1c14659842a95532f040bb8c0e9487290c6824aa79d72185a552c49b05f6292a551c2a104a52a7e326869c953b169c34e4a99833a0b342bc820b0d0609440e74a958eaa0a1a343c5ab1cc115b63ab85698e22044225cc56d097215a2145c28b0d0d2a3e1a4838a883f0f8c07e841e834b06945234a8d88ba109a51bca37084d2a261cc85ad0ab92a161a3838a9507121c7104a7f85360752533c5a714cd29f61298e75080929e6017840094ef0d1c1dd4a73846636b2538cf9f1cd63ea2536c66903420ab2512c48914491b5636a80ca94d73e747154a67892e1a6a38dc6d30e35293605a8a4c86030c0470d811685170a2c0ee8260816f0b8c08c40b3816e02ca532c3b507560e2252fc1691bf5294e79a8a530999296e0ea85df0399295e724856694ab1b3c0954a538a7617ba204c001081205362af814c949b02c400a4a4b9cc601340e54609846a1822365c6cb0f01291e1cc855c948b08cc00a4a438c16094a4ecc64b13b11b5636a875c947f180c32b4a3b8e220c3251bc45d076d28d605c812a94670a0410f4a318a42195a517ce31050d28b62d3849705ea3d0c34e4a2b866e0e4a513c2350559289604e811894430c9c31384fa943b13142608656943708d41294a1791c2094a391c7bb0e45285615681a1099927b616589ec942700bc19b4a0f8c061332503c4970d29280603981a893fb04f40e849ed839e27a612482ac93c3126c17d869c93bb09240ea49d98c8a13324eac2d90231274617982ac939b00b47ca49cb81fa263e2438116929711d47e448f98f260e4a470c2a103a9224e0e881d5033a089a448c59d0b46133243dc3d50be5219e24883bc8b4b06740e7459f8b3e1694266402586b200923a6c6610e991436246850c82df0dfc0b740d186c6034201ac4e1006903662ef80d8907f1414810482f856e3f92011c0231fe9209e1b98aa48dcb1494372405586e601523f8c2e51d61058e27f81628fb7134c7a340df89c2037a188c03d06211f4600d8ffa8f870dfc7b147ad86ca3f023d5c03b1e7d00a60148f188e4f122439346ef85c21bba186c2c306191e7e27b8fe888e311c4791479586ea3d6a3c0c0290f011b3e24c86ce8f2700c47d0476580a21eaa0a5c03102951d863f284890e4e18d4214474189660f82393c2e70d111bbe2428c8c8dd70acc18046df88e63f22367c2f701720472366c52108420d522fbc4810949173e05681ca8b8f11fc23784a4883f107c08b459782322ec4065450d87b20ef422784b489bf01b40109008898712941c3cc690d110e1624d82fb0d310d3e65c84a68687169c673430d88ea044a151c3d9096907ee36c811883970bec74141c985aa0c020e3c01f09aa1e520c5c03b1efd05be26a8f451eb5058e2688c2681ff2e9463e817918e9037e122813481a301242fb400180022792003c4e3000d023e024816e800f00ac00340358f02091436740078642391c099400181be2bbc051808f00022bac0688035000e2bcc07f80870812286c00c830d1d562bfc58385131616119422d84df016e0ee207fc0a3011e000457580d1007a001c08682a301263b0c0d581cb017a2a6403186df0e523e3c09940df8146023c0008aeb01a200f401a84e7000e04342ec80df15ce))) (q (q (ReplayFast.packedGroup 6 0x1866bf8d7d1a6235445eb854f0a16007c01d8f7b00c1038e35380e303963a1a073c9e91c95038e0db83a1074e1a7c2f185dd0bd20f541e186a70b4e16e473882811d721a1407180791d8a00bc6c0834081c7127409589e1017202d47be866508fa125c2338603022a025c75c868501ce0b2c0e881d30ede04fc09e81a1175a27643148a4d141e038c1f684fd06823bf43e282870daa1d7412b822f0ea6129c23f81010e0e3bcc72687730f2a0d146a640e7893a04ac4f080b9016a3df433282fb1d721a140738833012e2c7437b889681cf02e43b78eb906823bf415a87091066045404b823f04a209dc12682870daa2eb40c98a010eaa1d745b187530816129c223825701ce02542c9c2d705aa243212bcc9d183635646c48179104d039e073822f997a331c7158cc481cf17ec07381010e0e3934117879504ae34b21a0cd7f1aa2330c6be8d7b1ac213fc2a7804706ba0d043e38592836f06dc24e86a7039604aa4f4cab70ec91c562418715022d06de353849d036e04aa468c43511a1093612689e890ff3be477e4249850e1d743a9887f08fe12920dbc2490bca177c34f86a71de20a047ac80b905f6199410f81b5036e0cc419784f51ea906de33284970b4e0bec05c8f5913c21a142dc827714be02e410f81b502120edc22e8e07084e28740db86f1149906de10f8eb9047e005c0198079036e08d478084cd09fa36045618bbb1792135c09a871f0e521efc3d885310ff6372c7bb8dc88ff70f1c3fd4bc9800634846838ce91a1613540684bbb9b8e34746018ca71b463b4c6f24ac395862eec0bb817b17912eee5dd817919d12b0e68e8c0302ea34fa0dac109059606d409e8ac29eb302e414085a7092e0edc22e89e1043e0e2413b8f590bfe13d43144f598ede3d5419b842714393d56165802f142d3bc62d389e10d3e125c3328521075e02d4084849d08fa1b8457b860306aa3b6613b8ed89d67169c24b8ab705ea0d54325869c86170b2c1854d819dfa0a1c3ab8c9b8e22294e15a8112806b3c8c01a41d78a16075a525c03511c628de706828691c73acc4b840359a6236045eb8d51193633dc0ba803484931a9c743849d0d3e11f424b85a70cca04244f08a3705960924324864315ee3cd470385ef099a0c2e27684e919bd09260848a370616125c13b80b90b4e278424e869f08fa2d8c50e88e305f619940848a4b13c21a9c50e82cb05023a3c2f78f6f0492094c1508ef11dfa294a778ca530f8a073403c809711661b4a529cf19163a22da51bc30b092e09dc2d389e10212127434f847d0cca294c51b8af788421b82529c2fb13c22d8c50e85850bde2b9c14085488617169c4f08277092e12741858af7068e19243218e0714a52bde08485a713c21a7c23e849716c6287447182cb0b4e278417d849715ee195c5738ef095ef08d42ff838b0ede094a471c3af1ca90c2e2d3849706160d1c5468ae28617125c13b80b90b4e2784084849d0d3e11f43328b63143a16142f785390cae180c37089e116c6280408482fb0d3e28742c285ef0a72195c2a385411496025c048824d07160cdc00b87ad0f8a3d547a480c517b62edc185855b15ee06b4471430b92420c2c46c4f49998234bc5ea8d5f1e92000a7aacc29185e2e646128c211e9305d480347ad9ac235fc6b68c330f5a2f5a7a1c3e51e7a0e7c21346d3850e2c743ad86d30ff93d0673a8251080931f658e88c694631a742a38a3098eb0f1c4c24c5f948a0ab262dcc7b1e46326c6bf8bd71a6235b400d81ee81ff317c63a8c5b18ee2e9407f8c7d008a209a79fc7c5068e20a641488388f8b12743e24f3783c235fa799c44f076d1bee15b86fa9d633ac47f94f2790fe10c443e4eb19d620b8c16f89089e4735b45eb83711aa138a671486ea9e431d5470c88750906046278fcd7d186606b467b4f199af62f5c1b58d609e23120c7104efd92de10dc4b14ef9850e1d5470c89d510e93bc676c83af07213bae1718ff29dcb0f1c48b4ed987aa2b8c51883b69da70dc401a4ec38f461b5c1434eb988da11ac4cf4eb585b2046454ace1915293ace218896e93ab120c4ea4eb189060b647e94ead88ba0f02755ca73149922ce1e389828dab1b54143488f91660b044474a718fca38640ce820905e229c2751c47b1cce19fa742cea10a263b62132c2ad04ca07e2315c4f70c553a0e19984049cff0eac6bc426385aa098a34bc4ed0d2d283e50784669cdb13dc2664e6b8c0a08f2731c351085539860bb8bfa8b2f0b94244809d0b2d34de0f08d368ed712443b041598ed60562145c6610515397615883069cb30fac2334e558a423a8a5d8c19505721b6a3a5c4911762219a130c22b05aa07243a582609ca713d43174e4989e615f2723c5730af6276271dc497099a27642d8869c9c6b193478e4e3185763e72303c60707da08f263fc20705d60b1c63f4c938896324a0b0c20502c20bc471f4e2d9a961a2a715c4ff02dd3896333823b0559385e009800f011904ce70c87e514e1041e15882dc82071ca40994005820e00140814e09868e0e426fdc71118c51c4e631871308e107d638881f49a970b0c7094d358c1a3e22699c3ab1e9d3456282815c840738643f28b851f3e025c2c482029a1f17fc3294a9f85ea2a7a646c5170999320e34f8342836309040d841f58eae0b72039c1f500e50526276814898ff) (ReplayFast.packedGroup 6 0x2bc02680ad012e157c7a0846f072a0ad458e88b0872b2c7445882870eaa1d5c70c87dd0cde2754443424f80c2169c07183db015e013405480ad092e00d434f86a70bca175c1f783b708ba113c0c9824f0a922b9c147829b05a6073c1ca844794f2024a1cac24f012e1eb420084030666182c00b846f1e92127c1ca83fd90de1bec44343ef8a2e3e1c2a486270809018607183db00c20e4429c80350b4e038c1ed849700c20edc0c9844f08ba381c1f1c4030c3e13321cac34b0231018607180a901560f6c01a806107260ca4539801480c300d42eb853b0b4e01821a5ce190eaa25ac1a0c2b51fdd01867c384050c3e0d2424b827700c21a7414d8a4681c71a9c24e80e30255093e73a84008377187c68c404d809a0fba0d4c7930801064e227845d0c4e13ac1ff416d801a002c05d40e381c6072a073c55b0df9038e07185e90bc6177401a869f0d4e169c4f086cf016a3df41d383d50786039c73a8c7c81cf169c4f086cf016a3df417d84970cca1a142dc80970212101413b8f410496093c30582ad0682363c5b18a0103a201e40dd8435163a1b4c45740e38396169c24b86a70d3e00d407180e7076e1174703816d016a02e41f7809705f629cc0d48e7503260b2c13b811d005e296c15082530c16109c1a588bf0ff62344264434b958606ec21a884112e20f1c02e86d483770d2c1ca8963056a06ea1cac46d130906ee48581bb199a11fc4c8434b894226144b081bb92161bea0c9c21f032613c42f741a9876e113c22e84008327087c67540e78b4e05b405a80b907de278417d81090cca14840c9835508d2190c7a080e707fa3aac19684cd035215c47aa41a9843e17bc58e855f11620a1c3ab87dd056a19bc46440e794e6042420286270496039c0488033023905b624b82fb15ce15243138c7881c7038c01a40e785962852071c5a713c209dc071839306523aaa071c5a7092e14e403083b70d221174227861f080501861a38f871dee101201ac2810b4e125c07183db02da0ef41cc839b006a085410d81a90bca01841dd80e708ca11741ca869f0d4e09dc2e78339092e06ea124c2b50df618b443b41bb83760924160c983051310dc4ce4249958622ac75c82b50a4d06ee332824d05a61a4c21481bb0c063bf20ddceb9051209244378483094a1e6470c841e806b05b403085a701c60f6c1dd80e7092e0ef41cd839908ca1a7c35380e1037617bc2af8e77021600d4160869d05a60d2c77e8b1d105e23521a5cac318b50b062bb869f0d26148422340358b4e17bc0858e7700f2039c2c2809309de00d20ddc0790bae39e428b854909da13a41858093006b005c01a8efd056a3ae451b40618b4e038c1ed816d00c208742a0882701c101862d380e307b605b41dd83470696125c34f86a70376319434e89e107de0b4c17a80610bca086c2fd428985120ad443784830e2a12943cc8e190f0a1d3c1f188e5058225ca1f1c41907c517ee1c9876f10fe238c15a85fb060d21fe561887f056a223a43fceb90a4d018607183db02da03842d38061104f17bc0db839280c3038c1ed816d01c201e42d3849703761a7416983bb069631941f7834706ae1a7c75c80bd0d4e175c7c3806111c6107615a82af9c1a0c1a030c6850b7201820ddc0e30b4e0f6c0b683bb092e0ef41cd839908ca1a7c35386930376179410a821b055d0f8e20e89cb07c6252220fc94d139625c2157c1a906960fbc31a8347092e0e4c3b7827714620abc08f8eb9083e1f1e4718603850e17ee3aa8e191e4e12ac4d180fd0862256a20fcac3049221bc44d88af115a229424182e3083d092631682488a4f215431688b083771a4c07183db02da1a7c35380e100f2169c1dd834706962c1c1ab8497077a0e6c2328eb904ee2d9c52f8657046a17fc0dd8253055e0b2c0498017005e292a0b6c28102d913266d88dc706d62fe21f7c49714be3df417a869c82db038c069816c83271994759819284af0b2c66f41bb805a024c00a82cb037238920c9c6e10a422bdc51f416d81c60f6c2d3816d0bde064c73b80a9015602bc05684970d3e1a9c06683ef076e381c22e82570b0a28b452f81ba84af13cc12b41bb8b4e038c1ed84970d4e1a7c05680af015602a40b68193019a0fbc1db845d1c0e17bc2af80010cca161416585fb0992149c314869303762a8c0e641bb859606ec09e8c5e8bf70b2c2af80010d3e111c14d8693039a3cd41288608888f0b2c34e8e511e6a08d42a381bb04a50fbe2d385ef1cee025c0738eb31d7221fc7588d7b1a622f5c7918179109d064e071816d093a064a0dbc4f11425064e1ed869f08fa0e442d385ef0abe000434f84970cca0ebc1a386e1036e1a74147829b072613c419b8b19001e161426583ee82db038c2d383db0d3e1a9c0b68192845f0a641478252832739e405480ab015a025c24e847d092e19940668087045e0edc22e819309da095e01986f10029064e2a48ae705a61eb40c98efc845f145c3d486e10a920fb42768033002905b607185a707b61a9c29c853b02da02b404b80cd092e0edc22e8e07099a095c11787ac84af190c777422f91c60a1c79082d91e4d05b61a38f87075e038c05780ab0a7205b41ab85d7015a025c24e869f08fa125c2d380bd0d4e199434285b9019a021c37081b70d3a0b4c030819311c506de2d384970c063b620c9cf211d35)) (q (ReplayFast.packedGroup 6 0x2c74185889711ae3bf415f853b890214e616d8ccc81970b3424c8683089e0f0411f8f4f0532094c3c9830b1e7e032c07f806d017e08ca0dec49d006a1ad4166800709320ef41dd85ef089e0e6428b81bc87c735b45eb8d7b1a6205e41f1430b83fa35fc5eb8d511af631ec698837703c205e444e423397862ebc5d38bd100823e120c9cec30951046e24e830a800f0c5c003407385961dbc0e78ec70536064a003c49d0256046c03980070ba616742d185c5006a127435a8b211fba0a8424e86b505961a0c12b844d027a03a45264073800e171401a849d00e62e241194073893a0c5c039812a81632c741268af900eb279c0bc8ac080e7046c0848317000e01cc2e985a3076a17442e58589006a127435a8ecd059a02c4126854708de05c4329819108560e4403a8b1d116209241f182db0e99149e22c8463076d130e0da84a182421ad2003c49d000e0c2a234c2e711410c2e18b812a837708d40dd423186ee366a058c1090461001e0038035093a0c5c05886b5036b15e45c440b1862e02e40038097006a1274140827714e61ad410f8169171218942eb8405149a0ca43c98b1d0ffa225c1f1804d88de1bda003c317093a04ac24e804d006a1ad42bc830b0932046c2f48ecd036a0b2c237820b042e179433581ab000e025c2dc827702d20ff477e82870eb61d7437c8753016222cc06484a700f2120452d824905420e541298a4d0c460cbc01940b181621f1479f8a8c87fb2b0c45b87fb1b8e000c6e58bf91b92134400e8c5d0a9e1c8c2b2430b893a04ac1fe849d009a11bc05c80350d6a15e4003828104ee05a418585ef074e11a477e82870eae1d743888753094e12041248395149a04f40e8807914a511a625487a30dae2f5c6988f191af60a1c0bc88a886170a0424e80350d6a15e416585e30616152428b81a90d06094476380171e9235b21fec007069d0fbe15b82dc875313cc2c2439587da1bc2125c2d70dd5039e0298100819730d461c8c2d173238ac61d404d85020132058cf3f15ba1f12026c007009a0e9c2f185dd075217a41e18035093a02c433182cd0d5639c4237812b0172046c0658efd04ee0a1c3ae8753094e12041248427085611341f586530d06131c12581848197025c25487a30dae0e54254879d0df2039c06586f700ba23aa1cac2871e322072058c49d07dd01361fe86ab093a01341fe86ab059a198c003849d072a17bc2af856f1cee0004048812b017202c405a811b140209340198c5e872b1aac04b8035072a3bf42378091050e1d743a98829116611a42ad8c3088d322cc36a84a700ba12044c343959cf202441ca43fd893a00d41f7c27f0d690f8e3fd88b6876739dc2f743959ada3c8c5eb8c33018a20921a7c8b310650d2e143833589020d3a176c4eb06690b4e31e8970858b386c375407580ea120425287990f461f9436b82c505c21bbc4b586eb11fd0b16240894705b6093e15a8e8a80eb01d441189751fb223a203ac2870eba1d4c252847f134d001e1408006806300c47aa400787aa001c1c8807507aa001c29d8337071509264e18431137901d600383d5072201d409e82cb093a00d400383d5035217942eb8539039e06841244075800e0f541c8849d006a001c1ea81a90bae14e429d8075034a09260ea8233862e1ad203ac1a902da042424c83b71c0e133411a81d50d6a0b14176807483ab0b340decfdd0d0506a62258f32825b223444c88951592212a026ca35043d001e00385e50bbe0d2402783d5006a127402640e38902130a026c31902561ad47668109023602e405882cd043e06d40268c5f148a0684040cfdd04a501361c982cd005e3d540ea81a11fb9001e13f804d07aa00d424e86b5000e17bc2ba8a2a800f127401a86b5068e0f541ab85b90bae3e1c13b86551c96013c76282cd093a04ac0588a45002a03a4226868304a2001c79f87fd19ee34c40ba8bd6800f392c003808117862ebc5d38bd117be097c1fa841712b1020609681bc800f038c0038081186504b609681a9018a35c20decd2f018a30a20d4c12d018a000c0ba8022825b30b46108c1d184a30f412f83f502ea229a026c27f068e0ecc1d783d5006a127435a82cd025a17bc2af85790cee19c4000804d11f2094a096c49d006a1ad41a3834907aa0d5c2dc85290bae3e1c24e812b023602e413b81930caa04b20c9c13d164206840becfdd04ad04b613b8fcb059a005c0488033025a0944341844d01c63cfc47182870eb61cdc0d48193018a05f42ad4193993233046978d77032635d20d4cc21183a30a461e8c3b0327097c20b8efa81c735b46198cc317ae03147d9404d84660a9411a8acc800f34c467b8d5117ae05d40034035850200d434f86a701c601340c985df0bca169c1ed8497042a086c0de85cf077a113c22e81a907763f2c1cc846f04ee100c30586270c3e2d3c26685210d3a0b4c12483fd09060d2c08b824f13821bec4b8424f886a2542124c46f1586092445541bd892e0ef4227845d07322c1c0d48a2107c5064e2d3849701c60f6c02683bd089e11741dd8035037a064c2f784010f6a03820c9c517032615220dec69f006a038c02685a7092e0f6c1de83bb160e1174227824f0bde0e647f3858501c2100c0de861f1605093e7c3840080c31e8c36b828710d9013607180d3006a038c35383db0b4e1a7c030824f0bde) (ReplayFast.packedGroup 6 0x1e5e2e98ae48aff19a4331857e8f0b14743c28796906b19a433185b90b7627fc2bfc1c30afd209e1d28a02904b0ddc78a47fb86ea2d723e3c7c713ee2cd41af8b168f8f1f1c4f5836916211f1e1ad837513dd1eb6578879d86f22bd23cbc3a516251e4e58085bf15e11e16334866709f2133218ec4d907e60c72358c4b30d611cde2818505158d1c2626a84d3164d1c16418856310691bf628285328def16f42a781ad0acd08ce16d846d04651bc62c6874c8cdf0f2c04e866e8da70b6433bc483199919be241846d03f518763ab875d0e221f743a987971a0904de01384e1026d186612886188b5f16bc30e8dbd06ca374230ec36906f636da2d7cc0918020d845fb443d882a10f22b2c5111d75156e74c83448a8f0adc53545398862171a261c2db090a38441f744558906129c6348726883f122c6c743e988aa12d21b7c831078e260217ec3c50796209216ac78709450a9e23b8e2282730b2c09c8a16851b0b2c15089dc84af3f9c2be86691a21093624082b70a7108ce15b8cbf0bed06962d88497076d05f615d811081ff03fc1dd416995aa1592096c2e501c5037e01380de821b16bc0d240cd854e00042af829503a502c60bc828c815b12247e840a985c22422049c2db05ae0b54487408197ce0dbc601406198f63cdc6984031857e044a003c00707b600d424e80610b8a172c2d585a30b3a174c13f82770d6a2e240408093015a02ac05483b505fa0e445908fdd03aa00c422682a1016206e412b40b181623db2049c49d04fe1ad413b80e1023e0bf459081b902f9020603085c5093a00d413f86b50b5616742d180070126025c05683b504fe2e2413b808103aa1134185409380c2171401a85ab0ba616742d185cb000e0f6c070811f093a09fc35a8f4d04ee0bf4066807917120b341408ded1d9a16242378093021a07541268547089a112c764842909862c740b4812d04923c9c47182e70d160acc7094169846612940b4879b193622d2119c4810906215a0b4c855094a31a47cf40cd859a00bc0ea802d1fba114c27d8b78816304f401940718d4e0eda030c00707b600d42ad80710bbe09dc24e86b51712034c08f8c930cde188c30e806100e712445a7406188de1f1c26184a50f461b5c3cc8e1900c20a1c20f407184ee156c003811f006a127435a816905fa3b341ed828100e612447e2839515b20d441a38071015203341d78087002a02c42f78f870a9213b401940b18cee39647ef407195b20d442488fc5059a324c7bc80e110ce10a423283990ca607542a38ea900e101ce2ad8007023e00d4058816900e6025c040c4c308de08cc2528eb100c101ce14080b1000e127401a855b0d6a05a408f83db047e0eec6498cb30102175c7c3866f04a201cc63d823391c609247938a95170901ce261807311c6092479382e7050e1d5470c87e5022e3cac345803f082e246c04f81e1192a3e146964081800e127401a855b0d6a02c40b483db077632cc07082810bde19c40db810b010208ca0b4c3db015e0a045b340b1800e127401a855b0d6a0b341ed8b890c4a06d423d84050abe175c2b784030d4e000422a83e91ef23d7c05580a9140239ec129828104ee0a640b480b1118d17465ea81751a5d156e092800689871204241847f11050ff622c83b887c7027477540b7813a02da19ac45908c60ef2185c491084d08ce1858b1d07f906f622a8eac834f1494266411b85b21baa07fc86706a902360bd81751a75020658386d2800f001c08d407397ae34c467b817518b501ae0d3855c800f01cc19a85d301020b2c2e2859d0b4616ac2e885cb000e00d42dc823f093a0c5c35a81b503aa3f743d0803104ae156c09e81391e9e0a6c0e9808d00d60f8c79f80ff046622cc6978d4f1ade35d4282816e80e70cd42e980810b8a168c2e885cb000e00d424e8393062e1ad40de80728623058c794831087fb0ff445c843111750ff621b8435119900c60188330878313340d08b02866b020401a849d09860484040849d006a1ad42bc800709320b2c19a83c10776113c2f4866f04a2073c14d8f4e866b020424e80350d6a15e43788007066a17a42f186cf0ab611bc16582811e9e0a6c0e781d30ede01e46c0830a866b020424c849d006a1ad400383bd073215e4227866f0dee085c2f286f11532156c128861d0c4619ac0d585b908de2d3c1fe8efd1e7e092414388b306691bde2bc85ef0a2e3f72378c0070932020401a849d07aa2c1c1de844f0732048435a857903a9128626083548103001c24c80810de200d424e84a08de32e2431285dd0b8a0ef4353c45d089e100a0dec3d509321ad45c4862508f617141de845d0805020600380810b8a1a9c2ee83bb0bbe175c367855b050206f2353c5c5093217741de83990bae2c1c1c984f10b0a19c435346d387261a9e166876f14363f7a348c2b51999093e237824e8cdf0b343414387870e129a301c2b50bf70c1c78187568b9f120479545659d7a1c122adcebd1965032e70788ec81030c5c3678a33050212740038317006a1ad4065859d0b4617442e586cf010206f413b8dec837b02441f18aeb105102061668f4f07260a643c9808081970c5c14086cf000e00d42dc81bd07860f542f1849d0d6a0244237849901961c247e583c108ba10942ad8efd069609222adcabb1e322092065c09108de032c3118251065e))))) (q (q (q (ReplayFast.packedGroup 6 0x2e0a067cf251c2a3a5203ac57f030227fc00f87350cd2199c0bc8ad70a4a392c736825504da2a2c5c1805916c2105c320406995fa1c242ee8b0c8087010c0e08b5080870094598887f169a010c0d58b130e6a06040348acb00a201d45a987c915e101d626a81630f620efc4124069804a2cc43148b55162621fc5a684d50e6a298c3c08e4d0f62033c37e4043804a2cc443f8b4d0e6a06040218a2300ea2d44034879f16a901d63348663075101a6034860b16261144331845f16920ffc1f9899e80d32c4c26a86c11c9a1ec40b18b5316b223cc2b18af10ba626b2021c025166221fc5a68b130e6a0604085802d0c662d440a3823f09ee2d5453183f90f02010c3b487cd0976158c479404389aa1e043658e4d097a3daa012c143004a01a45118af10672118c22c804280d3050c0e3843d004a01a45a6833900ea07040ab8b510a061cd426a86c11c9a1ec45aa84510cc6117c531840707f223c44cf85630a5907060e18af082af06ac21e8143004a01a45a684d50e6a2d440ab8b530a9e16ec0e08a2314ae1b020e0c025028607045784157804a050c0348b4d038e0ce40c0846308b2055a03ac4d50e6a0604231845909ee2bc40e189cd16a2288c36087670f7601d40d5882516a6055e1888acb019f05e44f9407583021e7a034c1430672149c0128143067201a42e58b5880d319a4289846308b219942db83b903e22bc2012c6690cce18c401284ed097d0096318843d0286009403a8af90e122dbc26d87350a3e2b4c1fe85e100d228a203ac02502860ce439a80750712260203ac631004a01d428f8709038e170456b817913fd01d60a187750c61009631881430302009403a810b038628a40678157142101d631880750ba62be431880750ba6050c3bac33908c611641dc815783021cec5608775038d01d60128631038e050c19c818108c611642fa831100ea033c0ab85e1143205e44e74157947205e44e940cf8672118c22c815680eb0ce423184591452010e01681c1019e0ee2012c5b90c6210f40e3814306721cd40c0846308b2010c012831100ea2dbc56984db00d301a4360407588b2118c0c08339028618c4188843d1dae39343d8843d09aa140c39a8882804b16e401281810ba62be451e873b00e91dd60bc89e6808718c42e281c31619009602180c100491c2633486631c9110f621e86318672050c293443d887a2c6c27686690cce12fe28984cc87fb0ce423183fc887b050c58987350a0612fc520843d0eea1ecc57481c31dfe2c7a0e1c6690cc613cc0e144bf838e050c19c818113d605e4562873b0a4d10f60218f1686231cec1dc41c782860ce439a8181071622da0a1c629087a140c0a1888d0e6a1c240e384bf0a65071e446845f08a20ffc21e81430f8e0ce439a8181038e0c441f98a04887b1f1c58d8143111a0ce439a8181165229a41fa8311871e22e20a1c6670cc60c443e38143163627ec446873516ee0fcc3ca87690f1a10f4543462989ee18a20a1c503111a1cd40a189eb02f22b1457485d50afe2c8c58f8163097f1ebc74c877f1501050e333866302860c4627b8251165218c20a1c7c7111a0ce41c7873508a2117c1ff81430afe0c420a1c88d08be11441ff87c706720e3c39a81430623223c5824143911a140c1888b83028627fa188c88d08be11441ff87c706720e3c188889510962812188c88d08be11441ff87c706720e3c39a85d50622280c502883507e612fc4c4431188be11441ff85030e6a22541888b8c912b1cd4447c3f3131517562ea851e8a47199c332852304da194a441c8830a6122364468af50bd22daa446cb6b0d63198c33286b08a3f19a433281ed0a3d220e506817915c91ade5b7857f15f10c6618c86b6909705e456f47c789da1f1c425862908be11441ff8459067218d42128ae915ea220c582484b89da1f1c33486671612145426647c789da06042bf85e70a8a145431487c708be11441ff8459067210945c18b1f16c2220c02c47c789da18a43e3857f0302179c75085450a2a212c27e854f111a2c9c58b8b2b09b2346c2fc8dd8911b179c3318665111a035c5b5488d89da179c0c0854509fa22340a1c1430f29223633186650d622e52425c73516462d945c08b9109b6346c3b88e4d005229ba2c6c8c3117a163444e47c789da0ce40c0845908a2117c4f5884b0f8e28142a2851507fe27dc2128a0911070fcc20989b68f8f13b4314c6670cc62ca4314473586ae1cd473a87c68ff73a9c4f9836b16611cd63fd873510fe0d5c4418e751635220e39a835706fe39d458b48258a9e16ec2b347fb8e6a0d5c73a89ea8e6b20943fd44bf8bd228320afc5f904be12fc39a815e8ff71fec43fc4ed10811fee3fd89fa904b0ddc1b989f68fb70e9c52742ab803e3a5a0d3c6690cce069a126c46d049906060c082aa8f87199c33285230ca10aae0c48ac1055606244f3462b8cce199459b458593e60de44fb42ab8b0a0624155837f15e90aae0b981890b0a0aac282803b15d213544128532855716140c481730cd2118c33382ab08b2114433184f910fe1f0c72a8b090fb618ac58247c380762bb47b88a5d0f862bd243fc7b31e0e00ec7b28a5c8c5709443154585831a062457c41c3838616123efc7df0ac9212e2f18a0c908319a43338c8c8bc300b40e080cf819e3b3a2bfc5e10afd20963d98f071049) (q (ReplayFast.packedGroup 6 0xa43b18e99141a009455e81751a362b942918b9680d301a45be808f09d6009455e86690cce133428c85dd15c9023e0478273168a2dac1b48a0c819f156c38f408f80d22df40478ae5030e22fa047c06916fa0cf40348b7d011e2e4c28982a5081609cc5a28025157a19a433386630cca23044618f05099a2e5426784eb165a033c3968e2704aa18f432d8b96811f01a45be8273168a16242e88b0d0b1a023a2e8c069067a2df2152c273054a17422c6c1d908c61164332858d0bce0eda067c02b1c9a1ca40678613026917460348b7d11760cf60c78b0c80d309cc5a28025157a135c5b5836700d22e5c209833d004a174455e4069804a2af42e88273168a2dac1b386650a462b942ea865504aa01a43ef45d584e60a9622c845f084d09ce0128abd04e60a945be85d182f62832152c27314ea05cc0128abd052e1144152845f0a2e3c145ca8253048a1744596840707f224fa139c27316d5169606d809084e716945cb8459053e0a9422f85d5165a2a4c21484170eca2b94139825f129e0dd450645d58b4a17542928517172e2df45728a93082e097c5dc8a748bab16945cb8025157a116422f85d116fa135c2ea8f470f5e1cac54984291e261d9457245d58ba22df41bf8a0c8ba319a433385d08b4b199c3328521152616945be85230afe1944572840b008a175430c827b1f0d186612a8b6b004a2af459684e300ce29d22eec175141917562d28b7d16d614843348667141a0dd459685d189d613322d2ca0d15262dac0128abd003a05ec01c837f00ca1b7439585230c562b9412a8d148aff199c3328ad08a5b130432842af85b20ad423782ae8a070f2c66644fd945e318a0c9c3c703250e36236838c89f311bc2fb8cb905b9136e247869485bb0ad416e44d5879612fe17286f0897b320469b8d9289770bac1038e3e887b1a8c36843fd955205d40bd8d4887e704cc73443cf815e07f20f9c1ad1ae105160f9814487530aa41d443cd8ba2000a1d4c025039d070610381c0871b0adc745438988de0e2216ac2d518c50e2615a86d286df11b415b862c85fb0bf41b74335806a299a191c2cf0af219f2190c2cf1a550c7623d83198d5615e47da43118af21692155c495084d09a623d840084a311e424786a10969091e1038e4283e308ac12341c78916109a0e1cd6519e606b461741c185d63a920c0c47902c7122c25a415785c619ba0a3c3f906490516134870c828713040a2405f817e017a031c03701860df4031410b89ae14c207fc4ef0ce23b82067c02b064501d62908f1a80d310545494025830201a40128251184d01a601284f908a2117c20186ec8087109c32a40258302010c1e18025019e3f2c02881c1004a21fc57c8025019e069c26781811c9601d403480430e6a170457482ab1c9a1ec41368b090a0214b2067c0cf15d2010c03a873500d2009443f80cf15f217041558e4d0f62050a067c075004a21fc03480430e6a033c58d801f09b60c843b3877901fe198c33283cd079e12742dc831916f903fe012887f00d2010c06180c51492178451440cf80d2033c5628179004a21fc02183c30e6a06040a340cf808601d42e080690e6a0aac72687b1107e18a456f80ff019e2b3a07fc4ff02ae2b6a03ac02510fe010c1e18393004a21fc034804307861cd40c08463116e01d40e18b6f02f22b5c7e5852500a21f240f580fe80eb009443f806915f22bf40bc84f3034e2b02012c02500ea071c59e4075804a2c4403a8b3900860f0c034838d0e6a06042318459055622dc72681790f622b1c1888163167d01d603480251622007c02187350cd2199c2768075167a136c19087670f76042c0d581f1097e2cfa0f8c5bd0f4d042e0128b1100ea2cf4034801f0e6a136c190876309da06043348667178a13340858251168101d6012887f0e12175c5a2406980ea00940344075804a01d44f741c783862bb203ac07513fe070c4f341c18f9205be0f58334819f033c18e415795be114422f83ff159e0fcc3cb899a80eb01d40218735030219a433389fb140627ac28e84cd09ee28140ab8eff0f6239340e0415793f6141428089e31ec228220a3c393116d01d6021873513f627ac27f89e700ea273c76b80cf9c9a1ec477f4075808616241e185e1066901a643f89ee808701d40218069004a1cd40c080cf16222ce426d84ed0c5229845a087810ec6042c5a285e30a89042e27e85130a2a2cfc5a1854f0bf21afa067c0cf008621fc03a8b7d0bd21ac2067c87f15f201d60128075019e2c443c28b22819f01d402180cf104e00944f740cf80ea010c012810b167e007c0128aed0baa2b1c39b8179004a1cd43148b41019e2cd2085c0750086060431483a5171a042c2dc86b11725042e0a38adb0a0a042a0a3ce4b04da2e44280810b82de2d9203ac043021613fc03485bb0a9e1cd40a387b10f5e393439587bf0c52055c03a89eb140a07063c089d682af06043818fca80eb18a4726873500ea1eac5628adf0f02296203ac0690c5213fc3ed807502f200ec0ae825509fe153c31584d102ae17e47c44157874e29420a3c06909a21cd42964143907e2b02085c4ff00d216ec26880250e6a2c447a2873503021b0450f861916821e045304075874e28e2034c02500d22cf42bf8aec80d321fc35b83a500d215fc58f8b8109fe27fc00f8075163e1cd45b080cf0c52) (ReplayFast.packedGroup 6 0x3d5a098c3f7004e04c2319c72101bd18c6158853a806b00d41a14201840218c46a28175181518c60bd81771795116e14e845b0d3518ae0728629804214d2312cba3035a30521fec3fd155233bc0bc8d288c33127417f8a548c2b06b400145fb9fb623d22f3c0e5007e1af229ac03f00da14d22eec2371f6d17563dd87ca8263039409845d18a261bca2e7c20b1c6d163626e8d170e461bda2c2c2db090238b22bfc2b508de18b22b7c4931c6907ce0f98c3084c30ac413040b385e202ca0b1c47702c515b623b819685371a7c14d43a988ee32da09bc245026d0a5e14b83a884cb0bc413243c191220f02131c2b104c5159617a8e3a8abb0bd458a443d892607bc34c420d85920bbc351820d0879060e35081828ab70be4156453395c6117477745318a1e097c270816e8a4f0ad416c848307120c1c0608e1c8a470ad407885fa85730b3c15c451f8562140a0a3c347028d141e0f3809d0e3513fe6a585ce89af10d42e344d195f6278225ec60b054d123e7d384b488c72dfc4a54459891e3eea228c2b508a1115e5c28b6d1f3d1146241846f060a10743aa875d00f238643a98119094e025c1e180e0889711b437d43ff986630f420b8c2087730a1c19ec7570e223f6a16ec61505b90c562c484bc854712341514311874a10aa15cc20b06210a6e2b7829b0d36112c22b8e4f0526157214dc28f0536393c227855c8553276463341af8c9206ba152c6251c450a7e382880084e7392c25d40b785b2406405b425d886a0f1c254425989d23942106c10b0d3107be32486430999079e24180b683930adc70241b3856a15b416e41af89261a520d3c479032f0f4c0f3418b8fba38bc3364183891e11e434c810b0d3505c62d885ad099905be00e8175007606bc0ae41478fa63bba085c51b1c9e154c340405f806e006402f40e7856e3fba06cc46b0949035e245867481a7125c1cc85ad077903462f1854a811f13d4341406980720394073801d1e95018e36b81c880871164332845f0c56010a028c5871dbe1002014c999126e1c4c4c64025804a00a418b84b31d99009601480250cca034c02884d709a2051c54d80d9155d0146068802900a201a40b7808f01a6069c06b810b00760954012806302e21ebc3d98e991e0e060c7008ab8830700ec01286650c56195420585651c022a820b8c5050cc6199429885b90d660c543c9406381a600a4028806902de023c06881a701ae042c03187b10df9018e0b880d300520144034816f011e03440d380d70216141439480631f1105c6028808f01a603440d381b301ad02c674f830280c700a4028806902de023c06980d1034e035c085825904ba009432e86630cca018c4cc88c303220c544b282b706061d5405888ef040a24640cc80948163065c04a40638a0a009432e85330f5e1ecc3958f070316163c0cc8b531566007409a8c5d00c60ae4058410b84aa069c0128663152e2b2c56d8ac109ae00742df818309fe042c01e87b1158e1ca43158c5d15c206ac0d98f890a9e05c456b41b38cca18e44cb41a7804a05e40bd8a9681af0344069808f005201a4028816f004a198c33280d716022acc56d83150a0a00ec0ae872b0d661ebc2dc810a81af0344069808f00520094331866509fe069c01d815d01ae1cac54d80030f5e0c542df883f0d66177c55741a781a6034404780511596060c01c8a7a8307009454b801d09fe16fc784810a81af13fc0ae872b0f5e198c332810b0b7216fc06b8af081a3034c047802900d201440b7802513e6278c50189df0b7e135c0bb80d113de060c02289da830700944ef81770a0a042c3d7872b02ba09543158a091e26276a0b8c5df0b05034e03489fb00d22be401483150cc61994359806915f22d34014805102de2dcc0128aab15a605d4047801d03de292418a80d30bbe2dbc0b88217012228a406281ad100105c633186651152230446187f907de031451d8756811f01a4047416f82de2be4578879d02de2be40128a9b158205dc0c888be82df198c33283150ba61aca0a3c02509ae134c55a408f811e2d345ae837b13f5023e2c2837d06fe2d22028c0690052023c02885d30a3d014657c86670cd23adc26780510e7609ec0b8405195e22bd42318459147a051c02883b8828f0de40128a9b02e6279c00e80631e0e1ecc7a385231611023e034808f028e1e4c57c408f80d2023c0a3c1470a4d023e293802515362c0457c84ff09ae023c33181a700a205cc08589e70f621ca40b7801d026a2ba427a84f1160a2bf42f7854f1a6a264a0b7c0251536135c0158fae80a301443b2845908be3b5421441478306051a047c08f0306051c3fd8b4d13f60d9459c414782de3f2a047c7ad15f101a601486690cce01a428c81870a4613342a581b31e0a133c27585cb0bca009454d8b0115fa2ba45828b090056153c28385f90ea239cc0a38a5c80d300a433482a9053e198c3328069041a023c139420d8a2e0ed42e585b70d66152c10681f884e7145c228845f04e63e1c2a58f0507fe179457a8af115d22c141b6888e84e7063c0b9802515ea2b045788a9b1602279c285837b003a07bc51e804f0f52009454d801d0076116422f84290afe09547cd40698052198c33282730b9601a2139c02908b2118c1db808f8bc61ac2034c3170d6500a61398b45011e2dac53a8025157a01a459684e306b6))) (q (ReplayFast.packedGroup 6 0x42435a8709002e169c4f08af70c92190c1e0843d0b0e05020c9c19304c10506084879d15b205042f485e30511098615a890b060a1d5c3ee8985131611c449a40e385ca1e4c4b0874d086e038c6e8863508560d4c1d38c891dba07846a1414f88de053c2408f2b0fd61fb43a986d702e2129a0a7c93d1246255c465814f04c10a260e887b909f5011e023883c82e312743588e7d1dc90376240846f093a1d743a984a70d620f1c161861d12f9005e24e801707ca05c406e8347055604aa0efc329071d03761f28491093a00942e48d8f06a20374081c47b02d2119a06ec49d092204ac6c7818907ca3bb431a86cf00ce0f8417e846f0206037478787e3080906f626284cb1e62150c2be8ddd1bae16ec6ed418999ce0ed43844171893a1ae435d8ecd027604aa0b4c47b073205767338402823b0b3c23d83e50922190c324868f0efa1c8c08e413b859e11ec1f2849102121c2423383990762278432186490efa0476733868282070bf41c340dd9bae0dfc6004017802e20ca064c2d71cb902a638887dd0f4e20ec631881080d320e440787131089019e24e87da808f204c38988488047339c17d8d3280330f1c77e8437127e18c44de4017893a0064011806902560d1c215864f1f9a0fb467a825506ae102c08a86cf05e604740548ad904f605a41138bad002e3ba42a284cf008e001466440479b7a327c66780671b3100160028047085902a61798edb1a660e4413d854480d3008c00c849d0256015e7e683eb08c2117c226834708560d5c08a8057166638e432981bd0a2a005c3ce40579f9a0fac22e8ce705f634cc0b84017975a005c20587cb0ede0ff402b8069067e1dcc3bb8ef30dce040403280e5175501a664f8d0d00d22fda02bccd9199e32ec0ef8bb4804700641a3849d00463184215402380320d1c24e86b90d760b3c7e6842b089a11841f583ed0c921a4c735868f14da1df40f7868309d23c6c3e54019893a0bf41f0801902561b3c6bc822704f612741f082fd003204ac3678dd11dfa35e411380250046024c02b86350152180a02bc49d07c20bf46e8815d0855008e0b98b57092206ac2058ce7070a1c2455285ad076a34f40f784271b6e144402484cf027611341a280030f3a1dc400b81028033127435c80190c9a13440954019893a1aec33586b907c20bf401281ab081604ac2e481150d9e1c242688aa50d1e19243218ad90efa0ebc2118673003233446e58dc91a72373426c80450a9e328407281010e0e0efc2b5401985123bf404b890b050e1b543ad86f90192006402b8023050a05cc03286dd00b6040407286028047334c66080dd031205cc011800282bb12741f082fd0256335c3678115081632cc69e815d015232920aec0450a1e097c002870b0e6605740b987ba870f0e1c4c340a988de1fc421b80a913411fc63f88387890224441c347f1926e03c44c640a98902129c3cc87e50d123cac05447e185621cd22adc665033a156a0b8c34715c62a140b883908fbf1df455f81d48fb70f8417e8dd083f7120c0fd47cd8fa610ba3e5cad9071e0f823e3c3d50f7f0d1c56c46f18de221f23ddc2271af11ec61e589ac8aef24cc4bc861312dd15c61e58968887b0bec2b8857703de10f42e289e08f5f0b6c65f47ad889a3eaa3d3c80f08e220e20a4c149184e0e3a102c19d040a07323cfc3eb1c7102a617280a88f3b29341f686e106151e5e1e389868f2b0fac2144793878e25823c8c3cb127118be2bd862e8b9f15e42e7468196e21a043684785833a082c0e646f18c26218a300c3d50da10c3e1ea86f0820b039408280ef0efd09f6187827d0c011cf61cc8e6683631cf415882d7032a06c45d84781820a1dfe77980088efb15ec2b984cc8ef30f2c23786d880c71e8c15880628c0b013c0d4427184e21814513433d85b60cf437547758576044a3b5c7e10f4d1da677980048ea31ce43a846d989061b640f346678cce3a0230bc6a514cd17562598da68a4f1e9c2ea8616855f149c157476398ae1e6a39dce290ef91cde16d8e130fe11cd616b8ccc8d3711bc666425b8e220b0c23a8b0b022603940108fb0812b0b9c3308e190fca096c04a46818fd6025c38e8b848c572e14529862b1c1519ee34f832082e313ac0b8429589260a3c14a869b1fc610f22acc49307ca11ec331867b1c9e18841478295087a156434d44f589ea0cba2cdc3e50ed5116e332869b08b60a3c34084670aaa393a09fc2cf0c9207bc7ee857b027e285a14dc59b05351c8e1cc85730f211a7624b869c89a313440e547219faa219a368c3470d161a242c486350da11c6e1a9830a8e1b16840d7469d8d321a742d386ba8e130bec684420d892e0832382cf9914991c0e3508e5a897b1f7425e8d048dfb002c19944a186620cbc00584a0853b0cbc73b84f50cf5060e14e829503051bde0c783928de70d1c36046f1868e0c2c56c8ab107d60fb42e58a6511220cac52646ed868e0aaa299cb71012e04643a3871d0c6a1fac58783d30a651b4672b8ae28d97193421540e78eae039a360c4951b1d1ade24b8a9c81630b6c3308195056602c2358cc7513551a8e1368fd4809f013c3d4469588f21a0a337c9411372184c4e2466d8bb238f232cc4791cee393c33d828f059a13d432c8cae8cbb350c12f8cd88cb70f2c7eb4651848a2a9c09a464189de1554266463d808a) (q (ReplayFast.packedGroup 6 0x1024175819d058e09fc13c80dd035e0c2a0a4c193008e396c0028719038206e413c8e4b0399038e1f58fcc815305ac6f685190bd9011e0c480470f8e22cc05480050242064c0c4809704f23e2c2378273060a0c3c17081fb10bd02a60c480050242011c0c980e304f206e45568f8b025a0f0c237827302e2247a023c04704fe0012023c193031200147c580e3024206e402381d3012e02a41a3816d04f22ab40a48af283a7064c0718216808f064c0718189093a1d2c22e849d03a6011a10bc49d042d04b62f985f10776139c1a383510a9102a6054812c83a73f341f0418983a600140c48279076a07320e9c005032606240718283076a0eac1778a670556074a0c4c189000a064c0718283047a3a142e68046847b09e41418aad02420bbc533854b0d2e0a941e18af305ed062600282790312038c18983a5039b10ac3cf830a83730a0c00241898922001409080e303260b1c24e82ef14ce0a0c13f831103720e941f0830b1b1e0e3c00b81888373064c248800505de1a643218a670cca102416382a515622bac17e835300f2385c6b78d6d047a0ab40dc8ebf079a00bc0e68284852f0a5c4f643138326011a174c2e90ccd026e04d80990d910066103819d058e0062188cfcb0d962ab2187c6d910e90c1648686d910d10bde23788510db2227a134c3e504d10bce1a6851508550b562498a9e85570e441c584eb1d410a961a3849107222a145738f3883131dbc0c487cf1d8d0a26262854c850b2274283884e84e7222436c892e84c3124454f864d062108d61a387a0839f01442014019848e00640e7421787c2074e17e8d78839b0dcc6a74189805e0cac0c441bd89823d420d7c3b504e504b6237812d0db211a40fd4193862e00120c4cc1303a105c617283150e9905067f185b6825b215c42684bf10a5040e0e984f30399038e189800481bb117c30382ac81530f2c462409388de10dc16a406786fe0dcc5f240578b6206ba002c49d02560374002805700ce0d0c0a04067893a04ac02b86cf0205015e0498821093a295424e812b00ae03741a18005012602a477e834308de25ec489812d12ce18d473180e280af127409580dd0126001402b8efd00cd037606e814f893a295206ec005000e037209dc47b05490376049881f093a1ae404980050ae204ec0a780dd093a001435c813b029e024c77e8281044e35b2081c005093a04ac081849d0256001401a813b825612541f284270cca062409d86ba8127024c419414f82560f8402b83471f9a1aec35c8fc7085611341f58d330c921f7a06ec12b0d72134434787be8127127409580050126037401a814184ee0f9416580a91dda1b0429086531a1e08d453e40dd893a295424e812b0126001424e80dd02071ae43c1827707ca040c7e682fc8207127435c83e51dda1b047e6852107c2194c0de89ac81bb024c332813b093a1aec673870901260ed43604093893a04ac06e82f7028200140818277056a024c1834103828203743aa87e50206001413b809307860f1c0a784810da2260a0a7c00501521e5a081c2b508de040a0a0c0dd006a001206ec6cf01b904fe28b842a81bb037424e86b9000a015c15a846f05fa040e29d89b281bb001413b82b501ba164c18340dd8eae1c4406e846f14a601e400282fb02120b2c26886490c8604fc3be828d14d9037617d849d0e121994084800508fa1aec34e8ce715ee0eac2d78057130502a61ea834705562b6421583eb04ee38e202bc27700ad00b65c381d0802f0b3c22683eb0cfe18bc7274005893a04ac00286f3093a04ac4b58017078600b4237893b0c6226ca00bc109004a00141f284911b1e0d440818491000a363c1a883e51dda00b400b849d0d6a0374016800507ca02a47768635002e0bdc049884509fe211a054c005002e02a42bc847b059e1a0c310861b07820d4436040a9805a00141f280170922127435a8eed1b1e0d4405480dd9d7a191c1da83c11e6a17ac5978c78815312446c783e51dda18d417b849d0126053c10b80a90be2157c41786b11af102a61da8217008f35e464080c317c100b600b85a713c2192432183c10e12001455b843d005a0e9c360402d850a085c29e85ee800b1274002812a803300b47624005800a005c6418019008e0d1c155830f089a0c82023c81f105211bc41b85f70f461b5c083880c8053318c41c4019800a005c0148321089a1bb400c4029802e0c3c00cc46f00323bf43c984a90f361c44498817d01e2259a00cc017000a320c2378019008e12a41a58028808f13e43cb40298f361c444d08c631279006623788b300320d2c4c34005893a04ac0a0846f002e0d0c17b80050152011c3f4879b0902129425388290786202c41082d70da10016002819312cd001600b802907aa05041a180dd068e0d5c08a840b1b7a0aac0028cd881bb037424f819313420b6c0b8419393621c4c49d41719342267c6a586d081bb0d1c1ab8115081636dc1558cd7000b10ac56c83eb000a095471c40298282161c01485771dfa37ca014c01705ee05041a180dd0052045420581931ba209541798ebd04c233643b4877281bb1e5c06e817084c3336469983a71be236f428489d0805311bc4598019069600a20c9c46f04c200640c94141893a04ac00b849d0d6a169c766847d02121c244f08af702820f54571845d0555050624e847d1d9a) (ReplayFast.packedGroup 6 0xb0606c811f1071036608f846b058225b424082c318c61c3c38887e50f3614e406c84a7086e0f0c36789a302420b3417b86d105ca244a17bc1210f250b36403881d05ca1b42161c6cf00450b0636784fd00450a363af86ee83130b0411f818905190b0611f8189123e001c13b827f11e625ac12587551c32272c4aa426b82be129a126c86b11161bbc440418991e61b3c0c48874836709dc4aa40f388de0abc16c81b280630abc23782d909061bac30187550eae386438884ab023200c401f80e5010a01f407980a504d61bfa0c4c189055e0b64237848303b21bac30187550eae386438884ab023200c407280850a6906260c4812512d5044616187110fba1a1c0884249893a2d7a0eacb8b0a6a2e120e9c8ff086223ea0c4c27f029d05c623784a70f461b5c143896a827715a43cd410b86ca36e2055c5a10a91001e13f8006812b11bc26a400793460a344b5891f01b6001c04a846f056a247c171848318da386408c80970156166c4d940ab87ca124c78e86430b4e1b4c1e181d4812b120c48f82b5016e0b8c419809507b615fc4d986810581025624182b5123e02dc41982e30b4e092418a8119012e05c44ce8307086e0932003c395031204ec0e980ab031204ec0e9846f056a001c3168317133a0254479400787b6062416682e30906001c0858e190e3a1d543f5824b0c0223da0e9c483056a02dc41581d3012a20da0eacc9300e6189c20140ab8af2086c17b80ab00ee075400a4317937a10dc4cb4315856a0b8c80c42f589060e2415a873704a50bbe17784a685930f141c4428387961b6206dc0db13450936141899481b70a34126896b123e0b8c24182b507120c1c3aa8e190232025c06d814684930b8c124428d804621d2073c71101cd06ce2418e190956046420e81b301ea18a2126c0231d0d0926241824e84671e6c29c413d9042239c4bb804d87960132011c023019704844b54023823e008a01ac431127d008e48f893b106600d401180cb05ae0aac23f815f0631032e15581b505ae11fc18b899c806b008c15a8e9d0eae1c4417a846f056a0b5c09d8783134611fc28180071c1e240a011c83300460aac00289b105ae11b423f82b70a0606ac74582331cfa1d5c38884311cca0f0c225860b105e157c1658a5300f20a34164813d0196092401a89ba8197126453986a7149a0ef44d985a71359008e16b82b5064211b401189a308fe140c7078233120e00d4481402385ae0c8415a83070eae1c443aa873f0fca0bfc065824d093a0c543848035012e1aec1128ce7004616246bc8ee30796240a18ac9bd0dbe241a126c2ff093a1b0418a8709006a0ed457f40cb88da0b5c240868b049a16241e183c70f7e032a190c2d7056a0c1c3ab87110bf50c6615a869a84670b6c236823308620adc23f83070df620bc3aa87e509b2130c34586370a4d0c5e218824e862b0ad474e87570e223f6c47b43138a9e1daa0bcc2d90e7505de0bb8bbf1a4e05e4676408180ce0202148c2911d2105de189817702f62f32189cd4702ea3032033c31300ce0bf2189c36d06f20dec5f4431197f613241b38bee810302045fc430f980a378c0bc8d4085ef022c4fe41d587b6403a055c3db0af20e5475480ab06a63f143d0859d0b460752162c47b0c36085a076c5e70dd1025615f819504961d5404a8473057e1d543ab8e190e222e145c58a53022200fc042807d01d907362d381cc852f08542d583ce814f029c0d14237846e36b213ec1431e7506c63888031021e11140d840ed81da1e02139c2c5022d099633f8e4f09de15720e6c69f07b6125c6898f7919260eec290845a83131a7c38681cc82bb0a6c34f81891dce192c0ae41a188f61a0c17b81a1151108ae361870084330f9413941af9c62318a0cfc2cf0ab215cc7514077833e01da0c5c2c30315035624481ae803306741758219058e198c35583190af20ab406a832308a6006414b8e170e92099413e40b1845602c2080c77f02010c161cf84228603198c39e8e8885fb36746e3837517f50aa6270865083131a7c14d818909820aa217bc61b0c4215920aec64513b23f7c0ae42a98b420aa217ac833133a1b7c47942ef87961fca164c7dd14850ae617a8334847315ec33885731c8e08e42b242b385660ac446f427388f63f9c2ac42358bba0052108c0af0b562d9a096c0af0b560f6c09640d585920844175819d06460ae41568579046a1d240c680d4846b15e459041b98f0e09ca085c34705c6046404b83bb046a042c0dc40db87ae2dc206ac0db0be9018606a8060815b1f9424880ad0e4e117459d401787ca005a0afc7b110650116022815e85c3139c33642ad859e173a155c00513450a962488f42850b0b64180415f8a1e057a141c2c30c3909ce23784a284a7261c1e289ae847b025c7bc8760842f0b3c2bc8682828f260c1e289ac808f29dc023851b028d074e0028800839b1a7c14d82cd03123f74226867d0aea3f7c0f7860883830b5c12741af85ce06ba0dcc4910f9906be1a384911c321f9408c809714ee1f4c2c4868d085d064e68c8fde83130b347ee867e82e30f5c53b416b84a6157c470415d859a188c33e406b873a01aa0a6c3e508f60572000c001029a0332002c00510650526659830a8283145c21240dd8cd22bba023c3471ea60d1c2488a77046a1f4c0a040058372011c0a48005040e)))) (q (q (ReplayFast.packedGroup 6 0x25dc49982e3078a07ec04984a7092e028404f896f0f321e6c70c811704b625e4079894d139625c478e8649023a067a031c0ab00c2018c164894280c70ad4055848300c2004c23780a9086a10dc03181470e69018e495892512520f142b784a700c62432054c57f0155018600980b501d2001c48f811f08fe10d426b87991c32018405489cb01ea0dbc07fc277129903d615c895c815321bc054888680c3057403040e992d624ec00980ab05b2120c15a846f001e02f40748ab712aa0a1c3ab8285083a387c388803f01ea01b40be80ef1f6103a62bf8435134502ae08f887481530b5c1c64061843615e414d869f06460a047ee80ab01521684030408585b21142009c983024a021408f801308de25ec4e48889056a0b641e28676810b049404240ad890211bc1f940a7890211bc0534085890202d404281d9002611bc05e80e9078a129c3cc879b0f46386438886d701fe1154538810106821f9405a82091c32115c53882d3015a166c725896f0502318c4994101971611bc315894c81ff11bc08f834b10dd03a6240846f12ee0ad43d78147094d02160928013010a094c4bd8389023e2222042c01308de02f408f8147010a247c25f897701fe2212042c48108de129c3cd87110f320aec074877502fa008407580850da625da074c88510de1cdc42f4013816a086c1ed8013033a16ac14b80af1f7a0eec7bc82990eca0d4c07080e91d51004e092801281ff11bc15a862d086a001c49d4013823e21d4009896b016a086c22840ab859e15e434f867d0bea17c427480aa81e70b3c23d826504720b3c0d040f188ea0442044c7c301e1004e16c8012801f06ac0074007847e001a03bc08900ed03c6150827081971a8432c4027804e0aa205ac00f11e5021625f80b4801f003c0428483057e032c32d8fdb0e1e38640f389ad123e2c941758213136607fc13c895481db07cc00140d988620aec05940cb819620ca059c46b01e202ca069c5391bf61e6a065c125001d02ce241813b0949029e099855680fb392c58e404d886226ea019c431133900c62b189b4801f003c4b5401385ce0b8c48a400f856a003c04b8f110109003e007849d025625ac018804d002600cc48f83db039a23cc2d38c931ef211bc1258757031626c2019c013010a062415a846f123e18b449d89b300fa23ca009c031009a085400982f90b52068c1ed8f791926111c070401380620854026849d00660f7c07085ab1f9e2c1c7bc8c93088e003400980a701660a64108854110f631cc35a86550ce2064a019c031042a013424e83db052e16ac1dd8f79192614943b28867073605a422386b5006604b205cc09f01d900c6018896a816b38640ea4031935a23cc026808500620ad4237817902360e243aa875707860f1470c871114a601e405a80b90196038411086f7031e0c9c1c880d31f9e0d2426689a50c360f9c23d840281970f0c4bf898507ca124c6c7842904d2034c23d8075080502e624180b9008e246c39b89a681730bd448b40b58786272c070822104f62552058c2b5016100c6042804d07e200c447940b1850a105c16e403188de076416c8483017a00c408d86030eaa1d5c07780eb1c321c4425581190a6a294a042c00f10e901364b5804d016a02144ce407d81620ad423782d90906092c0fa87550c06044c70c87e501de03ac03e84ab02321a2420b80a10efe3e0a058c0b1050e03cc3aa40b5831224ea042c2d90a450136007804d09fa21c2026c18910c100ce10e80e0801f048404280d90b4e320c08f804d0312024416881cb01fe0f0c00787bf069d003e17d86b71906003c0808a4d1b5a08dc11d8a1d0cae3b841a486a70349003e17d86b7017202d4641849b0cca0424007823700662932007ca1d01963b840078e8281ff0624026811f010a03640e582fb0d6e320c05c80230b4e299c09e8115134615bc1f281490c8605c40a58edf01fe2f3c2f7821f02e602441848c1f188e311461581d71881052e0c48091080a052c001830902a505c604883091885054e60f8245189104f6026811f010a072c1d386c1022a268a019c5a70d6e199400780cb1d66192c32281a9076e381c266845d065a101c27b8032822b11fc4198fd711e5036608f815f01b104061948101006606341c940d9823e12740c4804d010a1b3c112811501b21aec73f8ce681b3024424d86650212127423d80d9074204f438240d98122036209ec3e1074e0ca40ef8033031a040208ac0850e12268c23f817082030ca42028c59006503661848c3081972d8c7358184810b23cc04280d9067a032a06cc11f10650216237808512da383c3678922810b047c41b404d809a0b34367804d01b2047c09e8085077223c2042c709012e102c011811508de200c40482d70496065420e86030eaa021403e80eb0e7e07940f1858913c20b5431a881704c6054c080413d8d9e013408f89a308fe04f416088db03a60702160c46f1c1e249209ec8090f8a0702026c0d9023e0b040908709012e0134161871312f2320c09e404d823e0b0406c8709012e0ad4367802318c61c4c388875705ee3a7449688dd009a320c49542f78192202a160c2c10312268c23f84310a721e6c3888c631fb2237a160c11f105a14e43cd87110312318c40640d985820364166c12112cd0b0623780d90d9e0b04166833d11f50b3647e8e0f124d) (q (ReplayFast.packedGroup 6 0x18e000890080c31224299404d89ce1f52025cda71cee37ba01ac001024e26a2019c5c30f7d00a6040806700520bf41b88da280530df411840238002210a00cc6f1110d0056000891c801f0d5c0324007890e02da002c9a90003003c3678001000e0922000c0070002003c05a801500320224090800518fe21d2002c005128900060028015016a003c10380010242008c0ce82eb0f2202b44304015802a008e002880c802b003c01186cf0029008e00282af1265005600288608003000449e8005800e01dc002800f016a02244d88c7f024221d2002c007000a02d40078019040e02240ce82eb0242057c0568874800b001400a896b00460a344aa4005800e001401180b5059e0054007896b006611ec0148217058a012c310859e80530b6c237848102be1a4200ac007006a003c3678062800b001c00a8029001e000405a8023000a06742e387990fca018404282eb040e0134099807a810b008c2e387990fca018437784f9128d018601185c70f321f9470c80b5000a0004030804d12be272c03d40618046171c3d186d70109013600782ab040e0b1c3b185c6805301dc00782f1002a02d4011819d040e0b1c09085c70f36315c02680a710ed005604480150052003c17580b50046067410385c7014e022c3cc40298112005400780b50046018423785c70f321e6c3f287110dde1dd403c82ad12a600a44a340618046120423784a50f321e8c3f286d70dde041c40a4015801e022403080b500460b3c0ce846f0b8e1e6c388877500f2024c00780b508de008c2e3879b0e221dd403c82ad0f32000424e80950d7202d4007819d059e0bc423d867f1c9e186c3be816704061b3c00a886c812b02d4007846f0046171c3cd87110eea01e41568799033a0b3c178847b0002127435c867f1c9e186c3be816704061b3c3fa4085850e0212049c207048e0334081857305d213340b385b3097501ee090824c80c311bc0308481094a1e8c36b8107004611bc0308481094a1e643f286ef00f6251c00780b5033a11bc24084a50f320bac103813301171f94377812110c901ee13c8077829e003a030c0610002008c04a8085055e21e4367800e80c300047228023000203644d04015802a18c2025c579042e067410581610e91003e007891e8053120416d851e8047001c045400f812601dc05e8089016a0aac007806112d5003e05e80b50556003c04482e509021984014802312d60ac439b80c90eaa1d5c3ae86d70fca1c443a9868b0d1209742c8858f0c6e11bc3f08e8b082e104c20686030eea3f8407780eb00f603040628739072e1b143a887bd0f661d9c02584b91e5e07740a886db096e090c12084e4812b0004069883c81270484014c00700510186172847f1cfa130c12787570c6e18ec20685851fc2163c030402990ea247c41980b5055600a424182e303ce027438b871d0fd6022433087470d1618ec31b858f136211b41f1840d0e8a01863ee8711061a3414030901a811300044d9404d800226d2014c0b50052013418e8089055e25aa044c2ab063a06d401a848308de203c41082b1016218b201ac035055e0216000897a80c301ec26c8750805300a448f80b5055611bc01983e28053247c05a82ab08de01841718ac9090620640fb8029101e09d4127882080c30b8c05a82ab000220f429c84310f461c5436b80fd10360a1c13c8822809b0134439800100c2013443c809510b9018e000887880c31fcc026c833123e013451289ac809b00043bc89ae806b20dc000c035000e000401180928003001c02680b5000225ac23780891346021423d867b1d86018a026c0930112268c04280a1190611fc4dd815f009a0182014c839013e00a2050c089134611bc2dc80630f361c44631899c813f1c44119409380023a1a044c005016902160428035800e186401a4085806a26c400380b5000a268c0d58833123e11fc15e846d0cbe0b5c73e85030eaa1d5c3ae81c90df6399474587110c221834301811301de03ac121807b018a030436d81990ace1edc3a186bf0d7a1d3c19d8155081e012a01ac96b0003001c01a80b5000a081c16387c10b6a12ec00080890ab5018e23f826a806b001c042802300c6247c05a82ab041a11ec13f8861006a171c3cc8e1903ce2032042c121000e0214045c2ab0169021623f846f00c60214106847b123e022c177879b0e22318c438408b88de0a0c419408588fe11bc0318b25041a11ec02684a50f361c44631899a80c7048448f807700c62c9443a8157135901de003883280c7248403b806308de0a0c43b4077800e2112031cb25138d01860dc8c62802b0f2c4394013841638fa003c46f016a004c003820901560f5c05780e1024a01e400a827700c210744b54015824a25ac05580b5000e0824092801500c2114200ac0b500260f5c0038209015e038404581251da201dc055819d05e207e40b28015046e0214499806312f5021605580b5000e08240424007824a25ac04982b50156247c171830712761d540038e19139606ca049c0ab123e0b8c241846f001e02f414386030eaa1d5c0778e190e2212ac08c80b914a5018e15d896f0166318c47180d50e1d004e009898280c30b7c16c894c8027004c05a8ed1024a11bc03080ab00c608fc06d891f086a0b8c38a80fd0afe03fa031c0ab09060184009846f016a003c05e80631226) (ReplayFast.packedGroup 6 0x150c7878d59099e31dc6ab8d551a5a32f42a781e10216011434280ef1ab5014e09e83a5074e1d940fe87a90016019428680151f2231dc6ab81e11a5900ae0248023074e008400d8353073e0e94015813d00c60e9409e83530922014c02a83a700ca14340024055874e07f428b85e303d23c3c1d48c771aae01546964063803a0e941d3851700c603442f181e902e6061c2a18f0f1ab207f469684cf18ee355c6aa850b03c201042a789250e5a1ca47c4860f026901967878d5c80c739e46ae402b80c600ac73c8bd080c72f745d289e713ca124405e805303fa2f0c02ac1e10029014e0c38ed51e3900ae205802b174d00f65ee803d174900ae0158bda807b07f45e181e1124900ae1fa802b09ba02143c58e4d0649008e01080490036016c011812717b600f427585170a92057c0b98bdd0b1a01bc5cc402380b613ac02480230dfa1ea2011c01b004235c426e8bd500b613ac0248517004607cc0e88c31007a057c2a1854900c635cc05886af0d4a05cc0c3854f120a239c4838d171a5e0adc16d871f0076142c0b783030e561afc116875502b618e41454023838a016a010c0490a2e139c02985430bae170c011802100b60154002405b80b6049c0838bd080b72f5409e8d4e8043008403240238a2e139c2a185c30bae102c092804f0042324c7bc802300ce1ed4200405582c639da029c4e70a2e17642a1404980a60154090811517a201242ec8e7705c22f7c209803507c2035c4d1404980aa0484029811517a21c9400d8bdb03a2048408a8bd10e4a2e640d684eb0ba22f74284805b1c7a150c2a58bdf0a3205cc2098bc31a2e0124067405580a62f4c09e8d4d09d61c9402a82e11c7a07440e1805b87b2018a02ac13d1a9a13ac00d8d6900aa176473b83f1192e35ac06881730a86131c63580ff1acd015609e8d4d0e4a07440e18d6b0966018a029c05317aa04846af40538236049c5e9403d97c2049c6bc402395d60384011401b976e32c401c8cf7007a33cc648801b01ca01540888127027a33e40018cf10e4a0e9c2758c2518e201b405f80531d1e05cc1154053976e33dc02a811119f204f4678812700061c94612803d19e60e9c63880bf192232c46808ec100b605cc0c3805304be339202dcbb719ee01540888cf9024e000c0688d0280ab32445db801b007a33cc67b8055070633c41fa814880ab2edc648801b007a33cc658803919ee33e402a8cf10702000c02d8ec10112003c3718f070f1a1ecc03b814707ee17040758cff02ba33ea02dcbb71922006c01e8cf3196200e467b80810f121e3c02d86e71fe201f4007408982e6022203ec25502e601f201ec03d176d052603b8e41029502267b08b1c807b33dc0908cf702ca0ce4002803d02d202aa01ec005029205cc0b38339007a33fc79689a3091605846c78258807b00f404441698966340a0a4c03d1922006c00786dd1d3233dc65884150291022667b808907ee3242044ccf701121e2474c814882cf0ce467b8d01082610ac4d14165882a32c20aec55302b905861ee80b082bf13ac29b415d8a363c6a0aac1551061055e167877d1125055609d87fc82a71fdc16e87fe82a303b478f811b0385053e6a98d63022a35ea06acd51023e3532018c5830062035461b408986ae0222040c357010101ee1ab807a82970d5c18f407786ae01da0a4c357067d051e1ab84b6827b0dd44c1413b8a56260a09bc377130504be1b9898280bb01744c1412d8792260a095c3711305049e1bd8982824b10cc4c1412386d6260a090c3691305047e1b38982823b0d944c1411b86c2260a08cc35f1305045e1ae8982822b0d6c4c1411386b2260a088c37f130504361be898281930de44c1402d8f7200b2045c6a10115010602080c8809b170c026410b80820324397826703c2142c2a7859882130ac40d8410786da260a081c035044d01ae2488e0706a6043403580ba813f027c439408381062362080c5ef106203a676580e91d9616fc2e08d8c81ab035447b402980520e4c4c140ab872202ac4c140ff8bf2009a07ec129000903ee1f2825681eb11341f440f38916123a010c2a30c0a1432004c17908ea121c16c82b70cbe2a0c183854703921bec3aa87570ac238643888117061a03ec07b806d0042002412d86c90d8a001c0cd83970db61d142fe82430d8d02c635481808003000449d857705b206bc4ce400182520002057c939138e184c4dd40ad816e04aa055c0ab015e02b40588bf081b7036c46940e781ce2352077c4c50a5903ae67e8cf881d336142de8d8681cf233c30988a281b724e4097890281b3083c63940d5810620da069c5171f7d033673c83b28193142c7c9408f865e39dc04740bd88ee3cf205cc4b315b102de0918004816b0b2c37d81c90c1605aa059c4ed0a8a2a3c2a540b1815e0d8c601408d800602347308bc6815f02ac056837906c22fca056c37d06f6042a055c31109920dfc1b48db281530a3c53f40a785b63ee2016ce77005901861e9806081431aa40d3403191ee00c44d7409f90b2158c43b40538fa2014c7f8409d873e119a04ac0e71615024e1fb81371cde0212045c3e508f2198c24581830ab208642338555052a07bc75184db0a3a19d2000c0010cdd015600080548113000421c4085800210ea040c001087d01ee00083d080ef00042204067800226e2032c001137d))) (q (q (ReplayFast.packedGroup 6 0x11e1da8aea8087010c0a283e50616052c0238103016204a478e85211a1e09dc76f404787ca3f341f2815f028a042c023830b0112037403a8758808f04a400a8119028101163f28f9f0b120112021c3e502bd00ce023804300663824021c047002e012404480ab005202c4094808f02161d641f281450086073c290861f0c823a22047ce770051012602385d70bb6170c0a580cd00c9011e0948049013e039c3388679028a023c09f804701c61df2023c035016e012407d80470252027c07386790ce2051404780ad1c11011e094809f01ce19e43388145011e13c402385810aa61efa023c4f1066e002c094809f01ce19e40a38b19033a3a4c023413f85e62dd207dc0490252027c07386790ce20514542808f813e023c014804d802a046409f4049825206f40248015011200a473b810b01f50126704804d0f7d0016024800482c73c340024161883e00120afcef50009011602280048143028400240f581ea0012058c0b1000902f605e800481e703cc002406180c20012045c08b00090576151800482af1c0c00241558c2e00120a9c4bd0009032e0658004829f1164002414b82c600120a4c56d0009051e1288004828b0a9c00241359b820012097c7d7000904a62458004823f1234002410b88ee0012081c6a500090406350800481ff1ab400240e987b20012073c4b50009036e259800481af12c400240c7895e001205cc4ad0009027e23c80048107020c6a8813717ad020e088812f17a101ee0938de280d72f6c6b881271af9006666a8ca30032377a034c3d30009019e085883280b7065c002405580aa001200ac54b002a150a029c7a900163a32028c07b04463fe2018cdc3024237ba016c0c71709006e184830c802f02dc00280350252014400d83d904c21d04029801700b600c4016827b020500b606b802d1b1604bc6ae40318e820f0c2d28583044a364406b80311b1630fc14f809f0222165c041405b87b212bc3a0829d026901261678e031c9e1df42ff8794802f001400d83d9025200d400b804904f608a2024c01b000a005c257805107b200d43a08067053a0bc402980491cbe0a4c13b81db1c05005e033800500360f6425780350e82016c2488277059e005c72784290c8e1df2033c00500360f6401a874100a209dc13d858700ce051c6f98111182d019e00d800500a20f6401a874100a6161c6fe80e700d20174607405b8c9e398a00dc051000a04a401a8491003612d4079847904ee019c0a58edf170e09ec136814f07fa039a00dc14900a200140948035016e124425880250036071c21486350c9a016c04480290dc2119c5c3802f09ea39dc19783ad04ee09ec351806b017203fc0818aeb020102e6354800080d705dc08f806b01722e3c0888dd48173049c0618c8680d7301c60680c917fd016e028806300a61794066805a8037001401a80b708ba0fac00d806300a617942eb80b910ce01ac1a884cd09d6016a00dc3eb08ba00142588149001600340288129006a02dc055802904ee0d445c3802f04f6394c0a982d510ce02ec0a286b302ae023c33c822901d2036c00d414580521aa40a2820b005905160148b8708c200941688145000205dc4634153805200bc05583b502a61aa42e98aeb00d1054e05583b5005200bc210800b02ba0a443e48aeb02aa054a0aec3b5005e108404786b30f82040c0adcaeb1065054e5ec8d6f024e35ea0a4c149000a03d4028815300a60bb4043415380a20cc401441498e36054c7f6814882a700142488051025200d425a83310295053e6fe8df3019237820a5c0670051052600284910852071c38d84b1004a108c1cd8234810f179402d4051800a021c13b87590c9e11dc20f83e509220a9c77a8051060209ec0df8088810f1d64327800507ca1c6c23b841f025200d424883d9074a0e7c012842304ee0a9c77a8f1b1dbe05fc13d87230452021a0a3c0e7027602ba09ac023025a175409b8de6825b044409e8daa8047008c6044107824e046c0838be2824b1aa400240198262000a000c0010031047e0a987ee8233152c00a8e3c8113022408c8b4b022227c208cc127019227e2044c08913e9045e16c8272822b333c20b8dc4814f1214053406380c6005429b410b825a26b207fc6b305121a541788e3281df03bc090813d1b3103be5fb811517d903ae08c8dbc81ab03546cd8be50242365206ac0d5027a04646d840d597de04545fc401589da063c275853f00b6005406a800481af1acc6c140d58966360a068c10702563012067c10d00fa39e46f140ad831e09f2044cb47021a2d6a042cc05023a36ea040c0811b4a04446d44081826e04f46f1407d8256049c6d240779bce04346e8406780ce39e4032406788ee02b2032c0651b4e37440958c0880cb01946d0812717d90196083813d1801018e2e5854a80b7016c6a88d6d02562f5a02ac0ab0966008402a81210246379a02acbf71b7e04446de4049829e035408b812f1ac101162458e19047a2e1201ecb9d01922e7a015cc43173604446224023981e04bc5f640219812303c08f8bf6802b012428b802100460e9c015876507460e7c1d281fd008a2e945ee8bc3175e078401e801513ce27941ec847708ce268c1f3841717be195c029c27b0a9500f65d28bdd178607840fe803d024a246a022c13d00a60e9428b8765074e03442f181e902e6) (ReplayFast.packedGroup 6 0x39d43b28355074a348c6a18df1003a14140f080108027000c0078013002a008408881211b7d005600a8019004a01d402c8e750eca0ff400f81111782305c0988baa803f37f4694813119590056505811116f5004e0018019001e005420b89a302523c743b78e770f72009c27a8015082e004a00acc19022237fa009c0130222305c5e08bab0c4a024a009cdfd1a52315465681ad0125000e0018339002603a400a801f134600dc08c8df4803f058473c4015800603a40078415009a268a001c0e9000601344d181190029004601c89a30022313c05f806d014a14d437a80f91e15000e0748002801f003c66b8069003d00a62dd80ae803f336400f8cdd02222ed200fc00f19ae01a45da8a911526336409e81211996333c73c805302160a92007c00f199600bc66e800f1996007c5da80010292016c3b7809f196a05ec0148ce1036e13c461187d5018a338c2df80508053337400085c11359007e00f8cdd0192336200fc00f005e332a007c035176a007c095831b078600f461188330186332463785e1196a323c2718cd900521654137876d19761b9c01d8175001d00f60628832805f0f0c08f80e709d604bc5da802f1846031402040378836104c66c400d806a0032019c001135900b600080b3005100ae0348764804721d44b580951361005608a8dbc801704640118a068007145c00a40018002000c1ea800b028e26c2000c017056e0004015800b029e010c020402b816e21d2005c00b002f03f44b5400b8006028415a80010082005c4d980a705b216e40054017816e000402085b910f2121416d8887002e11d41f784c30356072437d87550c7618dc26c87e506261a2a00bc88708c6216a005c2b5060e1d5470c84871506263c07b841913620ad418387570fba1c4436b865f08ea1bec4a5830d2036112426c807f013615443de8566800300044d1400381d2000400b802d006600a4001815d02161282001c001002e03f40168033016e00a44d180031cea002c01e8041008e23cc01b8615005500de01b896b056a2a0c43a40479346082c4b582b510ea010e003891e808300d4419403d806a010c4194033806a013c01985e502b500ce0298064805b00b4055808f00aa39e2016c0ab002e175c2f2808f1cea05440e888f2802f005c04781c50155005e000803500220d543d484c100de00a2000c035106601040198017006a00040818003007a39e43dc8331065e0a2407480b70156010c2e98721012e05b406c820b118e0c244d9805d005a21d2021c0470bdd000602a8041006639d401a8e7909ea1ee473b81630086017c184806702aa0bec117800080cf2e84626811118a5017e73b87b91cea02a40aa40438066005c020832f051203a4079404181d200cc03280d701d200cc0ae8087005100f60748042806f0304061803c80670f547e687bf1c12172c07a40318a0214bc757863c801b0894006400b8016009c018811d02423722005c00b004e00c46da8127010900c6005802717ea2ff408d8084804f002c01980db0061002e013800b0067036c60a400b8016036c013400b801604f46f7402780160c6c0688033027a2ff2005c02700162dbc58f84eb1081002e005802700be019c01b80a300b239d41d383a50eca014c1008040806f028c02c8e75074e0e7c05e87b91cf2378c6288cab1a4a322c6fc8cdb01ca00dc12284de80cf017c06d8dae80bf002c02f807d1b3d017e00580270146017c03380bd1cf2374c09380ce80bf002c013805f00cf014c03340419a4a322c6fb8d451bf232ac02087a501bd017e1cc83ad075e113c005802706a2017c033c07b1ba5017e08f80e7006a39d42758e8d1cf201cc017814d028a17fc0dd87e30bca074457588051e3e049c076400b804e028c5f58c0b13fe13ac19783330216002c3d481291e7a0e7c78780e70bca01aa013c0a300be2fac4ff8c0501922ff40138c1100b313d408f839f1d11009e60280c917fa27fc29480a3004e01645d98e75177a01d43b2820102622ea2013c5f91cea2ef460280c917fa2ea41fb802701d204ec4d6405f80ce04340888529006a37240388765061e35041d383a5190a39d46f48d1f0f561cb43998729003a3c1c62e805f035602446254071822204346e48b61014604a473a8d1f02f601c408583e5013901c673a8d1f0f72312c1d38c8509ea32a402f86331bd5019e294808080c7018c0338bf702363002033c127024236da031cdd1181204746de405582160572019cda501a23722011c51300290066011812d1bce04dc6d3401381de369c0758c08801b020c6a98d7b027a2f62001c0db000602e402a8063011e39dc2eb8015037a19c40384003801a1d940018671015a02e406b80db004a02240148e751cee1ed41fd82570dc2177c0708aeb03222c743fe400d81b600ca001c0350006177c2e28125015a035c06d80291cea39dc3ec87b508060514006800b1ef21d941aa80d3002602dc05d40138f0a0a3c0094003815a02e406b80db005239d473b87d90f6a100c0a286a700161b343b283550fce00d40de8143077a019c4d180ff0cf206ac04b808d016e05b41028003003202c46e68cd11a7214c45fc40b1882222c475a8854803300646e740ad8a2e175c00a408f81aa041c06a808f17ce044c5f8408f81aa04740958d9680eb031c182404992aa26744d881f11275)) (q (ReplayFast.packedGroup 4 0x34140a980790abe182c024899d016a04e407883f90ede369c06d802c800b027c080805b0009000613b8255002e00cc000887512760ac47f787550eae38643f28711000e0bc40ce8c63133a00244d88663059e04d44d98b851f3e04cc10180970b12003c06d80110776119437240098012054c4d1400790ea005c019893b05623fbc3ab87dd0002002c48f8135000e26c44d184710c9a1d644ce400190ea095400b82d911e624ec15986eb0eaa1d5c3f28711002a006400681091362294c087891f0886055c08b8e21136600fc009872704f6041431a800107fd00460f581ed0021006601a801a800f001c0204015806a0c22000c001006a3d72009c0990081004608f83bc801b00d4048400b808226cc512891e800700440018044800b047c04f80010202022c0ab80570016032c002800c8007036c001401185ce0182007c1490007000c0318065001e00440098dd7024e303a009c11101923002008c06300ca003c03b8c08801f014c0a58e788007003c0018019002630246f380111bea379c0918dbd16d20c6c074802500b239d408f83a5074e37cc6918df11912134c2fc817b002a00ac78e87ad118e012c14e828100510056280800f1a86197401887ab03c21cc40ac877b0b1618fa008cc09024636f45b48035004a0e9c29080751912) (ReplayFast.packedGroup 1 0x2dc0008955002e21d416c82ff06821d543ab8e190e221f744e589a3000626cc00289b10046006423a830d2036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25398 : (runProg 6 (evenMask 217) (s25398,get4 s25398 0) p25398).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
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
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h38 h60 h64 h76 h80 h92 h102 h103 h108 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u92 (R u80 (R u76 Z597 76) 80) 92)
  have u74 := (R u92 (R u80 (R u76 Z603 76) 80) 92)
  have u68 := (R u92 (R u80 (R u76 Z608 76) 80) 92)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4609 u38 38) u60 60) u102 102) u124 124)
  have u81 := (R (R (R (R Z4610 u38 38) u60 60) u102 102) u124 124)
  have u33 := (R (R (R (R Z4611 u38 38) u60 60) u102 102) u124 124)
  have u97 := (R (R (R (R Z4612 u38 38) u60 60) u102 102) u124 124)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s25398 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4804 u38 38) u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1199,(R Z6014 u68 68),Z1199,Z1199⟩,⟨(R (R Z2184 u74 74) u108 108),(R (R Z6862 u64 64) u68 68),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨(R u113 Z2928 113),Z7844,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z259,Z5301,Z259,Z259⟩,⟨(R u92 (R u76 Z1453 76) 92),(R Z6256 u75 75),(R u92 (R u76 Z1453 76) 92),(R u92 (R u76 Z1453 76) 92)⟩,⟨(R u45 Z2385 45),(R (R Z7117 u24 24) u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3208⟩,⟨⟨(R Z534 u12 12),(R (R Z5500 u60 60) u124 124),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),(R Z6480 u24 24),(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u49 Z2577 49),(R Z7510 u24 24),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3413⟩,⟨⟨(R u92 Z1017 92),(R (R Z5757 u38 38) u102 102),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1845,Z6676,Z1845,Z1845⟩,⟨(R Z2783 u102 102),(R (R Z7670 u24 24) u108 108),(R Z2783 u102 102),(R Z2783 u102 102)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4856 u60 60) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1249,Z6070,Z1249,Z1249⟩,⟨Z2229,(R (R Z6920 u24 24) u75 75),Z2229,Z2229⟩,Z2989⟩,⟨⟨Z317,Z5339,Z317,Z317⟩,⟨(R u93 Z1493 93),Z6368,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2446,(R (R Z7265 u74 74) u108 108),Z2446,Z2446⟩,Z3293⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z5557 u38 38) u102 102),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R (R Z1735 u33 33) u38 38),Z6554,(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,⟨(R u113 Z2615 113),(R Z7548 u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3489⟩,⟨⟨(R u93 Z1077 93),(R (R Z5801 u38 38) u102 102),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2007 103),(R Z6728 u68 68),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2818,(R Z7747 u64 64),Z2818,Z2818⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4891 u60 60) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1315,Z6132,Z1315,Z1315⟩,⟨(R (R Z2268 u12 12) u60 60),Z6993,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,(R Z3023 u60 60)⟩,⟨⟨Z357,Z5380,Z357,Z357⟩,⟨(R u29 Z1509 29),(R Z6404 u24 24),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2506 113),(R (R Z7335 u24 24) u75 75),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3319⟩,⟨⟨Z928,(R (R Z5644 u60 60) u124 124),Z928,Z928⟩,⟨(R (R Z1788 u33 33) u39 39),Z6592,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2673,(R Z7613 u108 108),Z2673,Z2673⟩,Z3540⟩,⟨⟨Z1133,(R (R Z5860 u60 60) u124 124),Z1133,Z1133⟩,⟨(R u103 Z2029 103),(R (R Z6805 u64 64) u68 68),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2852,Z7789,Z2852,Z2852⟩,Z3820⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5238 u38 38) u102 102),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1382 u28 28),(R Z6200 u74 74),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2324 109),(R Z7058 u75 75),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z402 u68 68),Z5437,(R Z402 u68 68),(R Z402 u68 68)⟩,⟨(R u29 Z1566 29),Z6444,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2531 49),(R (R Z7391 u64 64) u75 75),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3353⟩,⟨⟨Z967,(R (R Z5708 u38 38) u102 102),Z967,Z967⟩,⟨Z1823,(R Z6636 u108 108),Z1823,Z1823⟩,⟨Z2736,(R (R Z7653 u24 24) u108 108),Z2736,Z2736⟩,Z3620⟩,⟨⟨Z1167,(R Z5978 u68 68),Z1167,Z1167⟩,⟨(R Z2082 u102 102),(R (R (R Z6828 u24 24) u64 64) u68 68),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z2882,(R Z7816 u64 64),Z2882,Z2882⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4819,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1230,(R Z6024 u68 68),Z1230,Z1230⟩,⟨(R (R Z2188 u74 74) u108 108),(R (R (R Z6868 u64 64) u68 68) u108 108),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,Z2942⟩,⟨⟨Z276,(R (R Z5311 u60 60) u124 124),Z276,Z276⟩,⟨(R u29 Z1472 29),(R Z6274 u75 75),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2398 45),(R (R Z7157 u64 64) u108 108),(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5521,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R Z6488 u24 24),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2587 49),Z7531,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3427⟩,⟨⟨(R u92 Z1026 92),Z5770,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R Z1865 u108 108),(R Z6686 u64 64),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2787,(R Z7675 u24 24),Z2787,Z2787⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4865 u60 60) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1253,Z6080,Z1253,Z1253⟩,⟨(R (R Z2238 u75 75) u108 108),(R Z6959 u24 24),(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,(R Z2993 u124 124)⟩,⟨⟨(R u103 Z330 103),Z5363,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u93 Z1497 93),Z6378,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7273 u74 74) u108 108),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3304⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z5574 u60 60) u124 124),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1753,Z6562,Z1753,Z1753⟩,⟨Z2628,(R Z7556 u64 64),Z2628,Z2628⟩,Z3496⟩,⟨⟨(R Z1091 u81 81),(R (R (R (R Z5808 u38 38) u60 60) u102 102) u124 124),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u103 Z2012 103),(R (R Z6759 u68 68) u74 74),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2822,Z7754,Z2822,Z2822⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4903,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u92 Z1335 92),Z6148,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z7013,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3042⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z5388 u38 38) u102 102),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1530 93),Z6418,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2512 113),(R (R (R Z7342 u24 24) u64 64) u75 75),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3325⟩,⟨⟨(R Z933 u81 81),Z5656,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u103 Z1797 103),(R Z6604 u108 108),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2678 u124 124),(R Z7622 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3572⟩,⟨⟨Z1138,(R (R Z5870 u60 60) u124 124),Z1138,Z1138⟩,⟨Z2049,(R (R Z6811 u68 68) u108 108),Z2049,Z2049⟩,⟨Z2870,(R Z7798 u108 108),Z2870,Z2870⟩,Z3830⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z5255 u60 60) u124 124),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u92 Z1391 92),(R Z6212 u74 74),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2329,(R Z7062 u75 75),Z2329,Z2329⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z5463,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u93 Z1580 93),(R Z6456 u24 24),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2550 113),(R Z7494 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3372⟩,⟨⟨(R Z983 u81 81),(R (R Z5721 u38 38) u102 102),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1827,(R (R Z6650 u64 64) u108 108),Z1827,Z1827⟩,⟨(R Z2758 u38 38),(R Z7658 u24 24),(R Z2758 u38 38),(R Z2758 u38 38)⟩,Z3637⟩,⟨⟨Z1179,(R Z5990 u68 68),Z1179,Z1179⟩,⟨(R u109 Z2116 109),(R Z6842 u68 68),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2886,(R Z7823 u108 108),Z2886,Z2886⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4836,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1235,Z6032,Z1235,Z1235⟩,⟨Z2195,(R Z6875 u68 68),Z2195,Z2195⟩,Z2964⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z5317,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u93 Z1485 93),(R (R Z6290 u64 64) u75 75),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7203 u24 24) u74 74),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3243⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z5532,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u92 Z1643 92),Z6536,(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R u49 Z2591 49),Z7540,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3452⟩,⟨⟨(R Z1038 u68 68),Z5777,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R (R Z1869 u68 68) u108 108),Z6696,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2805,(R (R Z7681 u24 24) u64 64),Z2805,Z2805⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4872 u38 38) u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1281 93),Z6094,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2243,(R Z6974 u24 24),Z2243,Z2243⟩,Z2997⟩,⟨⟨(R u103 Z341 103),(R (R Z5370 u60 60) u124 124),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u29 Z1501 29),Z6386,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u80 Z2477 80),(R (R Z7308 u24 24) u75 75),(R u80 Z2477 80),(R u80 Z2477 80)⟩,(R Z3311 u124 124)⟩,⟨⟨(R Z904 u17 17),(R (R Z5599 u38 38) u102 102),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R (R Z1760 u97 97) u102 102),Z6572,(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨Z2651,(R (R Z7571 u24 24) u108 108),Z2651,Z2651⟩,Z3503⟩,⟨⟨(R Z1116 u24 24),(R (R (R (R Z5814 u38 38) u60 60) u102 102) u124 124),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u103 Z2019 103),(R (R Z6770 u68 68) u75 75),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2830 103),(R Z7769 u108 108),(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5199 u38 38) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u92 Z1348 92),Z6164,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u109 Z2316 109),Z7022,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3046 u124 124)⟩,⟨⟨Z383,(R (R Z5405 u60 60) u124 124),Z383,Z383⟩,⟨(R Z1552 u78 78),Z6426,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u49 Z2523 49),(R (R Z7370 u75 75) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3333⟩,⟨⟨Z942,(R (R Z5669 u60 60) u124 124),Z942,Z942⟩,⟨(R u103 Z1808 103),Z6612,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2687 49),(R (R Z7645 u24 24) u108 108),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3594⟩,⟨⟨Z1144,(R Z5958 u68 68),Z1144,Z1144⟩,⟨(R Z2055 u39 39),(R (R Z6819 u24 24) u68 68),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2874,(R (R Z7802 u64 64) u108 108),Z2874,Z2874⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5278 u38 38) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1404,(R Z6222 u74 74),Z1404,Z1404⟩,⟨(R u45 Z2335 45),(R Z7083 u24 24),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3195⟩,⟨⟨(R u14 Z478 14),(R (R Z5474 u38 38) u102 102),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1590 93),(R Z6464 u24 24),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2554 113),(R Z7502 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3385⟩,⟨⟨(R Z988 u81 81),(R (R Z5740 u60 60) u124 124),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1831,Z6658,Z1831,Z1831⟩,⟨Z2764,(R Z7662 u24 24),Z2764,Z2764⟩,Z3644⟩,⟨⟨Z1184,(R Z5998 u68 68),Z1184,Z1184⟩,⟨Z2136,(R (R Z6849 u68 68) u108 108),Z2136,Z2136⟩,⟨Z2890,(R (R Z7829 u64 64) u108 108),Z2890,Z2890⟩,Z4774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4846 u60 60) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1242,Z6052,Z1242,Z1242⟩,⟨Z2205,(R (R Z6883 u64 64) u68 68),Z2205,Z2205⟩,(R Z2972 u60 60)⟩,⟨⟨Z302,Z5326,Z302,Z302⟩,⟨(R u93 Z1489 93),(R Z6354 u24 24),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7230 u24 24) u74 74),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3260⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5550,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u80 Z1652 80),Z6546,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u113 Z2605 113),Z7544,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3463⟩,⟨⟨(R u29 Z1057 29),Z5788,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6719 u24 24) u68 68),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2813 u39 39),(R Z7740 u64 64),(R Z2813 u39 39),(R Z2813 u39 39)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4886 u60 60) u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1293 93),Z6120,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2264 u12 12),(R Z6978 u24 24),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3012⟩,⟨⟨(R u103 Z346 103),Z5375,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u29 Z1505 29),Z6396,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2491 49),(R Z7324 u75 75),(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R Z3315 u124 124)⟩,⟨⟨Z920,(R (R Z5621 u38 38) u102 102),Z920,Z920⟩,⟨Z1765,Z6580,Z1765,Z1765⟩,⟨Z2660,(R Z7605 u108 108),Z2660,Z2660⟩,Z3524⟩,⟨⟨Z1127,(R (R Z5844 u60 60) u124 124),Z1127,Z1127⟩,⟨(R u103 Z2025 103),(R Z6798 u68 68),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2840,(R Z7776 u108 108),Z2840,Z2840⟩,Z3811⟩⟩,⟨⟨⟨Z151,(R (R Z5213 u38 38) u102 102),Z151,Z151⟩,⟨Z1375,(R Z6184 u74 74),Z1375,Z1375⟩,⟨(R u109 Z2320 109),(R (R Z7037 u74 74) u75 75),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3050 u124 124)⟩,⟨⟨(R u80 Z393 80),(R (R Z5422 u38 38) u102 102),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R u29 Z1556 29),Z6434,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2527 49),(R (R (R Z7382 u64 64) u75 75) u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3341⟩,⟨⟨(R Z958 u17 17),Z5687,(R Z958 u17 17),(R Z958 u17 17)⟩,⟨Z1819,(R Z6628 u64 64),Z1819,Z1819⟩,⟨(R u113 Z2719 113),(R Z7649 u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3616⟩,⟨⟨Z1148,(R (R Z5966 u68 68) u75 75),Z1148,Z1148⟩,⟨(R u103 Z2064 103),(R (R Z6823 u24 24) u68 68),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2878,Z7810,Z2878,Z2878⟩,Z3866⟩⟩,⟨⟨⟨Z247,(R (R Z5284 u38 38) u102 102),Z247,Z247⟩,⟨(R u92 (R u76 Z1445 76) 92),(R Z6242 u75 75),(R u92 (R u76 Z1445 76) 92),(R u92 (R u76 Z1445 76) 92)⟩,⟨(R u109 Z2358 109),(R Z7110 u24 24),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3199⟩,⟨⟨Z528,Z5488,Z528,Z528⟩,⟨(R u93 Z1594 93),(R Z6472 u24 24),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2558 113),(R Z7506 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3395⟩,⟨⟨Z999,(R (R Z5750 u60 60) u124 124),Z999,Z999⟩,⟨Z1835,Z6666,Z1835,Z1835⟩,⟨Z2775,(R (R Z7666 u24 24) u64 64),Z2775,Z2775⟩,Z3661⟩,⟨⟨Z1195,(R Z6006 u68 68),Z1195,Z1195⟩,⟨Z2156,(R (R Z6856 u68 68) u108 108),Z2156,Z2156⟩,⟨(R u49 Z2895 49),Z7834,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4806,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1200,(R Z6016 u68 68),Z1200,Z1200⟩,⟨(R (R Z2185 u74 74) u108 108),(R (R Z6863 u68 68) u108 108),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨(R u113 Z2933 113),Z7846,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u14 Z261 14),Z5302,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u92 (R u76 Z1456 76) 92),(R (R Z6266 u75 75) u108 108),(R u92 (R u76 Z1456 76) 92),(R u92 (R u76 Z1456 76) 92)⟩,⟨(R u45 Z2386 45),(R Z7145 u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3209⟩,⟨⟨(R Z535 u12 12),(R (R Z5503 u60 60) u124 124),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R Z6482 u24 24),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2578 49),(R (R Z7511 u24 24) u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3417⟩,⟨⟨(R u92 Z1020 92),(R (R (R (R Z5758 u38 38) u60 60) u102 102) u124 124),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1847,Z6680,Z1847,Z1847⟩,⟨(R Z2784 u102 102),(R (R (R Z7672 u24 24) u64 64) u108 108),(R Z2784 u102 102),(R Z2784 u102 102)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4858,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1250,Z6072,Z1250,Z1250⟩,⟨Z2232,(R (R Z6931 u64 64) u75 75),Z2232,Z2232⟩,Z2990⟩,⟨⟨Z321,(R (R Z5349 u60 60) u124 124),Z321,Z321⟩,⟨(R u93 Z1494 93),Z6370,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2457 u16 16),(R Z7270 u74 74),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3294⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z5558 u38 38) u102 102),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R Z1736 u33 33),Z6556,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2616 113),(R (R Z7551 u64 64) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3491⟩,⟨⟨(R u93 Z1082 93),(R (R (R (R Z5804 u38 38) u60 60) u102 102) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2008 103),(R (R Z6730 u64 64) u68 68),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u103 Z2819 103),(R Z7748 u108 108),(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4895 u60 60) u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1317,Z6138,Z1317,Z1317⟩,⟨(R u45 Z2297 45),(R Z7009 u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3037⟩,⟨⟨Z360,Z5381,Z360,Z360⟩,⟨(R u29 (R u14 Z1510 14) 29),Z6410,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2507 113),(R (R (R Z7336 u24 24) u75 75) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3320⟩,⟨⟨(R Z930 u81 81),(R (R Z5647 u60 60) u124 124),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1789 u33 33),Z6596,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R Z2675 u124 124),(R (R Z7617 u64 64) u108 108),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3555⟩,⟨⟨Z1134,(R (R Z5861 u60 60) u124 124),Z1134,Z1134⟩,⟨Z2030,(R (R Z6806 u24 24) u68 68),Z2030,Z2030⟩,⟨Z2867,(R Z7790 u64 64),Z2867,Z2867⟩,Z3821⟩⟩,⟨⟨⟨Z164,(R (R Z5244 u60 60) u124 124),Z164,Z164⟩,⟨(R Z1383 u28 28),(R Z6204 u74 74),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2325 109),(R Z7059 u75 75),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z406,(R (R Z5445 u38 38) u102 102),Z406,Z406⟩,⟨(R u29 Z1567 29),(R Z6446 u64 64),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2532 49),(R (R Z7394 u64 64) u75 75),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3355⟩,⟨⟨Z970,(R (R Z5714 u60 60) u124 124),Z970,Z970⟩,⟨Z1824,(R Z6638 u108 108),Z1824,Z1824⟩,⟨Z2749,(R Z7654 u24 24),Z2749,Z2749⟩,Z3632⟩,⟨⟨(R Z1169 u24 24),(R Z5980 u68 68),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u45 Z2084 45),(R Z6839 u68 68),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2883,(R Z7818 u108 108),Z2883,Z2883⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4823 u60 60) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1231,(R (R Z6026 u64 64) u68 68),Z1231,Z1231⟩,⟨Z2189,(R Z6869 u68 68),Z2189,Z2189⟩,Z2946⟩,⟨⟨Z285,Z5312,Z285,Z285⟩,⟨(R u29 Z1477 29),(R Z6276 u75 75),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2409 109),Z7158,(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5522,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R Z6490 u24 24) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2588 49),(R Z7532 u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3428⟩,⟨⟨Z1028,(R (R Z5771 u60 60) u124 124),Z1028,Z1028⟩,⟨(R (R Z1866 u68 68) u108 108),Z6690,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2789,(R (R Z7677 u24 24) u64 64),Z2789,Z2789⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4869 u38 38) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1255 29),Z6082,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2239 u75 75) u108 108),Z6963,(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,(R Z2994 u124 124)⟩,⟨⟨(R u103 Z333 103),(R (R Z5364 u38 38) u102 102),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u93 Z1498 93),Z6380,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z7278 u74 74),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3305⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R (R Z5581 u60 60) u124 124),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1754,Z6564,Z1754,Z1754⟩,⟨Z2647,Z7559,Z2647,Z2647⟩,Z3498⟩,⟨⟨Z1095,(R (R Z5809 u38 38) u102 102),Z1095,Z1095⟩,⟨(R u103 Z2013 103),(R (R (R Z6763 u64 64) u68 68) u74 74),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u103 Z2823 103),(R Z7758 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3774⟩⟩,⟨⟨⟨Z113,Z5193,Z113,Z113⟩,⟨(R u92 Z1337 92),Z6150,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u109 Z2313 109),(R Z7017 u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3043⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z5389 u38 38) u102 102),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1531 93),Z6420,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2515 113),(R (R Z7361 u64 64) u75 75),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3326⟩,⟨⟨(R Z934 u81 81),Z5657,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u103 Z1798 103),Z6606,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R Z2679 u124 124),Z7625,(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3575⟩,⟨⟨Z1140,Z5935,Z1140,Z1140⟩,⟨Z2050,(R Z6813 u68 68),Z2050,Z2050⟩,⟨Z2871,(R Z7799 u108 108),Z2871,Z2871⟩,Z3845⟩⟩,⟨⟨⟨Z194,Z5256,Z194,Z194⟩,⟨(R u92 Z1393 92),(R Z6214 u74 74),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u45 Z2330 45),(R Z7064 u75 75),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3158⟩,⟨⟨(R u14 Z465 14),(R (R Z5464 u38 38) u102 102),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1581 93),(R Z6458 u24 24),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2551 113),Z7496,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3373⟩,⟨⟨(R Z984 u81 81),(R (R (R (R Z5722 u38 38) u60 60) u102 102) u124 124),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1828,(R (R Z6652 u64 64) u108 108),Z1828,Z1828⟩,⟨(R Z2759 u38 38),(R (R Z7659 u24 24) u64 64),(R Z2759 u38 38),(R Z2759 u38 38)⟩,Z3639⟩,⟨⟨Z1180,(R Z5992 u68 68),Z1180,Z1180⟩,⟨(R u109 Z2121 109),(R Z6843 u68 68),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2887,(R Z7824 u108 108),Z2887,Z2887⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4837,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1236,(R Z6034 u74 74),Z1236,Z1236⟩,⟨Z2197,(R Z6876 u68 68),Z2197,Z2197⟩,Z2965⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z5318 u38 38) u102 102),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u93 Z1486 93),(R (R Z6292 u64 64) u75 75),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2420 109),(R Z7207 u74 74),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3244⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z5539 u60 60) u124 124),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u92 (R u80 Z1649 80) 92),Z6540,(R u92 (R u80 Z1649 80) 92),(R u92 (R u80 Z1649 80) 92)⟩,⟨(R u113 Z2602 113),Z7541,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3456⟩,⟨⟨Z1042,Z5784,Z1042,Z1042⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z6700 u64 64),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R Z2808 u39 39),(R (R Z7684 u24 24) u64 64),(R Z2808 u39 39),(R Z2808 u39 39)⟩,Z3735⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),(R (R (R (R Z4873 u38 38) u60 60) u102 102) u124 124),(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨(R u93 Z1286 93),(R Z6102 u74 74),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2244,(R (R Z6975 u24 24) u108 108),Z2244,Z2244⟩,(R Z2998 u124 124)⟩,⟨⟨(R u103 Z342 103),Z5371,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1502 29),Z6388,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u80 Z2481 80),(R Z7312 u75 75),(R u80 Z2481 80),(R u80 Z2481 80)⟩,(R Z3312 u124 124)⟩,⟨⟨(R Z906 u17 17),(R (R Z5605 u60 60) u124 124),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R (R Z1761 u97 97) u102 102),(R Z6574 u108 108),(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨(R Z2652 u60 60),(R Z7572 u24 24),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3505⟩,⟨⟨(R Z1119 u24 24),(R (R (R (R Z5815 u38 38) u60 60) u102 102) u124 124),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 Z2021 103),(R (R Z6774 u68 68) u75 75),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2832 103),Z7770,(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3799⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z5204,(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨(R Z1358 u74 74),(R (R Z6170 u74 74) u75 75),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u109 Z2317 109),Z7024,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3047 u124 124)⟩,⟨⟨(R u80 Z387 80),(R (R Z5412 u60 60) u124 124),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1553,Z6428,Z1553,Z1553⟩,⟨(R u49 Z2524 49),(R Z7372 u75 75),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3335⟩,⟨⟨Z953,(R (R Z5676 u38 38) u102 102),Z953,Z953⟩,⟨(R u103 Z1809 103),Z6616,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2708 113),(R Z7646 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3613⟩,⟨⟨Z1145,(R Z5960 u68 68),Z1145,Z1145⟩,⟨(R u103 Z2061 103),(R (R Z6820 u24 24) u68 68),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2875,Z7803,Z2875,Z2875⟩,Z3855⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5281 u38 38) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1412 u75 75),(R Z6226 u74 74),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z7087,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3196⟩,⟨⟨(R Z483 u12 12),(R (R (R (R Z5478 u38 38) u60 60) u102 102) u124 124),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1591 93),(R (R Z6466 u24 24) u108 108),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2555 113),(R Z7503 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3386⟩,⟨⟨Z989,Z5741,Z989,Z989⟩,⟨Z1832,Z6660,Z1832,Z1832⟩,⟨Z2769,(R Z7663 u24 24),Z2769,Z2769⟩,Z3647⟩,⟨⟨Z1186,(R Z6000 u68 68),Z1186,Z1186⟩,⟨Z2150,(R Z6850 u68 68),Z2150,Z2150⟩,⟨Z2891,(R (R Z7831 u64 64) u108 108),Z2891,Z2891⟩,(R (R Z4775 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4848,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1243,(R Z6054 u24 24),Z1243,Z1243⟩,⟨Z2209,(R Z6889 u24 24),Z2209,Z2209⟩,Z2978⟩,⟨⟨Z305,Z5329,Z305,Z305⟩,⟨(R u93 Z1490 93),(R Z6356 u24 24),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2424 109),(R (R (R Z7231 u24 24) u74 74) u108 108),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3261⟩,⟨⟨(R u80 Z758 80),(R (R Z5553 u38 38) u102 102),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1712,Z6548,Z1712,Z1712⟩,⟨(R u113 Z2612 113),(R Z7545 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3464⟩,⟨⟨(R Z1065 u17 17),(R (R Z5798 u38 38) u102 102),(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6723 u68 68),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2815,(R Z7741 u108 108),Z2815,Z2815⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4887,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1299 93),(R Z6122 u24 24),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2265 u12 12) u60 60),(R Z6979 u24 24),(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,Z3016⟩,⟨⟨Z347,Z5376,Z347,Z347⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z6398 u64 64),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2492 49),(R (R Z7331 u64 64) u75 75),(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R Z3316 u124 124)⟩,⟨⟨Z922,(R (R (R (R Z5622 u38 38) u60 60) u102 102) u124 124),Z922,Z922⟩,⟨Z1785,Z6582,Z1785,Z1785⟩,⟨Z2666,Z7606,Z2666,Z2666⟩,Z3527⟩,⟨⟨Z1128,(R (R Z5847 u60 60) u124 124),Z1128,Z1128⟩,⟨(R u103 Z2026 103),(R (R Z6799 u68 68) u108 108),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2841,(R Z7777 u108 108),Z2841,Z2841⟩,Z3813⟩⟩,⟨⟨⟨Z153,(R (R Z5219 u60 60) u124 124),Z153,Z153⟩,⟨Z1376,(R (R Z6186 u24 24) u74 74),Z1376,Z1376⟩,⟨(R u109 Z2321 109),(R (R Z7041 u24 24) u74 74),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3051⟩,⟨⟨(R u80 Z394 80),Z5424,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u29 Z1557 29),Z6436,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2528 49),(R Z7383 u75 75),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3347⟩,⟨⟨(R Z959 u17 17),(R (R Z5690 u60 60) u124 124),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1820,(R Z6630 u108 108),Z1820,Z1820⟩,⟨(R u113 Z2720 113),(R Z7650 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3617⟩,⟨⟨Z1160,(R (R Z5968 u68 68) u75 75),Z1160,Z1160⟩,⟨(R u103 Z2066 103),(R (R Z6824 u24 24) u68 68),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2879,(R Z7811 u64 64),Z2879,Z2879⟩,Z3868⟩⟩,⟨⟨⟨(R u14 Z249 14),Z5292,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u92 (R u76 Z1447 76) 92),(R Z6244 u75 75),(R u92 (R u76 Z1447 76) 92),(R u92 (R u76 Z1447 76) 92)⟩,⟨(R u109 Z2361 109),(R (R Z7111 u24 24) u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3205⟩,⟨⟨Z530,(R (R Z5491 u60 60) u124 124),Z530,Z530⟩,⟨(R u93 Z1595 93),(R Z6474 u24 24),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2574,(R Z7507 u24 24),Z2574,Z2574⟩,Z3397⟩,⟨⟨Z1005,(R (R Z5751 u60 60) u124 124),Z1005,Z1005⟩,⟨Z1836,(R Z6670 u64 64),Z1836,Z1836⟩,⟨Z2778,(R (R Z7667 u24 24) u108 108),Z2778,Z2778⟩,Z3665⟩,⟨⟨Z1196,(R Z6008 u68 68),Z1196,Z1196⟩,⟨Z2170,(R Z6857 u68 68),Z2170,Z2170⟩,⟨(R u49 Z2902 49),Z7835,(R u49 Z2902 49),(R u49 Z2902 49)⟩,(R (R Z4790 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4810 u60 60) u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1228,(R Z6020 u68 68),Z1228,Z1228⟩,⟨(R (R Z2186 u74 74) u108 108),(R (R Z6864 u68 68) u108 108),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨(R u113 Z2934 113),(R Z7848 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u14 Z264 14),(R (R Z5307 u60 60) u124 124),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R (R u92 Z1461 92) u124 124),(R Z6270 u75 75),(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨(R u45 Z2394 45),(R Z7153 u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3211⟩,⟨⟨(R Z536 u12 12),(R (R Z5506 u60 60) u124 124),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z6484 u24 24),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2579 49),Z7523,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3422⟩,⟨⟨Z1022,(R (R Z5759 u38 38) u102 102),Z1022,Z1022⟩,⟨Z1850,Z6682,Z1850,Z1850⟩,⟨(R Z2785 u102 102),(R Z7673 u24 24),(R Z2785 u102 102),(R Z2785 u102 102)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4859 u38 38) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1251,(R Z6074 u108 108),Z1251,Z1251⟩,⟨(R Z2236 u108 108),(R Z6947 u24 24),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z2991⟩,⟨⟨(R Z323 u39 39),Z5352,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1495 93),Z6372,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7271 u64 64) u74 74),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3298⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R Z5569 u60 60) u124 124),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R (R Z1737 u33 33) u38 38),Z6558,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u113 Z2617 113),Z7552,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3493⟩,⟨⟨(R u93 Z1083 93),(R (R Z5805 u38 38) u102 102),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2009 103),(R (R Z6736 u24 24) u68 68),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2820,(R Z7749 u108 108),Z2820,Z2820⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4901 u60 60) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1327,(R Z6142 u108 108),Z1327,Z1327⟩,⟨(R u45 Z2300 45),Z7010,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3038⟩,⟨⟨Z366,(R (R Z5386 u38 38) u102 102),Z366,Z366⟩,⟨(R u93 Z1527 93),Z6412,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2508 113),(R (R Z7337 u24 24) u75 75),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3321⟩,⟨⟨(R Z931 u81 81),(R (R Z5650 u60 60) u124 124),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R Z1791 u33 33) u39 39),(R Z6600 u64 64),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R Z2676 u124 124),Z7618,(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3559⟩,⟨⟨Z1135,(R (R Z5866 u60 60) u124 124),Z1135,Z1135⟩,⟨Z2047,(R Z6809 u68 68),Z2047,Z2047⟩,⟨Z2868,(R Z7796 u64 64),Z2868,Z2868⟩,Z3823⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z5249 u38 38) u102 102),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u92 Z1388 92),(R (R Z6206 u74 74) u108 108),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u109 Z2326 109),(R Z7060 u75 75),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u1 Z408 1),Z5458,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1568 29),(R Z6448 u64 64),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2548,(R Z7489 u24 24),Z2548,Z2548⟩,Z3357⟩,⟨⟨Z979,Z5716,Z979,Z979⟩,⟨Z1825,(R Z6640 u108 108),Z1825,Z1825⟩,⟨Z2756,(R Z7655 u24 24),Z2756,Z2756⟩,Z3633⟩,⟨⟨(R Z1172 u24 24),(R (R Z5982 u24 24) u68 68),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z2110 109),(R Z6840 u68 68),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2884,(R Z7820 u108 108),Z2884,Z2884⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4829 u38 38) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1232,(R (R Z6028 u64 64) u68 68),Z1232,Z1232⟩,⟨Z2192,(R Z6871 u68 68),Z2192,Z2192⟩,Z2953⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z5315,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z6282 u75 75),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7165,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3237⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5529 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u92 Z1637 92),(R (R Z6492 u24 24) u64 64),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R u49 Z2589 49),(R Z7538 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3430⟩,⟨⟨(R u92 Z1030 92),Z5773,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R Z1867 u68 68),Z6692,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2796,(R Z7678 u24 24),Z2796,Z2796⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4870 u38 38) u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1267 29),Z6086,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R Z2240 u75 75) u108 108),(R Z6972 u24 24),(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,(R Z2995 u124 124)⟩,⟨⟨(R u103 Z335 103),Z5366,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u93 Z1499 93),Z6382,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u80 Z2471 80),(R (R Z7282 u64 64) u74 74),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3306⟩,⟨⟨Z883,(R (R Z5584 u60 60) u124 124),Z883,Z883⟩,⟨Z1758,(R Z6568 u64 64),Z1758,Z1758⟩,⟨(R Z2649 u60 60),(R Z7568 u24 24),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3500⟩,⟨⟨Z1114,(R (R (R (R Z5811 u38 38) u60 60) u102 102) u124 124),Z1114,Z1114⟩,⟨(R u103 Z2015 103),(R (R Z6766 u68 68) u75 75),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2827 103),Z7761,(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5194,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u92 Z1344 92),Z6158,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u109 Z2314 109),(R Z7019 u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3044⟩,⟨⟨(R u80 Z381 80),Z5397,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u93 Z1533 93),(R Z6422 u108 108),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7362 u75 75),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3327⟩,⟨⟨Z936,(R (R Z5660 u60 60) u124 124),Z936,Z936⟩,⟨Z1799,Z6608,Z1799,Z1799⟩,⟨(R Z2680 u124 124),(R Z7643 u24 24),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3589⟩,⟨⟨Z1142,(R Z5954 u68 68),Z1142,Z1142⟩,⟨(R (R Z2052 u38 38) u39 39),(R Z6815 u68 68),(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨Z2872,(R Z7800 u108 108),Z2872,Z2872⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5259 u38 38) u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u92 Z1395 92),(R Z6218 u74 74),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u45 Z2332 45),(R Z7066 u75 75),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u14 Z466 14),(R (R Z5470 u60 60) u124 124),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1582 93),(R Z6460 u24 24),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2552 113),Z7498,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3375⟩,⟨⟨(R Z985 u81 81),(R (R Z5724 u38 38) u102 102),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1829,Z6654,Z1829,Z1829⟩,⟨(R Z2760 u38 38),(R (R Z7660 u24 24) u108 108),(R Z2760 u38 38),(R Z2760 u38 38)⟩,Z3641⟩,⟨⟨Z1181,(R Z5994 u68 68),Z1181,Z1181⟩,⟨(R u109 Z2122 109),(R (R Z6847 u64 64) u68 68),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2888,(R Z7825 u108 108),Z2888,Z2888⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z4838,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1237,Z6046,Z1237,Z1237⟩,⟨Z2198,(R (R Z6877 u64 64) u68 68),Z2198,Z2198⟩,(R Z2969 u60 60)⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z5321,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u93 Z1487 93),Z6350,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2421 109),(R (R Z7215 u24 24) u74 74),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3258⟩,⟨⟨Z724,Z5541,Z724,Z724⟩,⟨(R u92 Z1650 92),(R Z6542 u108 108),(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨(R u113 Z2603 113),Z7542,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3460⟩,⟨⟨(R u29 Z1044 29),(R (R Z5786 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1871,(R Z6708 u64 64),Z1871,Z1871⟩,⟨Z2809,Z7733,Z2809,Z2809⟩,Z3741⟩⟩,⟨⟨⟨Z88,(R (R Z4874 u38 38) u102 102),Z88,Z88⟩,⟨(R u93 Z1287 93),Z6114,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2247,(R Z6976 u24 24),Z2247,Z2247⟩,Z2999⟩,⟨⟨(R u103 Z344 103),Z5372,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z6392,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R Z2482 u108 108),(R (R Z7319 u64 64) u75 75),(R Z2482 u108 108),(R Z2482 u108 108)⟩,(R Z3313 u124 124)⟩,⟨⟨(R Z907 u17 17),(R (R Z5614 u60 60) u124 124),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R Z1762 u97 97),(R Z6576 u108 108),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R Z2653 u60 60),(R Z7575 u24 24),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3506⟩,⟨⟨Z1122,(R (R Z5816 u38 38) u102 102),Z1122,Z1122⟩,⟨(R u103 Z2022 103),(R (R (R Z6778 u64 64) u68 68) u75 75),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2833 103),Z7771,(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3800⟩⟩,⟨⟨⟨Z147,(R (R Z5205 u60 60) u124 124),Z147,Z147⟩,⟨Z1360,(R Z6178 u74 74),Z1360,Z1360⟩,⟨(R u109 Z2318 109),(R Z7026 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3048 u124 124)⟩,⟨⟨(R u80 Z388 80),(R (R Z5415 u60 60) u124 124),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u29 Z1554 29),Z6430,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2525 49),(R Z7375 u75 75),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3337⟩,⟨⟨Z955,(R (R (R (R Z5677 u38 38) u60 60) u102 102) u124 124),Z955,Z955⟩,⟨(R Z1815 u97 97),Z6620,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2713 113),(R Z7647 u24 24),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3614⟩,⟨⟨Z1146,(R (R Z5962 u68 68) u74 74),Z1146,Z1146⟩,⟨(R u103 Z2062 103),(R (R Z6821 u24 24) u68 68),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2876,Z7805,Z2876,Z2876⟩,Z3857⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R (R Z5282 u38 38) u60 60) u102 102) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u92 Z1440 92),(R (R Z6232 u64 64) u74 74),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z7095 u24 24),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3197⟩,⟨⟨Z524,(R (R Z5479 u38 38) u102 102),Z524,Z524⟩,⟨(R u93 Z1592 93),(R (R Z6468 u24 24) u108 108),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2556 113),(R Z7504 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3388⟩,⟨⟨Z992,Z5742,Z992,Z992⟩,⟨Z1833,Z6662,Z1833,Z1833⟩,⟨Z2771,(R Z7664 u24 24),Z2771,Z2771⟩,Z3649⟩,⟨⟨Z1190,(R (R Z6002 u68 68) u108 108),Z1190,Z1190⟩,⟨Z2151,(R Z6851 u68 68),Z2151,Z2151⟩,⟨Z2892,(R (R Z7832 u64 64) u108 108),Z2892,Z2892⟩,(R (R Z4781 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4849,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1246,Z6062,Z1246,Z1246⟩,⟨Z2210,(R (R Z6905 u24 24) u74 74),Z2210,Z2210⟩,Z2979⟩,⟨⟨Z308,Z5330,Z308,Z308⟩,⟨(R u93 Z1491 93),Z6362,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2435,(R (R Z7235 u24 24) u74 74),Z2435,Z2435⟩,Z3263⟩,⟨⟨(R Z776 u75 75),(R (R Z5554 u38 38) u102 102),(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R (R Z1733 u33 33) u38 38),Z6550,(R (R Z1733 u33 33) u38 38),(R (R Z1733 u33 33) u38 38)⟩,⟨(R u113 Z2613 113),(R Z7546 u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3465⟩,⟨⟨(R u93 Z1070 93),(R (R (R (R Z5799 u38 38) u60 60) u102 102) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1917 109),(R (R Z6724 u68 68) u108 108),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u103 Z2816 103),Z7742,(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4888,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1304 u81 81),(R Z6124 u24 24),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z6980 u24 24),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,Z3018⟩,⟨⟨Z353,Z5378,Z353,Z353⟩,⟨(R u29 Z1507 29),(R Z6400 u64 64),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2496 49),(R (R Z7333 u24 24) u75 75),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3317⟩,⟨⟨Z926,(R (R Z5624 u38 38) u102 102),Z926,Z926⟩,⟨(R (R Z1786 u33 33) u39 39),Z6584,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2667,(R Z7611 u64 64),Z2667,Z2667⟩,Z3528⟩,⟨⟨Z1131,(R (R Z5851 u60 60) u124 124),Z1131,Z1131⟩,⟨(R u103 Z2027 103),(R Z6801 u68 68),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2843,(R (R Z7781 u64 64) u108 108),Z2843,Z2843⟩,Z3816⟩⟩,⟨⟨⟨Z160,(R (R Z5226 u38 38) u102 102),Z160,Z160⟩,⟨Z1378,(R (R Z6188 u24 24) u74 74),Z1378,Z1378⟩,⟨(R u109 Z2322 109),(R Z7055 u75 75),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3105⟩,⟨⟨Z395,(R (R Z5428 u60 60) u124 124),Z395,Z395⟩,⟨(R u29 Z1564 29),Z6438,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2529 49),(R (R Z7387 u64 64) u75 75),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3351⟩,⟨⟨(R Z960 u17 17),(R (R Z5705 u60 60) u124 124),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1821,(R Z6632 u108 108),Z1821,Z1821⟩,⟨Z2731,(R (R Z7651 u24 24) u64 64),Z2731,Z2731⟩,Z3618⟩,⟨⟨Z1161,(R Z5974 u68 68),Z1161,Z1161⟩,⟨Z2073,(R (R Z6825 u24 24) u68 68),Z2073,Z2073⟩,⟨Z2880,(R Z7814 u64 64),Z2880,Z2880⟩,Z3874⟩⟩,⟨⟨⟨(R u14 Z255 14),(R (R Z5295 u60 60) u124 124),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u92 Z1450 92),(R (R Z6246 u24 24) u75 75),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R (R Z2381 u78 78) u102 102),(R Z7112 u24 24),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,Z3206⟩,⟨⟨Z531,Z5493,Z531,Z531⟩,⟨Z1604,(R Z6476 u24 24),Z1604,Z1604⟩,⟨Z2575,(R Z7508 u24 24),Z2575,Z2575⟩,Z3399⟩,⟨⟨(R (R Z1015 u24 24) u28 28),(R (R Z5754 u38 38) u102 102),(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1837,(R Z6672 u64 64),Z1837,Z1837⟩,⟨(R Z2781 u102 102),(R (R Z7668 u24 24) u108 108),(R Z2781 u102 102),(R Z2781 u102 102)⟩,Z3668⟩,⟨⟨Z1197,(R Z6010 u68 68),Z1197,Z1197⟩,⟨Z2179,(R Z6858 u68 68),Z2179,Z2179⟩,⟨(R u49 Z2913 49),(R Z7841 u64 64),(R u49 Z2913 49),(R u49 Z2913 49)⟩,(R (R Z4796 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4815,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1229,(R Z6022 u68 68),Z1229,Z1229⟩,⟨(R Z2187 u74 74),(R (R Z6866 u68 68) u108 108),(R Z2187 u74 74),(R Z2187 u74 74)⟩,(R u113 Z2939 113)⟩,⟨⟨(R Z270 u38 38),(R (R Z5310 u60 60) u124 124),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u29 Z1468 29),(R Z6272 u75 75),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2395 45),(R Z7155 u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z537 u12 12),(R (R Z5507 u60 60) u124 124),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z6486 u24 24),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2586 49),(R Z7524 u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3424⟩,⟨⟨(R u92 Z1024 92),(R (R Z5760 u38 38) u102 102),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1856,Z6684,Z1856,Z1856⟩,⟨(R Z2786 u102 102),(R Z7674 u24 24),(R Z2786 u102 102),(R Z2786 u102 102)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4862,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1252,Z6078,Z1252,Z1252⟩,⟨(R (R Z2237 u75 75) u108 108),Z6951,(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,Z2992⟩,⟨⟨Z329,Z5356,Z329,Z329⟩,⟨(R u93 Z1496 93),(R Z6374 u108 108),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7272 u74 74) u108 108),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3299⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z5571,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1752,Z6560,Z1752,Z1752⟩,⟨Z2626,Z7554,Z2626,Z2626⟩,Z3495⟩,⟨⟨(R u93 Z1088 93),(R (R Z5806 u38 38) u102 102),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 Z2010 103),(R (R (R Z6752 u24 24) u68 68) u74 74),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u103 Z2821 103),(R (R Z7753 u64 64) u108 108),(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4902 u60 60) u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1330 u28 28),Z6146,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u45 Z2304 45),Z7012,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3041⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R (R (R Z5387 u38 38) u60 60) u102 102) u124 124),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1528 93),Z6416,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2511 113),(R (R Z7339 u24 24) u75 75),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3323⟩,⟨⟨(R Z932 u81 81),(R (R Z5654 u38 38) u102 102),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u103 Z1796 103),(R Z6602 u108 108),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2677,Z7620,Z2677,Z2677⟩,Z3566⟩,⟨⟨Z1137,(R (R Z5869 u60 60) u124 124),Z1137,Z1137⟩,⟨Z2048,(R Z6810 u68 68),Z2048,Z2048⟩,⟨Z2869,(R Z7797 u108 108),Z2869,Z2869⟩,Z3824⟩⟩,⟨⟨⟨(R Z166 u12 12),Z5252,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u92 Z1390 92),(R Z6210 u74 74),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u109 Z2328 109),(R (R Z7061 u75 75) u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u1 Z420 1),(R (R Z5461 u60 60) u124 124),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1569 29),(R Z6454 u24 24),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2549 113),Z7493,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3359⟩,⟨⟨Z980,(R (R Z5718 u38 38) u102 102),Z980,Z980⟩,⟨Z1826,(R Z6642 u108 108),Z1826,Z1826⟩,⟨(R Z2757 u38 38),(R Z7657 u24 24),(R Z2757 u38 38),(R Z2757 u38 38)⟩,Z3635⟩,⟨⟨Z1175,(R (R Z5984 u24 24) u68 68),Z1175,Z1175⟩,⟨(R u109 Z2115 109),(R (R Z6841 u68 68) u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2885,(R (R Z7822 u64 64) u108 108),Z2885,Z2885⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4835 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1234,Z6030,Z1234,Z1234⟩,⟨Z2193,(R (R Z6873 u64 64) u68 68),Z2193,Z2193⟩,Z2956⟩,⟨⟨(R Z296 u102 102),Z5316,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u93 Z1484 93),(R Z6286 u75 75),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2411 109),(R (R (R Z7187 u64 64) u74 74) u75 75),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3242⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z5531,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u92 (R u80 Z1638 80) 92),Z6534,(R u92 (R u80 Z1638 80) 92),(R u92 (R u80 Z1638 80) 92)⟩,⟨(R u49 Z2590 49),(R Z7539 u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3451⟩,⟨⟨(R u92 Z1033 92),(R (R Z5776 u60 60) u124 124),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R (R Z1868 u68 68) u108 108),Z6694,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2802,(R Z7680 u24 24),Z2802,Z2802⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4871 u38 38) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1278 u17 17),Z6090,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R Z2241 u75 75),(R Z6973 u24 24),(R Z2241 u75 75),(R Z2241 u75 75)⟩,(R Z2996 u124 124)⟩,⟨⟨(R u103 Z336 103),Z5367,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1500,Z6384,Z1500,Z1500⟩,⟨(R u80 Z2476 80),(R Z7285 u74 74),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3310⟩,⟨⟨Z894,(R (R Z5585 u60 60) u124 124),Z894,Z894⟩,⟨(R (R Z1759 u97 97) u102 102),Z6570,(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨(R Z2650 u60 60),(R Z7570 u24 24),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3501⟩,⟨⟨Z1115,(R (R Z5813 u38 38) u102 102),Z1115,Z1115⟩,⟨(R u103 Z2016 103),(R (R (R Z6767 u24 24) u68 68) u75 75),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2829 103),(R Z7762 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5198,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u92 Z1346 92),Z6160,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u109 Z2315 109),(R (R Z7021 u64 64) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3045⟩,⟨⟨Z382,(R (R Z5400 u60 60) u124 124),Z382,Z382⟩,⟨(R u93 Z1535 93),(R Z6424 u108 108),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2522,(R (R Z7369 u64 64) u75 75),Z2522,Z2522⟩,Z3328⟩,⟨⟨Z941,Z5666,Z941,Z941⟩,⟨Z1800,Z6610,Z1800,Z1800⟩,⟨(R u49 Z2682 49),(R Z7644 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3591⟩,⟨⟨Z1143,(R Z5956 u68 68),Z1143,Z1143⟩,⟨(R (R Z2053 u38 38) u39 39),(R (R Z6817 u64 64) u68 68),(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨Z2873,(R Z7801 u108 108),Z2873,Z2873⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5265 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1401,(R Z6220 u74 74),Z1401,Z1401⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z7067 u64 64) u75 75),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u14 Z476 14),Z5472,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1583 93),(R Z6462 u24 24),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2553 113),(R Z7500 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3382⟩,⟨⟨(R Z986 u81 81),(R (R Z5735 u60 60) u124 124),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1830,Z6656,Z1830,Z1830⟩,⟨Z2762,(R Z7661 u24 24),Z2762,Z2762⟩,Z3642⟩,⟨⟨Z1182,(R Z5996 u68 68),Z1182,Z1182⟩,⟨(R Z2133 u97 97),(R Z6848 u68 68),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2889,(R (R Z7826 u64 64) u108 108),Z2889,Z2889⟩,Z4768⟩⟩⟩,⟨⟨⟨⟨Z35,Z4842,Z35,Z35⟩,⟨Z1240,Z6050,Z1240,Z1240⟩,⟨Z2199,(R (R Z6882 u64 64) u68 68),Z2199,Z2199⟩,(R Z2970 u60 60)⟩,⟨⟨Z300,(R (R Z5324 u60 60) u124 124),Z300,Z300⟩,⟨(R u93 Z1488 93),Z6352,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z7229 u24 24) u74 74),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3259⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z5542 u38 38) u102 102),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u92 (R u80 Z1651 80) 92),(R Z6544 u108 108),(R u92 (R u80 Z1651 80) 92),(R u92 (R u80 Z1651 80) 92)⟩,⟨(R u113 Z2604 113),Z7543,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3462⟩,⟨⟨(R u29 Z1051 29),(R (R Z5787 u60 60) u124 124),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R (R (R Z1894 u33 33) u38 38) u39 39),(R Z6712 u64 64),(R (R (R Z1894 u33 33) u38 38) u39 39),(R (R (R Z1894 u33 33) u38 38) u39 39)⟩,⟨(R Z2810 u39 39),(R Z7734 u108 108),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4875 u38 38) u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1292 93),Z6118,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2253,(R Z6977 u24 24),Z2253,Z2253⟩,Z3011⟩,⟨⟨(R u103 Z345 103),(R (R Z5373 u38 38) u102 102),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 Z1504 29),Z6394,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2490 49),(R Z7323 u75 75),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3314⟩,⟨⟨(R Z908 u17 17),Z5616,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R (R Z1763 u97 97) u102 102),Z6578,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R Z2654 u60 60),(R (R Z7577 u24 24) u64 64),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3512⟩,⟨⟨Z1124,(R (R Z5840 u60 60) u124 124),Z1124,Z1124⟩,⟨(R u103 Z2024 103),(R (R Z6794 u24 24) u68 68),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2835,(R Z7775 u64 64),Z2835,Z2835⟩,Z3810⟩⟩,⟨⟨⟨Z148,Z5207,Z148,Z148⟩,⟨Z1374,(R Z6182 u74 74),Z1374,Z1374⟩,⟨(R u109 Z2319 109),Z7029,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3049 u124 124)⟩,⟨⟨Z389,(R (R Z5416 u60 60) u124 124),Z389,Z389⟩,⟨(R u29 Z1555 29),Z6432,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2526 49),(R (R Z7376 u64 64) u75 75),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3339⟩,⟨⟨(R Z957 u17 17),(R (R Z5679 u38 38) u102 102),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1818,(R Z6626 u64 64),Z1818,Z1818⟩,⟨(R u113 Z2714 113),(R Z7648 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3615⟩,⟨⟨Z1147,(R (R Z5964 u68 68) u74 74),Z1147,Z1147⟩,⟨(R u103 Z2063 103),(R (R (R Z6822 u24 24) u68 68) u108 108),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2877,(R Z7807 u64 64),Z2877,Z2877⟩,Z3861⟩⟩,⟨⟨⟨Z244,(R (R Z5283 u38 38) u102 102),Z244,Z244⟩,⟨(R u92 (R u76 Z1442 76) 92),(R Z6238 u75 75),(R u92 (R u76 Z1442 76) 92),(R u92 (R u76 Z1442 76) 92)⟩,⟨(R u109 Z2356 109),(R Z7108 u24 24),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3198⟩,⟨⟨Z525,(R (R Z5480 u38 38) u102 102),Z525,Z525⟩,⟨(R u93 Z1593 93),(R Z6470 u24 24),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2557 113),(R (R Z7505 u24 24) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3393⟩,⟨⟨Z993,(R (R Z5747 u60 60) u124 124),Z993,Z993⟩,⟨Z1834,Z6664,Z1834,Z1834⟩,⟨Z2773,(R Z7665 u24 24),Z2773,Z2773⟩,Z3651⟩,⟨⟨Z1193,(R (R Z6004 u68 68) u108 108),Z1193,Z1193⟩,⟨Z2152,(R (R Z6855 u64 64) u68 68),Z2152,Z2152⟩,⟨Z2893,Z7833,Z2893,Z2893⟩,Z4788⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4850 u38 38) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1248,Z6068,Z1248,Z1248⟩,⟨Z2212,(R Z6909 u74 74),Z2212,Z2212⟩,Z2982⟩,⟨⟨Z314,(R (R Z5331 u38 38) u102 102),Z314,Z314⟩,⟨(R u93 Z1492 93),Z6366,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2440,(R (R Z7264 u64 64) u74 74),Z2440,Z2440⟩,Z3292⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R (R (R Z5556 u38 38) u60 60) u102 102) u124 124),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R (R Z1734 u33 33) u38 38),Z6552,(R (R Z1734 u33 33) u38 38),(R (R Z1734 u33 33) u38 38)⟩,⟨(R u113 Z2614 113),(R Z7547 u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3488⟩,⟨⟨(R u93 Z1076 93),(R (R Z5800 u38 38) u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2004 103),(R Z6725 u68 68),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2817,Z7743,Z2817,Z2817⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4890,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1307,Z6130,Z1307,Z1307⟩,⟨(R (R Z2267 u12 12) u60 60),(R (R Z6981 u24 24) u64 64),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,(R Z3021 u60 60)⟩,⟨⟨Z354,(R (R Z5379 u60 60) u124 124),Z354,Z354⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z6402 u24 24),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7334 u24 24) u75 75),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3318⟩,⟨⟨Z927,(R (R Z5635 u60 60) u124 124),Z927,Z927⟩,⟨(R (R Z1787 u33 33) u39 39),Z6588,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2670,(R Z7612 u108 108),Z2670,Z2670⟩,Z3536⟩,⟨⟨Z1132,(R (R Z5854 u60 60) u124 124),Z1132,Z1132⟩,⟨(R u103 Z2028 103),(R Z6803 u68 68),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2846,(R Z7786 u64 64),Z2846,Z2846⟩,Z3818⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5232 u60 60) u124 124),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1380,(R Z6194 u74 74),Z1380,Z1380⟩,⟨(R u109 Z2323 109),(R (R Z7056 u24 24) u75 75),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u80 Z399 80),(R (R Z5434 u38 38) u102 102),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R u29 Z1565 29),Z6440,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2530 49),(R Z7390 u75 75),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3352⟩,⟨⟨(R Z962 u17 17),Z5707,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1822,(R Z6634 u108 108),Z1822,Z1822⟩,⟨Z2734,(R Z7652 u24 24),Z2734,Z2734⟩,Z3619⟩,⟨⟨Z1165,(R Z5976 u68 68),Z1165,Z1165⟩,⟨Z2075,(R (R Z6827 u24 24) u68 68),Z2075,Z2075⟩,⟨Z2881,Z7815,Z2881,Z2881⟩,Z3875⟩⟩,⟨⟨⟨(R u14 Z258 14),(R (R Z5300 u60 60) u124 124),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u92 (R u76 Z1451 76) 92),(R Z6254 u75 75),(R u92 (R u76 Z1451 76) 92),(R u92 (R u76 Z1451 76) 92)⟩,⟨(R u45 Z2383 45),(R Z7115 u24 24),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3207⟩,⟨⟨(R Z533 u12 12),(R (R Z5496 u60 60) u124 124),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1606,(R Z6478 u24 24),Z1606,Z1606⟩,⟨(R u49 Z2576 49),(R Z7509 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3412⟩,⟨⟨Z1016,(R (R Z5755 u38 38) u102 102),Z1016,Z1016⟩,⟨Z1838,Z6674,Z1838,Z1838⟩,⟨Z2782,(R (R Z7669 u24 24) u108 108),Z2782,Z2782⟩,Z3689⟩,⟨⟨Z1198,(R Z6012 u68 68),Z1198,Z1198⟩,⟨(R Z2183 u108 108),(R Z6860 u68 68),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2921 113),(R Z7842 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4798⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25398 ok25398)
