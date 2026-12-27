import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1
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
private def s33396 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9445881521099197104318) (lf 57349) (lf 57349)) (node (lf 95119098552453) (lf 15033172003) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564847) (lf 7379481350381815316524) (lf 1564847) (lf 1564847)) (node (lf 8523604055) (lf 7305586270103599759372) (lf 8523604055) (lf 8523604055))) (node (node (lf 1188959098322862084) (lf 3391773) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 26941055082509) (lf 1008922871206674499) (lf 26941055082509) (lf 26941055082509)) (node (lf 110514274869385) (lf 1130485979237498892) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274567) (lf 1153002877057630228) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731956875) (lf 3260743) (lf 9731956875) (lf 9731956875)) (node (lf 64324987412517) (lf 12080971828) (lf 64324987412517) (lf 64324987412517)) (node (lf 7449665551) (lf 91262686642203) (lf 7449665551) (lf 7449665551)) (node (lf 7449960495) (lf 9076689904751377694788) (lf 7449960495) (lf 7449960495))) (node (node (lf 810733704834072708) (lf 3277175) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 171528109367348) (lf 139651667968076) (lf 171528109367348) (lf 171528109367348)) (node (lf 12618104422856248573974) (lf 1153059508886437992) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 17114783987))) (node (node (node (lf 1204363) (lf 17249067233) (lf 1204363) (lf 1204363)) (node (lf 10846928735012479320070) (lf 918841536836894748) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 140750441906360) (lf 9371810776238875213870) (lf 140750441906360) (lf 140750441906360)) (node (lf 1153045214564942032) (lf 828739301008605196) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 900812294115631236) (lf 3326247) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1062952877763674252) (lf 105562780467216) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1663051) (lf 1153059502712422412) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 936838887815643172) (lf 15503777959) (lf 15503777959))) (node (node (lf 1140957193) (lf 3424597) (lf 1140957193) (lf 1140957193)) (node (lf 103916265447573) (lf 116559775957036) (lf 103916265447573) (lf 103916265447573)) (node (lf 53331750363153) (lf 138004279394352) (lf 53331750363153) (lf 53331750363153)) (node (lf 15906709713) (lf 9445840980998586548332) (lf 15906709713) (lf 15906709713))) (node (node (lf 963870385950048390) (lf 3441023) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 352283) (lf 7379472334386467536924) (lf 352283) (lf 352283)) (node (lf 15101239497) (lf 6789032397843495747592) (lf 15101239497) (lf 15101239497)) (lf 2105591))) (node (node (node (lf 9463472261) (lf 3219847) (lf 9463472261) (lf 9463472261)) (node (lf 8486322021408760414342) (lf 139649252048931) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 117111747289221) (lf 9371954901322555981888) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990887) (lf 8707745985290935238668) (lf 1990887) (lf 1990887))) (node (node (lf 42334217707533) (lf 3375413) (lf 42334217707533) (lf 42334217707533)) (node (lf 131403384971431) (lf 1144006673993547792) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939109294114947140) (lf 137998641790996) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1925227) (lf 8707800041680603316260) (lf 1925227) (lf 1925227))) (node (node (lf 936828446616682632) (lf 3375457) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 65425170178103) (lf 105565196386356) (lf 65425170178103) (lf 65425170178103)) (node (lf 14295916691) (lf 891820483057057819) (lf 14295916691) (lf 14295916691)) (lf 2007157)) (node (node (lf 120958896808076) (lf 963849490866397200) (lf 120958896808076) (lf 120958896808076)) (node (lf 4362575901) (lf 1135001675372658732) (lf 4362575901) (lf 4362575901)) (node (lf 2056415) (lf 891787497708060680) (lf 2056415) (lf 2056415)) (lf 1040507))) (node (node (node (lf 2617368583) (lf 3457291) (lf 2617368583) (lf 2617368583)) (node (lf 1044936279962452104) (lf 1144019866924613667) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1035937878814244998) (lf 1130484879457419272) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315693605) (lf 6051207674188580175886) (lf 7315693605) (lf 7315693605))) (node (node (lf 95118293082253) (lf 3440955) (lf 95118293082253) (lf 95118293082253)) (node (lf 1369121227842879504) (lf 9372080975723843518480) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 8117504253868195217548) (lf 1130504671606538262) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13429720636300764741676) (lf 936856480001851440) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 29139004465171) (lf 3391851) (lf 29139004465171) (lf 29139004465171)) (node (lf 101717107859607) (lf 109964048269376) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832804037) (lf 1130537660177088582) (lf 14832804037) (lf 14832804037)) (lf 16443547829)) (node (node (lf 1335331) (lf 12214362166) (lf 1335331) (lf 1335331)) (node (lf 16980091053) (lf 1008911880922333248) (lf 16980091053) (lf 16980091053)) (node (lf 15101305045) (lf 9076861008551869251592) (lf 15101305045) (lf 15101305045)) (lf 9445872513900345131196)))) (node (node (node (node (lf 548871) (lf 70927023841345) (lf 548871) (lf 548871)) (node (lf 125905424130181) (lf 16912769148) (lf 125905424130181) (lf 125905424130181)) (node (lf 4362592305) (lf 8265006130714777223212) (lf 4362592305) (lf 4362592305)) (node (lf 1843423) (lf 7231862344203410636812) (lf 1843423) (lf 1843423))) (node (node (lf 1188989885118226436) (lf 3178785) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 90673421238059478307651620) (lf 1144031966183538774) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638012103) (lf 882782497342185484) (lf 15638012103) (lf 15638012103)) (node (lf 7986798663) (lf 6125057705276382412822) (lf 7986798663) (lf 7986798663))) (node (node (lf 11745222791) (lf 3391821) (lf 11745222791) (lf 11745222791)) (node (lf 64325255864357) (lf 13691584588) (lf 64325255864357) (lf 64325255864357)) (node (lf 12322920488879407022094) (lf 1130512369261789222) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 16040943791) (lf 9445777908613570691140) (lf 16040943791) (lf 16040943791))) (node (node (lf 954862087519248516) (lf 3187075) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 106115288719529) (lf 139652204838996) (lf 106115288719529) (lf 106115288719529)) (node (lf 14967038103) (lf 1108015258960576620) (lf 14967038103) (lf 14967038103)) (lf 17114783959))) (node (node (node (lf 1597587) (lf 17249050849) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 1144021518205829148) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 680003) (lf 8265006135112823734324) (lf 680003) (lf 680003)) (node (lf 827427) (lf 1044912086343614476) (lf 827427) (lf 827427))) (node (node (lf 9597722763) (lf 3457325) (lf 9597722763) (lf 9597722763)) (node (lf 26941189349415) (lf 117657408552976) (lf 26941189349415) (lf 26941189349415)) (node (lf 614411) (lf 1130494775464869902) (lf 614411) (lf 614411)) (node (lf 1621353597059760200) (lf 8560118002699601379364) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 5435957261) (lf 3408215) (lf 5435957261) (lf 5435957261)) (node (lf 103915996881045) (lf 139649520484396) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709085556881) (lf 138005219033136) (lf 123709085556881) (lf 123709085556881)) (lf 130857723298000)) (node (node (lf 1286173) (lf 3211649) (lf 1286173) (lf 1286173)) (node (lf 1548459) (lf 9371756723147742019612) (lf 1548459) (lf 1548459)) (node (lf 123159665344712) (lf 8559919828922833928200) (lf 123159665344712) (lf 123159665344712)) (lf 2023609))) (node (node (node (lf 10000375941) (lf 3326211) (lf 10000375941) (lf 10000375941)) (node (lf 128104447402149) (lf 900827139401121836) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412670170696942895236) (lf 9298113888429124780108) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925315) (lf 8707754992490189996044) (lf 1925315) (lf 1925315))) (node (node (lf 80999653353768227677749252) (lf 3359031) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131404458745999) (lf 7379481334988652527632) (lf 131404458745999) (lf 131404458745999)) (node (lf 100344827939109294114897932) (lf 1130512368053829652) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726091) (lf 9445669804630327558180) (lf 15906726091) (lf 15906726091))) (node (node (lf 1204243) (lf 3490145) (lf 1204243) (lf 1204243)) (node (lf 30239992635415) (lf 117659824472116) (lf 30239992635415) (lf 30239992635415)) (node (lf 1744981) (lf 1130533261996294212) (lf 1744981) (lf 1744981)) (lf 68727329169461)) (node (node (lf 12751913102) (lf 10469531676) (lf 12751913102) (lf 12751913102)) (node (lf 8389107765) (lf 963865989043896366) (lf 8389107765) (lf 8389107765)) (node (lf 1126021967398977738) (lf 7305739390291907379208) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 2089211))) (node (node (node (lf 4765048839) (lf 3244301) (lf 4765048839) (lf 4765048839)) (node (lf 3154468875) (lf 963880277192015939) (lf 3154468875) (lf 3154468875)) (node (lf 44535120453701) (lf 1130504670667014152) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241477) (lf 7231862345302922264590) (lf 15638241477) (lf 15638241477))) (node (node (lf 112710479093893) (lf 3350935) (lf 112710479093893) (lf 112710479093893)) (node (lf 3691421747) (lf 98966515908636) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898083468) (lf 1130531059885998102) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980484325) (lf 1107994367903711280) (lf 16980484325) (lf 16980484325))) (node (node (lf 46732801187861) (lf 3309933) (lf 46732801187861) (lf 46732801187861)) (node (lf 135801968320663) (lf 123158187999296) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510330671253) (lf 1153030364848939078) (lf 121510330671253) (lf 121510330671253)) (lf 139104664330421)) (node (node (lf 417827) (lf 12885450816) (lf 417827) (lf 417827)) (node (lf 4362592303) (lf 954873083440300104) (lf 4362592303) (lf 4362592303)) (node (lf 14832804045) (lf 7231763265011608305676) (lf 14832804045) (lf 14832804045)) (lf 2089087)))) (node (node (node (node (lf 1138821) (lf 1729453183866765376) (lf 1138821) (lf 1138821)) (node (lf 6641602578041397330052) (lf 17046683715) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8657575993) (lf 7084360467899201519662) (lf 8657575993) (lf 8657575993)) (node (lf 1843297) (lf 8707601870102859120652) (lf 1843297) (lf 1843297))) (node (node (lf 92918464454789) (lf 3227941) (lf 92918464454789) (lf 92918464454789)) (node (lf 130303739125925) (lf 1144052854756982908) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107132035269) (lf 1130517865075179532) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577798375) (lf 7674584207470803320854) (lf 16577798375) (lf 16577798375))) (node (node (lf 26939175854093) (lf 3359055) (lf 26939175854093) (lf 26939175854093)) (node (lf 93091568025198314593337364) (lf 16912810108) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510223437) (lf 1130534359494672422) (lf 6510223437) (lf 6510223437)) (node (lf 1144045712696983726) (lf 9445777909713082318918) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1252047976952643590) (lf 3416479) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 12953526453) (lf 138553498501216) (lf 12953526453) (lf 12953526453)) (node (lf 135804116164759) (lf 1130538762373087342) (lf 135804116164759) (lf 135804116164759)) (lf 16577650871))) (node (node (node (lf 1409359877) (lf 141304224555201) (lf 1409359877) (lf 1409359877)) (node (lf 127005875314855) (lf 109964250382408) (lf 127005875314855) (lf 127005875314855)) (node (lf 1728707) (lf 9371954895824997842998) (lf 1728707) (lf 1728707)) (node (lf 942147) (lf 7231952416195958210572) (lf 942147) (lf 942147))) (node (node (lf 13624270987) (lf 3408175) (lf 13624270987) (lf 13624270987)) (node (lf 61026184060967) (lf 756690508969115664) (lf 61026184060967) (lf 61026184060967)) (node (lf 1679437) (lf 1130512367651176462) (lf 1679437) (lf 1679437)) (node (lf 1908967) (lf 7674737337554715590692) (lf 1908967) (lf 1908967))) (node (node (lf 44533509398537) (lf 3539287) (lf 44533509398537) (lf 44533509398537)) (node (lf 9002857885867424759972) (lf 109962840309806) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101206673) (lf 1130512370469748792) (lf 15101206673) (lf 15101206673)) (lf 7986913395)) (node (node (lf 51129237020685) (lf 9664225296) (lf 51129237020685) (lf 51129237020685)) (node (lf 2056383) (lf 9298023790048298139676) (lf 2056383) (lf 2056383)) (node (lf 680011) (lf 6051198663690790535176) (lf 680011) (lf 680011)) (lf 16443580601))) (node (node (node (lf 13221666949) (lf 3547567) (lf 13221666949) (lf 13221666949)) (node (lf 101716168319113) (lf 963869282075697204) (lf 101716168319113) (lf 101716168319113)) (node (lf 4899528711) (lf 137999849668635) (lf 4899528711) (lf 4899528711)) (node (lf 8929278100447367282850) (lf 9002947933666353479692) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 86321394720907) (lf 3506487) (lf 86321394720907) (lf 86321394720907)) (node (lf 1071961176664260750) (lf 8265006115321614434320) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130305886871693) (lf 1130531059751780372) (lf 130305886871693) (lf 130305886871693)) (node (lf 9224444023324234301610) (lf 9076861023945032040484) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5570224147) (lf 3309923) (lf 5570224147) (lf 5570224147)) (node (lf 93696104730989123407855654) (lf 105565330604086) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327672045637) (lf 1130538759554515012) (lf 64327672045637) (lf 64327672045637)) (lf 16980549875)) (node (node (lf 122058542596238) (lf 11543273516) (lf 122058542596238) (lf 122058542596238)) (node (lf 12953559221) (lf 918833291304992820) (lf 12953559221) (lf 12953559221)) (node (lf 8389402717) (lf 8560172030501967134728) (lf 8389402717) (lf 8389402717)) (lf 70926889558125))) (node (node (node (lf 13355786375) (lf 3244303) (lf 13355786375) (lf 13355786375)) (node (lf 15772000427) (lf 1144024269602144328) (lf 15772000427) (lf 15772000427)) (node (lf 44535120453641) (lf 1130531058946473992) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676901) (lf 8781388847497343172622) (lf 15906676901) (lf 15906676901))) (node (node (lf 7526974222789667537028) (lf 3547567) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16308936883) (lf 112160655638556) (lf 16308936883) (lf 16308936883)) (node (lf 7449747527) (lf 1153059503383511062) (lf 7449747527) (lf 7449747527)) (node (lf 16980484269) (lf 8560172056890246201400) (lf 16980484269) (lf 16980484269))) (node (node (lf 10182981059645553156100) (lf 3473779) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 9076626847213796245654) (lf 116561655005256) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426781003847) (lf 1130534362313244752) (lf 65426781003847) (lf 65426781003847)) (lf 69826975260759)) (node (node (lf 1466531) (lf 13423370312) (lf 1466531) (lf 1466531)) (node (lf 8523341871) (lf 1144024267790205000) (lf 8523341871) (lf 8523341871)) (node (lf 14832738461) (lf 9445372553860781031436) (lf 14832738461) (lf 14832738461)) (lf 115457138711704186634747998)))) (node (node (node (node (lf 1138823) (lf 141304359002305) (lf 1138823) (lf 1138823)) (node (lf 8412526040113556504708) (lf 878307490923020316) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620231151800) (lf 9371765740242601426990) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101321425) (lf 7305658327697637818380) (lf 15101321425) (lf 15101321425))) (node (node (lf 900799099506311300) (lf 3211559) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130303739076749) (lf 94567664025616) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638077641) (lf 1130534357749841932) (lf 15638077641) (lf 15638077641)) (node (lf 16040911047) (lf 7674593222366639472676) (lf 16040911047) (lf 16040911047))) (node (node (lf 44531361898505) (lf 3539279) (lf 44531361898505) (lf 44531361898505)) (node (lf 99517816152213) (lf 100067101294636) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510223377) (lf 138001057775664) (lf 6510223377) (lf 6510223377)) (node (lf 17248936169) (lf 9076861061328427384936) (lf 17248936169) (lf 17248936169))) (node (node (lf 14429642899) (lf 3539325) (lf 14429642899) (lf 14429642899)) (node (lf 516147) (lf 1134999475544096796) (lf 516147) (lf 516147)) (node (lf 14430150857) (lf 5239505895649074839560) (lf 14430150857) (lf 14430150857)) (lf 17249001717))) (node (node (node (lf 4630618117) (lf 17248821441) (lf 4630618117) (lf 4630618117)) (node (lf 127005338427527) (lf 123156577386531) (lf 127005338427527) (lf 127005338427527)) (node (lf 46734412128261) (lf 9371846814931498893376) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990885) (lf 9445561705045130936332) (lf 1990885) (lf 1990885))) (node (node (lf 42333143932939) (lf 3178801) (lf 42333143932939) (lf 42333143932939)) (node (lf 61026049777679) (lf 783718703803252752) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388872717) (lf 1130534357884059662) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908965) (lf 9002902910864219226148) (lf 1908965) (lf 1908965))) (node (node (lf 114908697059465) (lf 3473755) (lf 114908697059465) (lf 114908697059465)) (node (lf 9002857885867424645268) (lf 123156980039726) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839151123) (lf 1130534360702631992) (lf 5839151123) (lf 5839151123)) (lf 16443662515)) (node (node (lf 121508719730829) (lf 878307490117713936) (lf 121508719730829) (lf 121508719730829)) (node (lf 1126004373065187498) (lf 9371954881531346681884) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1810635) (lf 8559955857719852957704) (lf 1810635) (lf 1810635)) (lf 1908921))) (node (node (node (lf 1543577607) (lf 3260681) (lf 1543577607) (lf 1543577607)) (node (lf 828755251310133384) (lf 963877535526600768) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 127008023060679) (lf 138005219033115) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258181) (lf 9076861010750892507148) (lf 7047258181) (lf 7047258181))) (node (node (lf 112710479093899) (lf 3277113) (lf 112710479093899) (lf 112710479093899)) (node (lf 26941189365777) (lf 7822320286348798918672) (lf 26941189365777) (lf 26941189365777)) (node (lf 130306960629957) (lf 1153002877058244628) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792429645) (lf 882806686598234160) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 12013723795) (lf 3228009) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730988573316399126) (lf 117659958689846) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12544200348022960848916) (lf 1044943973456347206) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 139104664576181)) (node (node (lf 6510092305) (lf 13087653934) (lf 6510092305) (lf 6510092305)) (node (lf 12685058221) (lf 963870387090407478) (lf 12685058221) (lf 12685058221)) (node (lf 6241820701) (lf 9445624753240890982408) (lf 6241820701) (lf 6241820701)) (lf 114852675792889672658288700))) (node (node (node (lf 11208417415) (lf 3277079) (lf 11208417415) (lf 11208417415)) (node (lf 1417261) (lf 1135019264605519939) (lf 1417261) (lf 1417261)) (node (lf 57729259970569) (lf 1130538755527983112) (lf 57729259970569) (lf 57729259970569)) (node (lf 9003074085041038983332) (lf 9076861011850404134926) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7527046286980976582788) (lf 3260741) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1482805) (lf 138548935098396) (lf 1482805) (lf 1482805)) (node (lf 7449698375) (lf 936838887815544859) (lf 7449698375) (lf 7449698375)) (node (lf 139104127393965) (lf 9445669815625443835960) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 99516339626117) (lf 3309941) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953558581) (lf 116561923440716) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426780905495) (lf 1130533264412213352) (lf 65426780905495) (lf 65426780905495)) (lf 69826975031351)) (node (node (lf 10773348927599370608674) (lf 14228414548) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 17114341567) (lf 1135024765116842070) (lf 17114341567) (lf 17114341567)) (node (lf 6510338135) (lf 7305577262904345001996) (lf 6510338135) (lf 6510338135)) (lf 115457101795695841518534718))))) (node (node (node (node (node (lf 155653) (lf 9408965512754617893054) (lf 155653) (lf 155653)) (node (lf 125905692598437) (lf 15033720928) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325167) (lf 7527082324569524437036) (lf 17114325167) (lf 17114325167)) (node (lf 1040479) (lf 8559964867118130970636) (lf 1040479) (lf 1040479))) (node (node (lf 9740205138888510980100) (lf 3473693) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 59926672416805) (lf 1144030862041055299) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027399367) (lf 1130494775330652172) (lf 14027399367) (lf 14027399367)) (node (lf 7047274535) (lf 7674737328758622568468) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731956871) (lf 3293511) (lf 9731956871) (lf 9731956871)) (node (lf 64324987412501) (lf 12215189558) (lf 64324987412501) (lf 64324987412501)) (node (lf 12322920488879407054918) (lf 137999849750566) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 8523735087) (lf 9445624786226239815748) (lf 8523735087) (lf 8523735087))) (node (node (lf 954848892909928580) (lf 3309943) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115288719541) (lf 117661971955796) (lf 106115288719541) (lf 106115288719541)) (node (lf 14430134471) (lf 1130534364192292972) (lf 14430134471) (lf 14430134471)) (lf 16577880279))) (node (node (node (lf 1335435) (lf 17249067201) (lf 1335435) (lf 1335435)) (node (lf 10847144912193109418018) (lf 954870333855924252) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 565315) (lf 9298059828740921819182) (lf 565315) (lf 565315)) (node (lf 843877) (lf 882782497342357516) (lf 843877) (lf 843877))) (node (node (lf 1138699) (lf 3375405) (lf 1138699) (lf 1138699)) (node (lf 8707709974640019669132) (lf 109960827043856) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 630859) (lf 1130485979371716622) (lf 630859) (lf 630859)) (node (lf 1908841) (lf 1044925280483147812) (lf 1908841) (lf 1908841))) (node (node (lf 26939175837705) (lf 3473749) (lf 26939175837705) (lf 26939175837705)) (node (lf 101716973625493) (lf 117659287601196) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027432137) (lf 138004547862576) (lf 14027432137) (lf 14027432137)) (lf 17248919761)) (node (node (lf 237595) (lf 3473791) (lf 237595) (lf 237595)) (node (lf 94905178124558540946620442) (lf 9297933718055750565916) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1843413) (lf 7231754255613330292744) (lf 1843413) (lf 1843413)) (lf 17249001657))) (node (node (node (lf 10000343173) (lf 3285391) (lf 10000343173) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 139651064332414) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670172896167502018) (lf 9372081002112122585152) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892547) (lf 9445615748240659480588) (lf 1892547) (lf 1892547))) (node (node (lf 42333143932933) (lf 3391797) (lf 42333143932933) (lf 42333143932933)) (node (lf 131403384971407) (lf 7379472327789397770256) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344237589254090412032012) (lf 1130504671472320532) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449976939) (lf 8781587017975575740452) (lf 7449976939) (lf 7449976939))) (node (node (lf 114358941237388) (lf 3408225) (lf 114358941237388) (lf 114358941237388)) (node (lf 31339772698647) (lf 109963242962996) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309215443) (lf 1130512371275055172) (lf 16309215443) (lf 16309215443)) (lf 68727329415253)) (node (node (lf 990895282651824268) (lf 1135014318145765392) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 8389140541) (lf 819750800967778350) (lf 8389140541) (lf 8389140541)) (node (lf 1728715) (lf 936823494652854280) (lf 1728715) (lf 1728715)) (lf 1007731))) (node (node (node (lf 4764852231) (lf 3490059) (lf 4764852231) (lf 4764852231)) (node (lf 1400875) (lf 1144019869408149568) (lf 1400875) (lf 1400875)) (node (lf 8486466154191170060422) (lf 1130485978969063432) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564549) (lf 6125057700878335901710) (lf 7852564549) (lf 7852564549))) (node (node (lf 112710479126669) (lf 3473723) (lf 112710479126669) (lf 112710479126669)) (node (lf 1369129474381430800) (lf 11275567132) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 8707800064226900869260) (lf 1130511268676403222) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484331) (lf 1044942872669356080) (lf 16980484331) (lf 16980484331))) (node (node (lf 46731190509587) (lf 3457387) (lf 46731190509587) (lf 46731190509587)) (node (lf 135802102669479) (lf 112163071557696) (lf 135802102669479) (lf 135802102669479)) (node (lf 16443416773) (lf 1107994367903711259) (lf 16443416773) (lf 16443416773)) (lf 16443416757)) (node (node (lf 303139) (lf 13087719478) (lf 303139) (lf 303139)) (node (lf 16980091037) (lf 1135012670488936512) (lf 16980091037) (lf 16980091037)) (node (lf 15101305037) (lf 6051171644292049518604) (lf 15101305037) (lf 15101305037)) (lf 9445872513900345000124)))) (node (node (node (node (lf 155659) (lf 70927023611969) (lf 155659) (lf 155659)) (node (lf 99517413499013) (lf 16912449603) (lf 99517413499013) (lf 99517413499013)) (node (lf 8657575999) (lf 9298023798844391161900) (lf 8657575999) (lf 8657575999)) (node (lf 17114587351) (lf 7305649320498383061004) (lf 17114587351) (lf 17114587351))) (node (node (lf 92918464454791) (lf 3244321) (lf 92918464454791) (lf 92918464454791)) (node (lf 90673421238059478307651596) (lf 1135030262339436640) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13490512009) (lf 1130511268005314572) (lf 13490512009) (lf 13490512009)) (node (lf 7986798631) (lf 738672805482364950) (lf 7986798631) (lf 7986798631))) (node (node (lf 783705509597364358) (lf 3457357) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 64325255864341) (lf 14228455508) (lf 64325255864341) (lf 64325255864341)) (node (lf 12322920488879004368910) (lf 1130517866820010022) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 17114718439) (lf 9076861041537218084932) (lf 17114718439) (lf 17114718439))) (node (node (lf 1237015) (lf 3219847) (lf 1237015) (lf 1237015)) (node (lf 12953526455) (lf 123159664394326) (lf 12953526455) (lf 12953526455)) (node (lf 16577650887) (lf 1130538762238869612) (lf 16577650887) (lf 16577650887)) (lf 17114783927))) (node (node (node (lf 7158066364012550996100) (lf 17249050817) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100617059377319) (lf 94569274638371) (lf 100617059377319) (lf 100617059377319)) (node (lf 1614019) (lf 9372080995515052818484) (lf 1614019) (lf 1614019)) (node (lf 843843) (lf 1062926485121531916) (lf 843843) (lf 843843))) (node (node (lf 11476770955) (lf 3506477) (lf 11476770955) (lf 11476770955)) (node (lf 26941189349391) (lf 123154966773776) (lf 26941189349391) (lf 26941189349391)) (node (lf 15772262603) (lf 137998239137806) (lf 15772262603) (lf 15772262603)) (node (lf 1621353597059760200) (lf 7305793448880598712356) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 44533509398541) (lf 3424599) (lf 44533509398541) (lf 44533509398541)) (node (lf 134702859460773) (lf 98967723868206) (lf 134702859460773) (lf 134702859460773)) (node (lf 14027432081) (lf 140746078683163) (lf 14027432081) (lf 14027432081)) (lf 140753462198480)) (node (node (lf 1946329101) (lf 3244417) (lf 1946329101) (lf 1946329101)) (node (lf 2056381) (lf 7527091322972686172188) (lf 2056381) (lf 2056381)) (node (lf 761931) (lf 8707493781512778776584) (lf 761931) (lf 761931)) (lf 2105589))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (node (lf 101716168335497) (lf 878307492130979886) (lf 101716168335497) (lf 101716168335497)) (node (lf 8412670172895966150788) (lf 137997836312584) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925283) (lf 8781541968785162420236) (lf 1925283) (lf 1925283))) (node (node (lf 81000833945388945089052676) (lf 3408183) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 855780147877691534) (lf 7379508356586416799760) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912724082885) (lf 936830094608564244) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726059) (lf 8781695104366632828964) (lf 15906726059) (lf 15906726059))) (node (node (lf 1543675923) (lf 3514795) (lf 1543675923) (lf 1543675923)) (node (lf 34638307581975) (lf 123157382692916) (lf 34638307581975) (lf 34638307581975)) (node (lf 64327135158341) (lf 1130534361507938372) (lf 64327135158341) (lf 64327135158341)) (lf 13724936101522781798484)) (node (node (lf 14899396750) (lf 13087506460) (lf 14899396750) (lf 14899396750)) (node (lf 4094009373) (lf 1135002774884286510) (lf 4094009373) (lf 4094009373)) (node (lf 1810525) (lf 8560117987306438590472) (lf 1810525) (lf 1810525)) (lf 2056435))) (node (node (node (lf 9597689991) (lf 3260685) (lf 9597689991) (lf 9597689991)) (node (lf 7181000715) (lf 1135017065582231619) (lf 7181000715) (lf 7181000715)) (node (lf 57729259987013) (lf 1130511267736879112) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241445) (lf 7305649321597894688782) (lf 15638241445) (lf 15638241445))) (node (node (lf 112711552835717) (lf 3375425) (lf 112711552835717) (lf 112711552835717)) (node (lf 7717969971) (lf 100066027552796) (lf 7717969971) (lf 7717969971)) (node (lf 5436432455) (lf 1130533258909286422) (lf 5436432455) (lf 5436432455)) (node (lf 15906676941) (lf 1153035862406725680) (lf 15906676941) (lf 15906676941))) (node (node (lf 10182836931262867980292) (lf 3162479) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 7010591510958326464662) (lf 138551351017536) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470204565) (lf 1153059506604736582) (lf 134704470204565) (lf 134704470204565)) (lf 134705544077493)) (node (node (lf 1351843) (lf 13087801408) (lf 1351843) (lf 1351843)) (node (lf 8523358271) (lf 963880282695057480) (lf 8523358271) (lf 8523358271)) (node (lf 16980353237) (lf 7305550241306580729868) (lf 16980353237) (lf 16980353237)) (lf 70927023792239)))) (node (node (node (node (lf 1204357) (lf 17249067261) (lf 1204357) (lf 1204357)) (node (lf 8412526040113757855906) (lf 17047249022) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8657575985) (lf 7084369475098456277038) (lf 8657575985) (lf 8657575985)) (node (lf 8657838175) (lf 9445471633052583362572) (lf 8657838175) (lf 8657838175))) (node (node (lf 110510650499205) (lf 3260709) (lf 110510650499205) (lf 110510650499205)) (node (lf 130303739125901) (lf 1144052856904466556) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912455598217) (lf 1130531059214909452) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257863) (lf 8560027923010472411158) (lf 15638257863) (lf 15638257863))) (node (node (lf 44531361898509) (lf 3408207) (lf 44531361898509) (lf 44531361898509)) (node (lf 93091568025196665124454420) (lf 17047027838) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5436448785) (lf 1130537658029604902) (lf 5436448785) (lf 5436448785)) (node (lf 16040960233) (lf 9076861042636729712710) (lf 16040960233) (lf 16040960233))) (node (node (lf 10256777044238822162438) (lf 3441021) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12416622761) (lf 139653010145376) (lf 12416622761) (lf 12416622761)) (node (lf 135804116066455) (lf 1153059509289091182) (lf 135804116066455) (lf 135804116066455)) (lf 140204310421687))) (node (node (node (lf 2483101701) (lf 2105569) (lf 2483101701) (lf 2483101701)) (node (lf 127004935774343) (lf 112161460944931) (lf 127004935774343) (lf 127004935774343)) (node (lf 1613893) (lf 7527172407557188288576) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 7305739392490930634764) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 909820592747806859) (lf 3440943) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 61026184060943) (lf 7084252365015470014480) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928551710789) (lf 1130517865209397262) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638257865) (lf 8560181053094384680996) (lf 15638257865) (lf 15638257865))) (node (node (lf 5436219409) (lf 3359067) (lf 5436219409) (lf 5436219409)) (node (lf 9002857885867424759956) (lf 112161863598126) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728595) (lf 1130517868027969592) (lf 1728595) (lf 1728595)) (lf 111830139851395719213236274)) (node (node (lf 85837127663780156267462668) (lf 13087408144) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1466539) (lf 9371810766343270563868) (lf 1466539) (lf 1466539)) (node (lf 104576584825608356753915930) (lf 6789068426640514777096) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2007225))) (node (node (node (lf 13221798021) (lf 3178761) (lf 13221798021) (lf 13221798021)) (node (lf 128105521160357) (lf 900827140743299136) (lf 128105521160357) (lf 128105521160357)) (node (lf 6912925767) (lf 138001863180315) (lf 6912925767) (lf 6912925767)) (node (lf 1876069) (lf 8707908114877520871436) (lf 1876069) (lf 1876069))) (node (node (lf 95117487743115) (lf 3522871) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071961176664227982) (lf 9298023783451228373008) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510062301381) (lf 1130533258775068692) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941613) (lf 7305793449980110340134) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 3342691) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 109963377180726) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51132995510293) (lf 1153029265336860699) (lf 51132995510293) (lf 51132995510293)) (lf 16443662549)) (node (node (lf 4362313745) (lf 13087637548) (lf 4362313745) (lf 4362313745)) (node (lf 12953559213) (lf 954862088324022324) (lf 12953559213) (lf 12953559213)) (node (lf 6510321693) (lf 9445615746041636225032) (lf 6510321693) (lf 6510321693)) (lf 68727329366109))) (node (node (node (lf 10134610055) (lf 3195157) (lf 10134610055) (lf 10134610055)) (node (lf 11745452171) (lf 954875276826345539) (lf 11745452171) (lf 11745452171)) (node (lf 57729259986953) (lf 1130533257969762312) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547845) (lf 9002749776382260445198) (lf 16443547845) (lf 16443547845))) (node (node (lf 7527046280383705464964) (lf 3178821) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282388627) (lf 116558702215196) (lf 12282388627) (lf 12282388627)) (node (lf 5436399631) (lf 90163174998043) (lf 5436399631) (lf 5436399631)) (node (lf 15906480301) (lf 9445615772429915291704) (lf 15906480301) (lf 15906480301))) (node (node (lf 99516339626131) (lf 3178869) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651826838) (lf 123158724870216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 47834326425623) (lf 1130537660848177232) (lf 47834326425623) (lf 47834326425623)) (lf 69826975260727)) (node (node (lf 1351717) (lf 13691543628) (lf 1351717) (lf 1351717)) (node (lf 12953575607) (lf 954875282463555660) (lf 12953575607) (lf 12953575607)) (node (lf 16980353181) (lf 6051198665889813790732) (lf 16980353181) (lf 16980353181)) (lf 115457138711704186634747966)))) (node (node (node (node (lf 1204359) (lf 2105599) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 900805692213452828) (lf 1368103) (lf 1368103)) (node (lf 1153027620231151800) (lf 7379562416274619760686) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101305041) (lf 8560036924712169029644) (lf 15101305041) (lf 15101305041))) (node (node (lf 7379454313395251101828) (lf 3227943) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 846771849111306380) (lf 95667175669776) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027399305) (lf 1130537656284774412) (lf 14027399305) (lf 14027399305)) (node (lf 16040911015) (lf 8560036937906308562980) (lf 16040911015) (lf 16040911015))) (node (node (lf 3288473615) (lf 3342675) (lf 3288473615) (lf 3288473615)) (node (lf 134702322573477) (lf 105564659515436) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750395977) (lf 138001863180336) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040927441) (lf 9076870070726705397868) (lf 16040927441) (lf 16040927441))) (node (node (lf 12282159239) (lf 3359103) (lf 12282159239) (lf 12282159239)) (node (lf 516123) (lf 1144006674798854172) (lf 516123) (lf 516123)) (node (lf 1761493) (lf 6051162634893771505672) (lf 1761493) (lf 1761493)) (lf 16577896681))) (node (node (node (lf 2483200005) (lf 3162371) (lf 2483200005) (lf 2483200005)) (node (lf 6715398561535624495238) (lf 123158389915744) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 97926681115943860034904130) (lf 8265105220901695832128) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876163) (lf 7305793435686459179020) (lf 1876163) (lf 1876163))) (node (node (lf 42334217674763) (lf 3211569) (lf 42334217674763) (lf 42334217674763)) (node (lf 91277957943850287122169894) (lf 864783497096069136) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 59928820162573) (lf 1130538755930636302) (lf 59928820162573) (lf 59928820162573)) (node (lf 1908937) (lf 9076689887159191650340) (lf 1908937) (lf 1908937))) (node (node (lf 114908697043081) (lf 3490139) (lf 114908697043081) (lf 114908697043081)) (node (lf 1499191) (lf 138550143057966) (lf 1499191) (lf 1499191)) (node (lf 102158438002440724053245970) (lf 1130537659237564472) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16577880275)) (node (node (lf 103364630315148) (lf 900809545336029200) (lf 103364630315148) (lf 103364630315148)) (node (lf 1548349) (lf 9372080982320913285148) (lf 1548349) (lf 1548349)) (node (lf 2056413) (lf 9002677715489687502856) (lf 2056413) (lf 2056413)) (lf 1153056760913526968))) (node (node (node (lf 2617319431) (lf 3293449) (lf 2617319431) (lf 2617319431)) (node (lf 1044936279962468516) (lf 1008911880586788928) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 127008023044231) (lf 140754333728795) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047258149) (lf 9445795892225754628108) (lf 7047258149) (lf 7047258149))) (node (node (lf 86321394720901) (lf 3309881) (lf 86321394720901) (lf 86321394720901)) (node (lf 35737416622097) (lf 9298059812248247402512) (lf 35737416622097) (lf 35737416622097)) (node (lf 130305886822541) (lf 1153059503249293332) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792233005) (lf 891813885987192880) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14161207443) (lf 3260777) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 123157516910646) (lf 101717107957927) (lf 101717107957927)) (node (lf 12544308438262509879316) (lf 1130531063107223622) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16980549861)) (node (node (lf 158333969596432) (lf 12080930868) (lf 158333969596432) (lf 158333969596432)) (node (lf 12685058205) (lf 1135007172930797622) (lf 12685058205) (lf 12685058205)) (node (lf 8389369933) (lf 8560226073697495678984) (lf 8389369933) (lf 8389369933)) (lf 114852675792889672121417788))) (node (node (node (lf 13355901063) (lf 3293463) (lf 13355901063) (lf 13355901063)) (node (lf 26941055131685) (lf 1135019269370642508) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729796874249) (lf 1153059502443986952) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892455) (lf 7305649324896429572116) (lf 1892455) (lf 1892455))) (node (node (lf 1171471) (lf 3293509) (lf 1171471) (lf 1171471)) (node (lf 31339638579237) (lf 139648446742556) (lf 31339638579237) (lf 31339638579237)) (node (lf 5033746447) (lf 936838890701586468) (lf 5033746447) (lf 5033746447)) (node (lf 9298226494919463764140) (lf 9076861034940148318264) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117108525670533) (lf 3162487) (lf 117108525670533) (lf 117108525670533)) (node (lf 1405158271937331252) (lf 117661435084876) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 12618104422856248672326) (lf 1130534363923857512) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 13798732086116386390102)) (node (node (lf 10773348923200854310916) (lf 14227767363) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12819292335) (lf 1135030262674980960) (lf 12819292335) (lf 12819292335)) (node (lf 794719) (lf 7674512144379207122956) (lf 794719) (lf 794719)) (lf 9445881521099734106334))))) (node (node (node (node (node (lf 286725) (lf 2105473) (lf 286725) (lf 286725)) (node (lf 99517145063557) (lf 15033172035) (lf 99517145063557) (lf 99517145063557)) (node (lf 2089151) (lf 9297969755648862617644) (lf 2089151) (lf 2089151)) (node (lf 15101321431) (lf 6125057699778824273932) (lf 15101321431) (lf 15101321431))) (node (node (lf 1188989884648439812) (lf 3490077) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 59926672416781) (lf 1008923970718318659) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107132035271) (lf 137998104920076) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927751) (lf 9076861015148939018260) (lf 7449927751) (lf 7449927751))) (node (node (lf 11745239183) (lf 3342663) (lf 11745239183) (lf 11745239183)) (node (lf 33538930286613) (lf 12886278208) (lf 33538930286613) (lf 33538930286613)) (node (lf 12322848423588385046542) (lf 1130504672680280102) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 13503584176538450182190) (lf 8560226106682844512324) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 954862087519248530) (lf 3342711) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 101717107974313) (lf 123159530176596) (lf 101717107974313) (lf 101717107974313)) (node (lf 14430134423) (lf 1130537662727225452) (lf 14430134423) (lf 14430134423)) (lf 16577880247))) (node (node (node (lf 1597579) (lf 141304358772929) (lf 1597579) (lf 1597579)) (node (lf 10847144907794593103878) (lf 963877533110681628) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 581699) (lf 9371909855430677545006) (lf 581699) (lf 581699)) (node (lf 942181) (lf 891789696731316236) (lf 942181) (lf 942181))) (node (node (lf 1006739467) (lf 3391789) (lf 1006739467) (lf 1006739467)) (node (lf 1062952877763625100) (lf 112159850332176) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5167996939) (lf 738668406630473742) (lf 5167996939) (lf 5167996939)) (node (lf 1621353597059760200) (lf 7305739405685070168100) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 44531361882121) (lf 3539285) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702591025317) (lf 123156845821996) (lf 134702591025317) (lf 134702591025317)) (node (lf 114912724066449) (lf 138004682096688) (lf 114912724066449) (lf 114912724066449)) (lf 1153052362330144976)) (node (node (lf 221203) (lf 3506559) (lf 221203) (lf 221203)) (node (lf 1564861) (lf 6715398554930970476572) (lf 1564861) (lf 1564861)) (node (lf 1745097) (lf 7305541231908302716936) (lf 1745097) (lf 1745097)) (lf 2023657))) (node (node (node (lf 11074084997) (lf 3293443) (lf 11074084997) (lf 11074084997)) (node (lf 101716168335525) (lf 810742501865848876) (lf 101716168335525) (lf 101716168335525)) (node (lf 7822338331541218279556) (lf 9298077857433082495048) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892515) (lf 7674737324360576057356) (lf 1892515) (lf 1892515))) (node (node (lf 42334217674757) (lf 3424565) (lf 42334217674757) (lf 42334217674757)) (node (lf 131404458746023) (lf 9297933711458680799248) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344827885064449117683724) (lf 1130511268542185492) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 109412288176133265261412394) (lf 9002947946860493013028) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 114358941237384) (lf 3440993) (lf 114358941237384) (lf 114358941237384)) (node (lf 65424767508519) (lf 112162266251316) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430134419) (lf 1130517868833275972) (lf 14430134419) (lf 14430134419)) (lf 68727329415221)) (node (node (lf 12819030159) (lf 1144021517400522768) (lf 12819030159) (lf 12819030159)) (node (lf 4094074925) (lf 900815594260594734) (lf 4094074925) (lf 4094074925)) (node (lf 2056403) (lf 1044909887320358920) (lf 2056403) (lf 2056403)) (lf 1007723))) (node (node (node (lf 2617434119) (lf 3178765) (lf 2617434119) (lf 2617434119)) (node (lf 3154485291) (lf 1144021520621748288) (lf 3154485291) (lf 3154485291)) (node (lf 1035945575395639430) (lf 1130494775062216712) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564517) (lf 738668407435853838) (lf 7852564517) (lf 7852564517))) (node (node (lf 112711552868493) (lf 3506491) (lf 112711552868493) (lf 112711552868493)) (node (lf 1369129474381414416) (lf 94568469331996) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 8707854109071898132620) (lf 1130512368188047382) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726093) (lf 1153029265336860720) (lf 15906726093) (lf 15906726093))) (node (node (lf 46732801122323) (lf 3195245) (lf 46732801122323) (lf 46732801122323)) (node (lf 135801968418967) (lf 116561118134336) (lf 135801968418967) (lf 135801968418967)) (node (lf 14295802005) (lf 1130538759688732742) (lf 14295802005) (lf 14295802005)) (lf 139104664461525)) (node (node (lf 319523) (lf 12885426211) (lf 319523) (lf 319523)) (node (lf 9298023808193998979228) (lf 1144019869743693888) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16980386013) (lf 6124958620587021942796) (lf 16980386013) (lf 16980386013)) (lf 9445872513899808129212)))) (node (node (node (node (lf 77978150488493595035746308) (lf 70926889394241) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 16913031292) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362543153) (lf 7527172396562072010796) (lf 4362543153) (lf 4362543153)) (node (lf 1827031) (lf 7674584201973245181964) (lf 1827031) (lf 1827031))) (node (node (lf 110510650499207) (lf 3178789) (lf 110510650499207) (lf 110510650499207)) (node (lf 90673421238057828838834188) (lf 1144037461594194016) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128106595147913) (lf 1130512367516958732) (lf 128106595147913) (lf 128106595147913)) (node (lf 6912794663) (lf 6789140491931134230550) (lf 6912794663) (lf 6912794663))) (node (node (lf 1187857) (lf 3490125) (lf 1187857) (lf 1187857)) (node (lf 64324987297813) (lf 14362673238) (lf 64324987297813) (lf 64324987297813)) (node (lf 1712209) (lf 1130531060959739942) (lf 1712209) (lf 1712209)) (node (lf 16040911023) (lf 8560226107782356140102) (lf 16040911023) (lf 16040911023))) (node (node (lf 47832446984211) (lf 3375485) (lf 47832446984211) (lf 47832446984211)) (node (lf 12416639145) (lf 138552827412566) (lf 12416639145) (lf 12416639145)) (node (lf 14430036119) (lf 1153059509154873452) (lf 14430036119) (lf 14430036119)) (lf 16577781975))) (node (node (node (lf 1089541) (lf 17249050849) (lf 1089541) (lf 1089541)) (node (lf 127005338443943) (lf 98967321215011) (lf 127005338443943) (lf 127005338443943)) (node (lf 1630403) (lf 8265006136212335362102) (lf 1630403) (lf 1630403)) (node (lf 843811) (lf 1107962482066325516) (lf 843811) (lf 843811))) (node (node (lf 13624254603) (lf 3522861) (lf 13624254603) (lf 13624254603)) (node (lf 34637904994343) (lf 138548129792016) (lf 34637904994343) (lf 34637904994343)) (node (lf 13758980235) (lf 1130504671069667342) (lf 13758980235) (lf 13758980235)) (node (lf 197919140266056) (lf 7674728330355460833316) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 3288473609) (lf 3473751) (lf 3288473609) (lf 3288473609)) (node (lf 134702322458773) (lf 100067235512366) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101206729) (lf 140754333728816) (lf 15101206729) (lf 15101206729)) (lf 140753462165712)) (node (node (lf 4093878293) (lf 1335363) (lf 4093878293) (lf 4093878293)) (node (lf 1564851) (lf 7379562406379015110684) (lf 1564851) (lf 1564851)) (node (lf 1007709) (lf 9002641686692668473352) (lf 1007709) (lf 1007709)) (lf 17248985273))) (node (node (node (lf 13221601413) (lf 3482023) (lf 13221601413) (lf 13221601413)) (node (lf 128105521160359) (lf 900827139937992756) (lf 128105521160359) (lf 128105521160359)) (node (lf 1630279) (lf 137998641618964) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 9002902897670079692812) (lf 1990851) (lf 1990851))) (node (node (lf 81000834017446539126980612) (lf 3424567) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1071961176664260774) (lf 7379562399781945344016) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 114912724082829) (lf 1130517865612050452) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943819) (lf 9003056033251550101540) (lf 16040943819) (lf 16040943819))) (node (node (lf 3422724115) (lf 3162467) (lf 3422724115) (lf 3422724115)) (node (lf 65424633159703) (lf 138550545711156) (lf 65424633159703) (lf 65424633159703)) (node (lf 46734814781461) (lf 1130537660042870852) (lf 46734814781461) (lf 46734814781461)) (lf 13724936101522781798452)) (node (node (lf 14899724438) (lf 1376419) (lf 14899724438) (lf 14899724438)) (node (lf 8389107757) (lf 1144009974139043886) (lf 8389107757) (lf 8389107757)) (node (lf 6510321749) (lf 7305793433487435923464) (lf 6510321749) (lf 6510321749)) (lf 2056427))) (node (node (node (lf 10134560903) (lf 3293453) (lf 10134560903) (lf 10134560903)) (node (lf 11745468587) (lf 1135017070347386952) (lf 11745468587) (lf 11745468587)) (node (lf 40136939708425) (lf 1130512367248523272) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443613413) (lf 7674584203072756809742) (lf 16443613413) (lf 16443613413))) (node (node (lf 112711552966797) (lf 3408193) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282405043) (lf 105563585773596) (lf 12282405043) (lf 12282405043)) (node (lf 5436432399) (lf 1130534358420930582) (lf 5436432399) (lf 5436432399)) (node (lf 15906676909) (lf 1108015258624950320) (lf 15906676909) (lf 15906676909))) (node (node (lf 10182981059645553156114) (lf 3285391) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 9076653869361651925158) (lf 139650862661696) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002017000365523092) (lf 1130531063778312272) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9298262528114529304756)) (node (node (lf 1368227) (lf 13423108168) (lf 1368227) (lf 1368227)) (node (lf 4228309039) (lf 1008916278968844360) (lf 4228309039) (lf 4228309039)) (node (lf 14832803997) (lf 8559928838321111941132) (lf 14832803997) (lf 14832803997)) (lf 69826975227999)))) (node (node (node (node (lf 1335429) (lf 17249067261) (lf 1335429) (lf 1335429)) (node (lf 8412490009117514285188) (lf 878296495806578716) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 96718788228421268288241712) (lf 7379517380278345973806) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8657838161) (lf 747674507178983436) (lf 8657838161) (lf 8657838161))) (node (node (lf 110512261177481) (lf 3309861) (lf 110512261177481) (lf 110512261177481)) (node (lf 103915460010125) (lf 85771570872336) (lf 103915460010125) (lf 103915460010125)) (node (lf 15638012101) (lf 1062926485121359884) (lf 15638012101) (lf 15638012101)) (node (lf 15638257831) (lf 9076861016248450646038) (lf 15638257831) (lf 15638257831))) (node (node (lf 1140973577) (lf 3440975) (lf 1140973577) (lf 1140973577)) (node (lf 101716973740197) (lf 95669054717996) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223433) (lf 1130538757541249062) (lf 6510223433) (lf 6510223433)) (node (lf 17248936173) (lf 9445777915210640457808) (lf 17248936173) (lf 17248936173))) (node (node (lf 1252047979033059334) (lf 3473789) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 12953526441) (lf 139654889193596) (lf 12953526441) (lf 12953526441)) (node (lf 9076798001593970114710) (lf 1153059509691744372) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 140204310323383))) (node (node (node (lf 4630585349) (lf 2105537) (lf 4630585349) (lf 4630585349)) (node (lf 100617059360903) (lf 112163273637964) (lf 100617059360903) (lf 100617059360903)) (node (lf 46734412161093) (lf 7822320312737077985344) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 8560117989505461846028) (lf 1892581) (lf 1892581))) (node (node (lf 1155085) (lf 3457327) (lf 1155085) (lf 1155085)) (node (lf 25841409253391) (lf 7379400270195359711248) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132727140421) (lf 1130531059349127182) (lf 51132727140421) (lf 51132727140421)) (node (lf 15638257833) (lf 8707755005684329529380) (lf 15638257833) (lf 15638257833))) (node (node (lf 79724190736521) (lf 3391835) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002839869819446395028) (lf 116559910174766) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839167571) (lf 1130531062167699512) (lf 5839167571) (lf 5839167571)) (lf 16577896691)) (node (node (lf 103914386137229) (lf 878287698908119056) (lf 103914386137229) (lf 103914386137229)) (node (lf 2056371) (lf 7527172387765978988572) (lf 2056371) (lf 2056371)) (node (lf 1827037) (lf 7231790284410349322248) (lf 1827037) (lf 1827037)) (lf 2105577))) (node (node (node (lf 1105927) (lf 3211529) (lf 1105927) (lf 1105927)) (node (lf 128104447385737) (lf 918841539252813888) (lf 128104447385737) (lf 128104447385737)) (node (lf 5839052807) (lf 138002668584987) (lf 5839052807) (lf 5839052807)) (node (lf 7315726437) (lf 9003056020057410568204) (lf 7315726437) (lf 7315726437))) (node (node (lf 112709673787531) (lf 3178809) (lf 112709673787531) (lf 112709673787531)) (node (lf 8781505959233624260750) (lf 9371810759746200797200) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323589) (lf 1130534358286712852) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792478797) (lf 9445669805729839185958) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 12013707411) (lf 3178857) (lf 12013707411) (lf 12013707411)) (node (lf 93696104703966975552176150) (lf 112162400469046) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 64327135043605) (lf 1153059506470518852) (lf 64327135043605) (lf 64327135043605)) (lf 16443662517)) (node (node (lf 6509797393) (lf 11678277678) (lf 6509797393) (lf 6509797393)) (node (lf 12953559197) (lf 864791195288076342) (lf 12953559197) (lf 12953559197)) (node (lf 6241820749) (lf 7674737322161552801800) (lf 6241820749) (lf 6241820749)) (lf 68727329366077))) (node (node (node (lf 11208351879) (lf 3277077) (lf 11208351879) (lf 11208351879)) (node (lf 15772016811) (lf 963882476215304259) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874309) (lf 1130534357481406472) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547813) (lf 9076536752677232869390) (lf 16443547813) (lf 16443547813))) (node (node (lf 7527046286980976582794) (lf 3195205) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16308953267) (lf 117658213859356) (lf 16308953267) (lf 16308953267)) (node (lf 6376005647) (lf 891802890870751259) (lf 6376005647) (lf 6376005647)) (node (lf 139104127590605) (lf 8560181064089500958776) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 117108525670547) (lf 3195253) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653868811560468630) (lf 138551887888456) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65427317907527) (lf 1130538760359821392) (lf 65427317907527) (lf 65427317907527)) (lf 65428660084791)) (node (node (lf 29140078338053) (lf 13690830915) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953575599) (lf 1135019267558703180) (lf 12953575599) (lf 12953575599)) (node (lf 9298167940976408625308) (lf 666609713886167052) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 115457138711704186634616894)))) (node (node (node (node (lf 1335431) (lf 17249067233) (lf 1335431) (lf 1335431)) (node (lf 30239724199943) (lf 900827138327379996) (lf 30239724199943) (lf 30239724199943)) (node (lf 140750441922748) (lf 7896071250339426730030) (lf 140750441922748) (lf 140750441922748)) (node (lf 17248821469) (lf 8707610877302113878028) (lf 17248821469) (lf 17248821469))) (node (node (lf 900812293645844612) (lf 3260711) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1062952877763674276) (lf 98965710602256) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15638012041) (lf 1130538755796418572) (lf 15638012041) (lf 15638012041)) (node (lf 16577781959) (lf 8781397866791225835556) (lf 16577781959) (lf 16577781959))) (node (node (lf 5435957263) (lf 3375445) (lf 5435957263) (lf 5435957263)) (node (lf 134702322573461) (lf 109962706092076) (lf 134702322573461) (lf 134702322573461)) (node (lf 44535388905489) (lf 138001997414448) (lf 44535388905489) (lf 44535388905489)) (node (lf 17248936145) (lf 9076897092324469669996) (lf 17248936145) (lf 17248936145))) (node (node (lf 14429642887) (lf 3383707) (lf 14429642887) (lf 14429642887)) (node (lf 417835) (lf 6641602571436743295004) (lf 417835) (lf 417835)) (node (lf 1843415) (lf 6124949611188743929864) (lf 1843415) (lf 1843415)) (lf 2023669))) (node (node (node (lf 4630683653) (lf 3187075) (lf 4630683653) (lf 4630683653)) (node (lf 8486322024707362447522) (lf 138549740404771) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 97926681079912863791333380) (lf 9298122889031309770816) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 7674728317161321299980) (lf 1876131) (lf 1876131))) (node (node (lf 24740957921293) (lf 3244337) (lf 24740957921293) (lf 24740957921293)) (node (lf 91277957943850287122169870) (lf 900812294115098640) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59929625468997) (lf 1153059502846640142) (lf 59929625468997) (lf 59929625468997)) (node (lf 1908905) (lf 9445624768634053771300) (lf 1908905) (lf 1908905))) (node (node (lf 79724123619464) (lf 3539291) (lf 79724123619464) (lf 79724123619464)) (node (lf 31339772796967) (lf 139649654702126) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430150867) (lf 1130538758749208632) (lf 14430150867) (lf 14430150867)) (lf 16577880243)) (node (node (lf 120956816359564) (lf 900827137522073616) (lf 120956816359564) (lf 120956816359564)) (node (lf 4362575925) (lf 900814494748966956) (lf 4362575925) (lf 4362575925)) (node (lf 1827027) (lf 7674584199774221926408) (lf 1827027) (lf 1827027)) (lf 2056315))) (node (node (node (lf 4764803079) (lf 3326217) (lf 4764803079) (lf 4764803079)) (node (lf 1044928033423917192) (lf 1135012670153392192) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1035945575462789314) (lf 1130480481410842632) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852630117) (lf 9003083041655174840332) (lf 7852630117) (lf 7852630117))) (node (node (lf 95117487743109) (lf 3359035) (lf 95117487743109) (lf 95117487743109)) (node (lf 35737416605713) (lf 9298077826646756917264) (lf 35737416605713) (lf 35737416605713)) (node (lf 130306960629901) (lf 1130494776001740822) (lf 130306960629901) (lf 130306960629901)) (node (lf 13429788191944845590604) (lf 936849882931986480) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 945853788350218387) (lf 3309929) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 101717107957911) (lf 138550679928886) (lf 101717107957911) (lf 101717107957911)) (node (lf 14295916741) (lf 1130533262130511942) (lf 14295916741) (lf 14295916741)) (lf 16980549845)) (node (node (lf 1297089473536032784) (lf 12080144436) (lf 1297089473536032784) (lf 1297089473536032784)) (node (lf 16980091061) (lf 900825489865244736) (lf 16980091061) (lf 16980091061)) (node (lf 6241755165) (lf 9445669789237164769288) (lf 6241755165) (lf 6241755165)) (lf 114852565098911132447113276))) (node (node (node (lf 13356032135) (lf 3326231) (lf 13356032135) (lf 13356032135)) (node (lf 59926403964965) (lf 1144026463994478659) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455614661) (lf 1130481581190922252) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449944167) (lf 7674584206371291693076) (lf 7449944167) (lf 7449944167))) (node (node (lf 3154255887) (lf 3342661) (lf 3154255887) (lf 3154255887)) (node (lf 31339638579221) (lf 11544100908) (lf 31339638579221) (lf 31339638579221)) (node (lf 7449862215) (lf 1130517866685792292) (lf 7449862215) (lf 7449862215)) (node (lf 1957999) (lf 7674737355146901635140) (lf 1957999) (lf 1957999))) (node (node (lf 117110136348821) (lf 3211639) (lf 117110136348821) (lf 117110136348821)) (node (lf 171527639580724) (lf 123158993305676) (lf 171527639580724) (lf 171527639580724)) (node (lf 12617996332616565440534) (lf 1130537662458789992) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 13798732086116386390070)) (node (node (lf 10773348927598900822020) (lf 14362001475) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1564855) (lf 1144037461929738336) (lf 1564855) (lf 1564855)) (node (lf 8523620447) (lf 8559955859918876213260) (lf 8523620447) (lf 8523620447)) (lf 9445881521099734106302))))) (node (node (node (node (node (lf 548869) (lf 70927023841377) (lf 548869) (lf 548869)) (node (lf 125906229469349) (lf 15033983072) (lf 125906229469349) (lf 125906229469349)) (node (lf 1581121) (lf 7379562415175108132908) (lf 1581121) (lf 1581121)) (node (lf 17114603743) (lf 738667307924226060) (lf 17114603743) (lf 17114603743))) (node (node (lf 1188989885118226438) (lf 3522845) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 90671650296583557193433100) (lf 1135024762163740739) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912455614601) (lf 1130504670935449612) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927719) (lf 9445831925420820168724) (lf 7449927719) (lf 7449927719))) (node (node (lf 11745222795) (lf 3375437) (lf 11745222795) (lf 11745222795)) (node (lf 31339638464533) (lf 13423149128) (lf 31339638464533) (lf 31339638464533)) (node (lf 12322920488879407054862) (lf 1130511269750145062) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 17114718443) (lf 9445669822222513602628) (lf 17114718443) (lf 17114718443))) (node (node (lf 954862087049461892) (lf 3449251) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12416639157) (lf 138552693194836) (lf 12416639157) (lf 12416639157)) (node (lf 14967038151) (lf 1108015258624950299) (lf 14967038151) (lf 14967038151)) (lf 17114783975))) (node (node (node (lf 1335443) (lf 2105597) (lf 1335443) (lf 1335443)) (node (lf 10847144912192639614982) (lf 1135014318951071772) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 614467) (lf 9371954891426951331886) (lf 614467) (lf 614467)) (node (lf 827459) (lf 936825693676109836) (lf 827459) (lf 827459))) (node (node (lf 80396297311661228071944203) (lf 3440941) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1433647) (lf 116557896908816) (lf 1433647) (lf 1433647)) (node (lf 876619) (lf 738668412469018638) (lf 876619) (lf 876619)) (node (lf 197919140266084) (lf 7674674287159932289060) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 3288473613) (lf 3359063) (lf 3288473613) (lf 3288473613)) (node (lf 134702591025301) (lf 138550008840236) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101206733) (lf 138005084799024) (lf 15101206733) (lf 15101206733)) (lf 140753462198504)) (node (node (lf 221195) (lf 3539327) (lf 221195) (lf 221195)) (node (lf 1548467) (lf 9371729701549977747484) (lf 1548467) (lf 1548467)) (node (lf 1843401) (lf 7674476113383164837896) (lf 1843401) (lf 1843401)) (lf 16577798329))) (node (node (node (lf 13221568645) (lf 3318163) (lf 13221568645) (lf 13221568645)) (node (lf 92919941079177) (lf 878307491996762156) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412634141899923931268) (lf 9371864833728054919240) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990891) (lf 8560181039900245147660) (lf 1990891) (lf 1990891))) (node (node (lf 42334217805837) (lf 3473717) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403384938639) (lf 7084333429808762830864) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114947084) (lf 891794098334777364) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960235) (lf 9076734923155465437220) (lf 16040960235) (lf 16040960235))) (node (node (lf 114358941221000) (lf 3473761) (lf 114358941221000) (lf 114358941221000)) (node (lf 65424767508503) (lf 116560312827956) (lf 65424767508503) (lf 65424767508503)) (node (lf 8929188018558074372242) (lf 1130531062973005892) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 68727329300533)) (node (node (lf 14966513807) (lf 10940022812) (lf 14966513807) (lf 14966513807)) (node (lf 4094074909) (lf 918829992770109486) (lf 4094074909) (lf 4094074909)) (node (lf 2056395) (lf 7231952413996934955016) (lf 2056395) (lf 2056395)) (lf 2072827))) (node (node (node (lf 4764917767) (lf 3195149) (lf 4764917767) (lf 4764917767)) (node (lf 7181017131) (lf 918844288233209928) (lf 7181017131) (lf 7181017131)) (node (lf 1646665) (lf 137997836484616) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 6789140487533087719438) (lf 6778560549) (lf 6778560549))) (node (node (lf 95118293049477) (lf 3522875) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466419) (lf 95667980976156) (lf 1466419) (lf 1466419)) (node (lf 8707854107422429315212) (lf 1130517865746268182) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726061) (lf 1044943972181000240) (lf 15906726061) (lf 15906726061))) (node (node (lf 29139004465157) (lf 3244397) (lf 29139004465157) (lf 29139004465157)) (node (lf 105015642742935) (lf 117660629778496) (lf 105015642742935) (lf 105015642742935)) (node (lf 16443416725) (lf 1153030364848504859) (lf 16443416725) (lf 16443416725)) (lf 139104664461493)) (node (node (lf 352291) (lf 12886237248) (lf 352291) (lf 352291)) (node (lf 4362592311) (lf 918844286421270600) (lf 4362592311) (lf 4362592311)) (node (lf 15101304989) (lf 639588116121894924) (lf 15101304989) (lf 15101304989)) (lf 9335178535360133824700)))) (node (node (node (node (lf 1106053) (lf 1729453183866994752) (lf 1106053) (lf 1106053)) (node (lf 125905692565637) (lf 17046986878) (lf 125905692565637) (lf 125905692565637)) (node (lf 70922862534705) (lf 9298059827641410191404) (lf 70922862534705) (lf 70922862534705)) (node (lf 2089183) (lf 8560027917512914272268) (lf 2089183) (lf 2089183))) (node (node (lf 110512261111943) (lf 3195173) (lf 110512261111943) (lf 110512261111943)) (node (lf 95119232770189) (lf 1144037459110920259) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027399365) (lf 936825696562053132) (lf 14027399365) (lf 14027399365)) (node (lf 16040927463) (lf 7305649325995941199894) (lf 16040927463) (lf 16040927463))) (node (node (lf 9346855575561) (lf 3539277) (lf 9346855575561) (lf 9346855575561)) (node (lf 93091568025198314593337380) (lf 15033761888) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436448841) (lf 1130533259983028262) (lf 5436448841) (lf 5436448841)) (node (lf 17114718383) (lf 9445669823322025230406) (lf 17114718383) (lf 17114718383))) (node (node (lf 1252030384766599174) (lf 3391869) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 106115288703145) (lf 139652339056726) (lf 106115288703145) (lf 106115288703145)) (node (lf 16577650839) (lf 1130537662861443182) (lf 16577650839) (lf 16577650839)) (lf 16577781943))) (node (node (node (lf 872488965) (lf 17249050817) (lf 872488965) (lf 872488965)) (node (lf 100616656707719) (lf 109962437656611) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663171) (lf 9371810780636921724982) (lf 1663171) (lf 1663171)) (node (lf 942187) (lf 1152998479011119116) (lf 942187) (lf 942187))) (node (node (lf 11476787339) (lf 3359023) (lf 11476787339) (lf 11476787339)) (node (lf 26941189316623) (lf 139647641436176) (lf 26941189316623) (lf 26941189316623)) (node (lf 1053954476615417994) (lf 1130511268139532302) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 197919140249672) (lf 8560172045895129923620) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 5435957257) (lf 3490135) (lf 5435957257) (lf 5435957257)) (node (lf 6936804533563976614036) (lf 105564793733166) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14027399313) (lf 1130511270958104632) (lf 14027399313) (lf 14027399313)) (lf 140753327947984)) (node (node (lf 33537050976269) (lf 10939924496) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564843) (lf 8265006121918684200988) (lf 1564843) (lf 1564843)) (node (lf 761883) (lf 9445363544462503018504) (lf 761883) (lf 761883)) (lf 2007273))) (node (node (node (lf 11074183301) (lf 3514795) (lf 11074183301) (lf 11074183301)) (node (lf 128104447402121) (lf 954870335466537012) (lf 128104447402121) (lf 128104447402121)) (node (lf 5839069255) (lf 137998775836694) (lf 5839069255) (lf 5839069255)) (node (lf 1990819) (lf 9445624755439914237964) (lf 1990819) (lf 1990819))) (node (node (lf 81000834017453136398098436) (lf 3473719) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1071952929991475342) (lf 7527136352371890192400) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 112713566560397) (lf 1044916485665652756) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943787) (lf 9076843009546522525732) (lf 16040943787) (lf 16040943787))) (node (node (lf 5570207763) (lf 3195235) (lf 5570207763) (lf 5570207763)) (node (lf 93694038668630720082395158) (lf 139650057355316) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327135158293) (lf 1107993268392067099) (lf 64327135158293) (lf 64327135158293)) (lf 13724904574675183108148)) (node (node (lf 14899724430) (lf 11544059948) (lf 14899724430) (lf 14899724430)) (node (lf 8389107741) (lf 900818892795478068) (lf 8389107741) (lf 8389107741)) (node (lf 6510321741) (lf 7674728314962298044424) (lf 6510321741) (lf 6510321741)) (lf 2072701))) (node (node (node (lf 11208302727) (lf 3162383) (lf 11208302727) (lf 11208302727)) (node (lf 11611234443) (lf 1144024264971190339) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874311) (lf 1130517864806744072) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676933) (lf 8560027918612425900046) (lf 15906676933) (lf 15906676933))) (node (node (lf 6346382602072256233604) (lf 3522881) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12148170899) (lf 109961632350236) (lf 12148170899) (lf 12148170899)) (node (lf 6376005703) (lf 1130538756467507222) (lf 6376005703) (lf 6376005703)) (node (lf 16980484301) (lf 7305793459875714990136) (lf 16980484301) (lf 16980484301))) (node (node (lf 10182981059645083369476) (lf 3482023) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9076653869361651925142) (lf 112163608428616) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 1130533262801600592) (lf 1761367) (lf 1761367)) (lf 2023543)) (node (node (lf 1400995) (lf 13422362691) (lf 1400995) (lf 1400995)) (node (lf 8523341879) (lf 1135017068535447624) (lf 8523341879) (lf 8523341879)) (node (lf 16980353229) (lf 8707502790911056789516) (lf 16980353229) (lf 16980353229)) (lf 69826975227967)))) (node (node (node (node (lf 1597573) (lf 141304359002337) (lf 1597573) (lf 1597573)) (node (lf 8412526037914533249156) (lf 878297595318222876) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115624304824) (lf 7896026214343152943150) (lf 106115624304824) (lf 106115624304824)) (node (lf 12987084341976450695248) (lf 7231871351402665394188) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 756683911430455428) (lf 3162407) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 130304812884133) (lf 11275468816) (lf 130304812884133) (lf 130304812884133)) (node (lf 13490495625) (lf 1130533258238197772) (lf 13490495625) (lf 13490495625)) (node (lf 16577847527) (lf 7305658340891777351716) (lf 16577847527) (lf 16577847527))) (node (node (lf 26939175854089) (lf 3457359) (lf 26939175854089) (lf 26939175854089)) (node (lf 101716973740181) (lf 98967589650476) (lf 101716973740181) (lf 101716973740181)) (node (lf 5436416017) (lf 1153059504457252902) (lf 5436416017) (lf 5436416017)) (node (lf 16040960209) (lf 9076861048134287851600) (lf 16040960209) (lf 16040960209))) (node (node (lf 12282159251) (lf 3506557) (lf 12282159251) (lf 12282159251)) (node (lf 499739) (lf 864783497901375516) (lf 499739) (lf 499739)) (node (lf 15101255893) (lf 1153059509825962102) (lf 15101255893) (lf 15101255893)) (lf 9372058511608756486326))) (node (node (node (lf 2483134469) (lf 17248821441) (lf 2483134469) (lf 2483134469)) (node (lf 127005875364007) (lf 116561320149076) (lf 127005875364007) (lf 127005875364007)) (node (lf 55531042086981) (lf 7896107289032050409536) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925349) (lf 8707691942095406694412) (lf 1925349) (lf 1925349))) (node (node (lf 42332338626571) (lf 3522863) (lf 42332338626571) (lf 42332338626571)) (node (lf 34637770711055) (lf 774711504548495376) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928820162629) (lf 1130533258372415502) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257865) (lf 8781541981979301953572) (lf 15638257865) (lf 15638257865))) (node (node (lf 114908697059469) (lf 3440987) (lf 114908697059469) (lf 114908697059469)) (node (lf 9002857884217955877012) (lf 117659421818926) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7718232147) (lf 1130533261190987832) (lf 7718232147) (lf 7718232147)) (lf 16443662547)) (node (node (lf 121506572181645) (lf 107213659176976) (lf 121506572181645) (lf 121506572181645)) (node (lf 2056363) (lf 9298167905236374257692) (lf 2056363) (lf 2056363)) (node (lf 1810643) (lf 7305577260705321746440) (lf 1810643) (lf 1810643)) (lf 2105529))) (node (node (node (lf 1006706695) (lf 3227913) (lf 1006706695) (lf 1006706695)) (node (lf 128105521160329) (lf 963875879145463872) (lf 128105521160329) (lf 128105521160329)) (node (lf 98531217821732469624815622) (lf 138005084799003) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852597349) (lf 9445777877827245113356) (lf 7852597349) (lf 7852597349))) (node (node (lf 95118293049483) (lf 3211577) (lf 95118293049483) (lf 95118293049483)) (node (lf 35737416622125) (lf 7527172381168909221904) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912724033677) (lf 1130537656821645332) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792478765) (lf 9076861025044543668262) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14161191059) (lf 3211625) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 116560447045686) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12544308438262509879364) (lf 1130517868967493702) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 139104664576213)) (node (node (lf 6510092317) (lf 11677491246) (lf 6510092317) (lf 6510092317)) (node (lf 16980123837) (lf 900819992307105846) (lf 16980123837) (lf 16980123837)) (node (lf 8389369941) (lf 8560181037701221892104) (lf 8389369941) (lf 8389369941)) (lf 114852675792889672658419772))) (node (node (node (lf 13355835527) (lf 3162391) (lf 13355835527) (lf 13355835527)) (node (lf 8633859947400709554314) (lf 1008918473160097859) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120437257) (lf 1130537656016338952) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369543845) (lf 9445471634152094990350) (lf 15369543845) (lf 15369543845))) (node (node (lf 7527046286980775231620) (lf 3227973) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8929043885775664726162) (lf 123155772080156) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7449747471) (lf 891802894427799588) (lf 7449747471) (lf 7449747471)) (node (lf 139104127590573) (lf 9076689898154307928120) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117110136283283) (lf 3277173) (lf 117110136283283) (lf 117110136283283)) (node (lf 1515577) (lf 139651399532616) (lf 1515577) (lf 1515577)) (node (lf 52232641372183) (lf 1153059507275825232) (lf 52232641372183) (lf 52232641372183)) (lf 69826975162423)) (node (node (lf 10773132750418740527108) (lf 13691805772) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1581247) (lf 1144026466813460556) (lf 1581247) (lf 1581247)) (node (lf 1826911) (lf 7231790286609372577804) (lf 1826911) (lf 1826911)) (lf 115457138711704186097745982)))) (node (node (node (node (lf 1597575) (lf 17249067201) (lf 1597575) (lf 1597575)) (node (lf 56628540203047) (lf 918820090991370268) (lf 56628540203047) (lf 56628540203047)) (node (lf 140750441922744) (lf 8265006131814288850990) (lf 140750441922744) (lf 140750441922744)) (node (lf 17248821457) (lf 9445480640251838119948) (lf 17248821457) (lf 17248821457))) (node (node (lf 900812294115631238) (lf 3309863) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1062944631225090188) (lf 100065222246416) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8560226109437932765320) (lf 1152998479011733516) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577781927) (lf 891802890870849572) (lf 16577781927) (lf 16577781927))) (node (node (lf 44533509398543) (lf 3391829) (lf 44533509398543) (lf 44533509398543)) (node (lf 103916265447589) (lf 112161729380396) (lf 103916265447589) (lf 103916265447589)) (node (lf 53331750395921) (lf 138002668585008) (lf 53331750395921) (lf 53331750395921)) (node (lf 17248919785) (lf 9445831973799331790956) (lf 17248919785) (lf 17248919785))) (node (node (lf 14429905047) (lf 3408255) (lf 14429905047) (lf 14429905047)) (node (lf 417819) (lf 6715389547731715719196) (lf 417819) (lf 417819)) (node (lf 1761481) (lf 630578717843881992) (lf 1761481) (lf 1761481)) (lf 16577896633))) (node (node (node (lf 4630814725) (lf 3195139) (lf 4630814725) (lf 4630814725)) (node (lf 8486285992611741450374) (lf 138551552704636) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926681115941660810297348) (lf 9371909865326282195008) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 8560172032700990390284) (lf 1925351) (lf 1925351))) (node (node (lf 42333143965709) (lf 3309873) (lf 42333143965709) (lf 42333143965709)) (node (lf 91277957943849737030778894) (lf 1134999474738790416) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 59928551661581) (lf 1130494775867523092) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638012073) (lf 8560226089090658467876) (lf 15638012073) (lf 15638012073))) (node (node (lf 936828446616682632) (lf 3318163) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 65424767508531) (lf 100067638165556) (lf 65424767508531) (lf 65424767508531)) (node (lf 16309199059) (lf 1153059505665212472) (lf 16309199059) (lf 16309199059)) (lf 9224480056519836713138)) (node (node (lf 120958896808084) (lf 918841536031588368) (lf 120958896808084) (lf 120958896808084)) (node (lf 4362575917) (lf 918828893258481708) (lf 4362575917) (lf 4362575917)) (node (lf 1827019) (lf 882780298319101960) (lf 1827019) (lf 1827019)) (lf 1024123))) (node (node (node (lf 1543626759) (lf 3391755) (lf 1543626759) (lf 1543626759)) (node (lf 1044936279962468488) (lf 1135014321366990912) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 963880284776317062) (lf 1130481580922486792) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315693637) (lf 6051198666989325418510) (lf 7315693637) (lf 7315693637))) (node (node (lf 112709673787525) (lf 3391803) (lf 112709673787525) (lf 112709673787525)) (node (lf 1369129474381430828) (lf 9371864802941729341456) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8707854109071898132676) (lf 137998776008726) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13429788191944845590572) (lf 891820483057057840) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1220629) (lf 3342697) (lf 1220629) (lf 1220629)) (node (lf 105015777091751) (lf 139650191573046) (lf 105015777091751) (lf 105015777091751)) (node (lf 117112149942421) (lf 1130534361642156102) (lf 117112149942421) (lf 117112149942421)) (lf 16980549813)) (node (node (lf 158336117374992) (lf 12215148598) (lf 158336117374992) (lf 158336117374992)) (node (lf 12684992669) (lf 918839888374759488) (lf 12684992669) (lf 12684992669)) (node (lf 8389369885) (lf 9445777875628221857800) (lf 8389369885) (lf 8389369885)) (lf 9445872513900345131228))) (node (node (node (lf 1122313) (lf 3375389) (lf 1122313) (lf 1122313)) (node (lf 33538393350181) (lf 963886874261880899) (lf 33538393350181) (lf 33538393350181)) (node (lf 13490512069) (lf 1130484879725854732) (lf 13490512069) (lf 13490512069)) (node (lf 7986815079) (lf 882786895388868628) (lf 7986815079) (lf 7986815079))) (node (node (lf 9961448974183116652550) (lf 3162439) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 29140480991253) (lf 11678318638) (lf 29140480991253) (lf 29140480991253)) (node (lf 6375923727) (lf 1153059504323035172) (lf 6375923727) (lf 6375923727)) (node (lf 8523735147) (lf 8560181070686570725444) (lf 8523735147) (lf 8523735147))) (node (node (lf 117110136283269) (lf 3252619) (lf 117110136283269) (lf 117110136283269)) (node (lf 171528109367350) (lf 138552156323916) (lf 171528109367350) (lf 171528109367350)) (node (lf 12618104422856248672278) (lf 1130538761970434152) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 13798700558169410289718)) (node (node (lf 99517413531813) (lf 14362894422) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325175) (lf 1144052855092527228) (lf 17114325175) (lf 17114325175)) (node (lf 778327) (lf 675616913140924428) (lf 778327) (lf 778327)) (lf 9445881521099733975230))))))
set_option maxRecDepth 524288 in
private def p33396 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x162632387108b0b16242c285c8a1471aac7fb8954a1430ac4112509fa0260b8a84ec07d1e6d426e339856320013cee2158f3aa13319fc398877f0ade15e4758842d00fa1a84231846708fe424c2458ead12ba36f449f8059006a216c0425097869a41f284ac8e912be1a9a849c46708fe1aac32c8eac9203109422b819110f22402848c6890af2115a847d06100ba42364ae8085211724fc42d508980da02721b9c69d00e2118a1b8c371075a0dca843c041026a41127f7c1e31fdd41f60f2907ca10b07941a2822720161ab2841c71110361ffa438c1e5055e089407f889b12fe21c2840c58d08c541fe0f282252036021283ec68300ca089a83dc42d08b941e60f2814b0686089c83bc193113a21e64b68878a0eb095c24e809e9ef701dc2304339840a05fc19ac339074e0cd25fec07d1ef52fee5fd880d10162ffa5fdcbfb10122ff2839c5bb0b6a0ffc3ff50718f163f42837c67f0cae1cc43528955131225ec3be506d83d6012c108506b82a60602834c02101b23d0a833c5e50a5a41964168620a0c72654454c96f115122b647888aca0c31a04355505f8cee08622afc55f0b91417630481cea0b70ff42008242a0b30fec1b55057921226444894f33857a1f0479950559f860e02829c8e912bd41460e6904f82a6061a826c395209720d4050504982fa0cca823c0a90215411605480f2a05f0f4c1fb902e9eab3d542e4503382ea40ca821c1ed20831a7c121503f87ea3e3a81ec10b04de02a4151503b872a0282473c9a7074623c4473503986a640de4d088cd930e233281ac42b0ce6112c2f6856b037d40ce2f681bea0630a74152826f01e140be1ca84168fcb1f940ec81d515d940b605480f08a7f14fc39f502b931625d2814c1ef04de00aa813c345044d40961fa8416a04710ac2238011095d07ee01981faa0431094034845692ef25b44bb501f85da0ee280ec1ed0d36194280dcf3910a540660a1809ea02f092c34d806f047d07ee0f1847100b607ec447c083111e40564c58854a0272564808c97f1179403e354900d844a402e79c8954a013262445c500788f611bc636500584da0b2a801c557132624864c38920a00310ac24b804708913ffe32887cb0e7617227fec3e908293fee1e187d69ff3108c21e4ff7931223fa7fac1e303f51f5e3df87d69fe701b404c4e27824204bc0968e268e6f1f2c39b4ff18846196423a843c8e6f1cdc2e44fef860e196c01d81fc9fdb0df444b898911a91da63b487e29fd7054c0c14fe98946173c26140f98c1e101440040f581ea004407c4fe58d76148c397476587f21f243c0881f0ffd1d5e3b287570ca116ae1e686db0fb513263038fe4898b13142d584c89fcf1f1c2f5875d0fcd3f963e488251fc70fe440047e595ee074c5b447358bde1f920c4c7c70fc61f9439a866d0ca106160c280130311108600580030972032a20fcafd15c60f7c0dd40a188420e9420f409f8142003c04f4fe180a21112420c00d108220fa7efc6cd095d133605684cd01e53f6603d8fd89fbb1f243c087ff0b7a1cfa7edc99b12813f6621685930d3a11927ebc66908853f560f68361049a09027e9c65b03f53eb62168fac9fa30ffc3fe48438cfa1ab241ec8d511b220f4421897b12b61dfc31286aa9f5300240008fa89f9f0bd41dc4fcd8bd213927e5c051030d3f261858ec49f8f26244aa4fc582a60682401c7c910053f0e4ad8fc192da23627d8c42d1f613efe21581eb00a600aa7dec31b06560ee226cc66f09b2112a7dccfb90d5525e64c5887292d726244b54847908e25e27ddccb90b913ee67d989569f6f19dc02984469f6b24fc47d4fb39316223a7d8c58d0906117a7d7c6931f413eb62c6848308c53eae0aa83b89f5319647d3c6ab1ede10fa7d2c4bf17cd3e8e216845e9f4310b42304f37885a3e6a48bcf37122d3e7e488898c9f3b1f24121869b0d3e200a7cdc6a108c13e6634f82409f2f07b41214f958bce3c8a7c9c4ad01653e460bd817500553e3e13682d09f1b10b42324f8b885a3e2635084649f0f07b435082429f0b0f5420e486992fe21a27c1c3d708393e061ca8b1292232674488487592da21d24b3c97f12cd26ae4bf89aa9eff1f1c3f24f7d931623d27bdc6a10481249e4ce8926909b213448b48a593222292497c94b125d212e425892a9ef323344c389149eef17c41ea81c09eeb0f4c7ae4f258be23c92793c6331e4e23ca7b6c5f31ed91ff63e487fc9ee700240008659087a3dc63558f6f91ea262c4ab4f6d87c607027b5c8c5130e264a7b4c26d05993d9e4cd898c9ecb0f4c20b4f63820e054c084802a9ec303a40e04f5f83de07c41dc4f5d84da0a8279ec7bf1e793cfe1f38f3e910326444404f5b9e8e10527acc1ff07b20a6a7abc109039d3d560ad81cc9ea723b4461c99111853d4621784310b913d3e29a855a9e9b14d42bf4f4b85da3d2613683d907713d1e4c788ec9e8b2a8c0e98aee9e8707040de83db030d3d0615e839d06a53cfe17483529e7b177c3ec4f3b8ce6112279cc989112d23be4d3841510a3214447748b790a222da4a6c83d129a18ca799cf330fed3cde4b789a29e6b0af4799c9a3116b25bc45a48af933a22ba798c1530055263e4c8898e933726744cd4f2f871e3cb61e884169e570f6414e4f298c662554793c98912993c960768f2387be0702427c84f1109) (ReplayFast.packedGroup 6 0x3ac4216807d0d4225d403e8f8703ba3b1c33f86570d4e257449f885b03ba1a8c04381171cda0b1c396511583ba19fc212847300ba115c848856f1d2201e40d08153222739f4888c0310109443e01a895d127e216c87ec12d010543367b79060a127077433f9092a0a7217482986a89f3701f47cd50c7a0a6217275fc1dd08e610942a4856506423ab401a843f202a02120eec1dd0f723afa840c85b05c224fc45f5079914218cc47489529f93119c7d0496580f6420246dc42d00f6164c231448d80ca41e2230c693085a11820eec1dd1d7e1a4c2468467085a236c230c07108c1236e46d8e991d4e077475f8dbd12ca01ec74883431f923b1c02d8089112e262446a837f0f6a431a7e4c7a51d7d25d6233846092cb077424684671f5e3afa46dcebf03ba1a4c216848d08ce01f423048d7927e236a0eecebf219a077446b8dbd00de3a640368e9106863ac434680551d7e1e943d78ec71d8a15e4398877f130225b444e90f691af077402a800f003e3ac424684671d7e11b475687b90f4a1ebc33488dd08923a9c7638ec51cfa0cd42cd830b11122d2474c857900f23a42444c30b11ad21ce4c5896483bb3afc3dc8ea71d623afc3d287b50f5e21cc6de8ea11d7e1ebc76287b51d921e94763848d08ce077474c86951f91077620787310d1201a41a280891132228444b898b11d226244ba8985111223543be877f06f615e417c830b1d2239f40a9804321e243f48358187021a06a42a4874b100e07727e4cebf0f4a3b1c3d78ec50e62123423381ed049e0904882833b1cfa0c2c7e490bb221b3ab4885c047013942ee33185550e9d3f2675f87af1d8a12343d28ec70e621a244b9898912f6113c3bf48739d8a3b247638ea7091a119c75f805d08da42ec756866911ba39f418588731d41235e1a28fed011121ce207838111ae23644c5896d10e6227442c808901023a6408b812303da39b47e48e0c90df26244375109850a197c25f90dea20f40241705077869a15e483b90b4a1c7079487151058086027246ec66911b93f26215804d0152112401585490ac605247e4816e8d8301a436051038c0e188285cc40d05c523762b290b88cbb267446e83a2891b3afc246865d0f7201ec038807d1d3236f4753805500ee39b474883431d4244060f28117055e021c80d8220a1ff0fe4411841ca197432c59850fd8ca6198c87dc32120023ab232ecebf091a1ee432e50b783ca42da879c12d010d432e20081c88cbb1974036806f1d323a9c7488343093a1e94879465d9d6236f432e807900e63a648658e6c8cbb3a9c21280551d221e943d78ec71d8a1a242bc834721221cc432e50cb822a432a87cc3f703912f4e73e8ea71d8a0cd4185855517a543de1a190b4a1e3010c04c46258296063a246c6251b7a3afc878842d0d26123423050f583da2ff23c8c79106e143ce1b88b52a1e318946de8ebf0f721aec7588ea7084a1e943d78ec71d8a1cc487886bd013943c6016804700863ab473e86630616155421f88470e9d43be73e8ea71d8a0cd41858b42a1db10ac22446c1a16a022419d86c11d8d43ae2f681bca1d32ad456690e787aa06ea797cea71d4210345b084171e5e0f54577906b035639f2872cbd710ee2f72871c22505c64026804889690ef0fcc1b583a7082d18a64c488768c4b18a431250b38686089a4c1c42b009a42ca32ec90313061dfa190c5650ace1974756431786420c5c1dc408983ca0222870c2b11799437e36186e09e4f1b0c79350dd8152043408550818d2610b4244908086bb0d741dc50c1854e042a854c425069a424485a90a9120542ce26d84468d83163c0d04629825a3a82312cebf0d8218a431187a51d8e189474c90cd00b60d1411388971312214c85d80828c4b1a5431290c11d6119763318ec48c4b017434a81ed0f4a3b1c32e8ec10c4a188c85d87b501063b24859885ca1b71e04328465d8cba1ebc76250d991d2261286bc98b129e18ca4c1c93f130523ee0f68240908f211c47d50d5931225ea869c9750e991b0675f90c30d81409e0f2805b01131a2c8134087810e000404450d186c60902867c423006a10fa360cebf1d621b0474c90cb80ba42ec3d287b901063b1c753885b068a24fc44f90b48d831b048658ebea19b1ee475350cb8d2a07b4758805d21761ed43d287af01063b247638ec510ba1a2439890b391d22614865877d067642ca865c7eb0e263b0a864c40d06fd431e764840f1d4142e621590b88d833afc86186c0a18b09d41dc5015a02a23d2861c693218310b424484608d833b0475f86c11d6142fe2808e6ca173014485c50b583ca1a341134fd58d2a3f52360c05d2176020c42d893f117e2174474890510aa262c4ba84250d823a6434a87a51d8e42447488fd51d4e1ed43d78ec91d8a1cc43e8874b0e9a152417c830b1cfa054c7508187081e012485a82e4a17b103c17146c180ba42ec04187a50d8142ee0168035006242ea360cec70d1a07942128cfd10aa217442d898b11d224fc4a78905113e115c11382250eea0a9c31986c10d863b0c34787110e32101430787fea17739f47568565085619a485cc495089142de1578224a16b0a1470650b38d7a0902858c405215f183c0e65095a12a2282856c34306163fb483e50ab801e007c3398563089142a649f889ea14f428c84850a58caa1aaa323c6970f2e)) (q (ReplayFast.packedGroup 6 0x774037809d0132092c0868ea71d421a9c4aa895912b626244bf896d12f622f446c843d1d2242e41538243067642641bf8ec7081e117221ec1531fd600ac07185f1095a1392120c24106b60ee20dac321008606d474c843d1d4e3b0c748806d02a633ec844859f0b4a3f141c38186887b3e6419081dd0d021aac4aa8989112e2224748806d02a61b020dacf9906420774340842500de06d41258f9b10fa3b1c8538e90836b3a8475389751d220c8403781ed1f320774340842519fa1aac4ab895512b2256c4c5898912fe25b447a88ff117a23648488ec70f3a1e847628ec9081e0e041bf82f90676410415382df05c6043487884970b4a3ab40c2843d1c1a06d40db80a10fc62d94805c74916d510f601c80c1087925d6190806f1d423e640ee868112ea1aaa7ccc32103ba194c32c90fa92eb07740a98681084a25544ad898912da23fc46c84570ade06844a7c33b219113660f28843056240320b2c32103ba3ac47cc846b1d5a426c7628165129e3a6473e868109b242ac748814b12ea064e3988579069a064a26cc1dd1d623e642358ead08ce05944a78e991cfa1a0426c8e91029641dc4ba44d98642011c036809906423a840ee909b1d8a195c023842b03ca39f435187b7072a3b2435389551312225c11282af1cda04d4706841303562bb439790eb09b206f27d3c1e50562403a7ccc165129e3a647588f991d6239f40b2894f1d32402c82a8ec5064242ac7568fa703b942ae023849721113e9e32b8681084a00f42aa8fa6a0ab1ecc0b2500b99f63e667488ec3a15225d267dc3211d4207940ee8681084a01b43d98ec50cae41844aa8989112e23fc113822508ae0cec15382af0ade39b40d08021021602543db83951d92104c5b04cf983420084085494f86420594125806f1d6207744a7846708d644324a7c1651d620c84125806f1f363b1c0ee8681084a21f4748894f212121f6190824b00de07b40ee8681084a0d8411d82410d363b0c43e856f08ae253e481893f12ba1ecc88b492b8cae1a9243ec3210342004c04b8105217d05967538e7d03ba3ac4190816508d63ab484d8ec5061607747538eb10d020c840ee909b1d8a195c750840d1255064e0c9877f21b221f241fce7d1d4e0c840ee8eb108d63ab484d8ec506160cd40ee8ea706423ac42358ead21363b1432b86811d4220fc76387a11d92103c495d0550d4d20fe19081dd1d6211ac7568ea11d4e426c351876f0f76103441a8b40887f00f4212895712aa262c4c488f511fe10f421f84570aa615342ff84a30f2316cc495857e8683022419fd00b0d55059673e90ab1d5a3a9c0b28eb0860b0044085426b83da0da47cc4165807a077432c8681084a33ec67c8ea10f223b1c355895712aa256c4c5898912da253c47a883f11fe236421e843f08ae1754251854d0aea16cc49d894b11ca10341bf8381067e0d043ba830502ca0e8c0f3800d04d618ca855c3212136125c87750a18d020d1c2bc883d06fd424e0f6905b03911e4601e81dd0cb21a0421286a912ae262c47a843f0aaa1e42842ce7d1c1a06ac09390e8a0d317c48344f9b83da43427c4c7310efe26044b6895b0d4d247e4c8891e9b7b1a0c84247378e6e17240ad85468ad301f47c5455f8ad2157a5fec55517a7108c21f49758f523b1a4afc1e5044d22260f286832165216e087808286430c8475047918f3a3b12224c1ed17f90c866de81dd12ea0c8421684490f521ecc88e8ec71d8a19fc32b87310d4e25544c4889712f644843c8885b08c615bc2c6877f1d220cec1a690f51d31216e233847f221e3ab23c8c6a10d323a64761846583ca4282224c321085a25d475384490b3e162c2c68ec71d220d1c5818f9b0f2111267538321085a25d46de84491cfa00c4444885b08ce169423f8ead17a61e747639093010a0154232485b9d4e2224216885b00f6118a444c1dd0d461a7435086991d8e3a6402d888912bd216e0188ea7085a07743518e9100b2216c23c8ead2156118c35086991d3242b44afcec50f561cb242dc42d03ba021442e885b11d224fc4af889f10864484761869908c51126190842d12ea36f4224912300aa016c7c48e98a24711fc75681dd0cb2119c88786ae88bb1e847644449885a077458384791d5a159402884490c6a1172890c1dd00fa01dc74c911b1cd942ae0ee807d21563a648568ec4a23b016c88e81ed1d31424e42e88e912be424a88fc5b3125724ac4c38936a23b016c02c8e991d222ff61b08bfca2371a0c85b5115815a1722889c659161719f435443219b7a0774758847300ba2c2c3d98ec52232257449f885b2226017421287a91d8e077423987b31d8a44644aa898911fe4244748868108ae15bc4ae893f10b6225c0a98321221e3ab40288187070e44540d08e9900e642dc7364b0b9b7a3ac40ee847312ea446c585859f160d446e02e81dd08e61a04018808510ba23a44af86ac864301740ee84730aca0c84756910f20c13afe0918082961739f46de89751d623a9c02e81dd08e61a8c5838b0d1d7e169c24f8b0b0bfe2c3c21985350b9a156448f89911286185c402840f01422c12879c95d127e216c87951198cae4182868c69f21a1217e28380a71226264442f51178d52195c76249759b7a0774351825d04c21edc3d487b3071a3b1c762867f0cae1a9c4aa895d131224fc47f885b222a) (ReplayFast.packedGroup 6 0x3a8634d823e9d3319648304e919d3e3acc75d840d08ea19fc1bf8eab1f8225d44ad8eb5133b195435349918d42118a4c5c11d026639924c4c69308c50a9602f82a48e6f3d4439b490180ce2402438c06110e1261e02d907e930311cc847497f8d063e9a26cc68309b125c634186ac86831a0c1a0496f892a442a4b6c1ed1f39077621581dc832701e40c9496380ae446a4b0c05b216d254e03490a892a31094848494b80d243da4a4c1e31fa516ae3df85aa8ed31f1c3b4493f8a223fa249ec5f11ec11f763df87dc83f3078c0fc41f783c607da0fec1e303f906ce0d181b28877108c21d493b86f23cfa114c1e5045108860f2822088af109422b422583ca0892111c1e5044523c62008f568fe71f043f947f98f821fe23fac7c10fe91fc63e087f08fb31efc3ec47db8f7e1f6a3fbc7c10fed234e47888d2910f23c444348e39296238a053c94b014d24364a5894891d3252c486484991d2212242ec8e910b9211649f8844920724fc481486d927e21b2362c96f0d8920ee4b7883a921725bc48548c5930e231249bc991126d23864c888e090c32644430490993222422472c99d11c923264ce88c8927325b44c0488b92fe222a433c98b10cd00364c4800c8e6725c439946c592c61b1249bc9610d8918ce4a98632926b254431945b3927a16ca499c9370b65246e49c85b291cb24cc2d948e3927616ca470c9350b6514ee48d853a874723941d148df91c20e8a431c8e30745218646f83a2814f218c053483b90c2029a006c83b00192116422800c909321240064e7d8d3241ea736c06921690dce21683729c1b10b47bd494f83da416a46dc1eb20bd23660f690168a7f1f2c29f48bd885e3f7a39ac7c70e69225e2158fe090f70fd47b2483f8f923f8a41ec07b1f6120062158fd68fff01ec7d6473f8f961cfa13bc1ef04ed1fee3e487fa8fcf1f243ff47e38f92200211fc1ed047d08f60f6823c895f10bc257421983d6086210bc1eb042d084e0f58212842b07ac10a423b83da08ea222c42b0889112e215844a8da31f3436847e18f8e1f8a3efc7c70fc116663e387de88c710b423142f783e20bda2a3c4310a8d08460f5821088bf1f1c3f34451879e3cf2223c42b088d110e215844284d701e4135443d8d3a236a20fc0791fa903e63e480f886cf01f47c3432188563eda121c06300d2398a0eec4d7088d05961d983af06d9024e22f8eb102ca01a474c81ed00c639b41908e9100da090c20f80931d4e0d842284093883e090c22f8eb102ca01a474c81ed00c639b41908e9100da024c19d845081273a4441f81530642117c7588165083e3a8420680691d3210f42b783670126119c036824304d63b1c0ee8681107a0dec17c8599030d20fe190845f1d6205940318e6d083e3a8420681351c1a090c73e81ab160a439c571443d88be3ac40b2824308791146082823a887b1154586441f86ce119c1908e9100da090c04b8047083e3ab21b3c24308be3ac41908e9100da077404e80471d5a11ac583424386ce167c190845f1d6205940348e99049607b40318e6d1d2201b42288091026a10f441f887b02a60404082802b0c86090a43dce0d0642117c758816500d23a641258e911cfa06ac7978aef074a06ea41fc367033e3a4221ec45f1d62059419080691d3207b4748806d03ba11ac756883f0856159422290010cde10f2228c32108be3ac40b280691d32092c7538ea11d2201b40ee8099008e010c0208ead08d6103484243678642117c758816500d23a6412580631cda3a44036887b012a024409a8e0d06ce06840a981c5107e3cba1b3c45f1d6205940318e6d064221ec09a8e0d012202540348e9904963a441b38f2f08be3ac4228816490f7117c758816500d23a641908ea104963a9c74880631cda10340ee868100da21ec04c8467112e125c8308ead12b2256c7b9897f12da12c445e88d9129e0684010810b054e0b8c16f812704f2421c706494f88be3ac40b280691d320c84750824b129e3a9a761c33b06fd21ee0088013021608ac0d0441f88be3ac40b281dd0d020c84748806d012e010c0208e7d1c1a06ac7b98a970182107a41fc83f08bf21ec21683211d2201b42c6845e91af0404015487b89160c82113c68303ca0cfc11342a5881a06541bf88d710f50a7e14f83a905493a467a583211d8601bc74880671d923ac27a5c3211d8601bc0b28ec98d42122c7d04ec39d223b0c74c4ec58d061aa247ac5b3074623d449d4ec3864201940b281dd0d0625ec763834d112e3b0684a907c99fb103c1bf8fc30d5d33ee03889838d323e824bec0711e6d25ee245842d0b160dca22ec68108ba3f1c83049758cde260a47fc3fb1e95221644283a311eb252c4724241849601bc0f690170d360b0416282408327054c0c948a185f2061a44bc32103ba195c32c8ec521363ab243ec06f04963e6a360c8e9114111760f28425112e23fc1138457067615bc0d041b58802073a0c9c369034105960b28eb1064206d423381dd08d63ab421585651fc2400431e866f0d823a44760863521363b147cc868108ba3a6443e8ea70f6e1ea47648ec70fa215e41a6873103261dfc0a4897d1f96262c17c90d290fb077434081b508ce11ac756842b0aca3f84190909b1d8a400431e86350cde117474c86c11d223e6484a88888d83010c036843d013111767cc83210086))) (q (q (ReplayFast.packedGroup 6 0x3fe0898ca50d5a06c412180930cb2047c047806f08ce3a7c125887d1d7619fc352895510de18a427a869b11b223ec153833b06c23a3c02f80ff0016063a27ac4f501253a7e08f806f08ce3a94311840d12b2256c8088fc105c60a9c1598eb71d2f1a6c7618f969cc702ac13b46ad8916127475941b1811e01bc0d84243811e01bc7c541b19f163a7a047c1b11cc6024c089808f091639ac1218467093a39bc3568e969d570fe420e4ea987ee107274bc5a7161d1ab630a8e770f6e1e847338dbd1ce906c674d809303623a5c03886ac8363044c24e811308ce122c74f81b11d653a9e25b8ff0994b122c6524ea38bca166274ec3a9038139ce7b888769cbf01944444ca792ae1a92277c3f50835053634c8f8c811f044c35f81130126053412d8113012613bc0474ca5892e3aaa277c46709163a747318e731cd5023e0898093011e119c2458e9d194e32947308e631cca39ac0f28683084a090c311895712aa3df479c8ff71cda089422b833b055213ac2778fc50342397c0a484971cd221dc01e8fc31082154c29a883b12353a7675781b109e63a7a0d8c1b11f4d053673784f31d6639bc047814c9cf7101461bc60f039d1ab627b8f8d0d323a72152c95d0c4506c679c86ac829b13dc7c686991d95047619d81a08227053408e806f02260a941258e651eae399a089c11d00de39ec08e806f1322024c089809d005a011c020804309e6027c0868eb31d56382c43b84b9014a23dc4348c370195044e089814d023a01bc4c8824b1d363a7c0d88ea490ef00e47b041b1881a43e45b0411d829a044c08e81b110ee1ee47d6487784ae398c7308e67068639942068b5310ee2d8274dc4f301253a263318bd28363024c089814d023a13cc0d88e971d3e0abc865411d829a2c1c08e8e631d12096a748cf6f08753a26089814d084239ac7308e7392a61ea473a43738d4a39d44aa8ff712a1053e2b290ec823b10840a68093023a13cc7598e971d6a3a7c3418e0b014a21c20a6c093029e0dcc731806f132205347c38047049e02721b9c113029e398404983730f72053c04981131cc20dcc0d8814d11ba397c84d8e731cd6399c19a830b089e2d221b9cf871cde3dec1b98683213639d4739834d0cae3b020a7ce89029e01bc73dc24f054b02740209018829f3a2403789910226024c756804701320274125809313223a8c754814f1d5a050c4ba8e7b08de0a947678e8d8f421cba152c3470af20a9273dc093029e39ec745c69f212539ee73d8e909d133a2474d84210226024c2798ec919ea2c3a744ce9b04ae10840898093023a3a2402f84f31d4a3a5c74f8343055e10347b24e89823a3a3c7468e891d16018c7534eaf89e63a5a74dc42101263a6c75e81131d5e3aa476680931d5a426c75c8113029e13cc75986570d4e255479c90970f523aea757ce9b029e0d0c7578b029d7b10840498e9b0226053c12d8ea300be0abc766811f09e63af2766c6830d1a3aca74dce9708de3a6a75ccecd08de3ae27d6ce671cca10347308e630686439279dc3d5037d3abe1fe81c89d270bbc0ae4e7b868e3aea67bc2f302b91abe2f881bc8d5b2554311c6af0c461ab267ac609039530de70581ab1cf52ed64aa86a489eb13dc2798eb689db15ac79d442180e23e8a0d8c071131106be30781d0829f3a4c2378e8e822701b40898c370086011c00981a107fa073c2de85b50c1216a43d7856c829b39ac2348e68822730dc0208047005a004c036809302263abc7d881a1013e0ff40a6826b1f5a13cc7598e0b1d563aec7b0867f1efa255c356414d821a010c0208047005a024c0a68de31cd2397c25c81cf0b6a16fc0d581bd09c22ed20a6c4f309da13d47598cf519ee382c7558e7b1d2e02942118f6103ca018447988f7001a21bc434814f029a108407f81b1035e0ad415b88f49d5f01b47574113986e0104023802d00da024c7578fb102263eb67378e6b1bc639a43408fad1ec1044e7d8809300da30dc02380411d5e02442798e0b02262a8a7d8c06d1f453eb67b78f9a9d5f3e8c756ceaf1d6611d47554c3780da024c7568fa3186e027412b8fb0986f01b404e806d01263ab47d18fad0132050c61b824b1f6130de7d1809304b63ad427982431cca39bc73186811f6e30da267c0ad099e22f27e1cf9b0cb200f44ab8f7d17a530de3d487b3072a1edc3568e751ce639dc4ac8657082626ac1138c370ef220427dbc6150f6e39da75aceb31cd63a5c74f86831f4e3ce44aa86a91f36195475589751d693ec673384f31d493eb60368fa31d5a024c04c8ea9049604340498fa31d463e1c2798eb31d2e1a0c03082af1d7b438c20987b71d793e9e030911a9f3b1a0c1124f9b8cb21aa27ccc69908c53aa6754846f1d493e1e737846f1cd53a8e74f846f1d453dee73784751cd13d96171900904413d8625c8ff09d5f11bc2348eae9e97195c3574eada11201b40498ead1e960ddc2798e651eaf103479f4f4b9f463a7c20683771e7f412c5b04f3d81a200aa756cf3f049e024c756806d1f460ddc74f8eb3081a11d4755909b1d723d2c79e8e7b066a0c2c7978b409e973ae41bb85a90aca39ec19a830b0a2a2d2a79fc3770d7a096a79ec15303420ff482e4f2f906e0282764c6150f6a3af2763c33b0f2d3ac62f381bc9ce313cc2788e709d5b11bc2798e6e9d4f1a3420682af21c5) (ReplayFast.packedGroup 6 0xb84233846f05623c4c78d858d1cf9398e24d81391d1624ce41e8f1291133dc47fc446180d604d40548ca4887f11d407f8932849f093c76b843f1e321274444868d08c122264448e629cef00dc1408ff49113194c73b8ed10cca199c4444e77887e3c64776824f1dae011412a8ec1042e3a5417c8343094a22743da8fc69cc710fc78c8eed049e3b5c7318e950686129444c889d1f663f0473b8ed1008a095433582170f6a0be47db8f209cef10fc78c8eb51e16426c46e8f1d1d0a0c2c73b4eb5887e3c6401f81fd06121ebc78e4e63887e3c64776824f1dae259478980691cc639e485b88991f663ad47858ec11da23b3c01f8e8503fa010c0a982f90612061c2b38f1c9d9f00f418381fc9d831274022825521113ad621f8f19213623748558f1d1d0a09541858ed11cef00ec0fe4e63887e3c644b28f13093a3bb41278ed71d1639dc84d88dd1cc6103478e8e8511260c2c7604e8b80d201b47768099002200b402280411da239641408ff51317262c4464e779e16127409a81391cb2138c78b84b908d21af45f34e6380da10fc78c849d008e426c46e90ab01323c747428255026a0c2c73b8ed0894b01941a1895e887f3bb41278ed70d0610fc7898071091625bc35389551e7212940328e9512fb1634210496f8cb2195c444cf0b21363c72252c683044a0ac4745443f849e3b5c3418069087e3c2c84d84971e3a195c252846f1e2e25bc84a888892df3bb40868f60894b10fc785909b1e3a195c24b824f1dae01a43418eed0d56089c4aa895906863ce44458e9511123e9c036845d021a39e40a981351d0a39640d5840d03b510fe1278ed700d21a0c6c38d890cb211ac830822706863a5421f806d08ba054c742424f849e3c6425284670916126c24b8f131e2e3c2c46b89339cb21a0403784f109e63c6c73c8e6304d6091c76844a5849e3c647d88d871b1225bc1238ed103c6196c75a8309060e3c74742909b0086159c7858187007e05240a98e9512fa108c340846b00ce41844ab89551efa21047fb8ff917a6129422b85d50a6a17fc2ad892112653ad61278f1912de091c768865b00de3ad47e58e849d6b25bc1238ed1049e3c6432d806f1fde3ecc4ab8ecf0d4e1a0475a4ecf8cf61a9a4b7c24f1e323ec403791051d0a3b3c4b7809c9d9f0c2c1838f1d1da20114738c675042d25be02380451e1639c4768424f80de3bb46c5849d049e3b3c34a910512de3b443d788fb1d0a3c2c333803f1e3a0cec18681fd0f6a224c7e3cf211f823ede207837a9f633edc7d887af1e313ec67db909b1e160be403783771ce23b4402282471f613cde20683809ce3196403788951ce23cda7dbc2f900de0ddc78e8fc71da20cd43328fb7049e3c647388fcb9f963cde79b8f129f9701bc7688fb7049e3c6473890f10086362c44a8f0b0aca400422286351f9611bc78b81390a52132c26985a90b0a424a7e5d06112ae3ecc0fe80371eae396244ac03f08d622540fe4e7188ce122c24b8f131e16418401f8e7112ad3ede0219105012e122c24e8f131f6e3c627e3c06f06ee362c02282471d9e3c647d8cfb11e26025c04e8fb788ce126c24b8f171e16235c72c81351ce93ec6123804500de122c35090f5211208fc17683fb06dd3eb61708f87a026188a7bdc6351f413d9607284e29ec304e473c840d1d753d5e09a813b1ce639e2767c255008a01bc47f4ecb8cd60852764c9831f5e1ca244acfb312ae4182436c4f71d1521960528281006e017c0f1814b03560324432886d001a22543138ff49d872f747978bec9d833f041c04ebd8a92061a75dc061055e1a0c8714295852a08424bec97d1e253ae626b8f169d6f3c5c785866903b93ad67d08f129d67011414f4eaf824e3bb247fc6950cd623ec11f821711fe0852756c677042d3a9616b8a989d430f4c20b83af05411fce47387f29d3f19dc10a4e9b80da025a74bce731e253a3e1a18624911339a4444806d1d293a2e4c18f1a88c311847894e7783fa00dc72c4e7589e639e2739c4f31e2d39c67d981fc9cdf13cc7894e6b92ae1a9a734c0470131399e43a88929ccb159c0c34e63807e196c35489571efa3ecc7fc8ff5096209e48434e618cb61aaa465c03f17a607f42a488a089d3232c1a944e389c616e4274411d9e72329473680210239028e346806903ca109479c8ff7194a39b422b80a3031a0032652c68d00d2262e79c90c104492366379872891af1964866887690df0b1c356c69b1f2d0dce0a988d684d70b1c750424387fa0dba089c9571efa144c7f8408f811e262c04940ff8cb239ca047c113011e03fc1218e6b04d639840338467093a125c7378e690d0219643568e6710fa0dca356c0ff0226024c04782431cd609ac3568e611ce2127473784971cd2196403784670d3623ec732833b081a33f48508e770f4239d2356ce6100ce01bc233824f1cde188c4aa8ff712a23a2c73a426b81fe090c735808f00de044c23386ad04d639d4344849d092e39bc734865910de1a6c11f88fb1cca0a9c1b08e67081a427c352486f81fe024c1218e711cd51ab607f82431cd6023c037811308ce093c1258e6f1cce3994206862312b2256c8088fc105c60a9c74b86ac8d9716940c346ad9ce2024a149c3b905261b2c73144f59152218a13ac69f047d06c617a853e831f09d432840ff9d3603fa08fc56b0895)) (q (ReplayFast.packedGroup 6 0x11e478b8f131e16013426b888d0642111432986350ce63b442a485650ffe3c740198e851d2a0c340a5816f82de07f20c8cf1b03ee3c6433e80371bc20644768865b1dda43cc354424f825e3c5a0c8c4fd006e37840c88e7900ae093c08a8082849f064473c824f1e263c6c0fb8f190cfa422c4ae8f9b0d523c2c329888d04ad064602581eb09fa093c789842d03ee3c6401b8de1015201dc01581491fc63e2c04288531e7218a4242856f0332064474a4f8b806e378402c805b1d2a3b5c0cc8f8a9fc73c6c0fb8f19006e378408680871fc3422c4ae8842890b01dc0858f8d054e1a842424fdf825a3bb27eac2b91f3925be01b812f1bc113f627e824f1e2600dc6f080351e1600cc7688677111a3c5c78d84f71cf202a403b810b054e25bc78d81f710863c6273ac28f077125be01b8de1006a3c2c00081f71e32255479c8f9d1dae1a8423f8fa089fb3c6c0fb8f19006e378401a8f0b00663b440188e85005a19f408684fd1e3a195c354895d2116021a446c47d03b913f633b856b065a112c0728218849f3c6c127850109e239e409b8f16849f00dc6f0805d1e3607dc78c867d049e00b40268f0b0cb2423435444859f3a3b5a127cf1b049e00dc6f0896f1e2e121478d80371bc201740fb8f190cfa223427e84f908ae25bc78b80b51b0e362473a808510aa3df47d98fd51e16135c816904504f20f7c4a481bf1da217b433b844a9ceb3c6c0fb8f190cfa00dc6f0805d111a115c27e84f912de3c5c05a8d871b1239d47ef8f0b0cb23dc47ea4fdf891e13b27eac6591f9539d678d80371bc201740fb8f190cfa223427e84f908ae25bc0fb8f191e3a195c78b80b51b0e362473a89571efa3f2c78584d7091e159444b4e7583ee3c6478e865716163c6a446c96f1e2e00dc6f0805d120a217404280371bc2121601980351da23c2c20fc677091e07720fbc0371bc23bb409684851dda3c6c01b8de11b162234789805d083e0a542368e591e1600bc46e8e85092221544298fb31e72119476b80751fae3b441408e7703ee19941838e74892300dc6f08e59005e020220fcf1b111a3c4c34280371bc20174776841f1e1619a47ea8ed7056213c41128f17113e124484581dd010600bc72c4fd5883e3c2c78d888d1e2600dc6f0805d090a362c03a8fd71faa13c478b4fd780a623fa7eac6690922077472c8eed006e37847688033010621547d9829f050239dc0fb8bbd0cca093478e8efb060e3a147e9c05109d9077602681dc883f3c6c4468f130d0a00dc6f0805d090a3bb46c38d89006a020c27c84fd09e2215442988591efa3ecc79c8ff70c523f0423284571dae107c76886671cee3f2e5e98ff91f8f17547dbc53511af131c312c90b1235107e03a8695006e378402e8d8b11fe092402788fb1d0a0cec20f86251d29107e34a8075049223ec19d841f21923bea446cf1b090a223478b807711ad3ec676888ff849223fa343c56f1f1911963438464890b121473c4faf806e3784016803300623b447428f6184a619ac7abc323042d121601b8de1090a3ade01a80311e1623747424485890a3c6a745c3091d15121627b85011d6e121478b4ecf806e02046f04eb7806e3784776811700ae3c6c2808f131f5e01f40408ed710a61a1c79c89609d6b199c7fc488d8d262232745c66503f939d678e87b11df5399e25586d09cc70bb41b74485890a3c4a0b7ce6702dd0a5601b8de1052a11b40268f0a931300dc6f0846708ee11c47858f13009a19a4876807d0b3626225fed01b044925be2788f1a91af13c48618f12911b1214706486d97fa3c72432c6a1047d0a5601b8de108ce11c42368eb684af13dc78b424f8a0239e2051c31f052900de01b804101463c4c038848b013204ec09a8f1710da39e2051c0370082093c77d80a30d021a3478c8ed7093a095c21fc06f0139028e01b824f1df6028c78c8f5720e9028e01b8041049e3bec776896f01460064037806b1dae39e47d388991e723ecc4aa88711e2e126c09d809f04a23b4421f846b1e16135c22280f30aca09e4742803b129110fe776896f014601bc76b806b1cf20cfc7d340a3806e01040518f570131028e4b780370936125c78b8f0b10e210fc4aa8ed71e7201a427982251cf20a9c09a9046806f093c77d8eed1cb2398c74a886504a2095c1258ed11e323b5c14080370d0601944a4888d1e7242dc73c806b11ae119c245809501463c4a46bc865049e3bec1258ed71dda398c74a806504ae3c6434182511da2396401b82811292223479c90b71cf201ac11282b11e360a9c7d9895712de260c78988711e2e04e4182c305013121c623786a890cb396477688d71e2e126c04f810d027239e4052886500e201bc7898ed70d1a21c2432c8d71e2e126c04f81391cf204347318e951cb23bb4882809d1d0a01144328ed091af396473a8e8b013a119c2458497093a3c4c46b8f0a9d1739647768047008a3c2c768829f05023a2a73ac07100d639d47894e639cb2398c8558f0b1d6a119c245849b093a3c4c78b88d791ae3c6275ace591cc642ac785803900da3bb4882809f21123a1408680451da20a7c14086671cee22444348e8b1e2e04e473c80a503560322745c50d0972138c5df4e63849e3bec776825104ae092c7688f191dae196c14086831cee22344488fb31e7240444ab8fa71cf2398c78b812b0d52) (q (ReplayFast.packedGroup 6 0x28c0658ed700ee3c4c0398e95001e19ac10b82f90f723bec4a583431fd9032e03a826a8147043c01b8de11cf2015c0658f0b006a2b74041908b12ba028c08c8f9b1e3104663dc8118814704640518ed70d060ade3dc8f1882333bec08780371bc239e402b80a31dae046474a8343056d046608780371bc239e402b80cb1e1600d456e808310a63ce40518ed702323c4c3468ade823318a408c815300f616340d04629806e37840878e7900ae028c76b833b056f4404776419587aa105a087ce79006e378408a8191006e37840658f0b08f23c64347846d1e26119c83d856f12ca3a540518ed71cf2015c08788530c5206541a187b91df5043e0658f0b006e378401a8e7900ae0202065c11901463b5c01b8de11cf2015c6c38d890196396446e85651e32043c7688033056e23fc041846708f63ae444b42b78cb600cc341805710aa214c7d98f39129207f44b18f9d12be0ba41e282b5056e13b632e88a30515043e08c80510aca032c72c8e790cee0b140a084d71d2d032e67e8f190232014473784ed1e3a195c0518ed70d0600dc6f08e79021e02942b290ed088a19dc2588ed1019622644b040cb806e378401788671f66032c0fe81a905f20612737c46701463b5c01b8de11cf233f478c8683090a214c79c896192c23bb267ec8dd02312b7e85b8eec945b11ec311411982323c5c74281910e3628b208cce85006e378456f8efb006239e402b81190102214c42b8f3920223bb40518ed71cf206447d382af1e320b8c38c840f1e412b7e74287b9145b3c645168eec95bb23fc73c44d38cee134a567c58d1f1928b60518ed7006e37840188e7900ae045c7d3889f211602024c4c71b1e2d23fe01b81151bc1232e8458082917f013c7b0486d8cce232a39cc60d039d058e39c82f681933df401b8de1005e216c4338213042e09e402980c91e16108c32c8bd302d2058c516884090b7194c33b867510da3c2a31bc07906c223ea160c04f0cea0cb410b423f925215ea0a7c04d0889050623f814e814700dc6f08e791dda045c02b80a302820b0411f8f13006e378402b89331da2014c33b885b0c6e43b242dc0371bc2158c2b28f1d1d0a195c31cc031130118de2478e72847f0b0423f823e86b700bc757431f8cb639da162c67700a6112a160c0371bc23c2c23c80351d5d0a0605688bc847f01f40c8869b1f4108f62418fa082831af478c40a3806e378473c8eed022e064434d80a31e321c6c38c8f171e4208f477d8637047e1c3c1608ed1058a396414f814105022ada162c191047a3bec34d8637047e0a9c7d780371bc2045c02b89890106215c808841305c50b066c581910d3623ec1ad823f058a0b041dc8f17006e378473c8eed022e19ac47f8fd7063e012c78584e3042639640a083d307c212e456f8add10122b3a11ec0371bc2045c02b840f047a18de03e8e6e847b00dc6f081910d36362c11f82a705c622fc8458ecf005a00cc7d840a3806e378408b81910d36015c0518637047a3b440198f1a847b064434d88fb067600dc6f0823d0096014c72c8f0b08f219640438cfd10aa3c847be871d10ee3c5a11ec1910d3608fc15380371bc208f47898fa108ce18b231bc0371bc201f478984730c5b13f4043423d88e61a040438857211640444ae82e10d5209e43298214814700dc6f0811703221a6c02b8d8b1df6028c11e90f511f60b141608f130036003c4998ed110b60ee418a82f70c72085a051cefb006e378408b81910d36015c6c5836106be0d6c74a8637054e0b0411a83b9014600b47c58ed10096014c0278e591e163a14052842308f219640a5808310aa422c420895d0c5a1aa27c5c02d006e378478dc9331e263e842338eae81473bec01b8de1022e015c42d8f131f42119c0518ed100663abe27e8082814700dc6f0811701460c7c72c8211090a09e48404e75a0220b8242dc0371bc2015c4998ed101460c7c72c821104f2216a499c68108e624ca31bc35b06be064434d80371bc2015c11f8019001e01f478984730d0218dc76889338066196c26546379b1618dc13c885b1cb2028c73a485b8d0200dc6f08473005e02942428855211613cc433895d1e2e03347cd86a909623c2c329848f088d18de1088215063e18dc2c3c2770771160e36782768ac300d404244fda1160a92242c02f00ae216a224c1530646061a0c8c4fd032107de12284488323158474a84850322396478d81f71e3219f401b8de10b06015402d805d1dae3c4c2c38f1701fe3c2c2c6847f1321161e35087fe8b07121401b8de10322396401781210105158624280371bc2064472c802f00b2021427ec4851e3607dc7f08f1889a7014c87644cba0a6020a242c1f71e32158474a84851da2196c27e4485806e37842b08e9500b2064472c846703ee3c6423d8f1708e63c4c23c8f0b1d5e00bc6c583210996134c12b80811f46214c79c84848ac307dc78c80371bc211ec78b8473126513f60c88e59006e3784757802f00b2020401b8de103ee3c6423c8f0b08e63c4c23d8f1708ce064472c802f1b1621544298fb31e7207f424284fd0ac2095c2658fa10c6a18fc811456189a6158422188970ce63a141868f1c890b07dc78c8f1b00fa01dc24244fd806e37840fb8f1908e63c4c2338fa2890b3b5c7ea8e7884af161c2c185c8832307dc78c80371bc20644233847b08e6) (ReplayFast.packedGroup 6 0x3b673b8123111d029e0c880330d1e028c01b8de100aa016402d805d1d2a3b5c0538f128067028c0c880371bc200cc02a805900b6017474a8ed71e261a6c053c2c706ce067c7c6403381da3c4c78c81910d32028c03b8fc9006e37840198e85006213f415b403381da3c4c0c88699014601dc7e480371bc200cc72c802f014e422c15b40a79e3203b478981910d32028c03b8fc9054900ce0c880a302d600cc23f8f0a806700cc768804f03d610b40518077015200ac0a98e9503223c6434c8fc9006e378401a84fd014d03b678c80371bc21a04239831f005a00d4018802f1e163a1472c80ed1e3200dc6f0847300663b444ae908b049d03b60198ed10cee3c644958f1d065a15ac162821901da0612127c26b049e021a1afc07510dd0c7e78c80371bc211cc147908b12ba00dc6f084730c450a3e01b8de11fbe020a019c00b014600dc0f9803300ea0972019cf19051e3c4c1af8e59006e378402e84731dda00cc091888f063d0d7e01b8de1051e3c4c02e81f31e32002c051819101520974163810b021a24ca147c1f30016028c0c880370d3201dc7c6826104ba21bc147835f065718340e642b7814601dc0c886991f1a029c2c68e94851f067c43740a78322028c0b580371bc20164053808283fb0484043400d857a22d4431400b816e00dc6f081910146032c76b805b00163b4401981fd0106422c4ae800d02d60a3c3418e60851f122478c41fd8322028c006816b014f25bc2418f16801b029c789800d0322028c0658ed70d1a07f478b849906563c620fec0371bc204bc053cf13014e00340c880a301963b5c34680b7006e37840058ed10066016c6c38d89010621544298f7d1f663ce47fb8ff503fa39b41128457078a0ba41f682650bfe0e8c4998f190932125478b8f0b09d63fe45e984b50a6a238a0fdc0832116257483040a7801a002c768865b1e32199c24a8f0a801b02dc0058ed103220a3c78c87191dda3c8400686651e3a1ec477d840f01422f72006c191051e3c6477680a301963b5c34680371bc2016c05b800b1da200cc15b8f170262020c4298f39044a0aa41568ff708ae39b442a8fb309d61c6421281e501f6361c6c481fb03fa39dc13f82d705d2237c1d18bdd119a029c050800d06ee06341a942b78e360642147c1910146032c76b868d00163b4432d82b71e2e0a3c195c00b1da2196c05b80371bc200cc0c880a301963b5c02d86a91dda255c4aa8fb31e723fd416c8f9c856f028c0058ed10322032c76b80371bc2016c0978932851f02dc01b8de100163b4401981910146032c76b805b157a020c09b88551dda39647d98e76816f028c0c880371bc2119c0b58f1308e602dc78c416b80ee260a05bc191006e378423889888017064401b8de1016e002c23389831e2611cc23889891e31002e05b819100163c4c34c89830193167c7c6400b8192002c15b41198096051a064c0371bc20324742803100163c6433581910146032c76b805b1b160464042885512f20a3c009814902b2085c10a81c505f20f640b5428f8322028c0658ed70d1a00dc6f0805b01923a14018808510a63fdc22b856f1e7239b419d8119016e0682087c5551d1103260058f190cd6064434780b7006e378405180cb1dae016c0278f61042e046418c832902a60324429810f010903260c880a301963b5c34680371bc2016c6c58f39044a0a9c0e281c707721b3c841400b806e3784147800b1d0a013c16083231e3a085c32b88fe80170a3c0c880a301963b5c3468425006e378402d8031010a21544298f391fee089422b82a700160c9478e86571301002e2ff80371bc200c47be885b016e064405180cb1dae016c07d86fd1b0e362410b801100a6012c0858f0b1cb2043432c8bd310ee032429a800b10bd0a3e0c880a301963b5c34680b7006e378402d8d8b023215dc7428031010a21548458f7d12f2257442d892b1e3a18e432c8f0b00a6085c10a82f906360cac14781c512910a3e01b8de10062028c6c58fbf038a05240b5c3b902d60a3c0d58e588c7300dc6f081190aee18e47424949802202bc7de82168aef02dc05180371bc20b040a98f1d0cae2604087c035005e3c2c72c80a91f7d02de051807300ee3c4c0878f19023206440658ed7016e3c5c2bb80371bc2028c03b8f13021e3c6400782170ca623fe33b8f0b10cf00d44c04577806e3784239868d00b60c8c1928e851e3a00c432b80852116257443840b7806e378405180771e26043c78c84730322032c76b868d084a01cc74a805b01f61bf46c38d890a1a09ac44f8e6d016e021c42a88531fee115c2bb8573031a217c785848f02062af242fcf7d00b6079401a865910822f4c7fc84a90baa141c314c84d123502de0c880a301963b5c03b8f13006e378402d80731d2a043c78c847304d6227c7368629016e00d42478f0a816f143401b8de108e61a34212805b03ca361c6c4808510aa214c7be8ff708ae15dc0c6848f10823c2c25486591f9602dc7fc46298322028c0658ed700ee3c4c34680371bc2016c0398e95021e3c64239826b113e0894736850d084a079407d86fd1b0e18a4042885510a63fdc22b8577031a210425482690242217a314c0371bc200d40178f0b1cb219dc0ee426b806e37848458085006a00bc785841f1cb104660c880a301963b5c74a8efb06e20d0c581410f8322))))) (q (q (q (ReplayFast.packedGroup 6 0xd0c1134e75823639d2869c03f0cce3fd2868c1170105433602d897ea19712c4861c6591ff111f623e90c189aa0c8285fc04b217d42ee3d987b70fc1211e42390baa17f19c414c821482df1994186816ea1731ee4199509f8ce6427a85ac13b0082026a859c5df079e1f6a432c07d10c942b6158910708c942ae32e8940a10b294c16e8a48892719bc0238493210942a62358e98a14f204c3f040ff8d0211bc07f50a18ea21cfa84fc48f213d41160279044a13f158c22144cb806a132a499c05d12654266034897ea127017422b50918d8e4072847c67f0d554236337848f210b1354223508388ea03fa623c7eb188d420631f86fa8223120c4c140cd80b20202052c0a5022203320fdc05d0caa11cc0fd4fb5a02a020a4b4c9691f6a3fe245dcfb3117541fe808907d881a0b9283bc2b302220b8283ac58b06dd406e80d8082a0bf1c6c12e44cb8cb2132a3b4c5eb07ba1da2372c6e50dd6194282dc82707c617cc7f48f7f0ea240d282acf6d00923eba829c1d71529411e0cc819d005541161968fdea08310ac21784dea06f173c26350358dd21b8c328500d84ca03f4806502387fa18340cf81cca03317e42fe8c3ea02f3db42f983e3037e012422590350dd2117a809c505201f2134496500d85b240261f887031e653fbe1fe819b03913fb637784e69e0b03a40e14ddb9e0a376c2368f0c9fd30f8c3f04efb8be63bea7d7c5f31f5d3f5e1df82d71fad3f8e2f983e3104e1f827f0c5f307c6209c7bf4fdf8cea0862201c40305a71e2430587e6859f0b4c1d782ce8b57173c45b85aa9faf09941454fcb8dde137a7e4c53511c90dc611583709f7f208438784030fc53ef64d087f49f63038c7b648178bca181c40b86209f5f0f8c0df4fa181c606f2798c5e51e613cd63818f350ff13e2e415841a92df20941eb85e512de1f827bbc3d71efd3dae03a823a924324844c94f618ce2085213dc2bd04f6141a4ccc3cb06921d2444389990fb93cc64188f7e9e5b1cec2a34f21a06e1fe278ec82522053c6e3c587e685ff0bfc0d94f1982be06ea78bc0e31eed3c4e377873490330f5c1fc881908393c2e2f583d7105e12a23eec6db0bb61f7277dc3e31efd3bb62ed85aa914f23144534ed78e9220ea768c6bd04c1131e25184c69d9f20a42674eb98bce3ade40e86071d2f14c431049219242156a74ac23520b13a2e42289349d131bb437386509d0b0fac3fa41df8a52077a73cc8350ad539de4d2890d1ce7144430b4e6f87921d243ec4e6583fe0bbc1974e6181ba39824c3c3e1130d3986069802a9cb30bb41994de18b7e13926c5cf5b0fb108be117836a9b1310547a387da9b0f084c2604cfd81ca051a56fc4a3098120ee1e4883b0fb1261e2f2898695bb2444283497987be25e24c4c54102b924964438924930f20b447a49798bce076a4b7c3f90c0e106c3cf87e692cb1b4c3ed496383fe0cc24b0c3d3092125260708f6c923303840dd48ff8946141a47ac6f11efd238e41a841c916f265c486861691271bcc447c0e50541222e157834e90df0fcc1c5841689331f043bc82e9093121b61f988638716106a42fc3d709210a56200829490b7180c25186ce90831c0c3fb483b9ed60c42367c7f7122e141a31cc3370aef0ecc14e417d82fa06fa2b5c3910141157e47489a4899f1d7c3f044b591c62692254c75d0fc1126647387f889230fd420e44898c06113c3bc85350af50d2e3bc87f486070c0c0d94349878a1754063831f82d206ca14ac10520b909ae13581b2851f20dc81d427f820a0b4213dc8b7123109ae485888284b3011404e424d925e2692109c8e9132d077e25785c883b703840e041c787e60e0c79641ad871602820c8c04f0421063611582ca81db19ac10940b78bce0702053c07b1f45028e3358037808a0852019c15300923992005c1910146002c019826b02d63c4c01b868d1dae09340ed4037852a02dc0d684890322028c135816b1e26029c019800b01f600dc6f08d871b12071c74a8eed01da076c1268ed7010a078c212885510a63ecc79c8ff71fea39b422b827f04f60d2c1a4818d10c62104254883a83b7028c01b8de1014e02dc2448295035a3bb40768e59015207cc019800b03223bec12c8075058e02140858857021a04dc4458f17081a077c38c86151e41071e7768191014609ac14788551f663df40ed8e8502a60a5405b81ad0912029c01980371bc2362c0768e590092071c18f886d1e150c7e0248669099e0c7a14ac1db1d0a06b413586670cca3c2c7e98f1c851f02dc7768489014e00dc87e8de083b706b424480330f6a1ee43d78f211df63c741838e8b11263f042088380835b0644051826b02d63c4c0538033001600dc6f08ed104a63bec77684991d0a06b414a8e590246124442c87b50f5e3f047908f1d081e0c2c1c041ad8066002c76882531df600dc6f084991d0a0644051826b02d63c4c1248ed70d1a3bb424480a71b0e3624147898710a6215c15482ad1e72222c8088e6d067a04b420681db035606b443188a9051a0b9224cc191014609ac0b58f130066002c1248ed70d1a094c77d8489014e00dc6f084991e1611b414788531e723fdc736894b08ae0cec74a856f00e63f1224cc8dd0065122601980371d6e37821d1c0731e610c7e2af90ec856f054c7df42a58d1a0892135c0330d7e002a127c53511e9) (ReplayFast.packedGroup 6 0x1662349c6930ca147861d3836ea34b1d742cc44f587fa469217ec30705fa13d414342fb878a0bea81cc3950831237e46288de9fbf201481d46bf8d7e097a441c18d076641622c1c2c30b050bee43f88830cba22a417d439d808a3f7a17dc39d05f60a1a424c1f320861eea0b3c3ef0ef240e41a5416182c2059c42451df90461c3a8eec2f307711d4e33582168a7f1d4c29f4ead80a63ab28edc01b03014766009801b012d475e150829d1ce3012c73851d58046005407844cf87ba133a8e9c8150e1d472e1fa8f82a30f472c8c380f2a3a30efc14551cf801e060a831cfeb20c54736199804f0661472e00c800f01e54726012801701dd471e1a58b8aa38b011c27151c38b7a074274acc770fa231ca3ebc27301b23e4a13ec27d0fad066e0cd8e94a38301e41674a8d94b6202454651bf83de07b41665063865e46cc10a428da0c60a328dec22d059d43163e690c4a377143439451b98336065c01550a7a14e46de03c82caa28f1f2c8a351b58092012c19a50a785a20b2c34d88fa9e370f743af90a68b0702bc2c141898be63bec0c486c701f13c162f883db1e0921061ed8179108112ae89b83db0be224f483484ab225d0ffe1ff8f1aa3670cbc33a8332a36301ec0d051af87e203f438186030a26128c13d422f87fa08ba89dc2ed227546b63b787baa357057c7d74f35866219c44744e8b8c063cd210fc19f2329087610f821d1d1546a640f91528aff141c2d8857ea34f17a426f51a58c1a067c0e851a38d7a1cba8d0c70b0ff9467e378845ea2c3035c8b0802aa33b1acc394519b8a26216a367c6030d9d46664b3895886370ecc18d829c83131f1c88680f90c1e1a5c0c4420b87b2082c3bb518987b2082c8c4519787ee106a3b3c3d90ece1bdc3ef42f18a861e0c3aa82f09bab11ac6ea519585da0daa8c9c1cd00e6073a8c8c3d902f2039c0dd518f931a266c1a5433d8082025a15ac33d05691fce18c83b8856b0fb41a282b50fe5463603681a0a31723341aa518980820a6a8c3c0130341461611b82cca25b01bc47d504384c2096c03790428d5b01bc356422f833608ba5dac6ed22591dde073829a8977176c25d87da8ee71dcc3bb894d1769460e0ce81ca92db183c202896c9e83183c07c910d039a073c37e876f031603ec7a0518187861f628bfc75f1fc545f61ee88271e2545ee38182baa2f307fc14f5175904e45d28bbc6d3051545d63788962a2e71d841038334a2e31bcc14f50fb81f21c1c87d41899ea20622420c205065d131637e876f100505c6301884082db147421a84c4800705c4001816ca2df128c2279012a2db1af439341f183e21e52387c70f01f125964c789649bc316d46f0516b8f9a09c41dc516987b208343b08330a2cf01ac04d4c37880a03ec61b45178a2e113c28251658d7a07fc12d4f49816a3f32177c2ef1e914536084914ca2c73bb4109913c9e0b05e4782516184b601bc130515f8a4623628aec1cf0152450a8adc5f50b9145660579142a2af05cc0bc802aa2ab206c8a9c78b221941261ed9048a27b176c36d913ca2a315547e1496d92da01d461b4cf9a21a1e2c67c418f87660ea40c7514f87660ea4198514d820e00aa8a5c1cd1eaa0682178c2f10e7d211e423810e91d30cc4199804f04291e56177802a898f0b6413283cd0bb61b6c0609131115623a426347938f2a1e4a0bec5f107b605f449e81bf11e241a4255c173005509de25584ad04ed45260df91490381063e7af818f0771452602480f2a28f0bc41dc42a385460cda8a2c3b91ebe09c4328513f87b244fa8a1c1cd039e01cc085444b809a112a67cc60f080a44340e681cf0f1201cc67c51418042068289fc29d062a0ee2401c60f080a200a3c9c7930ca1448e2f69122a27b0304263c513098d44c636d9130a2770ff41dc513991523f5a89bc3db02f944d6328878f046e0db2151c3b3054544ce3a190d68f1f1e143c78650a2630304145424385da090a897c3db037d44b61ec820d04da0a72895c7090e1a194244ac6832149199e333889490e31a044385069802241a2894c5f91e99449e33e90a4a11f195c84750378a2240da806c6032019414e0ec9052819b00c40664fed8bde3fb27eac05b1fa942de03090b68e671f0c399453b885214ea362c7c50d8924de3e2893686970fbc1a5496387ba258a872c07121c93ad601f8eb4854b01a41524e6f8bae39ba087c03d021d1f761e687dc83b70f7c0ed417d8bda05f20a0c05102812546033895087330fdc82e431d8ce20e620b1c31d02c5047e339811e9d3f014c74f4f3187ae3cc27f4c5f31fd1028e12a80a2932301f44c848db80a6236a892c1c120aa03ca891c1bf038202a47c8512182f6070a82cc22b20b10d2e300834aa23b181c1ff87e6907f208c41f511b8e1e445e40d80f89f0720bc7c1510f8c1220e4310418d87f60632886c60f080a1f9a2d9c4a30baa16ca4b1c75f0fbd15de1ec839303fe15dc4b1510b875e0e9437982a0a20f01d482151038be2070239ac6f90e6944062b888e0a1b71e1c86d50fb880a183c07c87e70e16436a87bc1ff04c106be20281ae8733012c14c821886af19b4848435586ae0e641aa47058d861c12877c94f039943a63e187c51299404e2ff8535202615f20b1c15502c53e7602d8f9ca1cb121c85a411f80a2047a86cc06d1f890cfe19f8224844f)) (q (ReplayFast.packedGroup 6 0x243c0fd8887006206ca4ddc52d0a4e14c438e87170e3603d41c487091ca6395c096841324c91c262399262871314c429380f50e361c5c38e852d07121c2434c898320f6006400788bd1376324c12bc61b04ad26ee23c861b0b2e111464582568e132adc723438980ea01fc298852701ea1c6c38b871d0a5a04b44dd89bd15862b5c55a83890db62b6c2f28f7f1e6216641d283a907ba2b3456582d7157a2b2412e87090e1a0b2c822875702d637e40b48ad88713396c7298e491c3a05ac6f784131d7501d6298852701ea1c6c38b871d0a5a42741c480751c4a2ade7248e4f0a62149c296861b025a104c93284791c760c8484f8e0b1c9a166414181158fa22b1203ac52d0a4e14c438e87170e3603d41c48473156e37cc03a8933157a091470340758d36186408a80751bcd37ce71784731c4202842088b60956f14b429385310e3a1c5c38d80f5071204b42398933157a2b0c56b8ab7048a38440fd86db006a00c456d8e091be617947e98598956f11cc03f826106423cbc5668ab703f600d4721840f1c612ade72d840f1c6d0e2684e8e571ca638a47238ab724c60e241228e35081e04b4932cac315ae300656686db1e622b6a1c4ce2900fe098470782831586045c6f6835f058e0e2460082db180d498e7298e5708da38fc84f83210c36395470785990fa20a0c0968ac4956f032c6f68117156e2af4141846d1c1e0c8471f52618c32072a92ec6830d4e255479c90b7054a36640b58da4a1df043429380f51b3e1c6c38e852d0c12046c6cc926124c64974130825d00eb0d7c03a836121dd498e08680f51b52367c08d8d9902d636943408daf08260c846d1846b1f36255479c8ff724c6367412280a116c1498e0868609054a39b481082a705b20cec2b78c0707ee496c8a09142a4c3043429380f50a5a367c08d8d9902d6369438b8dab0e3636a432a80cb1b3a01a457e828305b2366c19f832108d6368a92fc80b1d0913be41a839109dd4976347869b04b90cfe341833e9ec710040e68f63039d3b3e1ee85e51d9d496e30483f70399496601a865f17a542d624d90b4836f1d042a48b01030a1d240db845f162139c61928e70a4af01b48825255805e3afa884c05b01054086346902092d312fc01c896922110e3e1ea838ea39f006c8e7524387a2490c20d525387ae1f7a418c3d710621072928c6ef1dc5493e1eb882f1e2549361bc8414a497209c39a4ee3904e4692490ce6f0e92248276fcee308f211cc76f51658726459237bc3e10ded465e1ea919682e30fc40b8445d80d2117208ec073023912661f7849886e701cc1b9524987de304a923c3eb07d20f9c60c5245879a1f6277ac3a506dd3b9e2b291a69b93158c1994ab9823e453a26dc6a10ca1112e26d844a8567045c1598ab89b8f371c2358dc89dc73b8c2368ee69de33bc42368ef48cf31d8410686789b8b2a5c0ec8b049b8323b420a4dbf9b8a36fc2358dc0a4870eb41d28330a483016c6de523f8042004c079523d936648ee0ec89eaa47317cc22f51b5a36a40b2916c075245948de05783b8a46b1eac1995233a2ae06fa918c6710df548be26984e2a45b3dac13a8e62a45717cc7b680a92249389e0ea8ae29b4f17f42d5404d80a6013218dc3d9063504a66d38e27025204cc6cf522987b607c4199833103d6455a913c5f109bd4896369872881bf037c01552238c7a192c37d40378ce200da840c63521011dae3b5833095632ac455d81d5172d2ac60ec81d7156148864018405087a07328a2c3d92289487e07b8142a43b02540a2463987b218e28b3c66f0885112e337844a97470f041df83c31745414e038804501350a8e022916680a3184482987e5154101361ec804d00a20a8a90dc3b307520cda90cc07300ea46523cac3db1ebe1e541dc510381c6440a90bc02f024607ea1a8c3e706a131262e885cf0b9a312290ac5f90af5450600c9140a42717b40ed51a58bd64692908c2e923fd41b6836819103753aae1ea8eaa871f17b40e042f787120e3c17b4165871a08ac0b2818ca2e719c410c515391b6086433884de860f0c1c1dc4dc3872645ca3bbc2010eed062620287c907c63d7c0c44365880a454c16981a0860f0d941834da79c4e369c0938dc2a41f0fe48f3473d808a025a37bc6f70b5b1d6c3ef430782b21cf417b400d85d20f1c0d1826507da0af400688b1116616b444088a5119a06cc143830706a547be30180fd23dd0c7e1e385d9063d48364cf853511c123be477834a9e8f0f0c1bc8e6f05fb3d1c7fe42fb83460bec17e81b2a24317b41ef80e72241482e05a8f6c90c70f5c1f98862a4130ef41885207809e0a6a82cc2f320b148160f290790445480e1e187daa403163c3cb4fff8d3a3ffa8d7c26505b246ba8ffc265078a2182754c3d51d5147be38191ee8b1319042c45059871a41628fecfaf20aa061a180c8a510c20c0414451fb8b5e1f6a39ac3e10e6947e61f083b8a3ef1af412f51f58042006c0854f2185ea0db2187c2e9061d0d661f78f2106b147ce4938488a3e31bf43f85199a3321b82546c1eb03da096a545ca8d1515218e4158862895317ac25451ef8946144c2835039905640e28f6c20101d60a7a8f5c2f306dd47a61fb91e787a610728f2c6ef0b3130c61f383eb18613fb6215842f23923fb237ac5ef0de90e7612d839d04bd1bd637a91e38eb6) (ReplayFast.packedGroup 6 0x351c211842d1a1a34d43e687cb07621f241da81eb0ede1a2c1a2836d04d6194432986710cea35e46be8731050635ec15182c9854e1c42151cd0d068a1a2c0388223113a24e4343877e85070ac4361920484d734341a283b707621a641668d7b0562122c60a41fb885a343469a87cd076e171c3e585c1076216ec1da81eb0cee12047ff86511afe0db434c8345059a35ec1588c1483c710b43e687cb03d6078c328867b0d323e6c4218d4a83f3360c8898d4883c719c433a814b0d063d2c689414ba14a24ac6c241158d021a0c684409b80ea32c46549099197101d679c8fa71a22140468440619ab6351c2368c70808f196432b8d4c802314b429385310e3a1c5c38d80f500ea011c72b8da919f6391c0088ded00c203d47298e291c1e0a0c3308e57013638d4207814b022a38fc22384450ce6178472a85990fa20c2460592431809045608a90d2829700b417541159122404408d82e4813738a472b809b005a0e2204dc1151c3601bc125809a822b38a434690b711323ecc0fc8ff521a60be401d8e3f1bfa476c73440619c5214c429684cb1c3601146f680611c6a094474d8cf480c30abc3468063081e046c87140118e36011c298852701ea14b403a8da919f6391c38b871d03f6386c034868d0a5a149c298806b1cd238fc7148e531cae104c0309265022a301c0088f2f04a20a8a08ac06b21e237f414182d91c1e089402282a304a222747f98e3510f23a3c70140619c5201ac8788dfd1c361a3408a828300c2383a08ac06b21e237f470d80690d1a0044030c045054609447f98e351c06113c24640119c3601ac70780990022262c869404780ea14c429380f50e361c5c38e852d0296011c6d78dab00c204546cc816b1b4a11ac6d183210c36427c6cd8dad0b320a0c20987d11782302c1ca8260822b36ac32a8daf03c636942358da30642186c84f8d9b1b5a1664141811b0229078e84e8d9d055e4972030c0750a62149c07a8717008e36ac32a814b0a5a078c6d2816b213a36640308d9c83c7078c02380750a62149c07a814b0e2e36ac32a8d9900c2367438e8daf0a5a0e648778acd1586103c1418abd1b4209146cd41e380ea14c429380f50e2e011c6d586550a5a078c12b8d9d058e43bc564425780d20cfa0f1c0750a62149c07a8717008e36ac0a5852d21de2b0c56b82d71801011e298852701ea01d40a5871b0e2e1c742968cfb03c6011c0358e6904ae0b247248e1d1c82196413542c981ea095c32a82c91c9e09ac70f42c98caa03d412b806b1cd2143487882c904d61a0c3548e3b1bf2256c2098fc31f8213ec0508e33175a05a41c0426b80d61a04354895504d63292164c06b01ea0b2470280450131095e0358e6904ae129c1828e1908d6385a253ce4f08d6390a182c3051c76104c25384fb1c66397c7008ff3008a096c04f44fb80d6027c04c82510022382c0858283054e434c45d82de894f1a0c32a9094860b1a0c32a909500d60a94153830484d7004404c42579c9211ac7348e40808f078c2968cfb0a62149c07a807502961c6c38b871d04ae129c27f8047088e09ac3298e491c3a1a0427d426b99f613fc190865504d6381476684fa89ff15742358e1709fe390a2aece4f1c3213fe209811b1d7509ae32a8cfb050609ac70c868309f509ae235826b1c2e3e9c1578e75113513ee84a8fa6894f37ac2358de904d7011c2d1844484af14c429380f50a5a143412b865b05921a0c03086a91bde255c1418fb304d50b2632d8e1d1c320a0c3408fb904d5095e293852d04ae38746f78e1100c20c8432c8e4084af19541648e191bd6018603082568593195429885270a5a0b246f28df100d20cfc209926507320b6460342c98caa14c4293852d00c6095c2538e1e84af0abc19f41e38a5a33ec298852701ea01d40a587170e3a07ec26582570592078c6f18e111c26129e209811b24c9078e340842501ea14340f1865b0d52255c4aa8f7d1f663fdc874826b050632546f7806308ae13ec27f84a7007e2f4c7e38eb484d730345d081f91fea434c25185dd078e00ec13584c28593132c7278e491bd6382c141862315862ef44ac80fd04964044719840f05bd095e12b846b094d095e2658e4f1c9237ac705865504ae104c08d82c8899701bc022824701350b2614182c921a5129e0378e691c82195412bc257005a01140238e091c8637a4141838988260bae08d8ff5059322ec172425780de02620a5cd9f0a5a14c429387171c5619540a58e1503f61a6c0378619129e073a0fdc06f058e0c120a5ccfb1c4a1a0c0fd82570c3243c46fa82eb1bfe49840e6814b05920ff420289010ade15e43238e2c85d73fcc009845c84af01b4035926083f733ec7128c8508d6388c02386190c36026422280190aba22f42e440758a62149c07a871b0e2e1c74296807503f638a470a8e2b04ae11cc23c8e251c461a644c1907b0b2e003c2224257990a1bf41758e250d32260c83d8019117a095a175c68300b622544aa8f3912be25748458ff712ae195419f81e51c5e1434212902105d624cc0418e07006a0c8471142eb8bfe0fb4439865501fa2c7413282bd04f622d42d884a3094e1b7486b87d105d61dd439941fb80ea14c429380f50e361c5c38e852d0a1a0e2438489bb025a1a0402e807f01ea2b0c56b8ab5157a128c1e5825d0642132c2ee84c31c82))) (q (q (ReplayFast.packedGroup 6 0x1843468709196a42dc08b889f21164422384c03500e604b4884885510a63df47fb90210ade3f14668810f0f6635f2349cd0d00b634841db83b1059a35ec2328501113e32d4845807324aa020c86e8c928cc3198446d46879af604b485646619a1a16c46ad827900a6016c69083b70756198464982a102461edc8468d811ada11c492a88572022104c17246618532107c32dc7b70e5d16c613c826b0cee016c69086991af616c4649888d1ada04c485645b184d61a646bd827900b6348409190ac8b2f13c46b645938f9a1f2c21686928ac306940d38c5103ca21122aec7cd0b8e17042dd8d511a8610b47ff44ff805e00c463f44fba12a409a265c07523ed129e25f8ff8894b342c6838d0908fa343a246c05b0681120623c8560888f016c21687cd0f961f240f5826b0ca2194c2238481060a089c67744818f961f2424044478f961f242238481860a35fa223c7cb0f9211e46a883058b161e5a175c47308f2350a157c65910cd08966aa846d18f5088663c8d6508da35420a0cc651a1211b468340898cee050203ac12700ea119c053825100ea02242338045044a134c7f985650441089623382af044a3fca157c2af08de11d46a142af9aae11ac6a242258b820ec4112422188ce01141db83ab076a19dc223909b0666224c10c41fb85c222e48088f3912b20a9435386571a250226128824704aa0edc1d583b1076a34d46868d21011207ec110833b068a35fc1578697059a35ec158858f21b233443d0879d083236046be8333081e0c2c60842af8f961f249004221844234d2112c139039d08866868d5b1cda22747e090c91a4107ee12a82471a1a02246ad82511a6a33a44a58343113a3f0469090c91a69022612a8d21048e343403a846704a20c1404482b1055e35ec0b58cb48113343469a8ce906860ed41d8836b08ce0edc0fd816b059a02220fdcd0d1a6a33a41a183b507620dac1db82cb0113348469a83ab0762105c2068c1280eb095403a8089044a356a044c07504aa07ec79c82511a6a091c6868d21044233a47fb87c900d21a341528e6d2042119485b82a7067602242b786471af5089612a824704a201d469081fb1e7234d46868221060a33a2110c7cd0f920194252834308ca19ec11082c91af501d603a81278b820ec40e64075848e188c4ab8f7d00ea19ec341848d022901d6123825103f60bac79c87cb0f92120403a8fa712be0cec04481270d3a164c3cb41279fee3ce4232895f0676129c11282a71f4e171c3e583ab0b820ec42dd87c90b8a132c3cb86971abe3eec20b812689971f343e4856f08ae13ea253c7cb0f9234e434b87970ade164c22b8d30811307ec7fb82510f92022469e8cad060a34c4810856f0ef2047404a8b76811307ec79c825107560ec40448cbb060a105c6b28127881a3fdc810856f023a02545b040758902091c12881fb05d6188c4ac90111fee01141d883b51a0a0c1468484570ade01d4093836d094d049e03687cd0f921a5c38882a7081a0b8c08681330132126c68540759a12341403683b7075617041d885bb059a01d46888ca909e2342c20b8139081a45740e08c8300a20264093852d15a1129e12390d9197e0944682862312ae40ac7be80451a2a45042538095092e126c6838d0b007a21dc75390c31906343c258829901e5129e02285c10b763fcc2538d070cb2043c01e8d1317a615242d487ab1d2d129e269909b0a92344c32b873106161d3a053c58d014d12361da83b1048e09444bd836d085a1f343e581eb04d6194468386751a26043c65f858d21b112062468fd9091a091c12881fb05d63ce43e687c9094e01a42658481056213ee1418d5e890312041d583b1082e103459744cb876e1f2c1d887c9054e0b34111869706764802253c24704a21204246800103f60bac31189592022255c7be83b7076234240318ca9094e0a9c166869704d6341c86184b1081a0b8c16f812704f2421c64144a789020eac2e083b1082e10345b080951542049c8ae8c82891b091c12881fb05d6188c4ad8fc1060a12041d883ab0f92105c206848d1a2a0dfc5b08b6d0ef2167c5b3448d80d235941a2837e890334c40348d048713342c0348d5686f71a6438842eb9e72340c68c8e5f19be0bac69483451cda3474182c48b12f90bae79c8d191cbe337c79c87c912f6163c68e82a51cda0a9c19d86471a4a14042788cab1a3e04e408e41fb84aa25540fd86231a4107ee4aa8251048e09541d883b50c4634d468681fb0ede0d141b68d3507560ec420b840d16a10a8e3e687cb03d609ac3288d470cea043c6be41fb84aa091c12889550c4634340fd8d5b0d1a01a402281eb1afe0a8c112889f120640842b7837b0d2e09ac6a382eb06090dee1db83b1059a35ec28084f1196a35b40358139021602a46498d3507560ec420b8127081a2b1a182c7cd0f961f243cb8651067600a469a88f311aa0eac1d887a10f3a10646c08d7d081e043c529837b19a2169445042eb84aa091c12889550c46351c68688f303f6356c34680690546089444f8903204215bc6bf8d35117201143e583b10f920ed431a8675040e1e5c6be836b021e01b46688153030e1e842d28d810132043485e42a384aa35fc1238d0d0f9a1f2415382b11af60a0e34b871084d71f343e581eb085619dc32841fb84aa07ec4bd8d7e83f70954123825103f6) (ReplayFast.packedGroup 6 0x424c2b7895d21160214239895d21161df2042c05d010a00bc0188465031606842248153083e3332232c465193a2544640446588ca254420f8d7488cb107c673444998fe3f146404033855e00ca196d0a900a73dbc370403380a63534239868100ba00cc482890310ba257404281fd214a00c46458d49198a0cb418e403380a63534239805d0892338c2328c8b0c462574845808500623314196803288cb11cc22ec4fd03f90da63e587c90d3e0da43cb444992a208663ce8d5080a711cc34080531a3643cc495405388e601740949118800f01d42658219000e319402981dd1a0d094e027844883bb11e43d98d130f52345484789571efa1b842a485c10762043c65f804f06464142029c075000e31942658d0304320edc1d5867700a634240328d0b08fa223439940658b8210ac0f586770b761f342e38fff1a2a11ec09887b308fe02246898cbf211e00c44ae908b019a020c66e80551131014e03a800718ca132c68182190cee014c685848f03ba430464192171a1d014e3d98d130cae11cc02e826b00a613c443881311a2225544ae86971fee422c68a8951010633740188cbf0646159482740078432132c03a80070726019422e8c6b04a6401c3438c6e84a7001c03a845d18d6086434589551e72132c633806518da01a42328c75054a0a9c346869718f2425c63183931f4e317c7fb8253204215bc08e87b70d0e1cbc18e814688bb001c03a84cb18ce086434589551e723e9c62f806518da01a42328c75054a0a9c346869718f2425c631807312ae3df432c846b08ba054c3d98c61112231da346c7cd0f921c42032c065000e01d42658c6704321a2c4aa8f391f4e317c03b83930d061a3419d89571efa094c3d987a918ee31e484b8c630b1a3f14630810f18d609ac23f832111b61a1c34c88d880cb001c03a8c6704321a2c4aa8f391f4e317c03b846702d631d4232806518c622662c68fa2912311ac087468d844639b415382b118da0dec63a468b800e01d426582190d061a9c32b87b318ed001e10c80071e72255434684730d1521e63538a2d023d1b8632c8479219d1a360038f3912aa227c84582190d06132c3d9868d0d4e016c32a8657023e349c6b08d8508f6495423f897519351a3626587b3000e3ce44aa82190d06011c353400780b60864265800708ce11ec23c847307261a32242cd1f1f4e1194242468d8d1a346c3438d1e8d1b3e9c23284850d0e350c1518d4a8d0f0a0c46d44859ae2355c0b58cb28507014c1db83ab0d0d047e32a86571b0a35cc23e8d60800f08642658007023e0a0c4b8411f806a047a003c219000e1214346895d21161b84141c05b0432001c242895d211649544aa8ff708ca3e9c341895f06763e741538d4b195e322c0548283212e338c039837b1a864084652856f021a3f14041803119890dee3e687c906f50a0e6a587cd0f920a0c6a846e1806a21e2346c0471d891216341805b1a361964355812992ba422c240411f8cb21f2c3e383250cea1db42a48bd31ede3b12003c219099609ac0948007010e1a644218d24810f001c68e91191a4e19dc3e587c7064a158c3b6400784d625544ae908b000e349434c86971a3a34a484b8cdf010e32ac2798485023e347a043cff7204215bc08e810d010d001e7ce82a71faa32ac34680071a3d1a364ae908b00b604be097841f02423212097c083005e047e20f8c84800f2574845895710e619dc215805b0d0607943e685c70b8216ec0f5812f11b609e43468083000e00bc0188c8519820c7469186550d8613c437090d71a3a12c47ff811f1a521cc4693468d821a049464280a909e2347403b810a825f0c8c6608031025e020a094c05b0432119434681291ae2196e098862c856f1aa4863910882530864311821909961a0c02d895f1f4e1a341358697056e3e7415384fd1122425c92a833b12aa3fdc810856f0726132c12988990252196c63e48998cb63202094c25300ea17041d880731f8a2264086915d0251226604184ff0cb70c7432d48919aea1df60988086856f09ac34b86991f4e32c46b28d57212e04c467284fd00e6016c92a8083191a00c405482b719911a3602d84650d16257484592550d1a132c1db83ab0e2e107c399c2a10726236a346c41f19311a2e31182188cc31f341db83b10f920b2c65a871109e61a646ad42a38f9a0edc1d887c90d3205ac16587108433132c1298d0d00ea31c41db83ab0726086467482a30cc2351c02988db0b62356c2388d6d0d0f107c84682a08cc3119c638805b086601843db87a90f6636046bf8d7d069a1a2c398895f113a24e43bf877d0ade1fac73e8d7a85470e4c129807518e2016c69087cd0f9607ac09686611a8e00d4041885510a63df479c84651af61a1c6ad842d0d3219443298671219e3fe46bc8549096e35b408882a30412006c0c38cd08d0f254c3d48d7e8cc3016c690826b11b616c413c8d5b12a635fc34b90ad1af50866265838d0726094c686807518e234843308d47006a1a3434382190e6621e609691088e6710b403a8c7100b61f343e581eb10aa214c7be8f3908ca35ec34c86510546194c1048cd1219e1c260a98ebc843311dc6b6858d0ffe46c431a801304311a1e03a84cb04a60e3463883930cc21a342168d0d00b634843e687cb03d609e410186510d321a1a346cc711a8e00d46868d211ab6)) (q (ReplayFast.packedGroup 6 0x14455542d580aa047c80382d508e611ac635821118dd0b5602a811f200e31b46ab84790422350a12cc6b10ca1092603681d08423001c1418e9e823f047c036806b076217040e8411f88ce0962042c007076e0eac10882170ce20a8202ac46700aa0214003824880ab0154088811f1a8e08a608881eb0cee04bc68680070b623a7a08fc05508ce11ec08f842d089a001c3e685c70b8216ec0f582291d3e19dc756826b0642134c13c812f1ffe0be433d86990962152416a834d1ae236442b18d8f0e621d3c4b98f3906eb425c41e8cec869b09ac33d86a700b60c8425880071d3e09e44ab895510e63ce486f844d090a170421681eb0b761f342e386771ffe11f40059097107a33aa16ac4a51a221b0c8cc899c8453001c6a282291a9a0b5468390f500fa264419d89830ade162c6a58d510cfa3e2216ac68300b61a9c4aa8f3912be0cec41e807519c60d346a84229885a11343e687cb03d619d43d9812f0ca215746978d070cf613ea08fc055085a113423380070f9a171c1d585c1076216ec1da81eb0ca619540978fff094a047c023855d0f661eac1b68d2f1aaa106468d8345081e2f5208fc0071d5a134c3b1811e810b01540888467000e31c46358ead09a6021432b876318ed02160f5805518d619dc2e0842d0b761f342e38fff18f20444638846709a61524135867b000e3ab417c856318ee1cc43a7902b1cd5015621687cd076e171c3e585c1076216ec3e483b503d6108c042865908f211240978fff0ca219ec34c845700aa01ec03b807108b6318c1ba82d518be319463c8c75069a0ae40f28c17183208a437f877120f1115e042847903d61124097846708ea096463287cb0f9a10b432886990b8216ec2e38fff18f231bc00383b1076a20f46318375069a08f663a8c65076e0ec4166823d18cd096600382588893021423c8467060b19d433886350cb2108c1d883b51c1a3dec02a807b00fa01c46318c6518e631dc62f8683054631d436182b9060a31e43d4836b00e90c160f28731069a18cc3608228858f001c04e4085800e04440428c7108ce0926038825882bb0edc2e383b50b8a04e409d80b300564414844815c822307ac3358592810b11dc2338007076e0ec46b680850f5235fc41e8ce9022243d4686834d054635ec69082cd047b0ac45e141118f520ec41da909d06e90216233883d1a6a001c1d883b519d200cc686836b0686001c58140758f961f2434e8304806743d483a8990800f001c0888467213a04440198007049201d46368d5b08f611e46ab80851a85044601980070492044411e8d5b058e18b21c0d07f12b10b1e11e80331a3a04b4088405980b2120211ec0070d4201f4567812684673dbc087422d9a6a34bc69d91511985080e01a8ea6825f1f343e5842d09b504460198007049201d43e685c70f9616ec0f58c7118da10b4350807d04d6194463586530ce219d41018207084631cc63b862312ae21cc7be812f18ea044463784df1d4e12dc002843b045a1b741048e950cfe31ec3d08c78845b1f1c5bf87490dae300a104c87322661b72097c6fd047a1ca2019c12f000e092403a803318e21a041198c6b0cb2428c003824507560ec420b81eb0f961f341048075000e0914019824918e204bc11982c718c60da463c8381045a19446338c69081a27aa116cc6b2152255432c868118ce31a421283ab07621f2411682310d3631d420b840d0892115c5308c2f18421dd4380894c88af1de43818c12889330fc3818c1c8703319c63487cd0f960eac1d887c9070219441168417081a407463a859f18361c0c61c438198ce31a41d583b1082e10342cf8a5286d3163c1b442c7841204bc003824900ea00cc638868118ce091463487cd0f960eac1d887c903d6019c4a8845718f215bc34f87a10f2e194420c8c7b0456103c3468a6514961c0c63a4209800e092403a803318e208cc6358659025e1a0421287cb0f9218d433886750412081c6398c770296255c7be810f18c20b1c22b856f0702318c4a88c790f421e5c115868d0e4d0e067be810f18c240ac1b4815318f2061c39885490e9610ec5e9837f8daa001486b42c78d02019c7d4870918c508ce003807500661f343e5842b0cee407463a808509e231ba042c007048a0eac1da848f0109020604084d2825f001c1248075006631c4226824507560ed4233846b200e31ac6378085810a134a040c5651b9100ce2268007048a092403a83ab076a00cc040846708e201842698d6d010b158c2b283330d0d02060038249006601743e687cb025e10ac33b901d1af60214482885d010200bc649841f0b2d02160198007049204bc135869f0f9a1f2c2158677203a35ec11982310cf634841228d35212615bc27880851ada21643438fc105f23cda097c007049200cc69082451a6a01746a3803501022154429885710b23df47fb90111f8204bc6bd8501196a00d46908d3507560ec43e382c719d225446bf879d0f4235f420c8d810cc6103c5e9900b07010b1e6908d3507560ec43e48417081a0dfc19d835f1af61a14849856f06d235fc3bc8b6c8103001c1248d21025a0202097c7cd0f921a6c38882a7058e32d408b84f305c635b4207871d1b0100ce2398623000e00cc135869f046608c43e687cb0cee10ac80e847300ba257484584491a4a13c40978d1e889311cc34089551fee) (q (ReplayFast.packedGroup 6 0x17488842a59e721f343e587c914622fc4328869f0d2e341c6a587030549050600385c107621e740a084a518f10ace3408500855f018c3d48d5109b631e401a87b3023e35fc02384db130231e2129cbef17d21d245e74129808a0c8c8ec818680c70abc0318689023e109400180070f66126c224812918e231dc32c86a512ae25547be8ff7112225446308c6304b2094c2a482b28253018c15781290b820ec420f81cc8253018c15784490f661a2408f8003000e04a46be8cd10cc61cc4087855511e623e47fb897712a2424c674856f0f6e211c3a58d8105f21f446bc867108b6085c6868013001e0d840d0412980ba1a2432c81290a01112624d87b30d12047c0018d4718d6011c35289551fee254467184490a92094c6628031023e26046a3444980061ecc08f8d47008e1a24352849b18d6255c8158d4d0e6214bc00387c90e961edc6aa87d11a9242fc38b8c8b1a36352c09187eb1581107e2d28252855f018c344811f0006001c2dd85c50f660abc6a38d4d008e1a94398895712aa40ac7fb895119c6115c6359093083e15242b6874b04b219c46a487d10f6e355220fc56f00060eac2dd87c904a616a429881bf1e8a2ddc5b0877907162d4a157c7b30d12000c003812708ae0abc32c841f0a92094c2248c7719ae00d42a9854d0a02255c4aa8f7d1fee11f4861450180061a9223ecc570d1214343de85c107621f24849856f0aea128c2d488e10c3e244c6ca81cf01f611f45bb44498a921964344850d07561ef42e083b10b7615442a585550d4a255c4aa89591efa3fdc4d58c61189a00d484990c30ade15d425185a911c21844298861f122611240df81cf1e8a03ec408847d8fd6141a20fc2af024e001c22b87b30d12109400185bb0b8a0acc12c856d17d10dfe7b8810e8567196400180070c6a19c431b82b318ee361468990cf1ede2252159c6590e621a944ab8f7d20561b845e9843b0e960dfc63942af823e049c00384570f661a2421280030b7617146be8c710cc61cc415788f311f225dc1598be90ada096431a86710c6e35e468681e5129a1b0c6bd871d1b021f443a542b38a9215541298cd0855f198c001810f219e33442a4825280c711f408f8003000e07ac0318d21083e115c63882af0a5a13e4391871d056635e46bd804b0cbe25a464944f99a4234d41d583b10f8e1f246c08419081e12162428be4855f047c0318d211a6a000c00383ab07620abc38e8d810832139e2078bdc855f018c08f800708fa107c22b8c710006171c2dd81eb1af613e4157804b0e46324c2738fa51af113e66bd82af083e0acc583448189f2239220fcd350ede11342e083b1076a1714674859506de15e41a38bd8856714bc69087231af235ec32f89691926148c159902d015200d430f83ab0b8216ec3498079106a042c0df8f631b8a28ea159cd7b1a420edc1d88cb505a20aca157cd211a6a0eac1d887c91b02106420f406388fa1a2400180071f3625544ae8ff7211625440318ce108ae31a40a0c05d0901018e00387c91626000c3448f9b12aa3fdc4a8865908ca136c4ae908b00c61fac0a0886718f5050634480031f36257484589551fee254432c846500c61fb43f584db0a1a1094391861f055e050226dc0070b820ec4252c457039905060018f9b12ae196400387bd0f8e1f246258c7302821eac63b40638cb2001c25280630e3a33b422b886718e9018e00180071b2633c468b8457019634b463d8cbd00c6132e01a90d0894b000c00383ab07621f1c40284a517de202420d8bdc894b201400383ab07621f1c3e4852d17f61064242cbe1100e2f8a23ec003000e0eac1d887c71a5e11f46aa84850832346c2078bdd17c614b44038be0890b001c3e48b1288fb047c6a38c530d1214342128003000e1ef43e387c9100a1c8c38e861f1a92352c32a90a512ae25547fb895119c6115c63590930aea05043d58d4c82831b0c39890d703ce07a45208a39147a1fbc0a0446580d20d0222dc0691a42001c85f8c93000623cc47e8ff710ba254492a8ce908ae31c2031c00700ba019c0318c5f1946115e022849b211111266ca8d551122336a12cc04f1ead05063e987d52156185a08fc6bb000e19ac00187cd0f9607ac067ca3104b1015635b86508007047c23380cf0642050400182210d620152110c22108e211b46a2422198de11a46354055823e119c06783210282015400180070cd61ed411287b90f5e07ac3e587cd0ca21e9411083ab07621f1c38d8721083211246338c691d2a103c52f4141823e119c067832100aa000c33587a504421f343e587c70f9207ac6368d4308ee355c38d87b51abe35ac3f581410d2a19443d78721152635843e88d5c8283047c23380cf0642015400180070f4a08846368d4308ee355c38d8d5f0f6a35ac3f581411abe0edc1d887c9059a438468e40cf8006115c0038ead08ce134c46e80ce88af0b5429382d50a56000c3da83b10756107406c44498f9211b46a58d1b1a5e107e3f5840f17c90b5600385c70b76138485f84de819f0eac1da87632171000e16a811f00aa119c003806118e2356c74f8ead0642134c238827905f212c42a48d6d083e15946498cd109fe04840d580cf000621d443542eb85d631b42358c6a81b3001c1d585c1076216ec0f5834d037e3c940e0893d01b241b410a81730c76464c015434d8fca) (ReplayFast.packedGroup 6 0x259c10a827921be35ec80e82a10cc21184686408d80a6018c001800707560ec43e387c903d602346b786711a3e033c6b686811f8615546b987b30f56103c69940ff828235da067c7cd0f961ac435d8a310ca10236029806305aa000c003808d019e03fc08b82490cc615545f48a37025235e420f82188253001c3e687cb03d642fc33880551925045e00384b9161103fe02980cf000603fc85482330491033e001800707560ec43e387c90f661eac3d780cf01fe045c69b8d8d0566348a08bc003000e0eac1d887c70f9242fc6438ca105663212067c003000e0eac1d887c70f9234d46c082b31a41023603182d50006001c1138007000614442d285a317d9014e03182d50006001c04680cf00a612e41134053819e001c09d808d00c60b540018117000e0b04124814b0a92014c2d2812880a7014c639832d1af1014e0018007217e31740298c928493001c6c290bf1935052e2a480070582052c12482af043242fc3318d848493001c2e083b1093a3b04882806b03a108660018007055e42fc6398d2300ba00d486781311f69052e0018007022f12dc11340cf800e04ec160808d0a92013c03182d500060ed46b98663043235b445f8753019e41246b78227097e324468f814b18de017401a90cf11fa2174041810d022e46d465942198276018c10c808c844f16945f342198a9208646b78681000e0b046b98663009e000c2e083b10d52255c7be90cf087231bc6488249026a073a10cc007058235cc001822718de014e0299118811b04ec03182d50006023410c8c6f00ba00d422d8c91094a35b4854895d21163afc68f44a5800e0b046b980030f9a1f2c0f5866b117e033c6b784bf08fa1212067c66b0006001c0f580ce88fb28d402a445b800e0b040318d730cc60b5400187cd076e1f2c1d887c703d642fc6b78d1f08b619ac23e8a3f0ca21a543478d0b059a35c41588bca890b1f1c5f7847d8fa21ed46bb445b889a10943e38d6d093e1a045f48a2f17de2f9c35487430daa3ca210cc08d0276018c68f804f000e116c191821888b7018c16a814b844e001c160804f000617041d8814b1ada3b040e6414b9a6635bc1d583b10f8e1a040a58959202209240868449882e10345f18bdf0db60b92124c5c10762092221cc039094d089e00382c11ae6198c00183ab07621f1c3e481eb0ce200dc12c8d1f04f234cc0678d6d044e35c438a840f9aee0ace20c8140844f1a0400186a912b2404400390991a1601bc39e810d20f9050620784570b4e2f72067c7cd0f960eac1d887c70f921c7c6bb841908ae169c067408d800e04ec0a084b709720234159841f217e089a20fc66b0006001c3e687cb03d6107c328868f086f13c46c1441f893a28c2159c04f000e3b2c33587cd0f9607ac15790bf18e6348c09884f11b061a3c3288029136e03840c142af992e089e389811389e23262046c4b9096e001c001808d17d210dc21c8129044e324c62e805d2152257408988ca844f001c85f8d7910ce31ca094c0070b820ec492b81cc811b12dc25c8129000e0b040278063089a000c24f82af011a3fac0c191d9083e321c64d8c931902198c033822709e20acc64180cb1931107e00390bf026a13cc65b408d800e013c2e083b1011a092604b806b04910ace2798c7c811b001c160804f0b76023431d81db04290abe0278007043316ec0c88185030e076c8ec4129800e0b04031844d00061f1c12c83230ce206446c28c9704a6127c09480e10309050603182d5000e2c22046c3ab0b76023491480d1038104ee03182d5000e333410c814102762fcc00387c717ea000c5f387c90f66335c3a48bd10f6e169c1c8845719b505060318ccd0b7617142a4856d0f5e05046684219800e12dc25c8cd3217e31fa0a0c6810282420c63f41418cb2000c00390bf19a612dc74890a48277018c16a8ccd0276001c0a087ab0f5e334407f8c7f217e1cba0a0c063199a113400180070f9a1f2c1d587c7076a07ac66b833304a6085c00b80450ca2127c278868f19a904ee00383ab0b761f1c1da85c50ce219d48d98cd319ae15b425b8bf317ea1d245e8412782760702031c1270b4e047c15982af02821d043dd82190cae018c20f81270b4e0acc24d82af000e0eac1d887c70f92112463d445797f6121220fc68100061aac4aa8ff712ae3df44ae800707560ec43e387c9083e3554224cbfb0832121220fc05d211610943de8059083e00d462783690ac10ace093849b0282086432b806300061ef43d08c591aa231e4854895712aa25747be8ff72116107a093c0630a1a000c00387c70f92049c30f880517de2fc45f685d10bfa185c4a0899b24be20d45ee412787620eac157841b0282086432b80630006001c2e082b30892049c2528c68824f000c003812708ae139c6334449800e17041d884a518f50ace34087bd0f8e1f243558bef17e22f744ab895512ba20247be8ff72116355462d841e84330abc031811f0006001c3e387c91afe1e846c0821917de2fc440388091d8508666bf87a10b4e001c27c414180c6047c0a08d7d0f3a35fa0a0c0630282196410c80468283018c00180070f7a17041d882b312ae25544ae8f7d1fee422c0a08c571a9a107c2528c76883f1a0401a90cf00b2424c7fc85350bfe128c2ea87908283018c001800703d619d416081411aa23314152849b18d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33c88987171abd045e80a9108819f001c85f8c8d0006257484581fc805b000c00387cd0f9607ac2168111005a351c6bc90bf0ce2324c09786511a4200e4686867b0d3235ec158808518e20114038848702ba414a042c12300b62ff4884402d805a018e241805fa13a0a8a016c08500be033c69180631ede00b2067c003000e033c6c190bf006e023464c8c750a4614ac0918abc819f000c889895712ba3df4845802d000e033c10a863509061ffc18280ff80b233aa067c003008a012c63981fd192d00b600180071ec2023401690ca810b000c00383b7076207ac6a48d4b1a3619c40978d07059a0ac426c8bc500b6121c635405f800607ac02f81f90ce204bc0f140638cb2000c5858d2480bf10b400180070f9a171c2e085bb0f9207ac02f8d251a4619c47ff8d290e46018c696405f92aa3ce421687cd0b8e17042dd81eb00be360c338812f1ffe34441ba8d9080bf255c7be8659085a000c00387cd076e171c3e583ab0b8216ec3e381eb00be1a747ff8e890cea08341508d8521ca31cc86785490906094a02fc9592022255479c8279000e0edc1d887c70f9201d4166805f1a2a002c1588723179a2f2c16f88091b2d01d6241909c80bf001c1db83ab07620b3402f87230542343c87282b11f3a31ca02fc003000e1f2402f8d1700c71fac2418bf080bf1f241588f9d179a2f143f5848718f5015601e8003000e1f341db85c70f9617041d885bb0f9207ac6ab8d45085a04446b6806300aa35bc3388e89025e3ffc68f867b0d32342c1668d751ae20ac48898bcd178a255422c8f3917921de41114055807a355c08886d30e52018c01e8d570d3204446b6805f00ea09e400180070c46255468f80550d06342c43280cb054e32cc08d8fac80ab34cc02a8d331ada35cc6a2865908461f1c6ba8731010a43d468581e506820d144a68f730daa2f6a042c3b1076a0db41b7807d159d017e01e8d57022235b403a8d7300c609e46a2865918aa000c00387bd010a342c87a807d03ee0cec1b18ce71aea1cc433f80cf1ae2032c68f8cb300be1a944aa895d21aa422c3bf856f1f32122c2658c6e819f19fc398865908461b0c893906f12ae25543f787ed10e63df486b90d521be1b7c0f3800503d21dfc25984bd0faa093c5e94085807a355c0888d6d00ea35cc03182791a8a1964211800303ca1a0c067820f01fe045c6b886c3224e255c43990d70dbe1cc43e88084822f10b42e081eb1ec60dea07fc1111ada1a0c32c800306fe3332067c1111ada1a0c0f28659084610b400180070f9a171c3e585c10b7607ac7ff82590ca235d466686990e62043c7938d7080eb00f46ab81111ada10b46a28003000e1f342e387cb0b8216ec0f58675025e3ffc328867b0f6635d4685865907620ed4699836d068a13ec5eb848b18dd018e6a2803d1aae04446b6865905aa000c00381eb00ea32440468d6f08723df44ab80631ae619d409788951a15018e6a28659097e108c03187c717e902363e687c7246102166ba87a31aed01d601e8d57022235b4003804b042a19d46b990bf1ade351432c842305aa000c3e38b1100c71f446bb80630f4235d2031d08f0e6219fc4aa8063177e28ac36a894c80c71b5c36d8a331299015668f83ab0f8e1f2403a87a110da03fa029c6bb14cd011e0358007026a1cf201ec06305aa000c00387cd0f9200f46a28053198a0b0408f8d470d02011c02a8c8b217e352435489592022346c099808504b20c8c31a819104f20b8415384f10e22352a042cd1b07560ec43e384491a5d015601e8d1b016a047c003803d00a63314160804f00c63514001812b010a0c8c02a8279050a3d846a440559a5e35346a38681070224aa029c063007a351416a8003000e1f341d585bb0f8e07ac0af80551a9242fc33886fb1916070c13c8d1b019e351c029812b0f8e1c546aa8117011a06ac5cc41178f9206ac5cd408d90123e1c172405582be018c01e82d50006001c3e687cb0f8e1f240f586d3023e351c34086550d52255402a8a3117de2f9c36d8bbd0e520234152901d1aa2045c683408d8006001c2dd87c70b8a19d4106856d04a6353202ac03d023e351c32a86810006018c35489551e72057c22680070f961f2424f80550c6a19d40468d510296341c736859f1d8d052e6a68d470caa1aa44ad8fc102be21f4896822d06760c2c1be408d807a047c6a386550d02000c0318d450d52255416a80070f8e1f2408b808d1a0e032c2798cae80ab047c031844d093e011401e8d470caa1a0400186a912aa3fdc36982d5000e0eac3e387c9076a085c02a8d5112a2338c04681171a0e1a6c31b92350e5d045e7fb8f39084a079473690210eea1de44a68bff0daa2fda046c0531a890156031811f0da63a32029c4f11a9500f603182d50006001c3e687cb03d6023401e866b00a612dc23e8be680a700f4335808d00a6018c001800703d61ebc0af87cd0f9616ec2e2856d1ae612142aa8a3700a900f60468053007a057c03182d50006001c2dd85c5022e19d42b6814b0d0208648a88d7284333a9c7b78e98829735b46be84b70aaa2fca09dc41908ae35da08bc08d0cbe1b4c029803d00c6000c08b86810d523f0c4ab85551efa1cbc75387ab1ae5045e046865f0da6014c01e806305aa113400180070f9a0edc3e583ab1ada12dc5f38a351ff2127c47988f7008a) (ReplayFast.packedGroup 6 0x1c74f85c70b820ec42dd870d008e168416284e501ca4572023c001000a1b4c28680071d3e171c2dd85a5058a13940728fe5106a036201ec5a5058900ce00080050a1a1254912402d89e235ea002c00109a6168c00083ab09a6158c0038ead076a171c369850d06423b9c1998e9f0b761394072839101b1000600280010d4201f4064909c800300cc0028111000200b4001803d0caa011c68d8d0700b6015c4bf82a706f6352a023c02d0066000c0008005022200f41018f7d12ae078a01ecd471a42343401a865f096e04c408b8ff8806f1a0c09882b6806700cc0028001022235e401680030cb6348a019c033000a04442168001005a143416a8003000e1f2c0f590bf0ce20234744812f0d3200dc25c8c93193232146418659219900de0f580050ce204bc08880010006351c02f8d1b1a0e016c26c4033800a00b428682d5000e0edc1d881eb0066352402f86710dfa04bc68d82cd00aa341a019c033000a04442168001005a143416a80030f9607ac01a80371af219c40468e89025204bc690867b0d3234346bd80398562021201bc001006a001401680030cb23fc447e8f7d10ba255c01b8b0b00c500de32c8003006e3b146874037800a000400181eb025e19d46c2908f00160da407f4033805a143416a8003000e2f9a002c00100fe00b428682d5007a000c0038d43000a127c0198d5d217e323425c8be6806700f46a18005005a1434000807f093e0b540018007096e2f9a002c001007a350c01a802d0a1a0b5400181eb0cd600146ae865f096e3fe447b8967006609e486f80391abd00ce01e8d43005a00146ae84b7000200d4001865f1ff223cc79c866b0846001c3e687cb03d603b476580170ca21a4434a80371aca34246b09027064a34c2000c02d0a1a0b5401e8003076e0eac0f580010cd604446a18c6d014600146ae82a1096e00e46af8047006500e63e687cb0d1e014c3284005807a04446a1866b005a143416a8003000e1f343e587c903d642fc3898c8d0e3e357c25c8d6b00a6194434886b3188e3592000c001000900ce27b8cb0800b00f4003802d1a86356c0198d5d1a3a12dc28682d507560ec439787b7000a34c2019c03d1a861964016850d05aa000c00390bf011a323468e8279007212e443b88f71efa21a44ab80a5196200cc0658b0b1abd00ce08a9082800300b4003800100b200cc6398c6b217e018c62e867d2105018e216802d000e1f343e581eb217e19c4328867b0d32420c64c405f885a1f343e581eb1a92352c33886990ca10166000842d005a143416a80070f9a0edc3e583b103d635e46a390bf0ce2324c09786511a4212e468686991af60b3402ac2b1178d00060008033808a001c038848b0139001620b840d17bd000601986d3085a00b42868003000e1f343e581eb18e231d463586550d32108c25b86510cea31dc02a90a512ae25547be90d51d4e10ec0028001041218bc02c8c65067e0a9c1bd40598d3243d403e833b1f1a15bc2c5877f18f10156638867f1d1a31e2019c6d30dfa46ec016c02d007a00cc08f8d5a806f19ec34786910d2a357c6b28d090d861cc40f2894c8067015401681111a4200cc6bd8003000e0edc1d880751a1a0b341588483178900ce0318054805b0154016803d00061f343e48655006e00cc6a18d4b01361a646358711054e015c0674033806e0154019803d00b2136c63640598136018c63a4033806e0154016803d0006001c0198d5f00b21ecc6b087c70f921c746b587d117de2ffc2d387a90b3e115c6b28bf907161de45ed4059807a34c46af8003000e0eac1d887c70f921c7468e8419028235aa019c03700aa00b432a8003000e00cc3d980591b1e00d421186550f8e1f2402f8d1103ca1a0c02d889512ae25547be8f3909061ea4861895f17de2fc46c886d50ee5017e87a833b06c6364433f87310d4a255486a84830efe15bc4c840598f9a1f2434c8711054e01d400181dd00af016c19f4033806e015401686550906017c24186a30006001c1d883b51a72015c3ff803306d633b46888bd7068e111a02bc6a10d3a34442468d90806f015401686550006001c361867d006e015c0878d1b18ce108c09186a912ba422c02c8cdf0f92120c2c68bf1145e10f45f590d70ee234a2091c67d0caa000c653410f807a347202bc03d0136347201bc055006e015c04dc04500e2121c163405780aa00dc33e802d0caa000c02b8c6b0d52255479c809b019f01d4683409b85623e7202bc055005a000c32a8969006e444c4ae908b00ae317402c883d1901015e001911312aa25ac02a80370cfa00b400383b70762015c04b87050906026a04bc2a70562219463240578f921f1c003800300aa00b488989592022255c7be803521861bf401b895d2116015c096809681371bf4381909d059a2f1204bcabf15821b6c38182e080af0edc1d8810d026e442404182d100ae21946544037805a1bf432a86d3007a000c6a18969191a444c4ab895512ba3df4845803718da00d492c809b012e043409b808300ae32c204dc003000e0eac7388d61021e332419181b6812f001c1d583b11a62105c206812d157500de01686550006001c85a806b00de026a016c03d005a350c6ae8007217e32343908d5b1a3a1c5c6af80cf18da00dc13c80450006444c4ac901120ee32c40358139012d033e3908d5b0006)) (q (ReplayFast.packedGroup 6 0x17ac3ae811683ef242c4a341e9903603fa0f3c44f0a05078e40691808223044439a8fec83bb075c4e541c39f0a005c01291e7243d06de202860f039a206c014801f06c906462e885cf14be044452a415d8dde3bea0a5c5d10b9e29ea0a0c3d521fd04ee28c89c2826714644da41318a3226e2097c5d30b9e2882096c82f1d5104ae3078129880a0d940e6412781c2050a092c4351cfd048e41384a8823f1bc47f0411d8dde3f82087c5f307c63bec789810e822f1da40c0856c822b0f8437887de82270f8447a41118a5601c62f78070821f1bc489240ff880a0b4a051c0a31de2372a076c42f085617c429580d981c61382067c82f019b1bc47bb40cb900a15aa064c5f11f4102963af83dd0665028e6e3847308f23bba04fc4052285026e1e18d8a812f0f247ad8e6e81131f1c2f98f50810f17ec042c5110b55020e35d872e80073d442158d5500020eac1da8029002e000c2a485550106336c0c38331000233fc2168d6b0856021c6aa400388563554331800119fe10b46b58029002e10c4042856d0b4a02240c0808d000629347be830912ae34fc3dc90611b0102362168d6b085635541d5801f002e11a41128d77024e0262044c00119fe0eac1da82f90662021e3dc86671b01021600083ab076a020c5278331072628da041c00119fe00a400b82f9061a061c66d4081885e10c46ca85c880ff263c737407d8bfa497a03acfdb0c2d01c6217842b1f9501a64e281d3145101562f287c700a9019651381d314bd018e2f3802c80bf2024536405d8a5a294c29889bd0a4e299c00b802501e6292484280c11c421044717405b87ee1ce202cc3f52009015e1e990fe80ab10bc21886090b91014e2f19040808f11e46ea403d87a213ba01cc81b06c900de2518d868067101441183d1083900c628889f6805f221c2d9402d8f92181c7a8400b8b86469a003c3d50921001676f8dbe800700fc5e94001800e000475683ab076a002c001848f0101000e08f80051ada00140168d730cae000a016c00b000a000400383ab07621f1c3e4856309a61eac2d3813a8007002c0028d33000209ac0038ead1d3e000c1d583b50e820ccc04485651aae134c162802d1ae21a6c34b8d0b08ca35d2016c6a30dfa457a005c005000209ac33d80071d5a000c192802d005e35cc32b86a5005e001400380011d5a0c946b9802d04d6002c34f8d750cae1cc43508d570cee096466682f90006255c4ae902b21161d3c2a4900118de347c018805d21f900be1088000805b0004135800b0d2a00140038e9f050635b2005c0050002001c74f828300161ee46b6400b8f52001400380011d3e0a0c6ba8ead064a35cc3988d0b0cee09646668d1f04d619ec17c80030cae3b144ab895512ba40ac79c8ff721161d3c7d390970a9232cc67384d3200211fc6378d57071200c484980830ade043408e4005800a000424b8001064200140038e9f076e0eac449809e800b00140008677000e00b401782590066002c114800104d619ec00180071aba356c66490bf0d1e1a540188c8d1a3a357c01c8d08801700cc00380010cee00bc12c8ead064a00b4002826b0cf63a7c13c842b00061f343e5800b1aba358466490bf0cae00c464680571a3a00dc3538d0912b2257480e90112116357c1709077019a0a9c6588ce506c23daa005c1eb000219dc0978033005e002c0328d028017000413580071d5a00cc0f58677025e015c2e0842b0b761f342e38fff005e0c9401680050cf6000c02d800b0106422c4ae88788067001c000802d000a3a7c13c826b000631cc63690bf02221a6462e8c6718e231d409580971f5900be016800104d619dc21580070f9a171c2e083b10b760ed40f5802f18da31a40978fff0d3231941b68c79068a08f2017c02d000e000474f827904d619dc21580030f9a1f2c02b802f0d2a1a8480e8d5b1a3a34c46af8381108500be02b802d000e000474f827904d600bc1148d5b1a3a3424347805b215a357a017c057005a0014000826b0cf6000c003803d217e00cc6468d1d1a623424017808500b636f41588d650d2e357a019c6a3000219dc21580030f9a171c2e085bb03d63ffc22e8032807b001c0008e9f04f209ac6ae8d231a1e1a6402d90ad1b0500b6023805700ba0004135803d0f9a10ac3e58677203a1a540028003000e00b42788d83217e0d6c64c40478f9a000421587cb0cee014c01ec00104d6011c00280071d3e01543478d790de600f41904055800a00040038e9f09e2360c6bd86bb0de60c82023c055008e0014003800300ba13f402b8083005e044c85f843680af00140038131024a348c85f8c8480ab1a8c002800104d6001c001869700aa017402c8d0f1a0642fc09880571d5d0166003800100ba09ac34b844d000a000c00580591a4634a485f8dbd190a3464092901b010d0166001813100b24422005c6a3000219dc00180070062015c85f800b19a636f412c8d3680b3000c27e4057800219dc0018007005e13fc12c803280ab000413586970dfa1094002867b000e3ab417c8e9f04f219dc00187bd18e6312c6338c6518f242fc0f2806918ba36f40958c69064a096463b8c610e62423c32b81fb12ae2554154902b21ae3fdc3a6874f2042175c2a7857509d61b1448d4053a03a011e2788c748067324c6418c9d2482321a002c00104d600cc00286d30a1a) (ReplayFast.packedGroup 6 0x13747a885f7141a174445b8190835b04c401f8a07006a493c217842b09c2172c2fd86171286263c50681918fb642cc1e68a14826327c401f8a07036e00d492785f107aa03640c88131035a271440389c28263007c09841ad807e281c29081b7006a493c0fd80718d7a01c20c8c03513e210bc215922701b20f542f8803f140e007c0df90f10a2a10b421581fb0e3e08f201ac003032a064438f8034832b20d439541918006192431d872d0e5220bc37d4183906a3aa20a5c3f10e0603f43674131a1e206fa031c3ab0762238a01fc83700c6186c01f40f38c36179c2f181c314410206237847b1b99018e0d6803e80bb08846ab8c6d08ee350a029c029002e168c0c1403f80061cb401ac7b90141000e3248643006a281c01f8063000620e40984003806a281c01f85e70412017400188050c41000e01a8a07007e179c1048f5100a601740018035140e00fc2f382091ea210b42158d551ad635dc234819080bb000c01a8a07007e179c1048f510a5a02045294003806a281c01f85e704123d4400083b70756065410c880900a6000c31087b30a5a1c5c040829d00b9014e01a8a07007e179c1d581c100c6052c00083b7002e009438e8715053a014c0794219807e00d450380631425085e4198620841300d43048a06832b00fc01a8a070052168c1278035140e169c419860914da00d4503803f0bce3d443108081806a281c216801f002e10ac38d853101320182001c003010100fe01f8035140e149c02986f3085610bc2f184e1239200b40a5403f807e065401a8a071072186c0d6c6191ea20ec41d5841c832b00d4503803f10721924321819512c2483c3884195832a00fc324863b0df600d45038839035a1cba0e1c42d0856169c2ce85a3143a28945118435089e143c77e41ad8f723cba0cac035140e00fc41c86490c860f5c24890ff0e2100fe01f89ea8323169c52941118a6a447c7a6403f807e04440a5c035140e192432182950e21044601a8a071042181c014801f025102262d38a06807f26cc0e989ca806b00d4044803f0dfa06dc1198249247617f44df81111372173c116403f836e1924321803f0e2104ce4d981d5139500fe1fb803f011200d4324863b239604cc0a5871523ce1bea0a5c025002e03c47ba820882670fdc04480350052005c01283d51d52065438a813301e6452487385b50b7617b40e7818705860c5a099c3f70c7600a400b864d042209b414e83b9227e0bdc10b4089846606b401a81b70c92190c0448805101627ac1fb8711020a070a044c0350112052c0c881330802088c1144191836e192432187110322077641a8006832300d40d681b70c92190c00b802503ba27ac1fb8711045204142e08143028a03dc1e9821881130224096812f83ba27aa096c3f71f05022601a8089025a06440978223849208cc2fe80350c2e18341114191849208cc01a86fd0321093e8bf91fc832317f41f587f7134a24344fb85cf0c2d04be0a5812f025a0642124c03500610906288851514cd08f67838f0f08da3772119c1b71425088e3e086fd1282250c4cd89110fee1fc41cd83eb14aa296425191010a0507e645b8e6e835b07e42868035036e1bf40d689f71426173c11941ad83f21c742868035036e1bf4111814b13d6284c2fe80750fee0fbc0d689e284471c740db86490c861c4442f89ea83f306dc01f89eb1016284a099c1b70c92190c38841119372202c4e2403f836e19243218711239606dc01f40719486201c51f4035836e00d440280710e2e04cc088813b1fbe28fa088cefb022104ce40281b70f9e201c09d903b148501c60db8071007e00d2098c0070e2100fe5068807142500d609884b1036e1924321842d085e10ac09981f90be208f491384e10e2a3c1c7878f1504461a0432c803f012642fc44480351bba091c3888ed5054e095a11ec13301da04c40db86fd0c92190c38e87170e223bec003923b138626e44e285d1046717ec116c3eb00ea1fda113cdd3044e3762099c9cb03aa04cc29589b2826706dc09889cb03aa075c099904103aa08cc4d941338c92190c216842b0e2a1c5c3898f071e1e3bac78a82230d023e6c4ac901105920b8a01fc659007e2222098c1b70c92190c217842b0a1a04c426f92270b6a08b40994233836e16d43248643045b1c440dac105036908a608281ce826726cc0ea8132826308b438987150de61b4c2868071036e1bf43248643085a00a4215813101b228a45138a150e2217f440385d1079a041420085150fb628744c6849f13361fdc1f58a190392016c1144131845a1c542868071036e04cc7548131027704ec549880d14c904ee405880714bd04c628680710da61bcc11681330e2a3aa4098813b0ba208cc3ed4131845a04cc38a8ea9036e26344cd81310a322712098c6fd0bfa1fdc1f5813084670f0c1e68a46845b07544d987150a1a075c0db86490c8600a438881050802073c0e481450c1a27ac114c0a1092246341d4836105950366217842b01b1089e2358dde844b3fa42b38fae844710b42158f071e1e11ac78a421980b2090443d406185d60182108c001076e0eac14e40d98be20362107c1051cf508264d98a0d13ee458c4e941fb885a10ac0fd8ddb08d6080e2398dce83fb1ed43d2910c83f710b42158efd008e3c320fcc42f08561c6c3899226822f00a400b842b0862))) (q (q (ReplayFast.packedGroup 6 0x273c4d68a0307ce0ba42e8837513aa0b5c1328ffd013623ac47687470e8a19744c781a5034e3404679803503ea08721bec9af03b2280a1bdc7b306c1078e2e881e286eb07b40f7840102510dce1de83bf14890c26406880b15210a3e40187192219077e1ca8360832b267c0b84181910a0d22077c83501dd04a608282ca81df02841ca89cc813314ac0a3401583d6008c00a81951399005600a801d051e169c04e402381de26bc4f388330132282409489790046181c50788090b46273c50489db0c7a0054013864f0eda061c4fc80c90e9227cc91186db1e3d008e2f3859d002a009c32785a30c42061c2a38023075606fa094c0991412276c31e8015004e193c0c089c70252168c507876d13f220240b487491d0d03be08688330c1203bc2f3859d002a009c32785a30c42061c7a18547037e0eac1ef84cd0b9103be07789e6825300740138609025103be0e989c68133168c2ce80991052193c01385470bca1f1c0ef40238c96008c07741df8c96008c07781218c121882077c61903bd02662d389ed1052009c2d191fd01de169c00a801d01320dcc322859d08c618f4876818703d6276c4d789c702d20c241ba846d024237da1bac1211bf10c266db8db51b6211ac6dc87b90f5e36cc1848dba86e7168c4fc40ef802a008c077873523a90da625188d686c31af4546435b83ae280a1abc80720190d063c3878102663b8a19fc6e3067e1f8c2da85bf1efe0ea4368433f874a0ebc7bf85b90da10cee1128fd084330b4410c82ca865b0b448df822c864b0fdc41843178f7e175c470426b8c1209aa182c40120b90bde20081050391027e307809e85d7100400142e585ae3ff2171c0531dd90b860298e6e85bf073c8c9822285ab1f0427584f111c2267c3f8401f84da007a166c26d1f1e007e1658f5d003e0a6a164c607104a0fe43f342c78da63f9a161c60911e10a5e09788ea8007182482e800303990a46148829707710b065c38b6510122e2215bc7e10b6a1f9c7af8220856702a402480028563073c157c3a50381070e31f838705da190431a81c2854b1e2c88e42a380ee3e8a141c6c70d3201a213fc4a91dc60e9c1d28fdd0ffa1c2c09942798f9210147aa42758a6a17e42be426b8bc614a431042678d9202b4257400380060e8a12cc0032465095e001922884a7000c8a241f1800607c2124c0030f2909060019156847b000c8dc423b800612aa119c00322c105f6001817c845b000c8a6418f8006063a114c00321f5089600187928447000c89142218006436a10cc00321210826001835683f7000c74441c3800644d20dbc00322550646001878e82af000c823413b8006416a099c003206903ce00186e481e3000c7c840df8006398206cc00306e503560019028811b000c80e408980061d5a034c0030ca100ae001802a80cb182c3c487fa80c33d145b0405f8a6a175c490405d8bfa021202ac27506de08ea029c12f131900d613386d723f61972018c1571eaa0e940df402d87660ea419740298006035406f40258006036c79e401f800619c484840178c021f0429a85cd0c2e25044cd89270fea1fc42bd839b0901000e001813b140d000e00f8031006a10b4014801708560154001861b0c3206440168f51076a0eac00085a70b46017403087af0f720cc40c381bf01b201a44d9880900c9000e00f8805026601540188003002e009430480f91ea2178c2f385a70b3a03cc02980f100ba0824110405d806a29c402f8a52803f04ec50381b70bce00c400f80170c123d44044809913e2017430f808c811304ec04441b7836e272c01a81d313d506de01889b2827700c401a923c82630f843788fe6825f266c0b84117820a10047c740ed880209fa031c60d036900c60db8a130052045c097824f03f6281c0768c490062119c2d48241043204c40db85fd0c2e25044cd860d036a018a098c1b7006a00a409d824f1432202c514411783f6281c0db80350262201409d8225022d04c60fd8a07036e00c42cd8131025e484c111822501da070a111c0310b3604bc90981fb140e06dc09880ed104e070e4fb851b038504be0fd812f140d08660fd8a07035204ba08bc1b7006a201408b813a83f700c4001842d0b3a015488b80d903f618742f1861b13ee284c50688090432143c7874221885a08644fb850f1d0508261048219889e27fa104c9f7085a06ac2878e4483f7082402980310006445c30482950b3a10b47a889ff076241742278cc91abe07ec64681ab14521c0c50b42098c1200c42d18029002e179c7a18f51076241740fdc137026a017206cc03513d500c601a81fb140e06dc09789f10bf6036401882090b6a172c2f9813b036a01d40314209825e00a400b81db04123ebc8bf86ca841304bc10480d98a4a0362104c035036e04ec2fd8031038507ee2d389f080bb10b4215805c826716ec2e08620825f04bc01ac83523d200d201fc0e1053500d601a8183007e04cc50341ad900e3bb201ac03f140e00d42fd852b0a1a192431d83f71f061bec0d681c393ee274c2d58a0c835b000c40280a10f721c9a0cac3951da1064600f801709360262098c5fd0bf22a22038c3d72071018e509817113b100d601a80030d7620d43964035806a00fc5038003249e06dc031880500e21cb2031c003032a27c401f8a070a2a1b4c098803f140e00d49278063035a) (ReplayFast.packedGroup 6 0x3aac508447f88fe2844858818b080a048450285f908521094213857d125a21343078803039e1bf407d850a88ff04845028423085210943bc89e108fe27ec24389dd07b60e1c121818b04ea24a448f85590aae057c3a08e5888ff048450285f908fe27a4268c121140a07644d8921313a2133424b808513e9133626583fd0bda07240e781970b7e00941bd84bc8997040c7f7447f87aa21ba11fc5f90852109490a823f10960e6c7de43b788fe0eda25fc4971cf512f607790ea892f040c24b44b787aa0fdc11644b587fa0e1c73144a7986e142a240d0b11eda3ebc1208e7a824304842ce89fc8243048424084a7084a109c1cc84ab24b512ce293910e88f7099413d4121890220dc286847b0b96048223dc481106e14342d384b3096a29bc090859d0b4e29a430085e708f6286a25ac59d0b4e12cc534850d090225bc1648f1d14d61dbc2f387bf1436068c2ff823e89671434259812088f71f0424081a3096a08fc23d83f3071621b43b7818b23c112d63e081a3047e1de44f044b3896a179c2f184b30bca120425b85ff0a1e29f453c82c90f7e1dbc11f44b78b3a143c53a44b58bce178c2598481096a062c92d44b58b3a129625289fc8967068c2878a1e8957062c07d9012890312044f444a78b4627ea11fc429084a08fa252c7c10c0211ea24ec5270c41126e48e8558893311bc48d446d834602fc236447b8852109423d43b79cf605ac1db4497820203bc06444958e561d440ab448f8a62120a246d103090e0f6c52844818902085c4fa447d8f8210a4213847c84670f7c7ca80d7037e039c1194487884610a47378749200512062408a110c0e1234247848708c626c2247c59d14161efc2ed89fd091a10a421281ed0ede27240d185ff047f0e0411f448d903a181c2ce83ff09173ae420290b122820782240c59d0901121e0e989c88903168c24089fa890720cc23944818b46120424144858bce18242d187c71eda3ebc82a88291d9e061c77d826700611206258883308e6143429889b10902282c4c3824e89031824213880922c6052c4e8848113ad120e2ea87c113fa272430081a303a626c41c08465052a267c50589d7101205c2127cf6d247e093a240c401060a07342f383df1f2a09040df447d82e2180c25a447b870224a42be44799072479a10bc5e3042d11ce30485e70c4111be426850288db1894261446b87a2407a117c2ed070a2104117802a85e709b41d382f3053a3d74025802a88cf119c784846d1e21119e23c84731e0511362f680ef0ad910de136815722da475a20ec6f1102a3bea1c0c427085223821bdc0251d3a02ca1b0c609067b088c0e6433b8676478c221433b89aa459a018c0310b910c261f1922a85d71b4c4028efa85bf1bc439542cd85d23b5a159c105059d04d609a833c8523091c21b4015802a113213fc01504fd0a0e00a82cc84b300541c04241802a0aca11ec015067508ee00a8282846700541754003802a000a0e1c015038508b600a82de804b00540124029802a00a2114c01504b1089600a82408447005411e4221802a08ea10ac015046505f600a817c83f7005411641ef802a08a20f5c0150449077e00a8222836f00541104191802a07ea0abc015036d04ee00a8190826700540ab412b802a04ea079c015026503c600a80f281df005407840df802a037a06cc01501b1022600a808880d30054034402b802a00aa01fc291042900e6251841c804716d40e6401d8bde479200ac1ef01de07ac00e803f002a0d844e681df004600e485840238c220c2401189e6806b1e24401401d939a007400a402787e23cca00ec1df0c220dea00ac361139a03bc00a81df003a009c52d8035100a04ac184403583be07bc0f58035007e0dea1b0c0ef004e069e207824e81df03bc4e681a7002b00541b044658c12118e2f2853120c911861ed910286130c245454039803a009c01c41f98ba207e20f0c60903c2450a10bc6090a4e085a22ec40106b50c261848a63100e297222dc80b15c1116639686c70e5d115e4148ea2889b0424083802b047a4162224c6bd008b097c022825a838b48fc8fe410b80e6042c0e29236888f14d4314443f8f0a0bd41b7443d8bb205a42ad443b87c648e2157c1cb039216d415744398026003c0d04437808a10fa218c80b100e2daa217c29f06833ab427142cd87f609b416582350f8e0f8416691dd01bd0b361f087c707f609b47e782cc84ff204c1a0875d04fd0cfe1fd83b305ea0862148c001052109e63078278808f11d40234301902a0cfa0c7c3af031d0a9640e82a484cf134413342fb87da3d0215cc3c506010ad61e582fa843b0ae415a41e583ca0872119c0e7046510b68c9914a885745048c3441f8c02126212cc3db04b110762ff851688330f34898441787e23a2a1dbc60f2441063e1db818e8453206c114440f8eba3f8a1d1c8151e250e261fc881f05a50e0685780d91cf50dfe1f086f9111d0df641c8ea886f70df44f34375907247a21b9c0e522e10d6e3e391f8807f0f7c01f4015872600520d3c1a713cd09ae1bc82e924110336417924f07ae17cc0669148843f201c1a541f587fa087a0f6c821221907863038fbe834b20cc1354023806a03bc0d28023034f0d6c4e34035806a06961c98360806b0dec077802306e63f8c50489db06fa0d841bb838d0f7e07b40f081eb13be)) (q (ReplayFast.packedGroup 6 0x13ee1b08b6288b713ec406845a89f72b544038ad283ef07dc81b44f989f240bc02844f9835e2ac227bc76f23e20b3a067c0030be60cb492780cf049d131e01081550b0d0cb6554832d098e2d9a196c003090a0cb2214c42905950cb61968aa8886f209c1f086f1022a1bdc3a8843689e3098c8e844ef8dee06da127c40f049d130e3eb822282b71cec0ad8546865b0cb45c54479886a130a177c3eb05dd00363b7800c884b109423c448b9066468a001cb8d016e2aa401e8003042e2dea001c00310122e3c152848b098f074c57a400383a62bd42f3916316463e541ef816101ae039c0df8b370006101426344eb8d7a1eea263c361171d10ae0d0842b02a63ac2119c7cb1f9d05862f38232801300240b041e58012079223cc0091269110e00490d6884b002442243f584de088a01ec0b716ce110c2638b67016e2dec2128af507ea00f45a485a308f213aa263cb67016e110c5548b3716f60fdc23c84c7164513ae591899917050d761fa83d304da0d7443d42d985b2099420c44dd84aa1cba0a7c14f112e3ac205bc0b717150ae64c787bf24063fec2d782b8816f02dc554832d83b22d9a177c3e91849082e13683df08022ed48a3820b02ae0b441968109020e137417744e78dfa445a26ec5bb045102de05b8b8a86c347bc48b8170816f2aa40ea818315e90176381805c8153179c05b81bf00920ff41b080a920b9136e3a482e906f220ec0af915d03751366109903689af14440fc44d183220bca260c0fb201112ce07d84a78e06144442d44a59cee05c223ec3d90d721d8410686ed053e18e433c872f0092135c81840f181e21cba221c5e3096510a60ac80790341109e0ab82d0884b20e400340778d3a01da15bc813056d06be41a91e882430f8439a844322ce19cc3ef4009801204840ea89b1084a002409081af0ba6068c508847d13ae0bdc031818b0949109609085fb001206bc2e981a3085210942138e7b01f6206c07c910d0dfa1e1c285884d123603fc03b8d68870317ac0448598835f002409081d713d204840d78a11100e0fdc7c18a0a835f048400481d70c261fa440280090242174c0d18425084e03fc88680f903de1e1c37e86b900ee06bc1c08913094d06be3158627084a1efc40789ab12b21a9c6ac40779f1a3f6403b81ae897f1e2c1ff85bd096241cc838870b0e0e03cc8f1806889630bd485042b78f8e3c6c4b183dd0ebe16dc2da86e90dc60adc0db83ad0e7e1fec38580f289331e343c18068891b09cc11144238da63b8a1dbc38b20950e5e40980fe86031c1c1804259844607220e8c60d0266074211fcf5304d505ee202825880cb183429e85ed0396073c15881330762445202ec265004d002611f89c90012048403289fd00ba26c42e888070bfa18340ec89e907ee016c25b919301f627ec1cb89dd044227d428f861712822444268405d82f601744e883a387be246202ec17b019227d4403805c82f7201c2fe815f074627ec2f6817502f60d16306839f03960d1415843a38ba20e8c48f89430c2e167c28a89ee80cb08fc4fe89c900ca090450541f783ee185a032ca0b001204844e489e9023a202c2fe8423084e0edc4fa85cf0c2e250c4848064876f14444fa4121824228121d1c4230852175c2ac42418c1a016c1fb8f6d1f5e09040e6434581a204ca004c9c9047e0024508834503d2050452b4345868a07a4543434582420d141d181e915090e8e3df8429084a109c2e8880d0746206c858910d01f23f6437e85fb0a22359c24c43a3901a17440f48a75138212fc2468a7e868b04840ec8a0485fb3bb416b82fc847715140cc81731d25002641383b71df600243778a7c80130edc004815d14e900261f184a91fd23bec2f980090746405a032d20b098500263a8866d0c62108c004862b084a1e24032823b04123c04769877b2176261477786c1068a257a1dbc4b10242108c21484271fc2103c7f1812b104e1b4c1db874109b2155c491890b0982144454284d5151d136653f8a8309ab1c2c03244d1884a109c2fd8504876f04841db8a810baa29da243c39f055d11fe2af8170876f17342e78a72873f040c080802a873710040fd81c8872f175c243423f824228144e4823f0b9a17444fd840f141508fe0908a050bf215bc2148425076e1dbc90a823f142211fc50584d5084e10a449487bf11c21014307839f072e0e6c49888d3131e1dbc858818b232613644fd9137096e27744f4893b09a2278226cc7d90e82062c3b7848713ba1e2c4f0914108720d4c1bb825688ff08fc5088121140a109421483b70ede485442589450bf20f8c23f84d90c2d11fe1f18121140a109421483b70ede4854494891f084620147f487410aae12a44fd423f824228142128429076e1dbc90a884b13421f0411f807d100a201c4f48a0b1fd21e7c8cb43b7824228142fc842308521094213847f242a24a442589a1076e28443e0823f00fa238440389e91a9e282c9278f0b202d0ede0908a05084a10a423f9215125217e421184270902282c3df88e11ac60edc6a7447f88fe282c26d84dd0902284226ec121140a17e43e0882707c617cc2118429084e3bec7f484a90e8227ec2ab891d038223942258d5289b711fc50583e30242281440281891422202c3bc89e910da278226cc121140a14441d189f488ff0484502847f09ab2014406880713d2) (q (ReplayFast.packedGroup 6 0x263c28d8af101a212dc21b451b806212c45bf880702e2267c8118b55034620d473c91e9168a117458f44b1806204b425844b3894e231a258c4b30062060c59d852915ce20d48f484b1162913d67138a96896700c409684b289df12fc40384da896700c441a903b23d2016c75480fb0a0212ca26dcafb03aa2aba26aca9903aa2b92268c09515f912fe57c81d5155912ce0858b29172a2bec258ceed0db6031c26c44a7921640da243c09104b90fce1f9872e88d7147c27f445d87e21f04908443796f239bc5a243f3a10214b2190c091040212cc0a342278642089a1e9cb77086a2e2201fc671007d078620281e0846f144411b43cb902a1172194c32909b50e5e40984ee868b0f64732431387e611aa17ec3bd0a350bee8ba843685eb206c26a42d58f0a12c209ac815097d01ae035813483870fec0e14299880a0bea10ec60305a908563e0821c82df0a6410a403b807605ba091c3e1233d00c6018859f024614545b742df8a221454619426f9dda2c6a091c5110061039e2888b6281a7209c16f40a58b9e17345bc40838a5e020a018c0a501a6076401880dd02462cec5998a9b01a22cac073859b1669048e0f480d3014a00c406e902303b2048c5528b8116aa2dfc0688171168a267c4d38379131e214473782e516f2484c58f412381a6408c0f49247014a00c406e853d03b20bd4811860d01a2048c1378065020604040ef84bd074a036c178c133039909be06890230c1a0bc407d81cf03960e940cc819d004a095c13742f185e2129c23342f185e2129c5af8b4f17122ca43a482e907be038478c883a82472d745a68b9506f20ef417484a702e203ec4d089a703962334428818b06250376402880b101a03fc5ca40318c1a1f1c01840a581a6075c0288af115ce18342e783e9014a2be440681e915f6129c0b880fb133e073c0e5898f074a0ebc0cc819d1dda480c06e8ae4814b075c8118aeb07d21834578839715f6202c253817101f626844d381cf0396233442883ad074a048c0c583e9014a0bf457483bd05d20c4e4458ffc85fb0294172917515c90b961df82e4814b0ddc1bc80a515d10bc61e182fc8543133c91f8186846b010c09f41c581be050a069c1c501a608d2032c5ed0c1a019406d82b0846b07a411a407582e217ec03a426f826606ec133c04302790346306823b04ce036c068839f0266072a133c60d047605e42438133073e095a11ad0230c1a2d8c5978b5116d62db41f684a30bf6201c38187f70296129c4cf8aa101f6263c0e781cb1dda0e940cc819d163600942cd826f03762d941128e6f168107160f4805101a6408c3068b63165e2d445b58b6d15da0fb44038171094e267c07d898f039e072c77690b3074a0ebc0cc819d1636037636980df0541034e3e3860d01a600c62f98f6d20aa037411a83450062099c7f040dd9eda0f8c2f983d3099e12a401a81c481a70e5c5b18b2f16da173c2fd845b0e061f045768051100a166c2fd8b630946408c5a8860d16ca0c4c05a82f1163645d406e80d3168204cc18f81cb10fe03ec56e42f187da09940c08b4112c60bc43af86e90dc603cc24c86b10f760e4c58241818796068c174818086272d940d183ed09a22c6c37883e122ea04541508b410e820a7c13182e9078e05a40f9865d11820c4a268cb65034617ec5b184a307da173c13283cb018e13442978b61086a24fc483890f11ca197444382e903662d042a789630ebe1c5c72e44d196ca2d8c2cf8b61086a24fc71e890722ce19744b182e91681116e03a817082f30f6c0bc81ba87a718343e38efb0be63db482a826700620d1211ac23509fe209c11a881b100a0bd601a829d955a2abc54c8da71549095e0e783af08b60ac211ac805006a206c0ec8b6d1636403459741f584da08d2037c1f5033e48b427a402d83fe43dc016825b00de095c06b8546805b010c0169188846f17ec47f4235846a08dc1dc424584da0f4c81f80590e2a091414e423785ea08dc268454d8bea1612162c2c51571152e1af825e8a8f07fc8a78f588a7b17442e78b7e8a5b1cb422c87108a532cf44038b3a8a032c4c4038b1084df09bc28045218f42165228dc3c9078e2ec222ec4d5060201a2052c75f014a47347f5427184e201a2217c26d08b903ae07591ed085d145e150829f009e0352058c6cd016212ba282c1ff1e5513fe2888aa489fb1e643d1833289f345a412944db80021fca101cddb008e080c77e44d787d60fc4924446796be0de45a7422788ce089a259c723053d116e2dc80b2863309b41ef8776845b183420081cf039a06640fd40e78bf6135a01ac60d09f20f7c01a840104da073c0e681070266039c90381ba82170fc42534035806a060c27c403589f213fc01a88050216202c07f8aae8217201408580ff15a9042e3f4811f08b500d627f84f91e4a0f7c811860d15422a6c5528a9f0b9e13f407d84b3155e1f2420284812162464c556822d153a042c8ae85fb0a22128c0dd8319207a1b4c901898d1222141c37e8034845b10141168aa70902136c55644fda0462a7c1ef860d039e072c27e83af033206745538501005641540739191155a06ec54e874902be0ba41bc883a89670fa479284b31549140606b80b30b723c8a27fc4f903b213fc402850101fe2db2280c11f086113fe0ec8b2f09f23c945b181e906c22db227ed12100c9) (ReplayFast.packedGroup 6 0x209c08985eb170a04ac209917501062d2c0c28b73024205a4092412b929208345c981130b6a06d459c85eb170a04543a08b6915ee0f04378812b16b606042068b0f04a62d2c1748169062204bc4604253822616d408a86f10f8e1d9c18d87590a0a45e41d781cf04a604dc35a872e8303044c2f58b8515ee45d45a5818502d23a02095c3fd0996073c0e68101032e088c06f829f04022c3a06ac60d05e100361538b690532104c2058805164a2df4006840123a60bdc03181b5020a2e4c5c586030b7a16d406a87c1099e2bdc5a5802f170a12a477183a90dd203b410c871705aa4504120402f83460d2429a802e801b2c941df8b3904ca04ac57b81a30bba031c1ce8b5b001a2e4c3e0818116960f743af89630da63f5c27688ab05ce213c0d9815f06660e4c5874181818e068c1748181084613b2006c2b71cf642c407c910d169603ec0c586fd00190e7659280c7026a0bcc8118b9316962e2c3818603073a21fc45183491fae108e2118b84873b128c09a8b930f8217740d1899b122223943fc85350ae22e1428185a50ab504ae5928f6d1f5e3bec7f4917f025602d40af86d3073a229c7eb439d8d622d2c3a0826b16b62c3c1c6839c85330a64153c24f06990a665b48299054e209c8e98b93056a2d6c17b8063036a062c5c584cd0b6a1de44d084cf119a24ec5a542b583222c3a14ccb69164a0efc5be8b3907d2099416b8827056a2d6c14c8b930c0605c438189a3134e009c45a885105763ff4695821485332da416b82b716960de417288eb115e232414c42b5964a0b5c13283e9077e04d41798b9316961f040b889a710a23ff40ef8af70bba031c15a4579965a1de459b43f395d61de457a42c985920fca2bacaad235e2cea289c5131559159e1fd822b071a04ec79045658d721bb439745618a1e3b82215c3a904e64522161c4010c121674161842b0399157e8b388010e5d15761ed912f02e600940e0455b8a1e2dca06ac35d0391034606880d488df07a45c585ff03de1bb435c881b221a1dbc88b86fd21621cbc041818b0a1a2dcc49d844f08de233a2aad21305c22e121adc42906b5154e1bc8aea8aa32bb45b28169168112e67728e2f09723baa2a7ced91dba12e471045479de638e425c8ef88a2f145c06080bf15c9145e54a80c7153113f605a80bf1f2a2be227bc5ff000513ae2a78b62899b13ac1a584cd16b513ae5c58295166d133614a8b2c88ab1ae41c982072085092688d896d22c907c61ed87c9080a183c06c90b1232639ec8a0843903e20924112858301f213f44014179a162132c73d8197004a05e41cf44538ba2480a11ec6350e1608f2212c45308aa1092263c82b0ad50e76118839c841b0c04106427b81f609ea253d0d9028a11f629785a888b311647a741df825618fc1f187c707fa12447d784c7034d036e26584cd0202077c25e80ef074e036c012822313111166253892284131af41c6872d0e5e1164374813b0f761d44104839c85e70f743af8963070e0bb437486e31e6a04ec27540d587be038406a82f281af0ff41ef80d683eb0f641fe838705da39648e6833122d645a4194813b03e903661ef80e101b10e5e1808815041b044c08a85b50dee0e5c3a887fb0e1601a2026c1ef0ec21bb435c8679009a083440d847d02f618e2273c60f080a456473d448d9036446c67c4449a21a1ea405043ff82a6010c28b81470dda1b9c391871704790d5630b89411222139c11b40d9a16239ec21c80d9037507960f2835487eb206c1ff42cf84e60b3a179d19103b606ec2da8173073e0f52119c105036a132c17b85b50b7e065c1bd822881ab03841ef91911e4606ec26585bb02e6035489d402d87261af40f18741005908461d983a9066507d61fa824283230e341158449002a06342468882830f413c8f5818681af09b406b82330dda06440ab918481af09b41fe83df1eba084406b81f507720b2c08482f282cb08ac27b8164892304141c443d58396436409e438987fa073c0e485b5071109161ea8491020a06d417b85b507123cec86c82451f89150e28885298ef2005a235c4910752100e08290a705ed0e2626584cd032e00947a1813d008606f21aec3e3104e45fc25482a1a0aa413c7d7424580f20e240a240dda28e055a02cc2f7036a1704082840123d221ec02c8f8f06ba091403c870d11f500c606e803116c614a40ec8aa4853b0efc1de8c02806300c406e8835000e018c55281d515e1037614e88050062100c23580dd0a5200d4150805081bb10c406e8b6c88d714a414e803123962014754840309dd0a76294846b03d20a72184ca9903b22c6a14ec60d006210040e78529006a150c20381d900a20c2414e45438802073c2a185470612060c2a7caa122c62daa2a3c611069a472c25f8eed132a242c36d9163206e031c54a454389aa060c58d4205840a0982294c60d036a00c228fc52f012a051a259c4b304d5146e2188b6c89b3150c85042a187c617cc7b690551f5e12a41504437886e20345dd44b78e1a46f2167c3fb203d08e611c82ce896310d456f44379762201c5d9438f87aa0e3c819802487131c7416742418286051402080f6806300c41c4824086af1b6c26c424189620d5c1208b3286af12c45c04241896200c421b8035154a2c7c0ea8af104820d5c5bf4437806204b401884b10c1a2dfc4038171133e))))) (q (q (q (ReplayFast.packedGroup 6 0x68c0d580b3093502ee54a81a30a6a180440487c111ca0c5c43f891d133e0c7c2ab834b153a1d040fa80ba818b03d428b81811c861b6c8b38e5a80cf169c01b8061106618242d180b9086a1754246804d0f8217944c3859d0c4203d428b832d0676322425185ff00ce003201bc5a71066167419681e50c12123423985a30a1a053c0a880c51012180401b8f9507be058405a80a902ca03f4251814b0af22cb459a8e8503cf093424440fd954e2a6c23f800c806f00dc251814b22c62c545908b1d11e210d42278fa31e0500de2ed8a99154e2a8c36d8eed086a00da062caaf17122ddc29a85ff03ce2ca47ca80c5016a03f400690570071079e25185db0f7e1b6c16e80c1227a235c48783a1115a10620a8c14f0c122e1c5ba8aad02a2079c59383df09fa02a40068b5d23e6241a0f3c7c109462dd422784350baa2ab40608575001a23c44838fa31a8202ca0f2c987049d060657281d3153105965518361166105465ca8485009904ae004853102560a542328b3316fe169c2ce8b6f16f6113c0a88413082220245c081ed00ee1ea476d41518b3a2dec2ff85a716de113c2d18b790a6a05445c08171133e26844c7884b1cde12242be857b168a2d540c5876f096905462d1859d0b4e20cc0f690b1054a07f403b84391e223c3c22284751e0504be13282d7201104ae00485310256261c4bc8609052a20cc2d3859d0b461594310855f03de172c0b2812f082620241e9856116ed04be29885a71066168c14a8151166a2cc421a812e82a314c441985a70b4615940f7859d0c1218840a8898712f20a542e58165078605c4381899f1346263c42687db0da6122c58684a30c02030c5778b71034614d418b415182a22dda0b2cb3b03022e1a095c0090a62182414a8465091e20cc2d385a30b3a18842e5812b082610440f282c102ca060459d41658f7e202457d8b2916ee2e3c0d186db018e128c287816483032e5457c8b75171a1f0430187030346128c0c041e58b3a14c42d185a703da39ec85882a50f52040421c80f7088a153a095c531091e182441986210b9616742d185a708ca0a5410081e5162a2cec59886db1dda084c09541e5894607943df81e715ca2ca45908b23034605c4301920c840314c4419859d0b46169c24781ed1cf642c415287a9020210e407b84450a8e103425c41e78db63bb44c68995133622a40b88fd7018e2bea0f2c3e917462e5457c8b270c061c0c0b881a304ca0b5c01389a3134e03ec45a885120ba0aec17283fd042a2d720c0c447018505962ff8fb682a30f4c097c50f1e0d04ae59a850f096104968c78eec823744e44ca40c5809a058459e40bb953e074c57540b9954e074c57940b38bfe3f2204bcaf903a62ab2033c5350c49013655781d315f500362ea84a30a1e11e2004c009106a40ec587400996fa2da40068b9100120d34555804d16b60f9c0339163164a12345c98097081a0b6c08d8b39161e10041058319169608b48cd82e917161bf43bc834b1ed2268410d88cd06a1025e8b18b2516d22d6c04b8b4b0416049204bc3e707860de404b8415170a23ac2cd899b238d019e404848d172501365558b69091a2e4c404916302562c92004cb7d001a2e445b480bb009a104c206840901662d6c05c8b9300122ce4136840105ee018c082818b1716133416587791342086c8c5400981662d6c1e185db0f7e28040b88b0f133e26844d18881131e2334426920323021b4c3a0857716960ba47378745170a484c25186030e062bdc0d188e110c20aac15482690d9e142c1a784bb00ce05442b981b3001214ea05ccb5b16d2128c587846f04922d2a059d023099602e45c980c5167209b417b81b5020a045c0cb85bf01be0714059813d0e2e3acc11140c5971617fc25185db0f7e03140b8870315ee267c4d181a3109a238429a8b85018616945b940c38bfe128c28781e68173132c1fe8e7b0c1e42c408081970446037c587809104020c840a3829f0e2e1f8a026c0bb16fa00345c885db16d202e45ad804d172620240978b4b0186267c4c7920323021b4c3a08577161d04be40483e707860de420a88eb1336030e1a58b8b00c605c459c404d96b604bc5b484a3009a11bc5a540b9801a2e445be80bb025e2bdc5b49023171645545c980b9056a2ce205cc80907d617fc25181a30786176c3df8a010e0605c44cf89a3134e22044c788e1109a214490191810a7214dc20a86d90daa1d040fa8b4b061606cc06180b909761094281412f96d2484c0ed80d1170a16d45a581b5167203145ad8f4710122e4c0f480d8818b03445a59155172620242aa40bb96d200345c883c316fa176c59286db0176104c16b87db16722c3c4c68063036a083c082899b0bee2e4c0b284cc81771b6c5b483c30bb602ec59c8063036a083c2fb8b9307d620243ed898d132a266c45484cd0fee124437e8af701da031c27840bb8db62da41e185db01762e4c4048120817709945b483e90db60f0c2ed8e7b216203ec08181010316128c40d80f9221a1bf43b782bd116222cc452898f126e23347eb828924061f7405a80c7018a02ec208866515ee12f48aa8365170a2d6c0a4874303c9048602987da801b2df400686f102420d34555841d1f5e3bec21d8b93100a04bc0b1842f024904be3788efb100a10745c9812b81ae04961b08b3882431bc45b4894915ee) (ReplayFast.packedGroup 6 0x11840b981d715cd05ce01681ed02e505e60bc81f083e7075c57c41ed83c200c48aa81ef103607c4886845503c7075c57141e18a5607bc40d86b90dd61cba0b9c17322ea078440581e283d7075c57d41e183c2078e0eb917f15f507860eb809722fa209c8bf875f0062258c5728aeb15ea1b4c1df82d704ca0d2c01c899f15c60ddc45286bd10920a220b9c02d080e05cc0f0880b01a2075c21b41e183ae05cc01681e103ae05cc016816f01a205c44cf898f08a6078c36987410aee2b8a0f0c0d115f505ce0168173101606764068b9482e7075c0b98b29172a2bec2308087170105ce0eb85fd02de17440b98ae508c2129458f41738ba217f41df82d704ca05cc018819d226e05c4381899f134226944d38027131e212c48688511dda3ff45bd8b7906ee14d430b84f304ea15ec0c583470ede090c5aa419d83ae0b8c578417388c2099416b83bf0ba217f40eb81710e0626844d289a7004e212c486885101f63ff41bb817315ea185c28a84f315de1694579853504ea15ec0c5876f04860fca0b9c52b0c1a072c0cc819d0052050a0b7c5fd15f20f6c89b9103189212945bf40b78ef20d2c1269128805b101c01681d900a207848bf8aac805b18442e8880d005a07640f09023153602dc8aa85f9155e05bc286845a82df076454d880d032a263c0b9816f03c505ce3089023016e07642038051226e2a9c29a82ed070e0f6c54d83fd078620342e888a5123e263c22981e30e8207d472c83310612057c19481f304ca1b6c2ac8287154a10cc05a85f104ee13820b7c74103ea0792016c02d03b22a7a016c48d03c2101c0ec805115362abc1ed802d06ee103454b86bd03d6098c132830903fe141414d816f02e60d120f5c3e7101a44dc553861103d602dc1a587791342268c42588b522520d0c8bd41eb8bfa00c43068221033a13040e5402d880e01440ec880d0c2207ac01a80b70696267c4c7802d152d07ae203880d0612079e14b82e483cb0b6c75241e183b22a720dbc52b01ca1bcc1a08372809341ac024826683632d6c5c98779171504ee3e4840501f2443473d813b216106360a2813d0a5603da0b0c5df0f7e0f1406381611dda26344cb865d109e0bfa0c0c2e907da47fc274416d8a56038c0a1415185d20f14476815111860c3a0b2c3f7106a0edc23541618db6031c1468eec82a31efc47588ed0cba263c13e414f8da63d22032c49700c9052e1fe833c8277160c183405580aa0daa030c43920d500de030924b006d0186030917d006d04ae2978144822308947d740a9878a099405440f58bde209c37785990ea23c4c1d286f5060206dc8d0806880c304b45928b4b16d2018407a8b5b104e0ba41f383c5006e2bdc2f786ef0dea494408881a30b3207bc5c28b390e822e4c0b4826504d61f0446f40f38dc61ba4079849909b1018608e806081eb218c07a4111904e17bc377852b0dea12542cc40bd8a5602f207ec82707f63b8c25486e30dd20cfc1d4813b0a7e0862006c815060208f400640f581ea2c3a025c22b020a0acc26582f7031a065c139802b012204f40a2804b20bd03d641382090a56018205cc029017102f61fe84cb039202f40a140c58a4a4872060c45d133d02fe1fe8258817b065c01440bb8ace01a205cc4e309ca1104256802a8167133c2da81b481531c0c20f40a784ca0b5c46388c3115223b414582eb05c9025e41382f2801b0c0440a838101121ba400680f2807b0f0c1bc82b91b8100e61f588ee80233de41a9400d83d606c2004c009001a00dc2ce85a3107200445528b7b16f214d41be8af106ea0c9458f8b7f017a15ac5a28749063e249421e40119072101c00887cf007a0df41cc837501f6025c5538b21227a241c48885a70ad600e4053409786ea496c0c5839901f61f3c41c80970b4e15ac053851d22dd025e54a8a99133215ac54e401190720df400887c1064a000c30083750ad6025a008c325155a2e5457c87c909920fe430391df00ae078405f925b0022457427385132282323c18984f7012d029e58e8b7515de2dc44cc8b42812f2e345938af9170e00bc5a64037801a002441c80a10a620dd414a84650f721ea4164400d801200dc030859d091a2db43e08aa116c60cb43008097130e2dac2ed85a70b462d845b2851d0a6a10d4251800d08da2bb2006cf9502c202d4597800d20ae47ba04bc32d15422d8c58d80c1012e2dac36d85a70b462d845b2816d120e243c48888ad05b22cbc18280fb0071025e5508b63163603042468b6d065a18042f2882d235e2cbc304848508020c14833862101ea00440e680fb16c2029c0c5844f0072392c72789150fd6019e425858080c300242ce803700122d8c2478aed00c22dac3df85dd03462d9c14a8b2f00ce2db430085a70b462d845b2853509461c0c18b89130185019e0f68eb721621dbc2f0818b094617fc0888b6480c314c44c38463102e2c6c2fb860516da2d9c3e08ecf0b462d040178b64809b25d42b18598806f00240958037154a074c578848d170212145bf88090b4e168c2ce8b6f16f20cb402683df02c202a45998b5503ce05c2026c48d17022a9458f900d16660b0c0c88b08806f169c01b806100ce025c026859d0659013641985a70c12168c05c8435091a013440480c50baa128c227850f0166074c0a58ae708020c1425581cc816714d43e08a950176)) (q (ReplayFast.packedGroup 6 0xbbc5ac82650db60b5c01e419383262e0459480871729064e11281930c2d090e12181af04a5096e288823884b314445994253a426039e12681d701cd09362888af08487484c0d78075807e00c403a81d716da406422d8b2e80eb00fc57d807515cd045628885151889034e1f0882722ea1bc406981150dee468c397858923ae1ac413840a389ae30841f68c2e800b028c2068004847f25944cf41fd8bf607f211ec03116cd02e62f480b8809b17ac02642158bae0b3200cc019042908e60188b7a82f314ac0bc4207840e0022052c0a5001108ce3c184d8844b14f4004421985f200b210ac02106f5080611f83e7249907f628a81f883a337ec1868e5082cf0ba41bc8166835733640d58c9e82ff068c05440af877a02ba053c26505ae0ef41bc80a705ca09ac4768741114a45dc21d417d87d20fac5d341098a22128c30b89411222249c28384c5225102ee16b80af86f200e204bc3e5103604ea00bc2d71e8d002e11e800b00a201f418482070bf6005c24084eb03b22a942d58aac802f08f4005807d00620cb417c802d0612014489b801703b2025c05d84ea802f08f4005807d00620cb417c802d0bf6081c1848051226e2a9c5528aaf0b56005c556877901762a7a03ec051226e0be4016817d02fe0744782860f003604247f7832d0736062c03e809795422db45a8824316c901f60ec8aa703fa2aba020c1d7049a01f457d400b85f200b40da85b5020a0bdc00580310c2201041ed91370466129c0df404185f200b40058031047a010404b80af033b075c5b18b1b16d6031c1ab819c815f0be40168031008206445714041820a0bdc200843922820634120806d21b214bc10c400b85f200b403182f7020a14ac0a2806d0286010410085a5001602bc04e420188c20be40168063036a16fc17b852b020a02f40a290d9028610040ff85b50472025420182010752085419b90bf044908e617c802d05ee04140a2806d028601042008219813a0e4c25b82190423084411c424d83ae0fcc57d42499e5a091e257915a832725044a1899b131e0d2c0c942438a3214a20d6c357035908f61e882f907224094016423b80e6470211ccdc30596109c1238755066908ae3f0872308bd08a65c6880d16cd070e5c7880b16cd06761378b6281771d7c21d83dd07f60bb41c38331218a19c40e1838705da1d7c1ee80bb11d1064e5aa8b191dda2d720bfc5f120d208a20bbc431033a2db2005c4010ec60e4c1c381050b3605fc295800b226e429c8a0921b21b20632057c105096e1af40c88763080245040ff80af059601e40d08177226e0ce419a8247031902be3b183a9015e0ccc29f90d90326097a01fc5d30b9e2bc2005c5e9062a0c8c01f8e9f001615b20bfc5e9088205fc21c91c30ad9089674f84de843b14445c040b3904e02ca10cc7610eaa063c0ab80ec842b1d843aa87ad0f62055c39642139ece01f2035c06b2389080685383a9040108160488204841b3b2c19a41f183e22db206ec40104da2ed41ec80dd022d08263868238840f146427f40af876602bc0c742018872418c0ffc3b30851007e082840104da0f6408b80e5228e007a062c07b01890746200823b1e0a07ec3eb81d0837708940dd41fd816e2a7a0fac5d10ba62be2034ce6700d1032e2fe851508b500ce1a587791342212c065402ba3ea00aa016c033005a39e4595402d806600b45974067922a113c033417b9046183c88680a10a5603c641f870b10461d943d380f082eb14ac0bd41738a5606dc1b9825119f905be06d849702ea07248c6813e81a349142288b9c808b096c0229172806700b40198b4101a20e5458040d1806600b48258b40818b01dc0a6880280670314016803303de455440d910d08aa2c12057c2070ed500ae057802a8197174c0d18535002e08742bd40c5805a03140658e7915da2db40b98aed08c22d8c5b680d11636021c8bf816e8197031401680cb100a15ac01680c501962bb45b68173a2fe10c2065ce7915da2db455084fb15423c948068b1a818b00b40d185d3018a20140b987690196133c4b185ef0da600c45b1901916ce2db45b291750a6a1f0458d80c70a220da20b9c8050ad6146a062c5d3005a17ec06284c716da05c44d2890d22fa05ca062c5fb0ba600b473c8b6d02e2269448680c502e739cc5b140c5805a05cc73c8b6b079e174c5b68171133e263c3ec87410fb61b4c0628b1b0aee2c12062c171134a24344d188b50e060fc42fd826503ea14545b08b050726025406286bf01f6086c15f41f58ba6185a0f8c34b16a105ce01681d51cf22a82016c02d02e62caa0bdc0e3019205ec0f6c043028d049e1f2813a813300a404c402d82e600b409381ed00622d145a485f9222e455437e8511094607c40eb8ae883e30fa406c8e7b162e03ec16b847a83db049c0f0802c824f05cc01681d703da00c45a78ae9168a2d244058127169a252420781df168e150c59f41279016042c0b8870301f6267c4d1898f109a3bb40618b17168614bc09341ed83ae05cc0f6880b101a2ea408e8c2a83db075c0b9802d03da3ec457441ed87d22d3c5748b4d1e4a038c2f881710e062c5c4cf89a305ae09944c788b5057a114c07d86d30a563784158417981ca1bcc917837282e705cc01681ed0062075c0f8817915cd07c65738b33167a202c068917f162a021c59d41ed805a) (ReplayFast.packedGroup 6 0x3c5c92781f50a5617e42b7821d005a083c02c81b5020a0bdc0058b170b6a16fc0a28143017a10e40d08b4f15d22d341e69153016a2cfc0a4808f069600cc4cf8881131e06cc01d80d0804f0034295802d020a05b40a1805701ca002a008c00d0a56004441a80a1004e20d430780f12219009e00882f9001a012478b883501420e2c82681651f022bfc57e8b0302fe2b8a008c2f9001a004407a881b008205d40934011801a00440138043820a05b2013c00d002214ac006910307520e94064815f1e4a038c2fc856f004e017c03a8f93039204fc86c8043044501d607d849716422d9459a812f1711009e7d88f250192038c5ca8b2716d62cec07b812f01b603ec8348235017d004617c800d0a5615bc03a82fd00221efc0138401020a06d417b8143017a17040c581ff01ca0f941dc8263010a068c0eb8b6d16a207c417483ef11cd02165768afb02ce2baa013c07500220bf40fa82f90bf208e4042806d004e021c0d181d716da2d4406081f0810f2bb457d80bb15d5009e13287bf001a02f407d80870346075c5b683f102e21c0c013408795da04bc57d4085801a14ac07286f306e606dc07581731eca051c0a1851f1bc20954885839f09a603ec0e688d91f9a065c37e84a1010e075c5b68f3f01460212043caed15f62bbc0be80858a2a1b3a03ac00d0a561bbc4138017a346005a013c027133e2184440898f0fb61f6414283028093039437981731d41010629580e50de60dcc0db84dd028d00f640d856503dd005e57181d71609004657c81d716d500360068183001a00f40168011002e02a40c94017835e00360068031002e083c0da810505ee16d42fb818b00820e240ed84390016413c7d7808500622d1c5a48b4f016e2cfa020c1b50bee083c05280310032039c30b89411286266c44080490016015c03a80410096078a03acb6515da0d2458d4017801a00b403a8087090208640188089002e2c8c59b8b67171a2e0c16b8f4722aa2d6200bc0310432022473d80fb0902455488b86fd018a025c5bc8b7f16c62d5400b8b1e812f42c40c58e7b01f617ec05280ef02122e1a044ce7b020642c41d180e107be03641ff904e810f00b404b8031010e2cdc5c68b8305c22e3a043c02d012e17ec05380df01f60e24042818b055e072c0e480b50b6a0e9404381bf02be03dc1e4805f171202245b240f784a62e5206fc5fb01be2ccc5c08b63025e2c7a06fc5fb01be03be28881f90b562c82053c21900620e8c07081db02be16d405383d501f603bc5bc805f16fd03be06f805f1712042c59a40df9676042c5ca40a78c220ff40e6904f013b010c23e8146812f3db47d78949016a057c0ef8fe10da6025c04e85fb014a07da04ec511012f2ccc5b18b55014e2c7a044cb2101762d5a03ac0751cf603ec00c803100c217e405280e706a901d60738074810f2ccc59e8b3b035a2c52036cb1b03ae2b92030cb6703ae2bd200ccaf103ae2d8a006c00d003200f602c8031048a0bdc08283b7087245040c6824100da14bc826809c80330034107800d006206d4200810505ee16d42df85f7031600f4909913701b600640ff8061010a2d345a28b4f16922c5c0928b3e810b00c4044808516f62e045b1816716a902160188085010d02265ae8b9516d6059c5c6408796522c8c58d8167163101861f18faf218a4364077814504120224115403d807a01240ce8af115ca021c57c404985ee062c0da85f7020a100413680dd022e0b2c37e821b00f201240cb80570062025c0eb8b6d047a2d443bc8060812f2bec57583f300c30ba41ac404981be071409e852f0e2e0a4414f403d85ee04142008031007a0124005805795d2075c5a040498062100408282f7007a06d42da85bd05f2012402b8439228209040c6875d1dc6124c2b64057820a03f201ec26d05060d6a006c02d007a0034008c82301420ddc02b88190282086401891a91cf642c407c910d12da018421c80fb0202062c37e876f01ee031409b87bf00222c7c5788b5503460602008c0970346004413280c702c2387c1568e2e80232c6411b82e907da004204bc09715c904de5938b5d15f2068c0d58180818b2ccc59d8b15012f08dc7cf8eec801b00f4016800d0062020e2f687c92162036c73d860f080a4504081842d097a0a0488b400d843200c473d90b101f604040c5800d047203140eb8083012d03161218af0810700c485880c51cf607bc40d86ed0d7215940418139026e2d84113829e8487183c57683e9222e0fd440d86fd15d6443411b837905d21dbc008423995ce075c597400d880a183c3e485eb001a0c04257842c807b090c01e82390a1a02a41c7821d820643e40368144815300b41268259043a068c12d8511163e02a41db8b54847300f40c1803d0486064e0c98213a09a2c4a0c9c12d0062084c57a8b23171a064c11c4213805a084c5998b1f15e20f1413281a30e060edc20f8b54842704b410985fb007e116a109cae716762c540c9c0c7035900f6121802d0326039c20780db043a096401e850d0426094c28882df0792099c58f4193848601d401685fb01b6103c0c9803c842700f410c821316662c7c5b1829d04cf02ec5aa4213807a084c12981710216267c07d898f028a3bb42684253964e2d745b58225877e02ea109c031165e2cec58a857904263bb201ec031166e2d9c5918b8d0472))) (q (q (ReplayFast.packedGroup 6 0x474416382a08077005c203811f00a1005e0248017004e005c0268048802f01848268aff000e01240068061209a14ac10e803b0022015c02083cf0ba62c3402d8017020206640998029028e01d4035406180ae00ec0d48219000e012400680410f7e068c597801107e201848118b5100e2020c0ca40718a560394379910b028603ac08080d480af00641098b6c809300ec0d48051106a40ec27a4041807606a4003804100220124200806300c23e0c5c640498076001c020800d0022068c00c8219005a015c024924f172a2cec5c6808f164d015e01d81a9005a0f1c10c80070082003400881a300322dac5978b6d00c20fc43e0902302e22d444cf82e910c2020c131837e808306a425f81a900a20fdc1eb882b08360e5427a403b8076010402b807f004e01c203fca95106a40ec71340758da60482038c019000e2b9c57d802d00e2004457a8171133e263c737859b15e501c65738a9500322bec003883523d2403426a405795da010602081dd008200ec003804d00ae01f404b8b4100e2033c306822d11e203a425e8b650b3e07f45b04071800e01040268aa10a3200642fd803b0ba2185c4a0899b03e206445824057808201345508519080200ec3e78031010a08f41ef80d704da082c5a0808916ca40cc890839b034207ec8db404d800e018c0088b668083060c03a800700820034016803b002201fc597404180821464550404180ea17f4597803b0ba2001c22d403b80e200ec0868041097e01c401d80410c2204b43f240418082060c5b54041821a010408e8faf021a0134597824f0be6048c06b8163085d013602b804d16c5015e08680071e4a4034184404d800e0d8201dc04d0076015c5d8403b809a001c01d924f001a2a5201dc04d000e2acc01d800c809b060c051800715a60034008852b2206038c0648c3d074a0194834804c814700cc0208033154101c600c807115f6043400c8b95008201d600c8b6c80e3006405180750146006401980711765007e003801f043101c600c803307ee01c45cd40a380322aba03acc4300ea2eea050c0631691025e08387d6807f209c01f4015871a005426183708127103c553408f82e2408c4cf845d16b90166032805880ff2d9c0b88065133e01fc5b2408780ca14ac02c4019810e00640038051002207a403040898bf2001c0fc4087800e12340ba800c810b001c27583088067001c0194077800e00440068239166e0324811815f04d62cb203ac0071e2e0032033c5a515450066003848d02f60032003c019000e20140338075007e05da03ac18300cd00fe01f810e80cf001c0288067000e20148f484d480cf019c8e5801900ea001c03b81d509b62bc48d78ae680ef001c402903b152d01d6033924f000e0142033c019000e13ba020c0cd007f00840d34019800e123200bc3f70655001e00b80070062493c00c4007802e001c402903b1619005e033803f100a0104018852b002e05da033c0410062038c29580650d5e41a488183a5009b07b406a4041800e070c01fc007100a010401f848100c1010640280ff000e08a201fc2f505a60eb41d2823301e616b41e5402f874e3bd2003c007025a001c00cc8052076112428040078082001c17c80b30059001e017880b0032001c0f5402f808200640038805005e49440988ee309522d8c36983a915da2db458d80c7007e14bc38b8b61206e241c48880ed01861c0c597403f808200bc928813100322db43e08ee30da6001c5768b631636031c0d18b41100a12a41dd803f0eba17ac2fc8615094640dc46b890f0a66221c0d9815f0ada169402688db03a2024a017c019008202142978067000e061440286150aa2332c01780178dde005a017c5f916c62bb45a08b65005e2c6a033c2fb01a501060bb8019800e201400c804123a60e5c07a813503ae00b42fc8ae7049a2b941f482d700ed010600c8007101a07ca00cc00715da00643e787e90bf215bc40282b723a60e5c07a827f101e2d8c0c289a913ca2d940168b1b00ea07bc0b4802f0ca61ae43e187c5199e331c34084428033022410c8087000e17e440281271cf642c488680f90082169407d818b0ede1bf400c8b6100ce08da044c8050e1d021e2b78007100a08643e48611024e39ec307910d01f2010408080b10e0e17d413c824880ef42c40c58e7b01f603e437e910d0ede01dc49d8b9f17562e9413284a3010d01de46788d1109a24bc2bf407580ee4432003c075025a01d4402815d011217cc0898efb0da63fa43a08007005a025c4058b8103be023c5af409780ea20140ae8faf02be3db405a8efb0da63fa43a08b630b9e103c22c8b64811f3ebc0af8f6d016a12ca044c075100a0622043c0f91cf61bf413d40858ade18442d4407580ea2014754817680eb05d403a4083965e2d049088b1a80eb001c10c81410ade201404191170c1e1014858910d1cf6022437e919303160d943b780fb016204ec13c81b900ea021428f880d1621021640685f9010901d603a851f1609021608a840b082602142278581201e1422042cc451846303c251847a80eb0b7c2fc8075125a213411b8509089e30ca03ac5f90b0244a42278c34800f2014003820f05ee0d740bb401f801a007c0054059a2060e9406480e302dd015e8268b98807714ac5d886ef104e468c5cb40339f620032013d04d02c900460068011004e) (ReplayFast.packedGroup 6 0x1c42d440b79e4a0022055c0710a59005e00b8064811b024c046401d803a0122049c00903c21232046c08d00a218240498008811b20cc028408380a20694004407b80663bda03cd04d007501c6291800880d304340448008807f25d401f406388420a8c0a2405d8c06017200fc171003d017e08d87da809700dc02484cb0bbe01dc028800902e214ac11f80b88037006c03c40478b22056a000c3ab000101062698042807f010c0b5872c805700dc0154033889e00fa013cfa3029a46747c6401780ae0de40304005804e012c06e8063020a0bdc02091410872005c02f80410802041417b80630096011c01981cf0b8216d423083db225e44dc2ae83b921b20b1403d823b028a1c6c2978005007d017e14a8064802f063486c801680830414020404b820a010417b818b00c6041473d829501620184032805100ae016c40481668067017c03182f7052a01a40258105031639ec0388033028a01d6295800880e30184032805100ae059c02d405f872601a2020c0bd001100ce14a8037080204140e785b505ee018c73d804b0726092c05890d9056604a437e8263075209b40df80410066068c02f80679012014202fc05f00ce007c20f8070802f04142008069072612dc6e180170eaa0842034c2950075011e17681fe8087127c023803e80571f3c05882ed07ba1f1c01582cf070e066c08881c7069900ae1fe82ed00621f1c01583830fca3ebc193808280570ff40159055008500ae3e383dd22760ff401581cf039216d411180ab0382010e03a834c80574864015403f8086085c004401d803a1f3c03480b6803b002401f88270dde007439240818f9e01a423280b080d302ec7f08863011a020200ec6b10d7200fc413801d1e261d441d48068811b00fc41380bf0e4d00fe3e7808d0162218c01f408d811a1c4c05fc7af08ad023604688270e5e02ee3778008811b1f3c04680b78162027e2938008811b027c3a8875b0e2e209c8d287c7016e17947bf83a7074a167430c879d0f660db41b7808d0d9a1cda05bc0370e2e3f84431834c813f1c5c7f0882724a6115c040c037069901e601083db044248fc0dd407587ae3e2a020c3c3079a010201cc031069a01d420080650786020400480570c1e18341108f0500a2016c00d8809073600e48c6807906ee47dc01d407580ea0022039d0b100e639ea03ac34d00ea0224834809f00ca0144059c809011d02c60548049002b00248be8009249e0194086801505ba022403e40158012493c032806100ae1bbc058804d02ba10ec402874123560052058c009249e074c03240a98092029e01b8030807f00dc1a68037007d0296051860d039606640128257027a024409940a38c1a040c8c140a18122046204dc6c721021c4204bc25d04c20d8c8834019803200b41f8801e80330fac1f48018810304341a68097001101d689b834c806700cc03a40478136080c02380808137080c04d847708d2375a04dcdd108e23bfa04bd1930441024e2f1849c80030ed4000832e811f01dc028900d00f90226792834c810f025409540858cd219bc397403587863622019c035101200ca041c43b07c60a4c7b64007800e06c201bc007006d0026003800880ff001c618407d800e2c9203bc007167101d60038bb680e3001c616406d800e2e12033c007187501960038b6880c3001c5a5405f800e30a202dc0071715015e0038b5a80a3001c5c9404d800e2bda024c0071721010e0038b728083001c604403b800e2c3a01ac007175d00ce0038bb88063001c555402d800e307a00fc007188100660038c26802f055c0c782d0802b0ef4100401190120d2a006c2dd0792105404d85af02a1002e1328416800f001c00b81d70016004400a801915ea018c5738297002e075c00c800b00222bd40318ae7003e2ba48118553000e003420382e500e201b200cc011000e002c0068461003202840164019800e002c00680430062001c005800d0066021c003800b001a17c479280e3002a17f40088017166a2e0c590860d003100ce00a800b002e101c0038e6f0e9226344c9899b118a05c403b4031800e002c00685f11e4a038c01980150bfa004400b8b8d164e018c3068b3b00330ac407d812e802b0044003800b001a005c0eb801915f62e3c0198461019201948118b95169e057c5c48b5f08ce0852008c0070022002e00b81d9080e001c028800b019e00c4811860d00fa2a7c54e8379002a2a6c116809711e203a482a86af097a2ab40af8215154d005600b81d9000e101c028800b019e00c403e8a9d20462a7c1bc8035061200640f38aae8017005c0ec8019155e17f4003803b00162a740208aad0ba2005455385a51546145430b89410092266c0c8821f153d012600b81d9152d005600b840703b2002c54e8041155a00ec00c8aaf0bfa01440038e6f00be02244c6815f040e266c35780e91d0a087c3b78a9f002a2a5a005c0170076101c02880070416002a020c017080e01440ec809305f2005c203805107c617cc7d787c7007610042a491fd02aa3eac217811d085500ee00b81d9153600ec55685d100822a9c00b81d900322abc00380cb00cd010600b81d9153600ec556802d00322abc00382e08077005c01683bd03b22a6c10c8019155e17f42038051000e3db41f180b500760c240f280bb04ca2a7c1fe8171025e267c07d88a50392)) (q (ReplayFast.packedGroup 5 0x1af40008043089616a48d187290f6e0d7c35f400d8076000c01886bd00ea0004002859b0b3e006c006825f04c20d9c020401b8b3e166c00180310146183401d86bd209a003c03a800101620014048801b01f604041cf80d5026615141d2801d1d92260c369872d100a1edc00487ab220605e402690b3131a266c00a800b80ee020c005807c803b14842ca878d0a59006e00180310146183401d8075014e050c0e581cf014a066409983b1005202b42a6400f800600c473d8101080a000401d807500360354050800e803701e400180311cf604048588073080a00dc3e4803b00ea000405381a102b215040a9803d103607bc88b8583234602143368dc3077211341f24015800600c4002801f0059003e002896d1cf642c408081330b1e0a3c243400d8d7a01d40a281470f6e00fc8d1400380f2000400a809300a202c402b810d00ca0034404806900fa0b7401c8061015e166c0014001a2aa0edc007834d01020124000801380ca20240414001801e01341a680810092177c1e780050002012c041800900ee05c401080130a82065c295899f029633dc440898f0b7e057c0d9814f2165003e00080db013e060c018819100ca0024028801d1e4a02ca000c3b700ca00ac0238067001a0014000802b008e0144036807705c20182000c02b0036013402381c7001a008c00284cb070e00040cb806500ce02340048077013214ac05e8053073e42cc369806a8003071c011800d000a00bc176801b07fa46547318055087e1a7c00791cf000213e4012879b041900be1fe806e8047408c1c283fd004646541188e63001a001435e8025808e16a43d080aa804700340cf80230202021c2d44023870a088c35e820480370ff404f8183001a0e2426581010036157411781970045006e04f838d030600342659023013e006c0cb80250a3e16a200dc183001a132c1fe81cd0b7a16d400d81bd19ee009200dc183001a027c811801b012a16a200dc09f03061af4006801b20460e2400283fd005e097c0098569030e025c46d8071008500be0c1800d07fa07342da84cb0712001404f8025073e0704027802f0d7a025a015c0a9021a0edc006401b8712040407081db074616d404e400b85ae017400588052359003600d806100ca00340188047069a027c0048051003a02244048191011d003600d80470162019403f801700620d3405b805100da015c03e88090e92003200dc34d00ca00c404f802b00123c94024906900fa006c11782dd0071011e24680379cf6040440d910d2162011c07c8707006e183c3e480b903c2091a04fc0bb013e00ea05dc483007502e60ba8008813b408c04e814a80e3) (q (ReplayFast.packedGroup 4 0x413400c806500ee0b5c01a40158076000c01880750029004601d800b000e000c01886bd001e01d400280a700b2484c008809b002b1edc8d140118f6e1cb2005c003006200ec00d808b0d7a01d40008005014e3e5c35687290016013402c92132101002e01d800300621af403a87290da61cb4402800d209a003c00080b1216626344cd801500ae020c008805a800f00ec00180310d7a41340078075000202c400280070da6005c02683cf0bbe00748b2800b028602d40328077010601f4404805e80171d8c005401d80761af402286f30011005e89b92130089001e01d8003006201d48d18805002e050c003800d000600c401d904d001e0004002806500ee015c041805b00c2002411280e500f9001e01d9165000600c401d80750d7a1ca4006904d001e0004002864700ca000c018803b00360254006800f0002001403b805b000e01f401982d71dd1005e0018031007601d435e8729001a003c00080050c8e005c3b1801c802f000c018803b00360254006904d001e000400b805b000e01ea00ec03b22ca002e001803101f600ec35e904d001e001400580648037003401d800300621af403a8001000a051c0a28103003a010c00d85a512ea468c39487b70a95007635e8367004e097c12e83930639006e001803100ea05140a3800d0076) (ReplayFast.packedGroup 2 0x2410b803b000600c4006801b012a001400085a8800b000c018803b00360254006807500c50006005801b000600c401d800706ee094400880150da6000403e837300110006026803b209a001400780030062000400980b0800b000c01880010162177c00780050076)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33396 : (runProg 6 (evenMask 217) (s33396,get4 s33396 0) p33396).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [12] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6199 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6203 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6211 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [12] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h20 h39 h76 h79 h80 h88 h103 h108 h120 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s33396 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3261,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z921,(R (R Z4101 u12 12) u76 76),Z921,Z921⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5421,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u45 Z2394 45),Z6923,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z3452,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1107,Z4655,Z1107,Z1107⟩,⟨Z1848,Z6040,Z1848,Z1848⟩,⟨(R u49 Z2578 49),(R Z7237 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3647,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1316,(R (R (R Z4939 u12 12) u20 20) u76 76),Z1316,Z1316⟩,⟨(R u39 Z1996 39),(R Z6401 u88 88),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u39 Z2803 39),Z7739,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R Z506 u76 76),Z3855,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R Z5028 u12 12) u76 76),(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨(R Z2214 u44 44),Z6672,(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u124 Z3026 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u120 Z3298 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z957 u20 20),Z4156,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5541,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R Z2485 u80 80),(R Z6971 u88 88),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z193 u76 76),Z3506,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R Z1145 u88 88),(R (R Z4740 u12 12) u76 76),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1871,Z6100,Z1871,Z1871⟩,⟨(R u113 Z2617 113),(R Z7504 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3710,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1345,(R (R Z4959 u12 12) u76 76),Z1345,Z1345⟩,⟨Z2048,(R Z6472 u88 88),Z2048,Z2048⟩,⟨(R u120 Z2878 120),Z7848,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z562 u76 76),Z3883,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1480 29),Z5092,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u108 Z2279 108),Z6720,(R u108 Z2279 108),(R u108 Z2279 108)⟩,(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3320,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z986,(R Z4309 u20 20),Z986,Z986⟩,⟨Z1756,Z5746,Z1756,Z1756⟩,⟨(R u113 Z2512 113),Z6996,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z263,Z3563,Z263,Z263⟩,⟨Z1187,(R Z4798 u20 20),Z1187,Z1187⟩,⟨Z1945,(R Z6188 u88 88),Z1945,Z1945⟩,⟨Z2681,Z7541,Z2681,Z2681⟩⟩,⟨⟨(R Z402 u88 88),Z3758,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1367,(R (R Z4980 u12 12) u76 76),Z1367,Z1367⟩,⟨(R u109 Z2116 109),Z6533,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2946⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4027,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u29 Z1503 29),(R Z5325 u20 20),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2320 109),(R Z6820 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3366,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1041 u88 88),Z4549,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1814 u103 103),Z5964,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2529 49),Z7054,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z287,Z3593,Z287,Z287⟩,⟨(R (R Z1224 u20 20) u56 56),Z4903,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z1972,Z6252,Z1972,Z1972⟩,⟨(R Z2757 u56 56),(R Z7644 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z465,Z3803,Z465,Z465⟩,⟨Z1394,(R (R Z5002 u12 12) u76 76),Z1394,Z1394⟩,⟨(R u108 Z2173 108),Z6592,(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R u124 Z2987 124)⟩,⟨⟨Z830,(R (R Z4075 u12 12) u76 76),Z830,Z830⟩,⟨(R u93 Z1535 93),(R Z5368 u20 20),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2356 109),Z6876,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3206⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3268,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z925,(R (R Z4114 u12 12) u76 76),Z925,Z925⟩,⟨(R u16 Z1614 16),Z5459,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u109 (R u79 Z2412 79) 109),Z6949,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3469,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1117,Z4692,Z1117,Z1117⟩,⟨(R u108 Z1852 108),Z6061,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2589 49),Z7307,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3672,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1322,(R (R (R Z4943 u12 12) u20 20) u76 76),Z1322,Z1322⟩,⟨(R u39 Z2002 39),Z6416,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u120 Z2817 120),Z7758,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z511 u76 76),Z3866,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1444,(R (R Z5041 u12 12) u76 76),Z1444,Z1444⟩,⟨(R u108 Z2222 108),Z6683,(R u108 Z2222 108),(R u108 Z2222 108)⟩,(R u124 Z3031 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u124 Z3302 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z962,Z4188,Z962,Z962⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5603,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2494 49),(R Z6976 u88 88),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3531,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1149,(R (R Z4745 u12 12) u76 76),Z1149,Z1149⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6120,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R (R Z2651 u20 20) u56 56),Z7516,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u16 Z368 16),Z3718,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1350,(R (R Z4965 u12 12) u76 76),Z1350,Z1350⟩,⟨Z2071,(R Z6488 u88 88),Z2071,Z2071⟩,(R u120 (R Z2889 u88 88) 120)⟩,⟨⟨Z671,Z3888,Z671,Z671⟩,⟨(R u93 Z1486 93),Z5126,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u108 (R Z2290 u76 76) 108),Z6725,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3327,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1019,Z4332,Z1019,Z1019⟩,⟨Z1762,Z5800,Z1762,Z1762⟩,⟨(R u113 Z2516 113),Z7004,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z268,Z3572,Z268,Z268⟩,⟨Z1194,Z4816,Z1194,Z1194⟩,⟨Z1950,Z6200,Z1950,Z1950⟩,⟨(R u113 Z2713 113),Z7545,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z406,Z3762,Z406,Z406⟩,⟨Z1374,(R (R Z4985 u12 12) u76 76),Z1374,Z1374⟩,⟨Z2136,Z6552,Z2136,Z2136⟩,Z2965⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R Z4051 u12 12) u76 76),(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u29 Z1507 29),(R Z5334 u20 20),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6830,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3375,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1056 29),Z4567,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1819,Z5988,Z1819,Z1819⟩,⟨(R u113 Z2551 113),Z7085,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z291,Z3613,Z291,Z291⟩,⟨(R u29 Z1255 29),(R (R Z4908 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1976,Z6272,Z1976,Z1976⟩,⟨(R u120 Z2771 120),(R Z7658 u88 88),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z478,Z3816,Z478,Z478⟩,⟨Z1406,(R (R Z5007 u12 12) u76 76),Z1406,Z1406⟩,⟨Z2180,Z6599,Z2180,Z2180⟩,Z2991⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4079 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1555 29),(R Z5375 u20 20),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2360 109),Z6891,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3289 u56 56) u60 60),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z930,(R (R Z4119 u12 12) u76 76),Z930,Z930⟩,⟨(R u16 Z1625 16),Z5510,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨Z2435,Z6954,Z2435,Z2435⟩⟩,⟨⟨Z179,Z3491,Z179,Z179⟩,⟨Z1128,Z4730,Z1128,Z1128⟩,⟨Z1856,Z6072,Z1856,Z1856⟩,⟨(R u113 Z2603 113),Z7312,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z356,Z3680,Z356,Z356⟩,⟨Z1330,(R (R (R Z4950 u12 12) u20 20) u76 76),Z1330,Z1330⟩,⟨(R u39 Z2032 39),Z6436,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R Z2839 u103 103),Z7786,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z3875,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨(R u124 Z1452 124),(R (R Z5049 u12 12) u76 76),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2231,Z6696,Z2231,Z2231⟩,(R u124 Z3035 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3306,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z971,(R Z4276 u20 20),Z971,Z971⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5701,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2502 49),Z6982,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3538,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1155,(R Z4752 u20 20),Z1155,Z1155⟩,⟨Z1924,Z6136,Z1924,Z1924⟩,⟨(R u124 (R u120 Z2659 120) 124),Z7531,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z372,Z3724,Z372,Z372⟩,⟨Z1355,(R (R Z4969 u12 12) u76 76),Z1355,Z1355⟩,⟨(R u120 Z2076 120),Z6500,(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u49 Z2895 49)⟩,⟨⟨Z689,(R (R Z3975 u12 12) u76 76),Z689,Z689⟩,⟨(R u93 Z1492 93),Z5146,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2306 45),Z6750,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u124 Z3093 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3339,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1029,Z4447,Z1029,Z1029⟩,⟨(R u39 Z1772 39),Z5902,(R u39 Z1772 39),(R u39 Z1772 39)⟩,⟨(R u113 Z2521 113),Z7013,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z275,Z3578,Z275,Z275⟩,⟨(R Z1198 u88 88),Z4854,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1960,Z6212,Z1960,Z1960⟩,⟨Z2731,Z7559,Z2731,Z2731⟩⟩,⟨⟨(R u1 Z421 1),Z3773,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1382,(R (R Z4991 u12 12) u76 76),Z1382,Z1382⟩,⟨Z2153,Z6564,Z2153,Z2153⟩,(R u124 Z2973 124)⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R (R Z4063 u12 12) u76 76),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u93 Z1527 93),(R Z5343 u20 20),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2332 45),Z6842,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3169⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3385,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1077 93),Z4588,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1825,Z6008,Z1825,Z1825⟩,⟨(R u113 Z2555 113),Z7091,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z295,Z3620,Z295,Z295⟩,⟨(R u93 Z1287 93),(R (R Z4912 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1983 39),Z6292,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 Z2775 120),Z7691,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z485 u12 12),Z3839,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1410,(R (R Z5014 u12 12) u76 76),Z1410,Z1410⟩,⟨Z2203,Z6616,Z2203,Z2203⟩,Z3011⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4084 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1568 29),(R Z5381 u20 20),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2364 109),Z6900,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3294,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z934,Z4148,Z934,Z934⟩,⟨(R Z1654 u88 88),Z5531,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u108 Z2466 108),Z6962,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R Z189 u76 76),Z3500,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1140,(R (R Z4736 u12 12) u76 76),Z1140,Z1140⟩,⟨(R u108 Z1861 108),Z6088,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2613 113),Z7493,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z360,Z3688,Z360,Z360⟩,⟨Z1341,(R (R Z4954 u12 12) u76 76),Z1341,Z1341⟩,⟨(R u39 Z2039 39),(R Z6452 u88 88),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u120 Z2871 120),Z7835,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u79 Z551 79),Z3879,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u29 Z1473 29),(R Z5086 u20 20),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u108 Z2270 108),Z6713,(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u124 Z3079 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u120 Z3310 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z981,(R Z4293 u20 20),Z981,Z981⟩,⟨Z1730,Z5716,Z1730,Z1730⟩,⟨(R u113 Z2508 113),Z6991,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z256,Z3545,Z256,Z256⟩,⟨Z1167,(R Z4785 u20 20),Z1167,Z1167⟩,⟨Z1937,Z6156,Z1937,Z1937⟩,⟨(R u124 (R u120 Z2665 120) 124),Z7536,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z386,Z3738,Z386,Z386⟩,⟨Z1359,(R (R Z4974 u12 12) u76 76),Z1359,Z1359⟩,⟨(R u45 Z2096 45),Z6520,(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R u113 Z2928 113)⟩,⟨⟨Z717,Z4008,Z717,Z717⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5186,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2315 109),Z6758,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3355,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1036 u88 88),Z4532,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1799,Z5946,Z1799,Z1799⟩,⟨(R u49 Z2525 49),Z7029,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z282,Z3585,Z282,Z282⟩,⟨Z1204,Z4861,Z1204,Z1204⟩,⟨Z1967,Z6231,Z1967,Z1967⟩,⟨Z2751,(R Z7633 u88 88),Z2751,Z2751⟩⟩,⟨⟨(R u65 Z446 65),Z3795,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1386,(R (R Z4996 u12 12) u76 76),Z1386,Z1386⟩,⟨(R Z2158 u44 44),Z6579,(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z2979⟩,⟨⟨(R u16 Z797 16),(R (R Z4068 u12 12) u76 76),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1531 93),(R Z5357 u20 20),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2336 45),Z6855,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3181⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3427,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1095,Z4615,Z1095,Z1095⟩,⟨Z1834,Z6024,Z1834,Z1834⟩,⟨Z2574,Z7165,Z2574,Z2574⟩⟩,⟨⟨Z299,Z3637,Z299,Z299⟩,⟨Z1307,(R (R Z4919 u12 12) u76 76),Z1307,Z1307⟩,⟨(R u39 Z1989 39),Z6369,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2780,Z7711,Z2780,Z2780⟩⟩,⟨⟨Z502,Z3848,Z502,Z502⟩,⟨Z1414,(R (R Z5022 u12 12) u76 76),Z1414,Z1414⟩,⟨Z2209,Z6656,Z2209,Z2209⟩,Z3018⟩,⟨⟨(R Z905 u20 20),(R (R Z4094 u12 12) u76 76),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1583 93),(R Z5406 u20 20),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2383 45),Z6908,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3263,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z922,(R (R Z4102 u12 12) u76 76),Z922,Z922⟩,⟨(R u93 Z1594 93),Z5434,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6926,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨(R Z164 u20 20),Z3455,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1108,Z4671,Z1108,Z1108⟩,⟨(R u108 Z1849 108),Z6052,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u49 Z2579 49),Z7257,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3649,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1317,(R (R (R Z4940 u12 12) u20 20) u76 76),Z1317,Z1317⟩,⟨(R u39 Z1998 39),(R Z6404 u88 88),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u39 Z2807 39),Z7740,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R Z507 u76 76),Z3856,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1440,(R (R Z5036 u12 12) u76 76),Z1440,Z1440⟩,⟨(R u108 Z2217 108),Z6676,(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u124 Z3028 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u120 Z3299 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z958 u20 20),Z4164,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5549,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2490 49),(R Z6972 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z194,Z3527,Z194,Z194⟩,⟨Z1146,(R (R Z4741 u12 12) u76 76),Z1146,Z1146⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6108,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2628,(R Z7506 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z365,Z3712,Z365,Z365⟩,⟨Z1347,(R (R Z4960 u12 12) u76 76),Z1347,Z1347⟩,⟨(R u120 Z2068 120),(R Z6476 u88 88),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u120 Z2880 120)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3884,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1483 29),Z5100,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6721,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,(R u124 Z3085 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3324,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z988,(R Z4312 u20 20),Z988,Z988⟩,⟨Z1759,Z5752,Z1759,Z1759⟩,⟨(R u113 Z2513 113),Z7000,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z265,Z3564,Z265,Z265⟩,⟨Z1190,Z4803,Z1190,Z1190⟩,⟨Z1946,Z6192,Z1946,Z1946⟩,⟨(R u49 Z2682 49),Z7542,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3759,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1368,(R (R Z4981 u12 12) u76 76),Z1368,Z1368⟩,⟨(R u109 Z2121 109),Z6536,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2952⟩,⟨⟨(R Z722 u77 77),Z4044,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u29 Z1504 29),(R Z5328 u20 20),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2322 109),(R Z6821 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3368,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1042,Z4550,Z1042,Z1042⟩,⟨Z1815,Z5968,Z1815,Z1815⟩,⟨(R u49 Z2530 49),Z7082,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z288,Z3594,Z288,Z288⟩,⟨(R (R Z1226 u20 20) u56 56),(R (R (R Z4905 u12 12) u20 20) u76 76),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z1973,Z6256,Z1973,Z1973⟩,⟨(R u120 Z2762 120),(R Z7646 u88 88),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z466,Z3806,Z466,Z466⟩,⟨Z1395,(R (R Z5003 u12 12) u76 76),Z1395,Z1395⟩,⟨(R u108 Z2176 108),Z6593,(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R u124 Z2988 124)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4076 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1536 93),(R Z5371 u20 20),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2357 109),Z6887,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3207⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3274,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z926,(R (R Z4115 u12 12) u76 76),Z926,Z926⟩,⟨(R u16 Z1616 16),Z5462,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u109 Z2420 109),Z6950,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z173,Z3471,Z173,Z173⟩,⟨Z1119,Z4702,Z1119,Z1119⟩,⟨(R u108 Z1853 108),Z6064,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u49 Z2590 49),(R Z7308 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z349 u103 103),Z3675,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1323,(R (R (R Z4945 u12 12) u20 20) u76 76),Z1323,Z1323⟩,⟨(R u39 Z2003 39),Z6420,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u120 Z2818 120),Z7761,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z512,Z3868,Z512,Z512⟩,⟨(R u124 Z1446 124),(R (R Z5042 u12 12) u76 76),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u108 Z2223 108),Z6684,(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u124 Z3032 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u124 Z3303 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z967,(R Z4253 u20 20),Z967,Z967⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5652,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2497 49),(R Z6977 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3533,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1151,(R (R Z4746 u12 12) u76 76),Z1151,Z1151⟩,⟨(R u109 Z1905 109),(R Z6124 u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7522,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z369,Z3719,Z369,Z369⟩,⟨Z1351,(R (R Z4966 u12 12) u76 76),Z1351,Z1351⟩,⟨(R u120 Z2072 120),(R Z6489 u88 88),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u120 (R Z2890 u88 88) 120)⟩,⟨⟨(R u16 Z682 16),Z3889,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1488 93),Z5129,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2299 45),Z6726,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3333,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,Z4380,Z1023,Z1023⟩,⟨Z1763,Z5874,Z1763,Z1763⟩,⟨(R u113 Z2517 113),Z7005,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z269,Z3574,Z269,Z269⟩,⟨(R Z1195 u88 88),Z4828,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1951,Z6203,Z1951,Z1951⟩,⟨(R u113 Z2714 113),Z7553,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3763,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1377,(R (R Z4986 u12 12) u76 76),Z1377,Z1377⟩,⟨Z2144,Z6556,Z2144,Z2144⟩,(R Z2967 u60 60)⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R Z4052 u12 12) u76 76),(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R u29 Z1508 29),(R Z5338 u20 20),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2329,Z6833,Z2329,Z2329⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3376,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1062 29),Z4583,(R u29 Z1062 29),(R u29 Z1062 29)⟩,⟨Z1821,Z5992,Z1821,Z1821⟩,⟨(R u113 Z2552 113),Z7086,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z292,Z3614,Z292,Z292⟩,⟨(R u29 Z1267 29),(R (R Z4909 u12 12) u76 76),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u39 Z1978 39),Z6276,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u120 Z2772 120),(R Z7666 u88 88),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z480 u12 12),Z3818,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1407,(R (R Z5010 u12 12) u76 76),Z1407,Z1407⟩,⟨Z2182,Z6600,Z2182,Z2182⟩,Z2992⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4080 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1557 29),(R Z5376 u20 20),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2361 109),Z6892,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z3291 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z931,(R (R Z4120 u12 12) u76 76),Z931,Z931⟩,⟨(R u16 Z1626 16),Z5521,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u16 Z2445 16),Z6958,(R u16 Z2445 16),(R u16 Z2445 16)⟩⟩,⟨⟨Z180,Z3493,Z180,Z180⟩,⟨Z1131,Z4732,Z1131,Z1131⟩,⟨Z1857,Z6080,Z1857,Z1857⟩,⟨(R u113 Z2604 113),Z7314,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z357,Z3682,Z357,Z357⟩,⟨Z1332,(R (R (R Z4951 u12 12) u20 20) u76 76),Z1332,Z1332⟩,⟨(R u39 Z2034 39),Z6440,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u120 Z2867 120),Z7789,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z536 u12 12),Z3876,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u124 Z1454 124),(R (R Z5050 u12 12) u76 76),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2235,Z6700,Z2235,Z2235⟩,Z3038⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u124 (R u120 Z3307 120) 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z972,(R Z4277 u20 20),Z972,Z972⟩,⟨Z1712,Z5708,Z1712,Z1712⟩,⟨(R u49 Z2505 49),Z6983,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z244 u77 77),Z3539,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1158,Z4757,Z1158,Z1158⟩,⟨Z1930,Z6140,Z1930,Z1930⟩,⟨(R u120 Z2660 120),Z7533,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u16 Z373 16),Z3733,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1356,(R (R Z4970 u12 12) u76 76),Z1356,Z1356⟩,⟨Z2083,Z6504,Z2083,Z2083⟩,Z2916⟩,⟨⟨Z696,(R (R Z3976 u12 12) u76 76),Z696,Z696⟩,⟨(R u93 Z1493 93),Z5147,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2312 45),Z6753,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3351,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1030,Z4516,Z1030,Z1030⟩,⟨(R u39 Z1782 39),Z5914,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨Z2522,Z7022,Z2522,Z2522⟩⟩,⟨⟨Z276,Z3579,Z276,Z276⟩,⟨(R Z1199 u88 88),Z4857,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1961,Z6216,Z1961,Z1961⟩,⟨Z2734,Z7588,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z434 65),Z3774,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1383,(R (R Z4992 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2154,Z6565,Z2154,Z2154⟩,(R u124 Z2975 124)⟩,⟨⟨(R u16 Z791 16),(R (R Z4064 u12 12) u76 76),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u93 Z1528 93),(R Z5345 u20 20),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2333 45),Z6847,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3175⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3413,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1082 93),Z4595,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1828,Z6012,Z1828,Z1828⟩,⟨(R u113 Z2556 113),Z7092,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z296,Z3632,Z296,Z296⟩,⟨(R u93 Z1292 93),(R (R Z4914 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1984 39),(R Z6353 u88 88),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 Z2776 120),Z7696,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z491,Z3842,Z491,Z491⟩,⟨Z1411,(R (R Z5016 u12 12) u76 76),Z1411,Z1411⟩,⟨Z2204,Z6620,Z2204,Z2204⟩,Z3012⟩,⟨⟨Z883,(R (R Z4086 u12 12) u76 76),Z883,Z883⟩,⟨(R u93 Z1580 93),(R Z5383 u20 20),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2365 109),Z6903,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3233⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u124 (R u120 Z3295 120) 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z936,Z4151,Z936,Z936⟩,⟨(R Z1655 u80 80),Z5532,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u108 Z2472 108),Z6965,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z190,Z3501,Z190,Z190⟩,⟨(R Z1142 u88 88),(R (R Z4737 u12 12) u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u108 Z1862 108),Z6092,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u113 Z2614 113),Z7495,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3706,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1342,(R (R Z4955 u12 12) u76 76),Z1342,Z1342⟩,⟨Z2041,(R Z6456 u88 88),Z2041,Z2041⟩,⟨(R u120 Z2872 120),Z7844,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u79 Z555 79),Z3880,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u29 Z1475 29),(R Z5087 u20 20),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6717,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,(R u124 Z3080 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3317,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z983,(R Z4296 u20 20),Z983,Z983⟩,⟨Z1733,Z5738,Z1733,Z1733⟩,⟨(R u113 Z2509 113),Z6992,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z257,Z3546,Z257,Z257⟩,⟨Z1170,(R Z4788 u20 20),Z1170,Z1170⟩,⟨Z1940,Z6164,Z1940,Z1940⟩,⟨(R u124 (R u120 Z2671 120) 124),Z7537,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨Z392,Z3739,Z392,Z392⟩,⟨Z1360,(R (R Z4977 u12 12) u76 76),Z1360,Z1360⟩,⟨Z2107,Z6524,Z2107,Z2107⟩,(R u113 Z2933 113)⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4010,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨Z1500,Z5192,Z1500,Z1500⟩,⟨(R u109 Z2316 109),Z6761,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u124 Z3100 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3357,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1037 u88 88),Z4534,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1811,Z5950,Z1811,Z1811⟩,⟨(R u49 Z2526 49),Z7030,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z284,Z3586,Z284,Z284⟩,⟨Z1209,Z4866,Z1209,Z1209⟩,⟨Z1969,Z6232,Z1969,Z1969⟩,⟨Z2754,(R Z7634 u88 88),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z447 65),Z3797,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1388,(R (R Z4997 u12 12) u76 76),Z1388,Z1388⟩,⟨(R Z2159 u44 44),Z6580,(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u124 Z2983 124)⟩,⟨⟨(R u16 (R (R Z798 u12 12) u15 15) 16),(R (R Z4070 u12 12) u76 76),(R u16 (R (R Z798 u12 12) u15 15) 16),(R u16 (R (R Z798 u12 12) u15 15) 16)⟩,⟨(R u93 Z1532 93),(R Z5361 u20 20),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2337 45),Z6857,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3182⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3428,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1096,Z4616,Z1096,Z1096⟩,⟨Z1837,Z6028,Z1837,Z1837⟩,⟨Z2575,Z7206,Z2575,Z2575⟩⟩,⟨⟨Z300,Z3639,Z300,Z300⟩,⟨Z1309,(R (R Z4920 u12 12) u76 76),Z1309,Z1309⟩,⟨(R u39 Z1990 39),Z6371,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2785,Z7725,Z2785,Z2785⟩⟩,⟨⟨Z503,Z3850,Z503,Z503⟩,⟨(R (R Z1435 u20 20) u60 60),(R (R Z5023 u12 12) u76 76),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R Z2210 u44 44),Z6660,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R Z3020 u60 60)⟩,⟨⟨(R Z906 u20 20),(R (R Z4095 u12 12) u76 76),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1590 93),(R Z5410 u20 20),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6909,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3264,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z923,(R (R Z4103 u12 12) u76 76),Z923,Z923⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5441,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u109 Z2409 109),Z6946,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3456,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1111,Z4675,Z1111,Z1111⟩,⟨Z1850,(R Z6056 u88 88),Z1850,Z1850⟩,⟨(R u49 Z2587 49),Z7285,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3651,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1319,(R (R (R Z4941 u12 12) u20 20) u76 76),Z1319,Z1319⟩,⟨(R u39 Z1999 39),Z6408,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R Z2809 u56 56),Z7742,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z508 u76 76),Z3857,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1441,(R (R Z5037 u12 12) u76 76),Z1441,Z1441⟩,⟨(R u108 Z2219 108),Z6680,(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u124 Z3029 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3300,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z959 u20 20),Z4168,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5576,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2492 49),(R Z6973 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3528,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1147 u88 88),(R (R Z4742 u12 12) u76 76),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u45 Z1880 45),Z6113,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R (R Z2649 u56 56) u60 60),Z7513,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z366,Z3715,Z366,Z366⟩,⟨Z1348,(R (R Z4961 u12 12) u76 76),Z1348,Z1348⟩,⟨Z2069,(R Z6480 u88 88),Z2069,Z2069⟩,(R u120 Z2887 120)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3885,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1484 93),Z5103,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6722,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3325,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1017,Z4318,Z1017,Z1017⟩,⟨Z1760,Z5759,Z1760,Z1760⟩,⟨(R u113 Z2514 113),Z7001,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z266,Z3566,Z266,Z266⟩,⟨Z1192,Z4811,Z1192,Z1192⟩,⟨Z1947,Z6196,Z1947,Z1947⟩,⟨Z2705,Z7543,Z2705,Z2705⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3760,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1369,(R (R Z4982 u12 12) u76 76),Z1369,Z1369⟩,⟨(R u109 Z2122 109),Z6540,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2953⟩,⟨⟨(R u79 Z767 79),Z4048,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u29 Z1505 29),(R Z5330 u20 20),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2323 109),(R Z6823 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3372,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1044 29),Z4552,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1817 u103 103),Z5980,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2531 49),(R Z7083 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z289,Z3595,Z289,Z289⟩,⟨(R (R Z1227 u20 20) u56 56),(R (R Z4906 u12 12) u76 76),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z1974,Z6260,Z1974,Z1974⟩,⟨(R u120 Z2763 120),(R Z7651 u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z469,Z3811,Z469,Z469⟩,⟨Z1402,(R (R Z5005 u12 12) u76 76),Z1402,Z1402⟩,⟨(R u108 Z2177 108),Z6596,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z2989⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4077 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1552,(R Z5372 u20 20),Z1552,Z1552⟩,⟨(R u109 Z2358 109),Z6888,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3208⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3280,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z927,(R (R Z4116 u12 12) u76 76),Z927,Z927⟩,⟨(R u16 Z1623 16),Z5464,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z6951,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩⟩,⟨⟨Z174,Z3488,Z174,Z174⟩,⟨Z1120,Z4706,Z1120,Z1120⟩,⟨Z1854,Z6068,Z1854,Z1854⟩,⟨(R u49 Z2591 49),Z7309,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z353,Z3677,Z353,Z353⟩,⟨Z1327,(R (R (R Z4946 u12 12) u20 20) u76 76),Z1327,Z1327⟩,⟨Z2030,Z6428,Z2030,Z2030⟩,⟨(R u120 Z2820 120),Z7770,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z528,Z3873,Z528,Z528⟩,⟨(R u124 Z1448 124),(R (R Z5045 u12 12) u76 76),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u108 Z2224 108),Z6688,(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u124 Z3033 124)⟩⟩,⟨⟨⟨Z35,(R u120 Z3304 120),Z35,Z35⟩,⟨Z969,(R Z4261 u20 20),Z969,Z969⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5658,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2498 49),(R Z6980 u88 88),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3534,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1153,(R (R Z4749 u12 12) u76 76),Z1153,Z1153⟩,⟨(R u109 Z1906 109),Z6128,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z7523,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u16 Z370 16),Z3721,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1353,(R (R Z4967 u12 12) u76 76),Z1353,Z1353⟩,⟨(R u120 Z2073 120),(R Z6492 u88 88),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u120 (R Z2891 u88 88) 120)⟩,⟨⟨(R u16 Z683 16),(R (R Z3899 u12 12) u76 76),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u93 Z1489 93),Z5138,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2300 45),Z6728,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u124 Z3091 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3335,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1024,Z4432,Z1024,Z1024⟩,⟨Z1765,Z5886,Z1765,Z1765⟩,⟨(R u113 Z2518 113),Z7006,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z270,Z3575,Z270,Z270⟩,⟨(R Z1196 u88 88),Z4849,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1954,Z6204,Z1954,Z1954⟩,⟨(R u113 Z2719 113),Z7554,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3765,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1380,(R (R Z4989 u12 12) u76 76),Z1380,Z1380⟩,⟨Z2145,Z6560,Z2145,Z2145⟩,(R Z2968 u60 60)⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R (R Z4058 u12 12) u20 20) u76 76),(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u29 Z1509 29),(R Z5339 u20 20),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2330 45),Z6839,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3378,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1070 93),Z4584,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1822,Z5996,Z1822,Z1822⟩,⟨(R u113 Z2553 113),Z7087,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z293,Z3615,Z293,Z293⟩,⟨(R u93 Z1281 93),(R (R Z4910 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z1981 39),Z6280,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u120 Z2773 120),(R Z7680 u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z482 u12 12),Z3823,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1408,(R (R Z5011 u12 12) u76 76),Z1408,Z1408⟩,⟨Z2187,Z6608,Z2187,Z2187⟩,Z2997⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4082 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1564 29),(R Z5377 u20 20),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2362 109),Z6895,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3228⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z3292 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z932,Z4132,Z932,Z932⟩,⟨Z1628,Z5522,Z1628,Z1628⟩,⟨(R u16 Z2455 16),(R Z6959 u88 88),(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z186,Z3495,Z186,Z186⟩,⟨Z1138,(R (R Z4733 u12 12) u76 76),Z1138,Z1138⟩,⟨(R u108 Z1858 108),Z6081,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2605 113),Z7390,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3683,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1335,(R (R Z4952 u12 12) u76 76),Z1335,Z1335⟩,⟨(R u39 Z2035 39),Z6444,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u120 Z2868 120),Z7807,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R (R Z537 u12 12) u15 15),Z3877,(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,⟨(R u124 Z1457 124),(R (R Z5056 u12 12) u76 76),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2241,Z6708,Z2241,Z2241⟩,Z3043⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u124 (R u120 Z3308 120) 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z979,(R Z4280 u20 20),Z979,Z979⟩,⟨Z1723,Z5710,Z1723,Z1723⟩,⟨(R u113 Z2506 113),Z6986,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z247,Z3540,Z247,Z247⟩,⟨Z1160,Z4758,Z1160,Z1160⟩,⟨Z1935,Z6148,Z1935,Z1935⟩,⟨(R u120 Z2661 120),Z7534,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z380,Z3735,Z380,Z380⟩,⟨Z1357,(R (R Z4972 u12 12) u76 76),Z1357,Z1357⟩,⟨(R u45 Z2084 45),Z6512,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u113 Z2921 113)⟩,⟨⟨Z714,Z3980,Z714,Z714⟩,⟨(R u93 Z1495 93),Z5148,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2313 109),Z6754,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨⟨Z88,Z3352,Z88,Z88⟩,⟨Z1031,Z4520,Z1031,Z1031⟩,⟨(R u39 Z1783 39),Z5922,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2523 49),Z7024,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z277,Z3581,Z277,Z277⟩,⟨Z1200,Z4858,Z1200,Z1200⟩,⟨Z1962,Z6220,Z1962,Z1962⟩,⟨Z2742,Z7611,Z2742,Z2742⟩⟩,⟨⟨(R u65 Z440 65),Z3793,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1384,(R (R Z4993 u12 12) u76 76),Z1384,Z1384⟩,⟨Z2156,Z6568,Z2156,Z2156⟩,(R u124 Z2976 124)⟩,⟨⟨(R u16 Z792 16),(R (R Z4066 u12 12) u76 76),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u93 Z1529 93),(R Z5352 u20 20),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2334 45),Z6848,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3176⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3417,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1083 93),Z4599,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1830,Z6016,Z1830,Z1830⟩,⟨(R u113 Z2557 113),Z7093,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z297,Z3633,Z297,Z297⟩,⟨(R u93 Z1293 93),(R (R Z4915 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1986 39),Z6365,(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨Z2777,Z7699,Z2777,Z2777⟩⟩,⟨⟨Z492,Z3843,Z492,Z492⟩,⟨Z1412,(R (R Z5019 u12 12) u76 76),Z1412,Z1412⟩,⟨Z2206,Z6624,Z2206,Z2206⟩,Z3015⟩,⟨⟨Z900,(R (R Z4087 u12 12) u76 76),Z900,Z900⟩,⟨(R u93 Z1581 93),(R Z5388 u20 20),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2381,(R Z6905 u88 88),Z2381,Z2381⟩,Z3234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u124 Z3296 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z953,Z4152,Z953,Z953⟩,⟨(R (R Z1656 u80 80) u88 88),Z5536,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u108 Z2473 108),Z6966,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R Z191 u76 76),Z3503,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1143 u88 88),(R (R Z4738 u12 12) u76 76),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u108 Z1864 108),Z6096,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u113 Z2615 113),Z7497,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u16 Z362 16),Z3707,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1343,(R (R Z4956 u12 12) u76 76),Z1343,Z1343⟩,⟨Z2043,(R Z6460 u88 88),Z2043,Z2043⟩,⟨(R u120 Z2874 120),Z7846,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u79 Z556 79),Z3881,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u29 Z1477 29),Z5089,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6718,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3318,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z984,(R Z4305 u20 20),Z984,Z984⟩,⟨Z1735,Z5741,Z1735,Z1735⟩,⟨(R u113 Z2510 113),Z6993,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z261,Z3547,Z261,Z261⟩,⟨Z1172,(R Z4789 u20 20),Z1172,Z1172⟩,⟨Z1941,Z6168,Z1941,Z1941⟩,⟨(R u124 (R u120 Z2672 120) 124),Z7538,(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3741,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1362,(R (R Z4978 u12 12) u76 76),Z1362,Z1362⟩,⟨(R u109 Z2110 109),Z6528,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4012,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u29 Z1501 29),(R Z5317 u20 20),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2318 109),Z6798,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3105⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3359,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1038 u88 88),Z4546,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1812 u103 103),Z5956,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2527 49),Z7031,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z285,Z3589,Z285,Z285⟩,⟨Z1215,Z4874,Z1215,Z1215⟩,⟨Z1970,Z6244,Z1970,Z1970⟩,⟨(R Z2755 u56 56),(R Z7635 u88 88),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R Z455 u77 77),Z3799,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1389,(R (R Z5000 u12 12) u76 76),Z1389,Z1389⟩,⟨(R u108 Z2164 108),Z6584,(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R u124 Z2984 124)⟩,⟨⟨(R u16 (R Z801 u15 15) 16),(R (R Z4071 u12 12) u76 76),(R u16 (R Z801 u15 15) 16),(R u16 (R Z801 u15 15) 16)⟩,⟨(R u93 Z1533 93),(R Z5363 u20 20),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2338 45),Z6862,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3183⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3430,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1102,Z4619,Z1102,Z1102⟩,⟨Z1845,Z6032,Z1845,Z1845⟩,⟨(R u49 Z2576 49),Z7207,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u39 Z310 39),Z3641,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1310,(R (R (R Z4937 u12 12) u20 20) u76 76),Z1310,Z1310⟩,⟨(R u39 Z1994 39),Z6372,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨Z2787,Z7733,Z2787,Z2787⟩⟩,⟨⟨Z504,Z3852,Z504,Z504⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R Z5024 u12 12) u76 76),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R Z2211 u44 44),Z6664,(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R Z3021 u60 60)⟩,⟨⟨(R Z907 u20 20),(R (R Z4099 u12 12) u76 76),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z5411 u20 20),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u45 Z2385 45),Z6911,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3267,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z924,(R (R Z4104 u12 12) u76 76),Z924,Z924⟩,⟨Z1606,Z5454,Z1606,Z1606⟩,⟨(R u109 Z2411 109),(R Z6947 u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3458,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1116,Z4687,Z1116,Z1116⟩,⟨Z1851,Z6060,Z1851,Z1851⟩,⟨(R u49 Z2588 49),Z7291,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3671,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1321,(R (R (R Z4942 u12 12) u20 20) u76 76),Z1321,Z1321⟩,⟨(R u39 Z2001 39),Z6412,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u120 Z2815 120),Z7747,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z509 u76 76),Z3861,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u124 Z1443 124),(R (R Z5040 u12 12) u76 76),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u108 Z2220 108),Z6681,(R u108 Z2220 108),(R u108 Z2220 108)⟩,(R u124 Z3030 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u124 (R u120 Z3301 120) 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z960 u20 20),Z4184,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5580,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2493 49),(R Z6974 u88 88),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z218,Z3530,Z218,Z218⟩,⟨Z1148,(R (R Z4744 u12 12) u76 76),Z1148,Z1148⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6115,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z7514,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u16 Z367 16),Z3716,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1349,(R (R Z4964 u12 12) u76 76),Z1349,Z1349⟩,⟨(R u120 Z2070 120),(R Z6484 u88 88),(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u120 (R Z2888 u88 88) 120)⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z3886,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1485 93),Z5114,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6723,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,(R u124 Z3087 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3326,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1018,Z4328,Z1018,Z1018⟩,⟨Z1761,Z5760,Z1761,Z1761⟩,⟨(R u113 Z2515 113),Z7003,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z267,Z3568,Z267,Z267⟩,⟨Z1193,Z4815,Z1193,Z1193⟩,⟨Z1948,Z6199,Z1948,Z1948⟩,⟨(R u113 Z2708 113),Z7544,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3761,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1370,(R (R Z4984 u12 12) u76 76),Z1370,Z1370⟩,⟨Z2133,Z6548,Z2133,Z2133⟩,Z2964⟩,⟨⟨(R u79 Z768 79),(R (R Z4050 u12 12) u76 76),(R u79 Z768 79),(R u79 Z768 79)⟩,⟨(R u29 Z1506 29),(R Z5331 u20 20),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2325 109),Z6829,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3373,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1051 29),Z4556,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1818,(R Z5984 u88 88),Z1818,Z1818⟩,⟨(R u49 Z2532 49),Z7084,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z290,Z3596,Z290,Z290⟩,⟨Z1254,(R (R Z4907 u12 12) u76 76),Z1254,Z1254⟩,⟨Z1975,Z6264,Z1975,Z1975⟩,⟨(R u120 Z2764 120),(R Z7654 u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z476,Z3813,Z476,Z476⟩,⟨Z1403,(R (R Z5006 u12 12) u76 76),Z1403,Z1403⟩,⟨(R u108 Z2178 108),Z6597,(R u108 Z2178 108),(R u108 Z2178 108)⟩,Z2990⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4078 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1554 29),(R Z5373 u20 20),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2359 109),(R Z6889 u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3209⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3286 u56 56) u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z928,(R (R Z4118 u12 12) u76 76),Z928,Z928⟩,⟨Z1624,Z5471,Z1624,Z1624⟩,⟨(R u109 (R u79 Z2424 79) 109),Z6953,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩⟩,⟨⟨Z177,Z3489,Z177,Z177⟩,⟨Z1127,Z4707,Z1127,Z1127⟩,⟨(R u108 Z1855 108),Z6071,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2602 113),Z7311,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z354,Z3679,Z354,Z354⟩,⟨Z1329,(R (R (R Z4947 u12 12) u20 20) u76 76),Z1329,Z1329⟩,⟨(R u39 Z2031 39),Z6432,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u120 Z2822 120),Z7775,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z3874,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨Z1450,(R (R Z5046 u12 12) u76 76),Z1450,Z1450⟩,⟨(R u108 Z2225 108),Z6692,(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u124 Z3034 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u120 Z3305 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z970,(R Z4273 u20 20),Z970,Z970⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5662,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2499 49),(R Z6981 u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3536,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1154,(R (R Z4750 u12 12) u76 76),Z1154,Z1154⟩,⟨(R Z1920 u103 103),Z6132,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z7525,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u16 Z371 16),Z3722,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1354,(R (R Z4968 u12 12) u76 76),Z1354,Z1354⟩,⟨(R u120 Z2075 120),Z6496,(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R u120 (R Z2892 u88 88) 120)⟩,⟨⟨Z688,(R (R Z3974 u12 12) u76 76),Z688,Z688⟩,⟨(R u93 Z1490 93),Z5143,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2301 45),Z6730,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3337,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1025,Z4444,Z1025,Z1025⟩,⟨(R u39 Z1770 39),Z5890,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2519 113),Z7008,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z273,Z3577,Z273,Z273⟩,⟨(R Z1197 u88 88),Z4850,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1957,Z6211,Z1957,Z1957⟩,⟨(R u113 Z2720 113),Z7555,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3767,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1381,(R (R Z4990 u12 12) u76 76),Z1381,Z1381⟩,⟨Z2146,Z6561,Z2146,Z2146⟩,(R Z2970 u60 60)⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R Z4062 u12 12) u76 76),(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u29 Z1510 29),(R Z5342 u20 20),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2331 45),Z6840,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3382,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1076 93),Z4587,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1824,Z6000,Z1824,Z1824⟩,⟨(R u113 Z2554 113),Z7089,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z294,Z3619,Z294,Z294⟩,⟨(R u93 Z1286 93),(R (R Z4911 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z1982 39),Z6288,(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R u120 Z2774 120),Z7688,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R Z483 u12 12),Z3830,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1409,(R (R Z5012 u12 12) u76 76),Z1409,Z1409⟩,⟨Z2189,Z6612,Z2189,Z2189⟩,Z2999⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4083 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1566 29),(R Z5380 u20 20),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2363 109),Z6896,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3229⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3293,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z933,Z4136,Z933,Z933⟩,⟨(R (R Z1653 u80 80) u88 88),Z5526,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R Z2456 u44 44),Z6961,(R Z2456 u44 44),(R Z2456 u44 44)⟩⟩,⟨⟨(R Z188 u76 76),Z3498,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1139,(R (R (R Z4735 u12 12) u20 20) u76 76),Z1139,Z1139⟩,⟨(R u108 Z1859 108),Z6084,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2612 113),Z7492,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z359,Z3684,Z359,Z359⟩,⟨Z1336,(R (R Z4953 u12 12) u76 76),Z1336,Z1336⟩,⟨(R u39 Z2037 39),Z6448,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u120 Z2869 120),Z7810,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u79 Z550 79),Z3878,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u29 Z1471 29),(R Z5077 u20 20),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u108 Z2269 108),Z6712,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3051⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u124 Z3309 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z980,(R Z4288 u20 20),Z980,Z980⟩,⟨Z1729,Z5711,Z1729,Z1729⟩,⟨(R u113 Z2507 113),Z6987,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z251,Z3543,Z251,Z251⟩,⟨Z1165,(R Z4784 u20 20),Z1165,Z1165⟩,⟨Z1936,Z6152,Z1936,Z1936⟩,⟨(R u124 Z2662 124),Z7535,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z383,Z3737,Z383,Z383⟩,⟨Z1358,(R (R Z4973 u12 12) u76 76),Z1358,Z1358⟩,⟨(R u45 Z2095 45),Z6516,(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R u113 Z2927 113)⟩,⟨⟨Z715,(R Z3988 u20 20),Z715,Z715⟩,⟨(R u93 Z1497 93),Z5185,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2314 109),Z6755,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u124 (R u108 Z3097 108) 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3353,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1035,Z4531,Z1035,Z1035⟩,⟨Z1789,Z5942,Z1789,Z1789⟩,⟨(R u49 Z2524 49),Z7026,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z281,Z3582,Z281,Z281⟩,⟨Z1203,Z4859,Z1203,Z1203⟩,⟨Z1963,Z6224,Z1963,Z1963⟩,⟨Z2743,Z7625,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z441 65),Z3794,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1385,(R (R Z4995 u12 12) u76 76),Z1385,Z1385⟩,⟨(R Z2157 u44 44),Z6572,(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z2978⟩,⟨⟨(R u16 Z793 16),(R (R Z4067 u12 12) u76 76),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1530 93),(R Z5353 u20 20),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2335 45),Z6850,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3180⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3422,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1091,Z4603,Z1091,Z1091⟩,⟨Z1831,Z6020,Z1831,Z1831⟩,⟨(R u113 Z2558 113),Z7094,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z298,Z3635,Z298,Z298⟩,⟨Z1304,(R (R Z4916 u12 12) u76 76),Z1304,Z1304⟩,⟨(R u39 Z1987 39),Z6367,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2778,Z7703,Z2778,Z2778⟩⟩,⟨⟨Z495,Z3847,Z495,Z495⟩,⟨Z1413,(R (R Z5020 u12 12) u76 76),Z1413,Z1413⟩,⟨Z2207,Z6628,Z2207,Z2207⟩,Z3017⟩,⟨⟨(R Z904 u20 20),(R (R Z4088 u12 12) u76 76),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z5389 u20 20),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨Z2382,Z6907,Z2382,Z2382⟩,Z3235⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u124 Z3297 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z954,Z4155,Z954,Z954⟩,⟨(R (R Z1657 u80 80) u88 88),Z5537,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u108 Z2478 108),Z6970,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨(R Z192 u76 76),Z3505,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R Z1144 u88 88),(R (R Z4739 u12 12) u76 76),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1867,Z6099,Z1867,Z1867⟩,⟨(R u113 Z2616 113),(R Z7503 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z363,Z3708,Z363,Z363⟩,⟨Z1344,(R (R Z4957 u12 12) u76 76),Z1344,Z1344⟩,⟨Z2045,(R Z6464 u88 88),Z2045,Z2045⟩,⟨(R u120 Z2877 120),Z7847,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u79 Z557 79),Z3882,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1478 29),Z5090,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u124 (R u108 Z2276 108) 124),(R Z6719 u88 88),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,(R u124 Z3082 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3319,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z985,(R Z4308 u20 20),Z985,Z985⟩,⟨Z1736,Z5742,Z1736,Z1736⟩,⟨(R u113 Z2511 113),Z6995,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z262,Z3550,Z262,Z262⟩,⟨Z1174,(R Z4797 u20 20),Z1174,Z1174⟩,⟨Z1943,Z6184,Z1943,Z1943⟩,⟨(R u124 Z2674 124),Z7540,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R Z401 u80 80),Z3756,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1364,(R (R Z4979 u12 12) u76 76),Z1364,Z1364⟩,⟨(R u109 Z2115 109),Z6532,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2942⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4016,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u29 Z1502 29),(R Z5318 u20 20),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2319 109),(R Z6819 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3363,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1040 u88 88),Z4548,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1813 u103 103),Z5960,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2528 49),Z7039,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z286,Z3591,Z286,Z286⟩,⟨(R (R Z1223 u20 20) u56 56),Z4875,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z1971,(R Z6248 u88 88),Z1971,Z1971⟩,⟨(R Z2756 u56 56),(R Z7643 u88 88),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z459,Z3800,Z459,Z459⟩,⟨Z1391,(R (R Z5001 u12 12) u76 76),Z1391,Z1391⟩,⟨Z2171,Z6588,Z2171,Z2171⟩,(R u124 Z2985 124)⟩,⟨⟨(R u16 (R (R Z802 u12 12) u15 15) 16),(R (R Z4074 u12 12) u76 76),(R u16 (R (R Z802 u12 12) u15 15) 16),(R u16 (R (R Z802 u12 12) u15 15) 16)⟩,⟨(R u93 Z1534 93),(R Z5364 u20 20),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2339 45),Z6873,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3205⟩⟩,⟨⟨⟨Z141,Z3451,Z141,Z141⟩,⟨Z1106,Z4651,Z1106,Z1106⟩,⟨(R u108 Z1846 108),Z6036,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2577 49),(R Z7228 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z321 u15 15),Z3642,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1315,(R (R (R Z4938 u12 12) u20 20) u76 76),Z1315,Z1315⟩,⟨(R u39 Z1995 39),Z6400,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u39 Z2801 39),Z7735,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z505,Z3854,Z505,Z505⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R Z5027 u12 12) u76 76),(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R Z2212 u44 44),Z6668,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R Z3023 u60 60)⟩,⟨⟨Z920,(R (R Z4100 u12 12) u76 76),Z920,Z920⟩,⟨(R u93 Z1592 93),(R Z5417 u20 20),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6920 u88 88),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3260⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33396 ok33396)
