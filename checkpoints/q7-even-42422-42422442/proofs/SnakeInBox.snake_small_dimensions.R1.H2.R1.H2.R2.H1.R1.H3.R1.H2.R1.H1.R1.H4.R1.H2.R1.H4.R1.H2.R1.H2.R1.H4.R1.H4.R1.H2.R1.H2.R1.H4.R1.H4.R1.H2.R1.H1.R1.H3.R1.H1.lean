import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s29200 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391789) (lf 57349) (lf 57349)) (node (lf 1581201) (lf 9150359765465805717532) (lf 1581201) (lf 1581201)) (node (lf 8389107765) (lf 1130504671069667342) (lf 8389107765) (lf 8389107765)) (node (lf 16980353181) (lf 9002947939163911618582) (lf 16980353181) (lf 16980353181))) (node (node (lf 1188959098322862084) (lf 3228009) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15771984011) (lf 8264952087519248678956) (lf 15771984011) (lf 15771984011)) (node (lf 15503794375) (lf 1130511269750145062) (lf 15503794375) (lf 15503794375)) (lf 16040911015)) (node (node (lf 9731956875) (lf 1134993975838007326) (lf 9731956875) (lf 9731956875)) (node (lf 1450159) (lf 112162266251316) (lf 1450159) (lf 1450159)) (node (lf 8707854107422429315212) (lf 1062958374113345606) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 68727329169461)) (node (node (lf 1237015) (lf 16912449603) (lf 1237015) (lf 1237015)) (node (lf 135802505322663) (lf 136353669906516) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098999269653364932) (lf 6789194529629104635916) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1139548161054703804))) (node (node (node (lf 1597575) (lf 3211577) (lf 1597575) (lf 1597575)) (node (lf 12148121765) (lf 7527136358968959959068) (lf 12148121765) (lf 12148121765)) (node (lf 4362592303) (lf 1107970730014720014) (lf 4362592303) (lf 4362592303)) (node (lf 876645) (lf 114360350015526) (lf 876645) (lf 876645))) (node (node (lf 13490069641) (lf 3449251) (lf 13490069641) (lf 13490069641)) (node (lf 130303739125901) (lf 9298077842039919706156) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535120437257) (lf 882802294390292528) (lf 44535120437257) (lf 44535120437257)) (lf 68726792233005)) (node (node (lf 26939175837705) (lf 918841538044854318) (lf 26939175837705) (lf 26939175837705)) (node (lf 16308936883) (lf 112162400469046) (lf 16308936883) (lf 16308936883)) (node (lf 999913480043151502) (lf 1130538760359821392) (lf 999913480043151502) (lf 999913480043151502)) (lf 134705544077493)) (node (node (lf 118209782145171) (lf 7527046280379342618640) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288719541) (lf 738675560167014408) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108007568553951382) (lf 82472901722126) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3350935))) (node (node (node (lf 10000343173) (lf 3293509) (lf 10000343173) (lf 10000343173)) (node (lf 11745419399) (lf 8265105201110486532124) (lf 11745419399) (lf 11745419399)) (node (lf 12953575601) (lf 738675561106538518) (lf 12953575601) (lf 12953575601)) (node (lf 1925283) (lf 108863999754296) (lf 1925283) (lf 1925283))) (node (node (lf 42334217707533) (lf 783715955024183312) (lf 42334217707533) (lf 42334217707533)) (node (lf 61026184060943) (lf 8265006131814288850990) (lf 61026184060943) (lf 61026184060943)) (node (lf 13758980235) (lf 882806692436803640) (lf 13758980235) (lf 13758980235)) (lf 9298226494919463764140)) (node (node (lf 11879456909) (lf 1008913531800387648) (lf 11879456909) (lf 11879456909)) (node (lf 134702322573477) (lf 116561118134336) (lf 134702322573477) (lf 134702322573477)) (node (lf 1712329) (lf 135250333057128) (lf 1712329) (lf 1712329)) (lf 135805189939383)) (node (node (lf 1269907) (lf 9297969740255699828752) (lf 1269907) (lf 1269907)) (node (lf 16711688377) (lf 698140415009931276) (lf 16711688377) (lf 16711688377)) (node (lf 2056413) (lf 9530310670) (lf 2056413) (lf 2056413)) (lf 3408145))) (node (node (node (lf 2617368583) (lf 3408215) (lf 2617368583) (lf 2617368583)) (node (lf 12416491657) (lf 105563719991326) (lf 12416491657) (lf 12416491657)) (node (lf 117111747322053) (lf 747687708499165220) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547845) (lf 13288407110) (lf 16443547845) (lf 16443547845))) (node (node (lf 6346382602072256233604) (lf 878297595318222876) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8781442908838841073806) (lf 7527091336166825705524) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939107644646129676) (lf 107762542248004) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 130857723101360)) (node (node (lf 10182836931262867980292) (lf 1117004870861127756) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 65424767508519) (lf 136352864600136) (lf 65424767508519) (lf 65424767508519)) (node (lf 14295916691) (lf 7305586267904576503816) (lf 14295916691) (lf 14295916691)) (lf 8121032761)) (node (node (lf 10551960982613777399822) (lf 9298113855443775946768) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564827) (lf 9396248588) (lf 1564827) (lf 1564827)) (node (lf 6510321693) (lf 7305703369191469744150) (lf 6510321693) (lf 6510321693)) (lf 3473695)))) (node (node (node (node (lf 155655) (lf 3359023) (lf 155655) (lf 155655)) (node (lf 303139) (lf 8264925057125391384604) (lf 303139) (lf 303139)) (node (lf 12953559221) (lf 1130512367651176462) (lf 12953559221) (lf 12953559221)) (node (lf 6510338079) (lf 7674674287159932289060) (lf 6510338079) (lf 6510338079))) (node (node (lf 1188989885118226438) (lf 3178861) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 26941055082509) (lf 100067101294636) (lf 26941055082509) (lf 26941055082509)) (node (lf 15503909063) (lf 1130517866820010022) (lf 15503909063) (lf 15503909063)) (lf 1108016365720617126)) (node (node (lf 11745222795) (lf 878297596391964716) (lf 11745222795) (lf 11745222795)) (node (lf 12953460909) (lf 9150593965840568942644) (lf 12953460909) (lf 12953460909)) (node (lf 14966988999) (lf 1098987171132375110) (lf 14966988999) (lf 14966988999)) (lf 139104664576213)) (node (node (lf 10256632915856606773254) (lf 7379400270195359711248) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651925142) (lf 136353804124246) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269653250196) (lf 8781442889593360089100) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 8389599329))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369412773) (lf 9298023790048298139676) (lf 15369412773) (lf 15369412773)) (node (lf 4228243487) (lf 1130511268542185492) (lf 4228243487) (lf 4228243487)) (node (lf 106994141370981130044981282) (lf 1107976775717945382) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9597722763) (lf 3416479) (lf 9597722763) (lf 9597722763)) (node (lf 130304812884133) (lf 117659287601196) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912455614661) (lf 936845489918836784) (lf 114912455614661) (lf 114912455614661)) (lf 15906726093)) (node (node (lf 10035244958226898321416) (lf 1008905283517022260) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1482805) (lf 123157516910646) (lf 1482805) (lf 1482805)) (node (lf 1071978770662473870) (lf 15838961772) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 9150688575524852891828)) (node (node (lf 1237141) (lf 9297933711458680799248) (lf 1237141) (lf 1237141)) (node (lf 12953526455) (lf 1130511267736879112) (lf 12953526455) (lf 12953526455)) (node (lf 778333) (lf 7231916388498450808846) (lf 778333) (lf 778333)) (lf 3547567))) (node (node (node (lf 11074117765) (lf 3227975) (lf 11074117765) (lf 11074117765)) (node (lf 15503515783) (lf 136349911810076) (lf 15503515783) (lf 15503515783)) (node (lf 614467) (lf 1130500273559961622) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 8781587028970692018232) (lf 1876069) (lf 1876069))) (node (node (lf 95117487743115) (lf 900809545336029200) (lf 95117487743115) (lf 95117487743115)) (node (lf 91276186993368266130636814) (lf 109962840309806) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1679437) (lf 16845832248) (lf 1679437) (lf 1679437)) (lf 201218077802542)) (node (node (lf 7674638247921714299016) (lf 12885450816) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 103915996881045) (lf 9150593972437638709312) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709085556937) (lf 1099008061853302892) (lf 123709085556937) (lf 123709085556937)) (lf 1117028512710705334)) (node (node (lf 10478164998020038606868) (lf 100065222246416) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 499755) (lf 792718755963994124) (lf 499755) (lf 499755)) (node (lf 2056415) (lf 7674674278363839266836) (lf 2056415) (lf 2056415)) (lf 3277077))) (node (node (node (lf 4765048839) (lf 3440987) (lf 4765048839) (lf 4765048839)) (node (lf 96768164659336) (lf 116558836432926) (lf 96768164659336) (lf 96768164659336)) (node (lf 125907571875973) (lf 891802896575283236) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892455) (lf 129756331606096) (lf 1892455) (lf 1892455))) (node (node (lf 7527046286980775231620) (lf 900827138327379996) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 35737416622125) (lf 7527136372163099492404) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510062301381) (lf 1071964473856475204) (lf 121510062301381) (lf 121510062301381)) (lf 16577896691)) (node (node (lf 14295408787) (lf 1008922871206674499) (lf 14295408787) (lf 14295408787)) (node (lf 93694038668630720082395158) (lf 116561923440716) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1744981) (lf 7674638242969750470664) (lf 1744981) (lf 1744981)) (lf 136905708437688)) (node (node (lf 8191210140077751713934) (lf 9298275985030361579536) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 2056371) (lf 1062934733606715404) (lf 2056371) (lf 2056371)) (node (lf 8389369933) (lf 7674728322658879438870) (lf 8389369933) (lf 8389369933)) (lf 3195173)))) (node (node (node (node (lf 1106053) (lf 3211569) (lf 1106053) (lf 1106053)) (node (lf 1368227) (lf 7527082315773431414812) (lf 1368227) (lf 1368227)) (node (lf 12685058221) (lf 16845488142) (lf 12685058221) (lf 12685058221)) (node (lf 1827031) (lf 936838889426518052) (lf 1827031) (lf 1827031))) (node (node (lf 13490004103) (lf 3162479) (lf 13490004103) (lf 13490004103)) (node (lf 90671650296583557193433100) (lf 9298023798844391161900) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1646665) (lf 137999850209318) (lf 1646665) (lf 1646665)) (lf 1621361843598311496)) (node (node (lf 6420178585566483398790) (lf 918828892922937388) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1581233) (lf 136351522422836) (lf 1581233) (lf 1581233)) (node (lf 14966988943) (lf 13959913552) (lf 14966988943) (lf 14966988943)) (lf 139104933028053)) (node (node (lf 14429642899) (lf 9150287701274697891856) (lf 14429642899) (lf 14429642899)) (node (lf 35737953558581) (lf 138553498501216) (lf 35737953558581) (lf 35737953558581)) (node (lf 12617996332616565440534) (lf 108861046964236) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 211114555015232))) (node (node (node (lf 2483101701) (lf 3375425) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 7896125283639350624284) (lf 1368103) (lf 1368103)) (node (lf 12819292335) (lf 16845537300) (lf 12819292335) (lf 12819292335)) (node (lf 1876163) (lf 882802290967740464) (lf 1876163) (lf 1876163))) (node (node (lf 13624270987) (lf 3539325) (lf 13624270987) (lf 13624270987)) (node (lf 8707655931444491223180) (lf 136350985551916) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 936859236700815496) (lf 96767425970224) (lf 936859236700815496) (lf 936859236700815496)) (lf 15906676941)) (node (node (lf 9731956877) (lf 864791188510081078) (lf 9731956877) (lf 9731956877)) (node (lf 64324987412517) (lf 9150485886046581620800) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750395921) (lf 16375832692) (lf 53331750395921) (lf 53331750395921)) (lf 66528440148023)) (node (node (lf 1515669) (lf 7822203192758487072784) (lf 1515669) (lf 1515669)) (node (lf 16711622839) (lf 10402988040) (lf 16711622839) (lf 16711622839)) (node (lf 778315) (lf 9076590795872761413646) (lf 778315) (lf 778315)) (lf 3293449))) (node (node (node (lf 13221798021) (lf 3391821) (lf 13221798021) (lf 13221798021)) (node (lf 11879637157) (lf 94568603549726) (lf 11879637157) (lf 11879637157)) (node (lf 1663171) (lf 1130512368188047382) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 135252279214136) (lf 7047258149) (lf 7047258149))) (node (node (lf 95117487743109) (lf 1008913528579162128) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318524477583) (lf 116559910174766) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928820162629) (lf 891820488761327684) (lf 59928820162629) (lf 59928820162629)) (lf 16040911023)) (node (node (lf 12013723795) (lf 1008916278633300040) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 136352327729216) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027399313) (lf 1130538762775740532) (lf 14027399313) (lf 14027399313)) (lf 66528440393833)) (node (node (lf 12684861581) (lf 105562780467216) (lf 12684861581) (lf 12684861581)) (node (lf 94905178124558540946620442) (lf 828739305504964620) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1728667) (lf 114359142055956) (lf 1728667) (lf 1728667)) (lf 3391773))) (node (node (node (lf 10134610055) (lf 3375457) (lf 10134610055) (lf 10134610055)) (node (lf 1400875) (lf 136350046027806) (lf 1400875) (lf 1400875)) (node (lf 7822338331541218279556) (lf 90170356203556) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274535) (lf 9076870055333542608976) (lf 7047274535) (lf 7047274535))) (node (node (lf 25839664226315) (lf 1008895937198424092) (lf 25839664226315) (lf 25839664226315)) (node (lf 1369129474381430828) (lf 9298023803242437673012) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 130306155323533) (lf 1107993270875504708) (lf 130306155323533) (lf 130306155323533)) (lf 16577880243)) (node (node (lf 12147990677) (lf 14362001475) (lf 12147990677) (lf 12147990677)) (node (lf 93696104730989123407757334) (lf 123158993305676) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12544308438262509879316) (lf 108860778528776) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 1024123)) (node (node (lf 1302673) (lf 7526983236581629083676) (lf 1302673) (lf 1302673)) (node (lf 9224227824150015983770) (lf 1130537656284774412) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305037) (lf 891795196571336726) (lf 15101305037) (lf 15101305037)) (lf 3326245)))) (node (node (node (node (lf 1597573) (lf 3424565) (lf 1597573) (lf 1597573)) (node (lf 29140078338053) (lf 98966515908636) (lf 29140078338053) (lf 29140078338053)) (node (lf 16980091053) (lf 1071941932995690510) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401457348688) (lf 107763280150566) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 13490004101) (lf 3342703) (lf 13490004101) (lf 13490004101)) (node (lf 90673421238057828838834188) (lf 7822338316140471222316) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57729796874311) (lf 1098969578946330662) (lf 57729796874311) (lf 57729796874311)) (lf 15906726059)) (node (node (lf 44531361898509) (lf 11543273516) (lf 44531361898509) (lf 44531361898509)) (node (lf 3691405331) (lf 105565330604086) (lf 3691405331) (lf 3691405331)) (node (lf 16040845511) (lf 1062963871671484496) (lf 16040845511) (lf 16040845511)) (lf 136905641074869)) (node (node (lf 12282159239) (lf 86871082516496) (lf 12282159239) (lf 12282159239)) (node (lf 1405158271937331252) (lf 698134917183275016) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 135804653068487) (lf 6124994650483552600078) (lf 135804653068487) (lf 135804653068487)) (lf 3195139))) (node (node (node (lf 2483200005) (lf 3547567) (lf 2483200005) (lf 2483200005)) (node (lf 10847144912193109418018) (lf 112160655638556) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1581121) (lf 1130534358286712852) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 11812012080) (lf 1892547) (lf 1892547))) (node (node (lf 24740957888523) (lf 3244417) (lf 24740957888523) (lf 24740957888523)) (node (lf 1433647) (lf 8264961095818015064110) (lf 1433647) (lf 1433647)) (node (lf 114362699776136) (lf 1071953478740197424) (lf 114362699776136) (lf 114362699776136)) (lf 15906480301)) (node (node (lf 11879456911) (lf 918839882200670272) (lf 11879456911) (lf 11879456911)) (node (lf 64324987297813) (lf 112163071557696) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101206733) (lf 129752774836328) (lf 15101206733) (lf 15101206733)) (lf 136905775440087)) (node (node (lf 237595) (lf 95667175669776) (lf 237595) (lf 237595)) (node (lf 1515701) (lf 1071941932593037320) (lf 1515701) (lf 1515701)) (node (lf 104576584825608356753915930) (lf 891790798524825614) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3162383))) (node (node (node (lf 1543577607) (lf 3391829) (lf 1543577607) (lf 1543577607)) (node (lf 11879637129) (lf 98966650126366) (lf 11879637129) (lf 11879637129)) (node (lf 42336097181701) (lf 137998776467478) (lf 42336097181701) (lf 42336097181701)) (node (lf 6778560549) (lf 129755526299716) (lf 6778560549) (lf 6778560549))) (node (node (lf 95118293049477) (lf 734173611149213724) (lf 95118293049477) (lf 95118293049477)) (node (lf 131404458746023) (lf 123156980039726) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344827939109294114947140) (lf 13153894427) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16040730801)) (node (node (lf 29139004465171) (lf 954875276826345539) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857885867424645268) (lf 112163608428616) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7718215763) (lf 6493893499862860808200) (lf 7718215763) (lf 7718215763)) (lf 66528440295481)) (node (node (lf 1302559) (lf 8265060158517142978576) (lf 1302559) (lf 1302559)) (node (lf 1548443) (lf 1130512367516958732) (lf 1548443) (lf 1548443)) (node (lf 1810525) (lf 7305649325995941199894) (lf 1810525) (lf 1810525)) (lf 3522845))) (node (node (node (lf 13355901063) (lf 3539297) (lf 13355901063) (lf 13355901063)) (node (lf 11611234443) (lf 9150368781461153497132) (lf 11611234443) (lf 11611234443)) (node (lf 1630279) (lf 1107975678689460260) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 16509747304) (lf 7986798631) (lf 7986798631))) (node (node (lf 25840603750411) (lf 774708756708950046) (lf 25840603750411) (lf 25840603750411)) (node (lf 11879702701) (lf 7822338320538517733428) (lf 11879702701) (lf 11879702701)) (node (lf 8707854109071898132676) (lf 13288824902) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 68727597867093)) (node (node (lf 14295670933) (lf 16644333688) (lf 14295670933) (lf 14295670933)) (node (lf 100617327796375) (lf 9150593983432754987092) (lf 100617327796375) (lf 100617327796375)) (node (lf 117112149942421) (lf 6493893502061884063756) (lf 117112149942421) (lf 117112149942421)) (lf 2072701)) (node (node (lf 1286289) (lf 86871887822876) (lf 1286289) (lf 1286289)) (node (lf 4362575901) (lf 738675560569667598) (lf 4362575901) (lf 4362575901)) (node (lf 16980353237) (lf 114359276273686) (lf 16980353237) (lf 16980353237)) (lf 3260711))))) (node (node (node (node (node (lf 90117) (lf 3440941) (lf 90117) (lf 90117)) (node (lf 1843345) (lf 9297933718055750565916) (lf 1843345) (lf 1843345)) (node (lf 4094009373) (lf 882790748645785614) (lf 4094009373) (lf 4094009373)) (node (lf 9298167940976408625308) (lf 10067181590) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 9740205138888510980100) (lf 3260777) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8633859947400709554314) (lf 9297969755648862617644) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13490512007) (lf 891803996086911014) (lf 13490512007) (lf 13490512007)) (lf 16577781959)) (node (node (lf 9731956871) (lf 10940039198) (lf 9731956871) (lf 9731956871)) (node (lf 106114751783057) (lf 8265096207105371308084) (lf 106114751783057) (lf 106114751783057)) (node (lf 8707854109071898083468) (lf 1130533262130511942) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 139104933028083)) (node (node (lf 30238650327059) (lf 16913031292) (lf 30238650327059) (lf 30238650327059)) (node (lf 135801968320663) (lf 138552693194836) (lf 135801968320663) (lf 135801968320663)) (node (lf 990909030104334484) (lf 7231916387398939181068) (lf 990909030104334484) (lf 990909030104334484)) (lf 1139548161054572732))) (node (node (node (lf 1204363) (lf 3277113) (lf 1204363) (lf 1204363)) (node (lf 11611185285) (lf 7822284264148849655836) (lf 11611185285) (lf 11611185285)) (node (lf 4362592287) (lf 738675560972320788) (lf 4362592287) (lf 4362592287)) (node (lf 942181) (lf 11140923430) (lf 942181) (lf 942181))) (node (node (lf 1646729) (lf 3187075) (lf 1646729) (lf 1646729)) (node (lf 97318390243469) (lf 112161729380396) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259970569) (lf 1130511270421233712) (lf 57729259970569) (lf 57729259970569)) (lf 13429788191944845590604)) (node (node (lf 44531361882121) (lf 11678277678) (lf 44531361882121) (lf 44531361882121)) (node (lf 12282388627) (lf 116560447045686) (lf 12282388627) (lf 12282388627)) (node (lf 1071971074081079438) (lf 1269864) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 9298276040563618513108)) (node (node (lf 118208171532423) (lf 7822194185559232315408) (lf 118208171532423) (lf 118208171532423)) (node (lf 12416639157) (lf 1130494775062216712) (lf 12416639157) (lf 12416639157)) (node (lf 1108003719927611542) (lf 7305649321597894688782) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3449251))) (node (node (node (lf 11074084997) (lf 3342661) (lf 11074084997) (lf 11074084997)) (node (lf 15503581351) (lf 117658213859356) (lf 15503581351) (lf 15503581351)) (node (lf 869299194305118384) (lf 747682760361295894) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990851) (lf 114361557975096) (lf 1990851) (lf 1990851))) (node (node (lf 42333143932933) (lf 878297594512916496) (lf 42333143932933) (lf 42333143932933)) (node (lf 25841409253391) (lf 9298023799943902789678) (lf 25841409253391) (lf 25841409253391)) (node (lf 1925323) (lf 1130511270958104632) (lf 1925323) (lf 1925323)) (lf 1957999)) (node (node (lf 14026940557) (lf 1116999922857476160) (lf 14026940557) (lf 14026940557)) (node (lf 101716973625493) (lf 9150548936441364922432) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027399313) (lf 138005219033192) (lf 14027399313) (lf 14027399313)) (lf 1117028513516142806)) (node (node (lf 1269899) (lf 98965710602256) (lf 1269899) (lf 1269899)) (node (lf 16711688377) (lf 738675560435449868) (lf 16711688377) (lf 16711688377)) (node (lf 1810587) (lf 130851414065166) (lf 1810587) (lf 1810587)) (lf 3457297))) (node (node (node (lf 4764852231) (lf 3424599) (lf 4764852231) (lf 4764852231)) (node (lf 12416589961) (lf 109961766567966) (lf 12416589961) (lf 12416589961)) (node (lf 125907840344261) (lf 792723704772952100) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547813) (lf 130855172161606) (lf 16443547813) (lf 16443547813))) (node (node (lf 7526974222789667537028) (lf 810737553593761820) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8781505959783715651726) (lf 8264961099116549947444) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939109294114897932) (lf 138001863475268) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 130857723101360)) (node (node (lf 10182981046450943836164) (lf 1135019264605519939) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 65424767508503) (lf 138551887888456) (lf 65424767508503) (lf 65424767508503)) (node (lf 16309215443) (lf 7305658325498614562824) (lf 16309215443) (lf 16309215443)) (lf 136905775554745)) (node (node (lf 10671546511) (lf 116557896908816) (lf 10671546511) (lf 10671546511)) (node (lf 2056383) (lf 16845471756) (lf 2056383) (lf 2056383)) (node (lf 6241820749) (lf 7674638250666331865110) (lf 6241820749) (lf 6241820749)) (lf 3490079)))) (node (node (node (node (lf 286727) (lf 3457327) (lf 286727) (lf 286727)) (node (lf 319523) (lf 9150368772665060474908) (lf 319523) (lf 319523)) (node (lf 12953559213) (lf 936833944174329870) (lf 12953559213) (lf 12953559213)) (node (lf 6376054815) (lf 107763145932836) (lf 6376054815) (lf 6376054815))) (node (node (lf 1188989885118226436) (lf 3195245) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 59926672416805) (lf 7527136367765052981292) (lf 59926672416805) (lf 59926672416805)) (node (lf 14430036103) (lf 11141341222) (lf 14430036103) (lf 14430036103)) (lf 1621361843598311524)) (node (node (lf 10671480967) (lf 810742501865848876) (lf 10671480967) (lf 10671480967)) (node (lf 1450157) (lf 9298167918430513791028) (lf 1450157) (lf 1450157)) (node (lf 16040730823) (lf 1130537660177088582) (lf 16040730823) (lf 16040730823)) (lf 139104664576181)) (node (node (lf 10256777044238822162438) (lf 7526974222785304559632) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076626847213796245654) (lf 138552827412566) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1761367) (lf 9002803818478277361676) (lf 1761367) (lf 1761367)) (lf 8389599297))) (node (node (node (lf 1089541) (lf 3473723) (lf 1089541) (lf 1089541)) (node (lf 15369281669) (lf 105563585773596) (lf 15369281669) (lf 15369281669)) (node (lf 12953575607) (lf 1130512368053829652) (lf 12953575607) (lf 12953575607)) (node (lf 1892581) (lf 9076626843361478115376) (lf 1892581) (lf 1892581))) (node (node (lf 11476770955) (lf 3441021) (lf 11476770955) (lf 11476770955)) (node (lf 130303739076749) (lf 9150593961442522431532) (lf 130303739076749) (lf 130303739076749)) (node (lf 110514274869385) (lf 1130517867491098672) (lf 110514274869385) (lf 110514274869385)) (lf 15906726061)) (node (node (lf 10035389090457605750796) (lf 1008913530995081268) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 31339638579237) (lf 136351656640566) (lf 31339638579237) (lf 31339638579237)) (node (lf 1712209) (lf 16846258284) (lf 1712209) (lf 1712209)) (lf 9298262528114529304756)) (node (node (lf 1237129) (lf 94567664025616) (lf 1237129) (lf 1237129)) (node (lf 136902151184567) (lf 891797947497889800) (lf 136902151184567) (lf 136902151184567)) (node (lf 761931) (lf 7305703364793423233038) (lf 761931) (lf 761931)) (lf 3178761))) (node (node (node (lf 13221601413) (lf 3293511) (lf 13221601413) (lf 13221601413)) (node (lf 100617059360903) (lf 138548935098396) (lf 100617059360903) (lf 100617059360903)) (node (lf 680003) (lf 882790749182656534) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 9002947957855609290808) (lf 7315726437) (lf 7315726437))) (node (node (lf 112709673787531) (lf 900827137522073616) (lf 112709673787531) (lf 112709673787531)) (node (lf 91277957943850287122169894) (lf 7822338317239982850094) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535388921925) (lf 138001058168888) (lf 44535388921925) (lf 44535388921925)) (lf 1958123)) (node (node (lf 1543675923) (lf 918844286085726280) (lf 1543675923) (lf 1543675923)) (node (lf 134702859460773) (lf 9298167925027583557696) (lf 134702859460773) (lf 134702859460773)) (node (lf 14027432137) (lf 1130537662727225452) (lf 14027432137) (lf 14027432137)) (lf 1112522164304265398)) (node (node (lf 10478164998020038606860) (lf 7527136352371890192400) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 516147) (lf 792710508485935116) (lf 516147) (lf 516147)) (node (lf 1826971) (lf 101165002326036) (lf 1826971) (lf 1826971)) (lf 3162391))) (node (node (node (lf 9597689991) (lf 3473755) (lf 9597689991) (lf 9597689991)) (node (lf 101166211170440) (lf 117658348077086) (lf 101166211170440) (lf 101166211170440)) (node (lf 125908377247941) (lf 1130512369127571492) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449944167) (lf 134154378182736) (lf 7449944167) (lf 7449944167))) (node (node (lf 7527046286980976582788) (lf 918823944650850332) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 26941189365777) (lf 7822284277342989189172) (lf 26941189365777) (lf 26941189365777)) (node (lf 130306155323589) (lf 1130534361507938372) (lf 130306155323589) (lf 130306155323589)) (lf 16443662547)) (node (node (lf 99516339626131) (lf 1008922877850550356) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407855654) (lf 117661435084876) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327135043605) (lf 96766150443016) (lf 64327135043605) (lf 64327135043605)) (lf 136905708437688)) (node (node (lf 1302685) (lf 136349106503696) (lf 1302685) (lf 1302685)) (node (lf 1400987) (lf 1071941932861472780) (lf 1400987) (lf 1400987)) (node (lf 6241755165) (lf 107762206408726) (lf 6241755165) (lf 6241755165)) (lf 3227941)))) (node (node (node (node (lf 1138821) (lf 3244337) (lf 1138821) (lf 1138821)) (node (lf 1400995) (lf 8264952078723155656732) (lf 1400995) (lf 1400995)) (node (lf 12685058205) (lf 85221681463310) (lf 12685058205) (lf 12685058205)) (node (lf 14967038111) (lf 8781587017975575740452) (lf 14967038111) (lf 14967038111))) (node (node (lf 9731907717) (lf 3244399) (lf 9731907717) (lf 9731907717)) (node (lf 90673421238059478307651620) (lf 105564659515436) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535120453701) (lf 1062940781927301158) (lf 44535120453701) (lf 44535120453701)) (lf 1621361843598295112)) (node (node (lf 1187857) (lf 918841537910636588) (lf 1187857) (lf 1187857)) (node (lf 1450129) (lf 138550545711156) (lf 1450129) (lf 1450129)) (node (lf 16040730767) (lf 16846028880) (lf 16040730767) (lf 16040730767)) (lf 139104933028021)) (node (node (lf 10671546503) (lf 9297861653864642740240) (lf 10671546503) (lf 10671546503)) (node (lf 66524279136309) (lf 138555109113976) (lf 66524279136309) (lf 66524279136309)) (node (lf 12618104422856248672278) (lf 114358605185036) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 211114286383168))) (node (node (node (lf 4630585349) (lf 3408193) (lf 4630585349) (lf 4630585349)) (node (lf 30239724199943) (lf 8265060165114212745244) (lf 30239724199943) (lf 30239724199943)) (node (lf 12819292319) (lf 85222084116500) (lf 12819292319) (lf 12819292319)) (node (lf 1876131) (lf 108863462883376) (lf 1876131) (lf 1876131))) (node (node (lf 7453250302387237781643) (lf 3383707) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709976289488486540) (lf 138550008840236) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 936859236700815496) (lf 138000521297968) (lf 936859236700815496) (lf 936859236700815496)) (lf 15906676909)) (node (node (lf 114908697059469) (lf 12215148598) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339638464533) (lf 109964048269376) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750363153) (lf 16846323828) (lf 53331750363153) (lf 53331750363153)) (lf 13798705064518622167094)) (node (node (lf 1515657) (lf 8264925050528321617936) (lf 1515657) (lf 1515657)) (node (lf 12953526453) (lf 16845438984) (lf 12953526453) (lf 12953526453)) (node (lf 1007711) (lf 7305739393590442262542) (lf 1007711) (lf 1007711)) (lf 3326217))) (node (node (node (lf 7231862348606289805445) (lf 3457357) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12416508069) (lf 8264925058224903012382) (lf 12416508069) (lf 12416508069)) (node (lf 1728707) (lf 936833944711200790) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 108864805060676) (lf 7315693637) (lf 7315693637))) (node (node (lf 112709673787525) (lf 1116999919636250640) (lf 112709673787525) (lf 112709673787525)) (node (lf 96218744414351) (lf 117659421818926) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535388872717) (lf 1130512371275055172) (lf 44535388872717) (lf 44535388872717)) (lf 1958063)) (node (node (lf 14161207443) (lf 13422362659) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 138551351017536) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101206673) (lf 5239505895649074839560) (lf 15101206673) (lf 15101206673)) (lf 66528440393785)) (node (node (lf 14832345229) (lf 7527172381168909221904) (lf 14832345229) (lf 14832345229)) (node (lf 1564861) (lf 882790748511567884) (lf 1564861) (lf 1564861)) (node (lf 2056395) (lf 936830093333495828) (lf 2056395) (lf 2056395)) (lf 3440925))) (node (node (node (lf 11208351879) (lf 3408225) (lf 11208351879) (lf 11208351879)) (node (lf 3154485291) (lf 138549069316126) (lf 3154485291) (lf 3154485291)) (node (lf 8412634141899923931268) (lf 1062939682415673380) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927751) (lf 15838576744) (lf 7449927751) (lf 7449927751))) (node (node (lf 17043571204103) (lf 1116999920441557020) (lf 17043571204103) (lf 17043571204103)) (node (lf 1369121227842879504) (lf 105565196386356) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 130306960629957) (lf 1130538759554515012) (lf 130306960629957) (lf 130306960629957)) (lf 9224480056519836713138)) (node (node (lf 14295474325) (lf 15033720928) (lf 14295474325) (lf 14295474325)) (node (lf 93696104730988573316399126) (lf 136353133035596) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 102762974726246480931749908) (lf 114358336749576) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2072827)) (node (node (lf 1581215) (lf 8264852999531353325596) (lf 1581215) (lf 1581215)) (node (lf 1548349) (lf 1107970729880502284) (lf 1548349) (lf 1548349)) (node (lf 16980386013) (lf 8707754997987748134934) (lf 16980386013) (lf 16980386013)) (lf 3162407)))) (node (node (node (node (lf 1138823) (lf 3359031) (lf 1138823) (lf 1138823)) (node (lf 10773132750418740527108) (lf 8264961085922410414108) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 16980091037) (lf 1130534357884059662) (lf 16980091037) (lf 16980091037)) (node (lf 15101305041) (lf 9076680881059448520742) (lf 15101305041) (lf 15101305041))) (node (node (lf 13490004101) (lf 3482023) (lf 13490004101) (lf 13490004101)) (node (lf 90673421238059478307602444) (lf 7896125292435443646508) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535120453641) (lf 1130537658029604902) (lf 44535120453641) (lf 44535120453641)) (lf 16040943787)) (node (node (lf 26939175854089) (lf 864786790463569966) (lf 26939175854089) (lf 26939175854089)) (node (lf 92487031301390908245950482) (lf 9150485880549023481910) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14966907023) (lf 1071971070926241872) (lf 14966907023) (lf 14966907023)) (lf 139104664461525)) (node (node (lf 14429642887) (lf 6420241635954756255760) (lf 14429642887) (lf 14429642887)) (node (lf 1405189058262908980) (lf 698136016694919176) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 135804116066455) (lf 6493929531958414721038) (lf 135804116066455) (lf 135804116066455)) (lf 3219847))) (node (node (node (lf 4630683653) (lf 3195205) (lf 4630683653) (lf 4630683653)) (node (lf 10847144907794593103878) (lf 8265096193911231774748) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4362543153) (lf 1098963531162615828) (lf 4362543153) (lf 4362543153)) (node (lf 1892515) (lf 130853695766576) (lf 1892515) (lf 1892515))) (node (node (lf 15944059559941) (lf 3342721) (lf 15944059559941) (lf 15944059559941)) (node (lf 26941189349415) (lf 9150404811357684154414) (lf 26941189349415) (lf 26941189349415)) (node (lf 1663051) (lf 1098975076504469552) (lf 1663051) (lf 1663051)) (lf 139104127590605)) (node (node (lf 14026940559) (lf 918841539252813888) (lf 14026940559) (lf 14026940559)) (node (lf 93091568025198314593337380) (lf 8265096213702441074752) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1712333) (lf 138004547862632) (lf 1712333) (lf 1712333)) (lf 136905775440055)) (node (node (lf 253979) (lf 7084360451406527102992) (lf 253979) (lf 253979)) (node (lf 16711622837) (lf 1130538755527983112) (lf 16711622837) (lf 16711622837)) (node (lf 1827037) (lf 8707754993589701623822) (lf 1827037) (lf 1827037)) (lf 3244303))) (node (node (node (lf 2617319431) (lf 3424597) (lf 2617319431) (lf 2617319431)) (node (lf 12416508041) (lf 8264961087021922041886) (lf 12416508041) (lf 12416508041)) (node (lf 97926681079912863791333380) (lf 1130534358420930582) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 130855037943876) (lf 16443613413) (lf 16443613413))) (node (node (lf 112710479093893) (lf 774708756574732316) (lf 112710479093893) (lf 112710479093893)) (node (lf 131403384938639) (lf 136351119769646) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344237589254090412032012) (lf 13154607172) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 15906513073)) (node (node (lf 46732801122323) (lf 963882476215304259) (lf 46732801122323) (lf 46732801122323)) (node (lf 1499191) (lf 116561655005256) (lf 1499191) (lf 1499191)) (node (lf 5704933395) (lf 7674485120582419595272) (lf 5704933395) (lf 5704933395)) (lf 8121131113)) (node (node (lf 10551816850382935736334) (lf 9150503874056812068880) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 2056381) (lf 936833944040112140) (lf 2056381) (lf 2056381)) (node (lf 6510321749) (lf 7674584207470803320854) (lf 6510321749) (lf 6510321749)) (lf 3359007))) (node (node (node (lf 13356032135) (lf 3309923) (lf 13356032135) (lf 13356032135)) (node (lf 15772000427) (lf 95669054717996) (lf 15772000427) (lf 15772000427)) (node (lf 12027736542807803314182) (lf 792724804284579878) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 6912794663) (lf 134156257230956) (lf 6912794663) (lf 6912794663))) (node (node (lf 81604190059559036492267526) (lf 864777994370547742) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 106114751783085) (lf 8265060178308352278580) (lf 106114751783085) (lf 106114751783085)) (node (lf 8117504253868195217548) (lf 16845946950) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 68727597867061)) (node (node (lf 99516339626117) (lf 16643981379) (lf 99516339626117) (lf 99516339626117)) (node (lf 135801968418983) (lf 9298167936022699835476) (lf 135801968418983) (lf 135801968418983)) (node (lf 134705007206597) (lf 7674485122781442850828) (lf 134705007206597) (lf 134705007206597)) (lf 114852565098911132447113276)) (node (node (lf 1581213) (lf 7527046286976412385308) (lf 1581213) (lf 1581213)) (node (lf 8389140541) (lf 747682759824424974) (lf 8389140541) (lf 8389140541)) (node (lf 14832803997) (lf 936831192845123606) (lf 14832803997) (lf 14832803997)) (lf 3309863))))) (node (node (node (node (node (lf 155653) (lf 3457325) (lf 155653) (lf 155653)) (node (lf 1843393) (lf 94568469331996) (lf 1843393) (lf 1843393)) (node (lf 8389107757) (lf 1130511268139532302) (lf 8389107757) (lf 8389107757)) (node (lf 1826911) (lf 135249997512726) (lf 1826911) (lf 1826911))) (node (node (lf 9740205138888510980100) (lf 3309929) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1417261) (lf 98967589650476) (lf 1417261) (lf 1417261)) (node (lf 127008023060679) (lf 1130512369261789222) (lf 127008023060679) (lf 127008023060679)) (lf 16577781927)) (node (node (lf 11745239183) (lf 10603749406) (lf 11745239183) (lf 11745239183)) (node (lf 12953460911) (lf 116560312827956) (lf 12953460911) (lf 12953460911)) (node (lf 14027415751) (lf 1071965573368102982) (lf 14027415751) (lf 14027415751)) (lf 136905641320661)) (node (node (lf 30238650327047) (lf 6420169578360718196752) (lf 30238650327047) (lf 30238650327047)) (node (lf 7010591510958326464662) (lf 123159664394326) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653364884) (lf 7674638245168773726220) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 1139548160517701820))) (node (node (node (lf 1335435) (lf 3326265) (lf 1335435) (lf 1335435)) (node (lf 15369347237) (lf 7896071240443822080028) (lf 15369347237) (lf 15369347237)) (node (lf 4228309039) (lf 747682760227078164) (lf 4228309039) (lf 4228309039)) (node (lf 876647) (lf 130853024677926) (lf 876647) (lf 876647))) (node (node (lf 1138699) (lf 3219847) (lf 1138699) (lf 1138699)) (node (lf 130304007577765) (lf 8265096202707324796972) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729796874249) (lf 891809493645049904) (lf 57729796874249) (lf 57729796874249)) (lf 13429720636300764741676)) (node (node (lf 44533509398541) (lf 11677491246) (lf 44533509398541) (lf 44533509398541)) (node (lf 16308953267) (lf 117659958689846) (lf 16308953267) (lf 16308953267)) (node (lf 1071978771065159822) (lf 1007720) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 9298276040563618513076)) (node (node (lf 118209782210711) (lf 8264916043329066860560) (lf 118209782210711) (lf 118209782210711)) (node (lf 136901614297269) (lf 792718755695558664) (lf 136901614297269) (lf 136901614297269)) (node (lf 1108007568553853078) (lf 6494001589552452780046) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3482023))) (node (node (node (lf 13221568645) (lf 3162439) (lf 13221568645) (lf 13221568645)) (node (lf 12282290311) (lf 9298167905236374257692) (lf 12282290311) (lf 12282290311)) (node (lf 565315) (lf 1130494776001740822) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 936849884542795832) (lf 1990819) (lf 1990819))) (node (node (lf 42334217805837) (lf 864770297789153296) (lf 42334217805837) (lf 42334217805837)) (node (lf 34637770711055) (lf 105564793733166) (lf 34637770711055) (lf 34637770711055)) (node (lf 1663115) (lf 1130512370469748792) (lf 1663115) (lf 1663115)) (lf 1648378493627318318)) (node (node (lf 14026940553) (lf 1135012667535679552) (lf 14026940553) (lf 14026940553)) (node (lf 134702591025317) (lf 9298122889031309770816) (lf 134702591025317) (lf 134702591025317)) (node (lf 1843409) (lf 1071986464089030764) (lf 1843409) (lf 1843409)) (lf 1117028513516142774)) (node (node (lf 1286173) (lf 7527091316375616405520) (lf 1286173) (lf 1286173)) (node (lf 2039993) (lf 747682759690207244) (lf 2039993) (lf 2039993)) (node (lf 1827027) (lf 135249460641806) (lf 1827027) (lf 1827027)) (lf 3522833))) (node (node (node (lf 2617434119) (lf 3359067) (lf 2617434119) (lf 2617434119)) (node (lf 828759099600830600) (lf 9150503881753393463326) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 112713432342661) (lf 828752501791981604) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369543845) (lf 135253218738246) (lf 15369543845) (lf 15369543845))) (node (node (lf 7527046280383705464964) (lf 819744752848519196) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959783715618958) (lf 100067638165556) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130305886871749) (lf 1062957274601717828) (lf 130305886871749) (lf 130305886871749)) (lf 15973613744)) (node (node (lf 10537312403) (lf 13691543628) (lf 10537312403) (lf 10537312403)) (node (lf 30239992635415) (lf 8265096220299510841420) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430134419) (lf 7231916385199915925512) (lf 14430134419) (lf 14430134419)) (lf 16712122612)) (node (node (lf 12819095703) (lf 117657408552976) (lf 12819095703) (lf 12819095703)) (node (lf 1466539) (lf 85221547245580) (lf 1466539) (lf 1466539)) (node (lf 8389369941) (lf 7305739397988488773654) (lf 8389369941) (lf 8389369941)) (lf 3522847)))) (node (node (node (node (lf 548871) (lf 3506479) (lf 548871) (lf 548871)) (node (lf 417827) (lf 95667980976156) (lf 417827) (lf 417827)) (node (lf 12953559197) (lf 1130517865209397262) (lf 12953559197) (lf 12953559197)) (node (lf 15101321431) (lf 108862657576996) (lf 15101321431) (lf 15101321431))) (node (node (lf 9731907719) (lf 3244397) (lf 9731907719) (lf 9731907719)) (node (lf 59926672416781) (lf 7822284272944942678060) (lf 59926672416781) (lf 59926672416781)) (node (lf 15503777927) (lf 16845684774) (lf 15503777927) (lf 15503777927)) (lf 1621353597059760200)) (node (node (lf 11745222791) (lf 878307491996762156) (lf 11745222791) (lf 11745222791)) (node (lf 12953460909) (lf 123157382692916) (lf 12953460909) (lf 12953460909)) (node (lf 14027382927) (lf 1107994370387132486) (lf 14027382927) (lf 14027382927)) (lf 134706483601589)) (node (node (lf 10671546515) (lf 7822122127965194256400) (lf 10671546515) (lf 10671546515)) (node (lf 9076653869361651826838) (lf 9298276029010826690656) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426780905495) (lf 101164465455116) (lf 65426780905495) (lf 65426780905495)) (lf 8389402689))) (node (node (node (lf 872488965) (lf 3506491) (lf 872488965) (lf 872488965)) (node (lf 125906229502117) (lf 109961632350236) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575599) (lf 936833944576983060) (lf 12953575599) (lf 12953575599)) (node (lf 1925349) (lf 7305793455477668479024) (lf 1925349) (lf 1925349))) (node (node (lf 13624254603) (lf 3473789) (lf 13624254603) (lf 13624254603)) (node (lf 6936768500368374268044) (lf 9298167914032467279916) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912455598217) (lf 11812429872) (lf 114912455598217) (lf 114912455598217)) (lf 130307900154029)) (node (node (lf 10035389090457605734408) (lf 12080930868) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 31339638579221) (lf 138550679928886) (lf 31339638579221) (lf 31339638579221)) (node (lf 53331750395977) (lf 15973179502) (lf 53331750395977) (lf 53331750395977)) (lf 9298276040562678857908)) (node (node (lf 1515671) (lf 6715398548333900709904) (lf 1515671) (lf 1515671)) (node (lf 1515703) (lf 1130512367248523272) (lf 1515703) (lf 1515703)) (node (lf 1007709) (lf 7674638246268285353998) (lf 1007709) (lf 1007709)) (lf 3211529))) (node (node (node (lf 11074183301) (lf 3342663) (lf 11074183301) (lf 11074183301)) (node (lf 127005875364007) (lf 7527046288075924013086) (lf 127005875364007) (lf 127005875364007)) (node (lf 1614019) (lf 1130511268676403222) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 12348883000) (lf 7852597349) (lf 7852597349))) (node (node (lf 95118293049483) (lf 918813493921603600) (lf 95118293049483) (lf 95118293049483)) (node (lf 91277957943850287122169870) (lf 9298077843139431333934) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928551710789) (lf 1130533261190987832) (lf 59928551710789) (lf 59928551710789)) (lf 16040943791)) (node (node (lf 10134659219) (lf 918844280247222339) (lf 10134659219) (lf 10134659219)) (node (lf 134702322458773) (lf 123158187999296) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101206733) (lf 1130537662861443182) (lf 15101206733) (lf 15101206733)) (lf 2039929)) (node (node (lf 85837127663780156267462668) (lf 8265006115321614434320) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 417835) (lf 828739301008433164) (lf 417835) (lf 417835)) (node (lf 1728715) (lf 107762072190996) (lf 1728715) (lf 1728715)) (lf 3277079))) (node (node (node (lf 11208302727) (lf 3539291) (lf 11208302727) (lf 11208302727)) (node (lf 101166882275464) (lf 9150593953745941037086) (lf 101166882275464) (lf 101166882275464)) (node (lf 117111747289221) (lf 11007123492) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986815079) (lf 135253889826896) (lf 7986815079) (lf 7986815079))) (node (node (lf 1171471) (lf 918820090991370268) (lf 1171471) (lf 1171471)) (node (lf 35737416622097) (lf 8265006135112823734324) (lf 35737416622097) (lf 35737416622097)) (node (lf 114912724033677) (lf 1098986071620747332) (lf 114912724033677) (lf 114912724033677)) (lf 16443662515)) (node (node (lf 117110136283283) (lf 14227767363) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104730989123407855638) (lf 9150593979034708475980) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544308438262509879364) (lf 792708308187611144) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 16712122552)) (node (node (lf 12953313437) (lf 138548129792016) (lf 12953313437) (lf 12953313437)) (node (lf 2056363) (lf 1130534357749841932) (lf 2056363) (lf 2056363)) (node (lf 8389369885) (lf 7674737329858134196246) (lf 8389369885) (lf 8389369885)) (lf 3260709)))) (node (node (node (node (lf 1204357) (lf 3309873) (lf 1204357) (lf 1204357)) (node (lf 1466531) (lf 9150395794262824747036) (lf 1466531) (lf 1466531)) (node (lf 16980091061) (lf 137998239596558) (lf 16980091061) (lf 16980091061)) (node (lf 1826975) (lf 11006705700) (lf 1826975) (lf 1826975))) (node (node (lf 9731907717) (lf 3285391) (lf 9731907717) (lf 9731907717)) (node (lf 90673421184014633310388236) (lf 7527172396562072010796) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57729259987013) (lf 1130533259983028262) (lf 57729259987013) (lf 57729259987013)) (lf 7449976939)) (node (node (lf 9346855575561) (lf 1008913530458210348) (lf 9346855575561) (lf 9346855575561)) (node (lf 1466419) (lf 7379562420672666271798) (lf 1466419) (lf 1466419)) (node (lf 16040681671) (lf 114359612014672) (lf 16040681671) (lf 16040681671)) (lf 136905641205973)) (node (node (lf 12282224791) (lf 85771570872336) (lf 12282224791) (lf 12282224791)) (node (lf 66524816023607) (lf 107762542403652) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804116164807) (lf 9396092940) (lf 135804116164807) (lf 135804116164807)) (lf 1729450434685042752))) (node (node (node (lf 2483134469) (lf 3473729) (lf 2483134469) (lf 2483134469)) (node (lf 56628540203047) (lf 9150503880653881835548) (lf 56628540203047) (lf 56628540203047)) (node (lf 12819226783) (lf 1062934734143586324) (lf 12819226783) (lf 12819226783)) (node (lf 1925351) (lf 891809490222497840) (lf 1925351) (lf 1925351))) (node (node (lf 1155085) (lf 3178881) (lf 1155085) (lf 1155085)) (node (lf 8707709974640019669132) (lf 8264952088618760306734) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 110514207752328) (lf 1062946279485440048) (lf 110514207752328) (lf 110514207752328)) (lf 16980484301)) (node (node (lf 9731956873) (lf 900825483422752832) (lf 9731956873) (lf 9731956873)) (node (lf 64325255864357) (lf 7822338327135587500096) (lf 64325255864357) (lf 64325255864357)) (node (lf 1513254010118275088) (lf 16510050422) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 136905775538391)) (node (node (lf 101165137297544) (lf 9150368766067990708240) (lf 101165137297544) (lf 101165137297544)) (node (lf 12953526453) (lf 137997836943368) (lf 12953526453) (lf 12953526453)) (node (lf 680011) (lf 107761669537806) (lf 680011) (lf 680011)) (lf 3195149))) (node (node (node (lf 1105927) (lf 3490125) (lf 1105927) (lf 1105927)) (node (lf 11208532105) (lf 95668115193886) (lf 11208532105) (lf 11208532105)) (node (lf 1613893) (lf 16845553686) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 114362363281476) (lf 7315693605) (lf 7315693605))) (node (node (lf 112710479126669) (lf 10939924496) (lf 112710479126669) (lf 112710479126669)) (node (lf 131403384971431) (lf 9150593962542034059310) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928820162573) (lf 936856485035114564) (lf 59928820162573) (lf 59928820162573)) (lf 16040911023)) (node (node (lf 7748434236364146507923) (lf 13422362691) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 9150503904843137646664) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728595) (lf 6493884492663606050824) (lf 1728595) (lf 1728595)) (lf 8121147497)) (node (node (lf 103914386137229) (lf 109960827043856) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548467) (lf 1130511268005314572) (lf 1548467) (lf 1548467)) (node (lf 1663131) (lf 8781587009179482718228) (lf 1663131) (lf 1663131)) (lf 3473693))) (node (node (node (lf 13355835527) (lf 3473761) (lf 13355835527) (lf 13355835527)) (node (lf 7181033515) (lf 7527055302971760164908) (lf 7181033515) (lf 7181033515)) (node (lf 8412670170696942895236) (lf 1071946881670430756) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927719) (lf 15972810856) (lf 7449927719) (lf 7449927719))) (node (node (lf 25839664226311) (lf 10940022812) (lf 25839664226311) (lf 25839664226311)) (node (lf 1369129474381430800) (lf 9150485879449511854132) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 121509793800333) (lf 936857584546742342) (lf 121509793800333) (lf 121509793800333)) (lf 2007157)) (node (node (lf 12147925125) (lf 15033172035) (lf 12147925125) (lf 12147925125)) (node (lf 101717107957927) (lf 138552156323916) (lf 101717107957927) (lf 101717107957927)) (node (lf 12544308438262509764628) (lf 9127657480) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 2056435)) (node (node (lf 1843359) (lf 9150296715071022415900) (lf 1843359) (lf 1843359)) (node (lf 4362575925) (lf 1130538755796418572) (lf 4362575925) (lf 4362575925)) (node (lf 15101304989) (lf 8781541974282720559126) (lf 15101304989) (lf 15101304989)) (lf 3211559)))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 1204359) (lf 1204359)) (node (lf 10773348923200854310916) (lf 9297978754052024352796) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1564735) (lf 1098963530759962638) (lf 1564735) (lf 1564735)) (node (lf 123709958095056) (lf 108862791794726) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1187977) (lf 3252619) (lf 1187977) (lf 1187977)) (node (lf 95119232770189) (lf 8265060173910305767468) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259986953) (lf 1107976778201088038) (lf 57729259986953) (lf 57729259986953)) (lf 9224444023324234301610)) (node (node (lf 44531361898505) (lf 900827139535339566) (lf 44531361898505) (lf 44531361898505)) (node (lf 12282405043) (lf 109963377180726) (lf 12282405043) (lf 12282405043)) (node (lf 16040648847) (lf 1130534362313244752) (lf 16040648847) (lf 16040648847)) (lf 139104664461493)) (node (node (lf 14429905047) (lf 7084324422609508073488) (lf 14429905047) (lf 14429905047)) (node (lf 1405189058732695606) (lf 698139315229851656) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1108007568553951430) (lf 7305586271203111387150) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3285391))) (node (node (node (lf 4630814725) (lf 3227973) (lf 4630814725) (lf 4630814725)) (node (lf 10847144912192639614982) (lf 9298113862040845713436) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 11806208975238779568176) (lf 1107970730417373204) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990891) (lf 134152230699056) (lf 1990891) (lf 1990891))) (node (node (lf 24740957921293) (lf 774708755769425936) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941189316623) (lf 100067235512366) (lf 26941189316623) (lf 26941189316623)) (node (lf 1679563) (lf 1107982275759226928) (lf 1679563) (lf 1679563)) (lf 139104127590573)) (node (node (lf 9731940489) (lf 954868679756505152) (lf 9731940489) (lf 9731940489)) (node (lf 93091568025198314593337364) (lf 9150539929242110165056) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027432081) (lf 130852286480488) (lf 14027432081) (lf 14027432081)) (lf 136905775308983)) (node (node (lf 1286299) (lf 7822230214356251344912) (lf 1286299) (lf 1286299)) (node (lf 16711622837) (lf 698136016963354636) (lf 16711622837) (lf 16711622837)) (node (lf 1810643) (lf 9076689875064563744782) (lf 1810643) (lf 1810643)) (lf 3293455))) (node (node (node (lf 4764803079) (lf 3473749) (lf 4764803079) (lf 4764803079)) (node (lf 12416589989) (lf 100066161770526) (lf 12416589989) (lf 12416589989)) (node (lf 97926681115941660810297348) (lf 1107970730551590934) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 134153572876356) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552835717) (lf 878296495806578716) (lf 112711552835717) (lf 112711552835717)) (node (lf 7010555477762724118670) (lf 138550143057966) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827885064449117683724) (lf 13154345028) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 15973843152)) (node (node (lf 46732801187861) (lf 1008918477656555596) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772796967) (lf 117661166649416) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430150867) (lf 78074452492296) (lf 14430150867) (lf 14430150867)) (lf 8121131065)) (node (node (lf 10551960965571011592206) (lf 112159850332176) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564851) (lf 1130517865075179532) (lf 1564851) (lf 1564851)) (node (lf 6510321741) (lf 7305658333195195957270) (lf 6510321741) (lf 6510321741)) (lf 3408159))) (node (node (node (lf 1122313) (lf 3178857) (lf 1122313) (lf 1122313)) (node (lf 11745452171) (lf 7084360466799689891884) (lf 11745452171) (lf 11745452171)) (node (lf 98531217821732469624815622) (lf 1130504672680280102) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577847527) (lf 135256305746036) (lf 16577847527) (lf 16577847527))) (node (node (lf 9961448974183116652550) (lf 918821190502998046) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11879702701) (lf 9150503893848021368884) (lf 11879702701) (lf 11879702701)) (node (lf 8707800064226900869260) (lf 108862053875782) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 66528305913909)) (node (node (lf 117110136348821) (lf 16912449571) (lf 117110136348821) (lf 117110136348821)) (node (lf 135801968418967) (lf 123159530176596) (lf 135801968418967) (lf 135801968418967)) (node (lf 121510330671253) (lf 6493920523659648335884) (lf 121510330671253) (lf 121510330671253)) (lf 139104664527037)) (node (node (lf 1843357) (lf 7895981168451274506268) (lf 1843357) (lf 1843357)) (node (lf 4094074925) (lf 792718756098211854) (lf 4094074925) (lf 4094074925)) (node (lf 16980353229) (lf 8707800033984021921814) (lf 16980353229) (lf 16980353229)) (lf 3326247))))) (node (node (node (node (node (lf 90119) (lf 3506477) (lf 90119) (lf 90119)) (node (lf 1008911880251736208) (lf 7822203199355556839452) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 8389107741) (lf 891797947900542990) (lf 8389107741) (lf 8389107741)) (node (lf 6510338135) (lf 96768029491236) (lf 6510338135) (lf 6510338135))) (node (node (lf 1188989884648439812) (lf 3342697) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 59926672416811) (lf 8264961094718503436332) (lf 59926672416811) (lf 59926672416811)) (node (lf 118210990497927) (lf 936839992360697894) (lf 118210990497927) (lf 118210990497927)) (lf 15503777959)) (node (node (lf 10671480971) (lf 783720904101576748) (lf 10671480971) (lf 10671480971)) (node (lf 11879702673) (lf 117659824472116) (lf 11879702673) (lf 11879702673)) (node (lf 14027415695) (lf 1130534361642156102) (lf 14027415695) (lf 14027415695)) (lf 136905641320629)) (node (node (lf 47832447049751) (lf 7084252365015470014480) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925158) (lf 9298276023513268551766) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098995421161226388) (lf 792710507210866700) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 9335178535360133824700))) (node (node (node (lf 1597579) (lf 3359035) (lf 1597579) (lf 1597579)) (node (lf 12148056197) (lf 8265006121918684200988) (lf 12148056197) (lf 12148056197)) (node (lf 4228309023) (lf 882790749048438804) (lf 4228309023) (lf 4228309023)) (node (lf 843843) (lf 135251071254566) (lf 843843) (lf 843843))) (node (node (lf 1006739467) (lf 3391869) (lf 1006739467) (lf 1006739467)) (node (lf 103915460010125) (lf 116559775957036) (lf 103915460010125) (lf 103915460010125)) (node (lf 12101424440460528091144) (lf 1130512369932877872) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 16980484331)) (node (node (lf 44533509398537) (lf 864790088998453300) (lf 44533509398537) (lf 44533509398537)) (node (lf 8929043885775664726162) (lf 9150593966940080570422) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1071978771065127054) (lf 2056296) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 9298276040563618382004)) (node (node (lf 7896026205551422750854) (lf 9150359758868735950864) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953526455) (lf 882790748243132424) (lf 12953526455) (lf 12953526455)) (node (lf 9076798001593970114710) (lf 91268994875406) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3514795))) (node (node (node (lf 10000375941) (lf 3211591) (lf 10000375941) (lf 10000375941)) (node (lf 15503646887) (lf 123155772080156) (lf 15503646887) (lf 15503646887)) (node (lf 581699) (lf 792718756635082774) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 8707800052675719594040) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 81000834017446539126980612) (lf 878307490117713936) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 61026049777679) (lf 7527172397661583638574) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772246155) (lf 1130517868027969592) (lf 15772246155) (lf 15772246155)) (lf 201218077835310)) (node (node (lf 114910844559497) (lf 12886237248) (lf 114910844559497) (lf 114910844559497)) (node (lf 134702591025301) (lf 117660629778496) (lf 134702591025301) (lf 134702591025301)) (node (lf 1712273) (lf 1130534364192292972) (lf 1712273) (lf 1712273)) (lf 1117028513516011702)) (node (node (lf 10478020865789331144716) (lf 9297978747454954586128) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 499763) (lf 1130494775330652172) (lf 499763) (lf 499763)) (node (lf 1827019) (lf 7674521155976508391444) (lf 1827019) (lf 1827019)) (lf 3195157))) (node (node (node (lf 4764917767) (lf 3391835) (lf 4764917767) (lf 4764917767)) (node (lf 101166882275492) (lf 112160789856286) (lf 101166882275492) (lf 101166882275492)) (node (lf 117111478853765) (lf 882795697320525860) (lf 117111478853765) (lf 117111478853765)) (node (lf 1099008066820014244) (lf 13959495760) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 7527046286980976582794) (lf 864780749122306076) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1450033) (lf 7379562419573154644020) (lf 1450033) (lf 1450033)) (node (lf 112713566560397) (lf 1130533261996294212) (lf 112713566560397) (lf 112713566560397)) (lf 15839396016)) (node (node (lf 12147925139) (lf 13690830915) (lf 12147925139) (lf 12147925139)) (node (lf 65424633159703) (lf 9298113888429124780108) (lf 65424633159703) (lf 65424633159703)) (node (lf 16309182611) (lf 7305703361494888349704) (lf 16309182611) (lf 16309182611)) (lf 136905708437688)) (node (node (lf 12819095695) (lf 123154966773776) (lf 12819095695) (lf 12819095695)) (node (lf 1466523) (lf 76974069186572) (lf 1466523) (lf 1466523)) (node (lf 6241820701) (lf 7674674279463350894614) (lf 6241820701) (lf 6241820701)) (lf 3178789)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178801) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 7084360458003596869660) (lf 1351843) (lf 1351843)) (node (lf 16980123837) (lf 10403037198) (lf 16980123837) (lf 16980123837)) (node (lf 1843423) (lf 114360215797796) (lf 1843423) (lf 1843423))) (node (node (lf 1122439) (lf 3309933) (lf 1122439) (lf 1122439)) (node (lf 59926403915789) (lf 8265006130714777223212) (lf 59926403915789) (lf 59926403915789)) (node (lf 8486466154191170060422) (lf 91269867831334) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 13282196222757368004680)) (node (node (lf 11745353871) (lf 900827139401121836) (lf 11745353871) (lf 11745353871)) (node (lf 11879686289) (lf 9298276004821570879540) (lf 11879686289) (lf 11879686289)) (node (lf 16040845521) (lf 1130538759688732742) (lf 16040845521) (lf 16040845521)) (lf 139104933028069)) (node (node (lf 12282159251) (lf 8264843985735028801552) (lf 12282159251) (lf 12282159251)) (node (lf 1515577) (lf 136354475212896) (lf 1515577) (lf 1515577)) (node (lf 12618104422856248672326) (lf 107761535320076) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 8120967233))) (node (node (node (lf 1409359877) (lf 3350935) (lf 1409359877) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 7822338307344378200092) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575583) (lf 10403086356) (lf 12953575583) (lf 12953575583)) (node (lf 1990885) (lf 107763951239216) (lf 1990885) (lf 1990885))) (node (node (lf 11476787339) (lf 3506557) (lf 11476787339) (lf 11476787339)) (node (lf 8707709976289488486564) (lf 123156845821996) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114362699792580) (lf 16845766704) (lf 114362699792580) (lf 114362699792580)) (lf 16980484325)) (node (node (lf 79724190736521) (lf 12080144436) (lf 79724190736521) (lf 79724190736521)) (node (lf 29140480991253) (lf 8265042170506912530496) (lf 29140480991253) (lf 29140480991253)) (node (lf 44535388905489) (lf 16846274670) (lf 44535388905489) (lf 44535388905489)) (lf 2023543)) (node (node (lf 1220745) (lf 7527055287578597376016) (lf 1220745) (lf 1220745)) (node (lf 16711622839) (lf 936833943771676680) (lf 16711622839) (lf 16711622839)) (node (lf 778323) (lf 96766553096206) (lf 778323) (lf 778323)) (lf 3227913))) (node (node (node (lf 13221666949) (lf 3457353) (lf 13221666949) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 8264916051025648255006) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630403) (lf 891797948437413910) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 134152767569976) (lf 7047258181) (lf 7047258181))) (node (node (lf 112710479093899) (lf 918841536031588368) (lf 112710479093899) (lf 112710479093899)) (node (lf 97318524510375) (lf 112161863598126) (lf 97318524510375) (lf 97318524510375)) (node (lf 59928551710733) (lf 1130538758749208632) (lf 59928551710733) (lf 59928551710733)) (lf 1958119)) (node (node (lf 14161191059) (lf 918844288233209928) (lf 14161191059) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 9298276011418640646208) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14027432081) (lf 1130538762373087342) (lf 14027432081) (lf 14027432081)) (lf 8121147509)) (node (node (lf 10537312397) (lf 9298023783451228373008) (lf 10537312397) (lf 10537312397)) (node (lf 1007659) (lf 828747552983023628) (lf 1007659) (lf 1007659)) (node (lf 2056403) (lf 108861583835156) (lf 2056403) (lf 2056403)) (lf 3375389))) (node (node (node (lf 13355786375) (lf 3318163) (lf 13355786375) (lf 13355786375)) (node (lf 101166882259080) (lf 123155906297886) (lf 101166882259080) (lf 101166882259080)) (node (lf 8412670172896167502018) (lf 16845668388) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047274567) (lf 1071971067906293840) (lf 7047274567) (lf 7047274567))) (node (node (lf 17043571204107) (lf 918841536836894748) (lf 17043571204107) (lf 17043571204107)) (node (lf 35737416605713) (lf 9150449850652492824628) (lf 35737416605713) (lf 35737416605713)) (node (lf 121510062301325) (lf 1130537660042870852) (lf 121510062301325) (lf 121510062301325)) (lf 16577880275)) (node (node (lf 10537312389) (lf 1008923977362178134) (lf 10537312389) (lf 10537312389)) (node (lf 93696104703966975552176150) (lf 9298167931624653324364) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12544200348022960848916) (lf 107761266884616) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 16712106168)) (node (node (lf 15100797085) (lf 6346391615862070296604) (lf 15100797085) (lf 15100797085)) (node (lf 2056347) (lf 1098963530625744908) (lf 2056347) (lf 2056347)) (node (lf 15101305045) (lf 108861718052886) (lf 15101305045) (lf 15101305045)) (lf 3309861)))) (node (node (node (node (lf 1335429) (lf 3162419) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 9297969746852769595420) (lf 1351717) (lf 1351717)) (node (lf 12684992669) (lf 1062934733740933134) (lf 12684992669) (lf 12684992669)) (node (lf 1843297) (lf 96768163708966) (lf 1843297) (lf 1843297))) (node (node (lf 1122437) (lf 3309935) (lf 1122437) (lf 1122437)) (node (lf 90673421238059478307651596) (lf 109962706092076) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 40136939708425) (lf 1071947981182058534) (lf 40136939708425) (lf 40136939708425)) (lf 16040960235)) (node (node (lf 26939175854093) (lf 11544059948) (lf 26939175854093) (lf 26939175854093)) (node (lf 3691421747) (lf 8265006136212335362102) (lf 3691421747) (lf 3691421747)) (node (lf 13624729743) (lf 138002668781648) (lf 13624729743) (lf 13624729743)) (lf 136905641205941)) (node (node (lf 14429708439) (lf 9297870661063897497616) (lf 14429708439) (lf 14429708439)) (node (lf 66524816023605) (lf 130852286586990) (lf 66524816023605) (lf 66524816023605)) (node (lf 118211661586583) (lf 129751768203276) (lf 118211661586583) (lf 118211661586583)) (lf 3162371))) (node (node (node (lf 4630618117) (lf 3522881) (lf 4630618117) (lf 4630618117)) (node (lf 10846928735012479320070) (lf 9298077833243826683932) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 864796144030826654) (lf 1071941933398343700) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1990887) (lf 114361021104176) (lf 1990887) (lf 1990887))) (node (node (lf 15944059559947) (lf 3211649) (lf 15944059559947) (lf 15944059559947)) (node (lf 8707709976289488437388) (lf 98967723868206) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114362699792520) (lf 1130533260654116912) (lf 114362699792520) (lf 114362699792520)) (lf 16980484269)) (node (node (lf 114908697059465) (lf 900827140743299136) (lf 114908697059465) (lf 114908697059465)) (node (lf 64325255864341) (lf 8265060184905422045248) (lf 64325255864341) (lf 64325255864341)) (node (lf 14027432137) (lf 16846340214) (lf 14027432137) (lf 14027432137)) (lf 136905775538359)) (node (node (lf 1269787) (lf 9297942718657935556624) (lf 1269787) (lf 1269787)) (node (lf 136902151184565) (lf 1062934733338279944) (lf 136902151184565) (lf 136902151184565)) (node (lf 1007699) (lf 108861181181966) (lf 1007699) (lf 1007699)) (lf 3244301))) (node (node (node (lf 1006706695) (lf 3244369) (lf 1006706695) (lf 1006706695)) (node (lf 12416589991) (lf 8264952079822667284510) (lf 12416589991) (lf 12416589991)) (node (lf 46734412161093) (lf 85222218334230) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 13154189380) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552868493) (lf 9664225296) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015105872015) (lf 9298167915131978907694) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928551661581) (lf 1130517868833275972) (lf 59928551661581) (lf 59928551661581)) (lf 16040960209)) (node (node (lf 1220629) (lf 13423370312) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 9298077857433082495048) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839167571) (lf 7674476113383164837896) (lf 5839167571) (lf 5839167571)) (lf 8121147449)) (node (node (lf 8117414155484147122316) (lf 7822338300747308433424) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548459) (lf 891797947766325260) (lf 1548459) (lf 1548459)) (node (lf 9224371956932425629850) (lf 9932963860) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3490077))) (node (node (node (lf 11208417415) (lf 3514795) (lf 11208417415) (lf 11208417415)) (node (lf 11745468587) (lf 8264925065921484406828) (lf 11745468587) (lf 11745468587)) (node (lf 8412670172895966150788) (lf 1098968479434702884) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986798663) (lf 16375513192) (lf 7986798663) (lf 7986798663))) (node (node (lf 25840603766799) (lf 10469531676) (lf 25840603766799) (lf 25840603766799)) (node (lf 1369129474381414416) (lf 109963242962996) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 130305886822541) (lf 1130517868967493702) (lf 130305886822541) (lf 130305886822541)) (lf 68727329415221)) (node (node (lf 14295408773) (lf 15033983072) (lf 14295408773) (lf 14295408773)) (node (lf 101717107859607) (lf 117661971955796) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470319301) (lf 134149546344456) (lf 134704470319301) (lf 134704470319301)) (lf 2056427)) (node (node (lf 12953313425) (lf 9297870667660967264284) (lf 12953313425) (lf 12953313425)) (node (lf 4362575917) (lf 698140415144149006) (lf 4362575917) (lf 4362575917)) (node (lf 14832804045) (lf 9076689879462610255894) (lf 14832804045) (lf 14832804045)) (lf 3227943)))) (node (node (node (node (lf 1335431) (lf 3178809) (lf 1335431) (lf 1335431)) (node (lf 10773348927598900822020) (lf 100066027552796) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4362592311) (lf 1130537656418992142) (lf 4362592311) (lf 4362592311)) (node (lf 843877) (lf 9076689888258703278118) (lf 843877) (lf 843877))) (node (node (lf 13490069641) (lf 3277175) (lf 13490069641) (lf 13490069641)) (node (lf 130303739125925) (lf 9150503889449974857772) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729796874309) (lf 1130538757541249062) (lf 57729796874309) (lf 57729796874309)) (lf 1941613)) (node (node (lf 44533509398543) (lf 918829992434565166) (lf 44533509398543) (lf 44533509398543)) (node (lf 12148170899) (lf 9150503894947532996662) (lf 12148170899) (lf 12148170899)) (node (lf 1071978771065159878) (lf 1130537660848177232) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 139104664330421)) (node (node (lf 118208171532435) (lf 7379472327789397770256) (lf 118208171532435) (lf 118208171532435)) (node (lf 1405189058732695604) (lf 1130485978969063432) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 999917328870719638) (lf 7674521152677973508110) (lf 999917328870719638) (lf 999917328870719638)) (lf 3293443))) (node (node (node (lf 9463472261) (lf 3260741) (lf 9463472261) (lf 9463472261)) (node (lf 12282355879) (lf 116558702215196) (lf 12282355879) (lf 12282355879)) (node (lf 12953575609) (lf 1130538756333289492) (lf 12953575609) (lf 12953575609)) (node (lf 1925315) (lf 107764488110136) (lf 1925315) (lf 1925315))) (node (node (lf 42333143965709) (lf 878296495001272336) (lf 42333143965709) (lf 42333143965709)) (node (lf 61026184060967) (lf 7896071250339426730030) (lf 61026184060967) (lf 61026184060967)) (node (lf 15772262603) (lf 1130538758212337712) (lf 15772262603) (lf 15772262603)) (lf 139104127393965)) (node (node (lf 114908697043081) (lf 1008911880586788928) (lf 114908697043081) (lf 114908697043081)) (node (lf 99517816152213) (lf 9298113881832055013440) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101206729) (lf 138004682096744) (lf 15101206729) (lf 15101206729)) (lf 135805995245751)) (node (node (lf 1302683) (lf 9150395787665754980368) (lf 1302683) (lf 1302683)) (node (lf 1581241) (lf 698139315498287116) (lf 1581241) (lf 1581241)) (node (lf 1810635) (lf 114358739402766) (lf 1810635) (lf 1810635)) (lf 3375377))) (node (node (node (lf 1543626759) (lf 3539285) (lf 1543626759) (lf 1543626759)) (node (lf 11879620745) (lf 7896071241543333707806) (lf 11879620745) (lf 11879620745)) (node (lf 97926681115943859833552900) (lf 1130538756467507222) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676901) (lf 114362497499206) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552966797) (lf 783715955829489692) (lf 112711552966797) (lf 112711552966797)) (node (lf 8781505959783715651750) (lf 7379517383576880857140) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344827939109294114947084) (lf 16845930564) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 15973843120)) (node (node (lf 46732801122309) (lf 1008918473160097859) (lf 46732801122309) (lf 46732801122309)) (node (lf 31339772698647) (lf 123158724870216) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309199059) (lf 6124994647185017716744) (lf 16309199059) (lf 16309199059)) (lf 66528306077753)) (node (node (lf 10551960982613777399830) (lf 9150539902853831098384) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564843) (lf 10403020812) (lf 1564843) (lf 1564843)) (node (lf 8389402717) (lf 7674593214670058078230) (lf 8389402717) (lf 8389402717)) (lf 3440927))) (node (node (node (lf 40133315338247) (lf 3211625) (lf 40133315338247) (lf 40133315338247)) (node (lf 15772016811) (lf 7527082324569524437036) (lf 15772016811) (lf 15772016811)) (node (lf 14430052551) (lf 882796796832153638) (lf 14430052551) (lf 14430052551)) (lf 16040911047)) (node (node (lf 96216999387275) (lf 1008913529518686238) (lf 96216999387275) (lf 96216999387275)) (node (lf 12953460911) (lf 9298077846437966217268) (lf 12953460911) (lf 12953460911)) (node (lf 8707854109071898132620) (lf 138001997692998) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 68727329300533)) (node (node (lf 7822230220957683957892) (lf 16912769148) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015642742935) (lf 9298276022413756923988) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704470204565) (lf 81373255860236) (lf 134704470204565) (lf 134704470204565)) (lf 1139548161054703836)) (node (node (lf 12953297041) (lf 8264916049926136627228) (lf 12953297041) (lf 12953297041)) (node (lf 4094074909) (lf 1130500273023090702) (lf 4094074909) (lf 4094074909)) (node (lf 14832738461) (lf 8781587010278994346006) (lf 14832738461) (lf 14832738461)) (lf 3375405))))))
set_option maxRecDepth 524288 in
private def p29200 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1746f8866b02c60164006805d00b637740908de11be2048c6f6807f001600041288dd90ca2366a006c1630242048c03f805900b6015c02a82d11bc6367c6ef8edb1d9237ec12882571bb6379c3b0800d0a3a37fa006cdfb0cd619446f3844f00160004006868f1bd221fc3cd87e9043e08741948333066a0a3c6e38e011bfa013c2bf866108ee1ad4396872b0e6e1db2168c16300b2015c3f84163824601740b182d11cbd15de2bb857b0bad165e30b820685a3058c6d9816300ba015c6db816300fe044c02e805503c620842cb82d10222008c0d681a7070636647328e610eb239026ccc76d0a822d82411c66b0d2120860b1807f00ba165c08982d10a2608440d6819d1cc63bb23e3c0af05a604422cbc16302420174719416382c6048c02d85971c411e7619283f08efb17dc27f459782c6016c02b8ee689d31c643b542cf9c461d64713421b863a0e1a0b1cdbd06f20dfc1c183771b720b3c343844f09d2048c03f805700fa01540d4819d032a123c6df811300aa002c00082d10a3a044412881c3015e12e46fb81631ce2384c6ea8e491cde19b42cb41639bee002c0048001043637247048cc71c8a19441f8866b0d2221fc3cd87c70fd2087c10e8329067202f41478e4b02c6391c33085690efa366210dcdf700160024000879d1ba63844199839b10421e6c3e387e902c202f410d479d9bee19ac34888830f3a208c1cd8dd10666383a6fbce431cce1d647364df39de620826decdb9059e048c02b80551dca3b226ddc415083208ba6dcc2cf0242048c71b42cf8d0e015c02a850d059e36e4764844f00aa067424784a91b6936e61808ede859f1a1c2278055059e15042474a35934e28d40608a00859f3b7c05a8055059e067476442cf88fe0b3a6d1c895104536663b6872c89d30d6c090812300fe016402d805d00ae0154005800109d236646f68d9d1bc237741688211049e19a4342825104ae37dc6f88dd91bca19443ac8d9b8d1e21fc3cd87e9043a0a3c36d8df29b330d6c02c805b00ae01546cc8de31bbe3b6c7644d9986b6016402d80571b32016402e805700aa3b241808d9a89d3048c02e84e91b46397a6d9c05b00ba38726d1c4e900b601746d18e1c9b57113410780510051368e2748edd06b6048403f811300ba015c02a800b00020844770824f0cd21a147768dab1b7a36e412882571b4636cc32887590d1e21fc3cd87e9043a0a3c6dd4eed84220154127868503c6044428880130046069c2ce855d1ca63ba631c862b08ee14dc23a4ee189d23b847764dbb8db636ea770c05d09d204841688e3289d30d6c091805b00ae01542748ec91c420d6c77444e980b6048c27481211dc23882775c65d09e611ba770c05b00ae0c047704da98bee175a274c1210246015c2748dbf05a238da448c8a3112113a676e8121060213a25ffcc1b1832175a2cbc65106661a3c10f85099de621fa274c1ad00aa1a1c227805700fa14346d48bff17fa12a424785050a12165c2eb84e904de3b8e332805108e5210643788409dbb3b741ad8ee30246017472f812300b601547648e209dc73b741ad812100fe016402d805d00aa3b8c7758de11bba084412786850d02094412b8df71bea37c46ec8eef1bc93bae1ad8edd1dc6016402d805700aa3b246ccc50d1b313b8e090807f0226016c02e8055035a3b8c7758eed03c6044401285131c3a398e02a824f0d0a09447308ef11cc53bce45287e89de339047328e0d1ddf1d640064eed80ba015c6db4eeb80b6015c02a8ee99d923b9e2868da69dc7016c02e805700aa38cc7648ee18a1a369276ec12300b2016c02e80571dc23b8c76d8edd0fe314346d0400d8cd6193c0058001001a1a3c0608887043a1e863d087f09dc73b84771812300b6015c7108ee585a236fa771cee1016a016c02e8541059e387402e805705a236da167c1a908aa016c02b807d00aa14142868da7089e08441678687091e09440c88053005202ce0e180b29dc304840918e37024201747198edf8242015c2868dae9dbb36741688ddc9db7367c1688dde9db317c425e853909f53b5e2868ed69d9b008c0d347db9d9a1f6a6cdcde10a1a366a76bc50b05c53b56108824e9da7102c1848ed1877e110a767c10f05c53b36459887082ef05a40bb80289d9717dc2c14ec984221a1c1274ec7907a1ede44e87b6801b19ac00647c9912a1f22446c89d11193b1637487229173227445c4ec38ee61e12760c8a51075218e3e88872900322a440047a38f46218a75fceb714c207ec4fc4eb783e63ada75ec84110de1fba75dc40b1d513ae640c88a10fa53ade0f58a2a801b0034000864f08b63ad63478eb39076229443f4eb184ee0b7a757c62b0e893ab633e87449d57084c10a83f09d5309dc1594ea787ae0b7a752c77308321afc3c347a58f4a1f0c0954ea390661f4645487d09d43088420882ac9197114422985d69193232c46480289d3f155c2b84e9d8aae164a74dc31d1d3309dc20883f09d2f06e42f681c89d2b0ee43924e938cc211d2748c7e7106f228c3f947a98f5220da405c89b1015202645988089d1f15742c248a79152229a746c8311d1722cc3ed47e390ee1f8a744c411055d1e9e3d387d69d0f06e405e81cb1d0b04ac741c7d111521f024d3ce83153e02fc4d34e83817a03144ed4e81837217841fc81c89cff06ec304842303bd) (ReplayFast.packedGroup 6 0x20aa40dc8b31035219e44a889e90af227442b47b5914a1ed218dc8a30635003e451800e8c5321ec31445b990da16e2432c8690b7120b643585b8905721942dc482990ce16e21e8c82d07a1205e41583d08f2f20a41e8431b902e0c6a007c797001d1e7e3cf800e9b73018c6dc438d889e0e32736c20f1cd937c63ba8df0843b195410e4de780d2379a075c1bf01d51e163b9878485a311341684dbb841e36ea775c44d1dd51f1e03987c682ab07040aa46f38eea1bca141c2130505075e0de81d6845f083c1174471889a11c223bc44d08ed1a763bb869c8f071dcc3c147818ee61e023bfc7730efd123e227848e864f085419341e9837e07a23c3c7730f0d11ce226847288df11342374f398d063ce2764c07b1d913b8e2268ee29d4b17f47524f6d89da11ca7b0c18d00510ade34286e90e9508f6338820b1ec208f2158c2b107ae0ada7b5c5bf0a493da636986e49ecf008c0704f278cba3c9a74dc4311d351f5e3eb83d110ee20b23fec82f0ff93d9626084fe9ec712f427f4dc984160afc6e4483b8cde20ea7b0cdbd0d1d3d7e783868c9ebb17342d34f5b8c2216827acc615097a147a42cc8730ec722a442c43478ec60d1a7abc033010d3d560ec82069ea708441354f519d4610f2732c14f0bad15f62be8e6488bb111422e4f4f841608f2798c20b0ce23cc277fc66f1dfd093e08a808480ef01dc1088383049d3d36337847a9e9704240144f0384163c0a7a4c6711e253d1e05685d69e8b193c335868c9e8704840424f418c9a1d6c7384f3f8cde3c1a1a3c6e90cc20d1a722ce450f653c8e325868c8b33166479147b181020a343d882f310de205279ec7ab01013cee28d85d69e73113c03c859b091d3cde08d80808f9b01943e64f358bee1612445c57d0369149e452888a8a47148c2e38526903f0d8440f808a8f73228c3dc4893913a224a799c28d0ca6135c7954f158fe60bca17ac20b05e9226636287fd105e2262413c8b3104e0f42789c20b1e252126307861c901f10541a7458986be3c522c3c5870b7a162223ac44d08e91eee07e87bb10910bd611d82f50fe7203c3f947cb91461f2a798c35f04793cbe2e6859c9e4f11340258f269e5b12f4292408b8416022a795c6950d493c2e378874486cf111c1b3858d1e2a3c2c4254f2980b6021a793c4f708e53c9627a84e70bad3c8e2ca85d69e4318442eb484580b621146f34f1f8ce61b126dcc67308f520ee6dc87fc8703017423d437b86f60e041f840839076020a1a3c57f068e1ca26f4c20b00b6022e33c8de881130224000808a9e3b1114019845c9e3719ec6e34f198fa21f726e9c27f07e120ee6e9883a9e2f07540bf4f15841619ec11e4ddb84160d7c6ed80889e270af411d4f11809e06d233bc6770ff93c3e4438086908b211445187ab010d221e3d9882f110e1a32786cec1108d3c2e43787fa9e131a3c783c47b1e0b367c43e4f03857e08ea780c63d0e453bfe3d98db9905e213423d45a5889e12ac6dc45a38b4617142d24efd8aba1682749c6e90cc2191a0c5c44d1d25001602c818b000a021a77dc047039e37ea773c3671dcd19de41788870d15163633b858d08f93be6738805d1def22140438ef590de1ec21c6c68300de123a1c5c38b07ba0e32778c03f025e38226ccc2091b313b9e1058ee69ddf082c1b0823d1b7a1a42776c7f70f7722743dd4ee78ce2019411e47cd8416052c1af823d03161fe41acc8950f990d561ac83d506a93b96308847f0b393b860cb86130b413b7e0b985fb0b093b765418af1080a29f2541c3fb07ea0fdc541472d897a1482393c72d0c5e1c9a402c89b10093b6e37d86fd167d02c6293851f01620442738c66f0d1d39be13982cc9cdb19941174e658af2175a731c0a901c1392e37487249c931134332822f02d605f401480cf08ed391e21883849c27384c7334e45905e221a713c8a3108a11ea10ec209006a0a3c10e4e139cd61d7c7214e1181520442704c0a901c91d2637487288e8f1d1c31b87489c030844127c685049d138e21684e29bff11342f785f108ed2076450881c9bfb0abc15b827901c537ee05480e29beb070c0de80e29be3157c3794ded842609e40144dc780ba371a6f4c3610479379e33d847b888e11ea6f2ce7d0ebe39426f1c44700d211f26f0c31d07e11d4e3a98e4c9bbf084434086469bb708f46ecc8370f5536ce24d8db293c3183c29049bd93c2270437c89bc93c31bec37e89e09bab02143f4c7e91ba722943d64813913a204a6e4c68d047636f641b887c901f228c4074db39b6636f40424dc7888e11ec04288451b7b228c3d5485b9142216a6dcc04508e936de32387750dde175a6d9c44704161fcc422823d0e6211f222dc44508b5367e45188449b3b082410e46eb8eea1baa6cdc4450c9e127c22d46eb8dd6175a6ccc3330ca200e410f481f87361fcc451881e904309dc05781108fe31c7c3c140eb832e184c0f440e781ce004c075479b8a6204aa3ccc54b0dcd16ae38d87090c8d138e13b82fb05c5137626e85ab09c5164e2c987a30fbd1e162fe87848af71dcc3c187850dd2196c32342d1809e11c212bc5650a1a167a0b1c7ad00ff003c3cd8798801b194410e400b8246016402e805702c600346f68d9d0016144c6fa400b82c60164006805d00b637740908de11be2002c12b87611bc9002e0b18059001a)) (q (ReplayFast.packedGroup 6 0x1fc283bc0c5039541d611f83ad04d941ce0bc83b9036941c6134820f005208ac32346a98d521ac4323506f8cba196c2c0506d8c261cf40d285a0a0d7106c300904f1d861c0c8315069833e068c0145067869a0b92832c27d05c5418e35786a70c8d4186385871d0c8d417e3038b46a0bb18dc3158728a0b7178482b5059897a171c27c47c582561f1443c4f71890a12ba2e3c6611ee211d41e4c0db03ad0a6e2e685c70b410a5614d83c90529414618090509ebb18447ae85289e5b14ec7965057880602f40e550558c122982829c5fb0e22413a828c23f05c1413e20d8782a05f18048175029813a0c4c814504d82e20d5257ac3f705d22bd2825c63d0e550b96331822e85c30b941ef82e0a09318440c885a096370414369830705c52bd6139829695bf2c6c57a839515bd2c6e1cb83911635411e0b98582a08b1e245b150438e020cf2820c56502a940fe245872ca07b103c761503b8b7a168281cc4c5016540de05a8290901b1f8c4065035847e0b7a19dc31707260cea819c6630cbe1e1a818c6a10bd21dea817c41b1d8540b61208028a057151c36981050a4940a61e2826e891b123429150278e261e0a3cfc4c5020202ca314c79f0c51409635986ab0c8d406620c9018a04703440648028a043171c27f44cb899615b280fc65d08e940760bc8584a03720743ef50198be6402280bc66108e540562b0815490bf1f6442f501382e20d4a808c55d0b3d403e2448646a01b01cc014500b811e09ba804c6b71d85401e3758728a00b0f7c157500390b615b26eec0c51bb9400621682e29fff0c5c4134ffd86620a626eec4571ff2377426e4ffb9bba136a7fcc3fd0bc603147fbc15d0399377642987d49b9320bc4574d638b0a16040278dc89ac308fc16e479b818203dc17581e10f361f0c3f04d5f9bba358403480671abd35866ee8d6300ca35826eec05900b601746ee4ff58cb23ec279bc0571e6d3fce09380889fe305346d54fef8cf608ea7f6c74d0d213fae0398f6c8caf00c40908dd51fb9002e0058086858b15ac32b42c38ca200c433880570f5a1eac7798837001a087c4348ef91e9e0c5c1fe82c3058a209c3ff82969fd3142c27f4fe7894a1a327e7c6651f9d3f9677a80809fc70fc4376c6ed064d3c5e0238f169fc321842c74fdf809611c27eec6511f613f6e332805108ed3f6677a88850d213f5e337849d00623f563288fcc9fa718f431687289fa319443358fa31f61093e0168057049d002e00580889f9f014423a4fcd910e02127e5ceb308b53f2617386e09f8f12a44354fc58cd61a347e1c8851dea02227afc66b1ebd3f0671387e69ee3013c7b8486b809621aa79dc4df10a620b2781c5171e75215633a8f028d9319d442a46c78d8e18943644fb98cea00b408a8fb89f7f05e41a94fbd897e1a727ddc67500b604747dcc2c7010a376411d4fb7909611ea7dac4990d193c36264847b1e1a116a7d9c06111513ec601a82891b393ebe01d8333043d3eb6032835f1e9d22a6053811711513eae18e843107113ea62dd85a09f4f05e47474fa5832205527d1cef310fe1a32790c55d1e413e862fb8f629be70ccc6cc8df3073d3e7e3088f2c9b7b1f9c10f45038ce236f227ec4fd0b7e140a3fec67b00d20afc3fe4f9d8d721b827b6c2db0d031a0476a46999eda3a4a150c5670de205520c4c14b031102ae1508699015536e62158442902f201440b47bb905221ca031c0631b720b043dd427f84fe191a7cdc5c50b9a14927ccc5cb0baa14827cbc57f08ed3c26337864f1e110a0e30a81e8815702ac1414ec78ca6029c01b828d018e3b1c22d4f9589a2366a7c9c4bd09f13e462f9877e9e6301947984f8f8bde160a6decdbd1e913e3643e8de79b3e379a0b6c16d02a93e2e326875f0d1d3a4e01b8e929f131d84348489388860f541c246578cae1172310c86f0fee18844494f878c9a1a327c2c64f10dd3e0e30a843303d122a615e88a89f0311ec78286909eff149425e8f7d815a038a7bdc31f02a93de610880289eef0c8c0aa4f758b06173427d4f73897a13ea349c7e50b710e2e1d8838a8d231a4c30f86909ee315fc0c54f6f898202ca635cc6918d6175a7b6ceb31ddd36f66de8eee9e9301847a44ef98ce208ea777c64f0d193bb633f848e9d27134c6cd4e878ede1ba43b647fd8ffa379a724c64d0ebe1a4a6e4c65d08e536ce2e285cd0a4122ce2628028915303f4776823a914b018c451cde70cf60af43fec84d0ffa08ea44ec5bb1139226e3ac889a91431a5444c489391261b1244fc687091d22762df85208cf319e46d9489b8ce23bba44ac49d1df121ee1078e4890ef100c743486f8ce23722436c6710d21207e02d881e90d711347b6486980ae3d2242ac05b1e2520e62268e9286cf01a41b3458d888e16322c4c0690b111d4e3a88752801b082400647f18ee61fc20e4c1b90391076e0dd81da83c306ec0f0477b8ee21dea10fc209043d072e0dc81ca839b06e40e641c78372071a22fc44508bd077e0dd81de83bb06ec0ee4237841608da23ec44708f908ee105823a8473082c11c47e590721f923ecc8390fb11f1641c87c4905f21dc42a4825905e20923d9c82f0f651e7e437879e909721bc42547bd90de1ef2429c89b10a5213e44d884e8f87226c3e1481991422062414c8a910511e5e454879690a322a4428482b9166) (ReplayFast.packedGroup 6 0x30c17b445f857e19d402d82f30fe608ea17bc1c3038236ac66d40c3851a06f426b86531e6627ec53f888f1082116c22f815d173a128c61940a18086070c0e08dab00562f4c5cc865317ca128c335907d1e462f6c43f8ec11f2900d61ec83eb056617540e085c303860bdc01a820f042e36ac05080290a02030c451828d1e1e42045f248a3889e170c2ea850107d606f41f08be91a8a339468088a305be324c15f8921018a2382451c673006e09545db8d390242125c320c05d070302147228eee81870f641f582b3006a070c0e0820f0052170c2ea8dab0a02028417b81bd07c2421446e80c317d2351467280bf09a622fc68c838120f204ec1714381858204ec60b40c387b20fac15985c30baa070c0e080351b561404842820f0052028410b82f707c23c3c16f8cb5174900d617b83d907d60acc0e083e10386190445188f9210a00d417182df042200a422680c31a92243c1c08be4921f06f446e80bf027622fa061c8f9037a23745f48c73017e030c487403591f242140e081c3037e41e45d28cb51a8a31cc15f82c1006a324c60b8211022200a4089890e996b41e484285d50382172c0e184d51c4e32d468d851f057e113c7bc8c869c4f17540e085cb038622f41088029089e14a265ac1c3037e30d62a38110974b41e40e081c3037e2fa45f582bf05822f145de8211022200a422685471a9123e647c907f17d1228e32082f707b20fac15985d503820f842e181c309fe1404226802904220b7c45188bd20f223e48388be891f30a241468c72917b22f416082bd192d22f62ea85cb0b8617445fd82bf17fd228e0e181bf1145190617b83d907d60acc2ea81c107c2170c0e181bf196a2f2465c8c630c820a3c27f8501089a00a410882df18f641e41638bfd114714f408842f787b20fac15985d50382170c0e182f7196a2f240508c63051e190427f8501089a00a4108863318f63fa410e8ca50fce19ec0348837047606fc47c85130a7a2ff407b88bc8c83318c14781c10386421426a84d7195232842268029042218cc23984ad04d102865e48cb507b20fac15985d5038206f42e181c3041e36ac01485011942113c26b8653006e329448988ef017a233c320894f08b602844218ba50f66420a320c49519610bde1ec83eb056617540e083e10b86070c17b8c350c820b74713820f1b5600a4280844f211a2f145de8bd317ae0184451849517c94236146908d20f1389e1f083d907d60acc17b864105ba30d42ea81c10b86070c838828d1c4e41e4014844d0a02423684284d7211731fc15e8c02a0e32f145de8bc3057a0a2c83c4e2787b20fac1598c35051a389c29d81bd051a236c84280bf0a8e22f2713c3d907d60acc61a864105ee18cc2ea85cb0b8613fc29090851fd23522320cc3507b20fac15982f70baa170c28984ff0a3a144c0e081c30c820a348428d4909aa11346d58c8719ea00a4707867b00d218cc10e84730fce124471346418a2607040e181bf21162f0c14590851a92113401486450c6618ec32084730da641c40508110a11714745eb851317b607040e181bf041e36ac0148bd31a92124c4a786d30222028425950899bb20212842c1c10386244448980289a93352426a84d117a535265ed84d719a930d61ec83eb05660bdc0e081c3192630d4014820f0c6635246728fe91a0219ec5f4820f18e60a240de88db006a18cc842891108e602fc24888bd1b8e02845db508597d2083c63982890baa170c27f853d0a2622f408b8c169fd317542e18fb71fd211ca7dbc4ab04d135261ec83eb0566324c1078c7317d20a242ea85c308aa3fd428087e7122220dc2698d191a92142c6804d498cf601a46a44c3587b20fac15982f719262fa42ea85c3089a113c2808ce51a0200dc33d8069186a31cc14486591226367426987e71a3220dc6a4cf130a26305a61ac631045e34e4649844f1a0201a433d844d19ca12543278c351f6e01a433d81c3037e1fec4428f4904763ed460b82b91a3204de09b8110986b1134672844f1a0212546498069006e2edc136812106860d140428c351a921eb476082c485ef17540e085c303860844014844d089e140417b8be919ca340401b908518e609545db8d390242128c843c66f1b8d42162268ce5006e06f4144891311ba02fc487cd39117e113c680844d19ca1254006890f0fde028477a8bb72107017404242f78b8617542268501089e3c3c145865512260bdc5e98bd7007a2f943378495122b3e8c00642f7837a0a2c46e844d006a135c26a80bf19aa338414588bf089e113466886550cde00343f58ef30aa6204c43f891505ee1e3c3454f0f889e11340de8f0f051a244c46e84d709aa02fc66a8c6719a222fc12a8ba719c212742a8890e9e1f2f4c5eb8bc30ca609545cc8be50066128c02e866f1e1d0e061ec83eb05662fa45e48beb0dc20e04840cbeb17d2192c1ec83eb05662f240e083e103862f1416f82bf20f20a2c5e1820f1b5600a45e9844f17ae01a424a886ea0f307040e18909120e00a21c0c66b0c9607040e18211005211342278bd317ae1254346887d1b3e0e0483c907f85162f0a1c0c1c3038236ac5e9866b042241f4014844f17ae125412a8381173141f60e181c11b562f4c01580431732128c34688851dea021c79b805d177a41ee2868bd6a0f3113c5eb84950a82243a3f8c5f9082a))) (q (q (ReplayFast.packedGroup 6 0x302c5d5c1110da6147a5d2cba508f202042ea85cb026a14825d2c1c3037e2e944618ba78da60442461cc8717b6020465683eb03820f641f081c305ba302c15e88c3118200a402182ad1c1e0a244cd4ba588f2221a5d0c7030de52e760ce81b494ff02146ec8854935f09bc1d68ec8810302046914985805a00cc5e948f98baa172c2944527809a419a040c0070a4e1b5c0404897912e128c2528cd4912f2ebc24f8ba68a4f149c040c081176212946884527810232b444b8bb1093a2f7c67c8d2d0a1a31b460782891fba149c3db4897810232b41f581c107c2070c6d5889717322ee45d38495175614345cd82e3022e0b040e181c1041e113c01481bd0a8e14ec4c289af044603144cd4897838607046d588898946336a32bcd2d1e8a336a1bbc057181d02066568bb11112225c5ef802d11f2020484385d50b96170c2e88c6b0cae3f4402d805700b234146418c07189e3db41bb826e94eb33444518c66810300b444b81c1038636ac0408641a10e3342040c02d010233d43378640810300b404048f9976232b44448bdf005a07040e18d1111f231b46d58cdb0103020474948f98cae3f4402b8d2d0a3a303a464c57b0e4d225e093812117b522265d88cad000e1b5c4448896914701747eb48978382070c5ef8d2d19f200b4090866b1fa2017463680851b563bd466d88851ddd222600386d7195a2ec40e081c317be34b43358fd118da36ac66d8eef110a3bd4127850d181d221e2ea85cb0a3d2056034886e902314740a447b18a163342005c02d00151ebe34b8dde8d8b083c10882668d4b083c10881b304d1194e09a811088bf197417b43e78c9e1944650805118c50bde275847285e7051446440f98e221e0a061c3b10885028631a86c08103210c3d9800a800f32b40038d28806b01640404007806a0f641f582b3000e028407c85d10b86011402085830baa140402180c3051a0bcc26b8a99185e06f44fd83d907ce057453f81b3069d0bce0228cda81f302845d840c380562e64022804317a623e45e18be50ca600343f78ef3108221fc7ca8bdb0a162f5c24a866f0d1902865ef8007006a00ac09086e70186028407c8513182503e602e864b093a19bc7e640a180ba048401580f9014233840288c71043a3f943f740a18242125c05040f98c9612743378887049d030e015850b19fa030c3d685131e6e301a061c64b0baa07042e585c30ba2070c7608ef3043a31ac6d58cd109ae128c22d40838106116a050c4d71d8d001e1f580a1057200d401583d90566001c06180f905ee0a2c32a8d9d0fce1fac448888d05e62ee40228ce885e70bdc32a828b05720fac1f086950d8a1a9433982f3008a352476b8cd085e70fac1f08b991756049476b8bae81f30f641f582b30572030c1f082e301f20bcc34a8097173204947998baf11123b5c4488f1f17550bce5dc804318e903e6329802b051636743f387eb1122223407c865308aa1a543628f330d4a19cc83d8d48818700ac061845f173201140218bd311f22f0c32982f31b3a149e779881088bf0a3417988110a4e3bcc799821d05ef0bdc028804517410bde5d3804318cd030e2ea85c317d62ee414680450a0233a426b82f6800f0fac1f080a105c60ae401a802b000e23e406186551b3a1f9c3f5889110260bcc1f583e10572049c0908bdb17d63b5c34a86c50ce62f5a003c3eb07c2028417182b9006a07040e18dab000e049c0908bdb17d61ebc76b869517ae19cc02e86c508f6212c44b4007838607046d582b90056001c22f87b10f5f2f4c24b881488bf117c0424007838607046d580070112117e3d7881305e60a345ef400780ba001c40a845f19d23414250888f8a1a346a40acbd317ae12842868bda88bf0a3417988110a4e1ed479980c719a214346a440c3805617542e585c30ba223e45e1812105e6204440a87b51dea0204003805d018e31ac26a850d1c1d028601a83d907d60acc05088f90186223c5ef88a31742048453a845f18c129d6050888f11462f7c5d0812107b20fac1598035018623e40158a751daa00ac5d0812104de31c41bb8c4100b20204335864b0d2a17542e585c30ba21eb43d78ef50a4e204c44286a50f6e1a3426a8bf9093a383c2868c6a94eb19a43438c6918e20174325849d1f99243e7228084914719545ef888f07b20fac15980350142030c34a88f9038606fc10e87eb111a204c35287b709aa228c5d78c351735228e5ef83d907d60acc01a80a101861a5447c8655043a1fac44686a509aa204c3db87ef02420bcc15f88a3024223e401a802b0baa172c487851f1d9229d42488fd11a2929d677a889f033a020402c8c52921f0f641f582b30a8e26aa451c1c3037e2fec61a8c86911f025c01a4137838606fc09b47b78582045c17942f781262682061c8f918ea19545f5802b043a1fac3f787b71dea21040618045177204844478d1b09aa0bda447c5d50b96170c2e88f3701022ffc02e850d1a090bde06380070101030e5f5802b0baa170c0df850119d2135c53a8a4d08b6030c07cc0971771030e2ea85cb0b86174409084970942031c6828d1b01f214345ff40a1806a0f641f582b30baa07040de85c30ba2070c6d5804d0a0202846748beb186e135c14689fb044e29fc0ae8583153102862e185d5038607046d58501006a0f641f582b3009a010c01582270142) (ReplayFast.packedGroup 6 0x2f3a256c037000e015401a808100e601c469486d70d9212b407d8f1b191d1b2667e8bd71906313c67a802d094a02143d58ef5106e221477386911a1a1d6c3748d08895b19bc24e80371b8d117e327845a849f33e407dc49d1a45020601a808111f1031e2568ca5196232e43358dc6810300d47cc86d71a5100d6003807d00f600d413440798952117a01ac00700ea01ec03c8055006e01f4694826d0102142c05380351972328463d8bfd19622f242518fb8806b00d40638c1918262fec7c28c02818f093c3d58ef5106e221405c88690d9234f205ccc8f192e3d1463f40a7895213aa01acd29092213ac4c280a70172128c63f8c4b10d21fec77a80348173029c4c28be518ae323c05c80c6814f304c2518c02810301f4003807b04da01d403c8055006e23a404080a71826129460540a781f612946298bdb190e00b405388c281f72f9462b8c8f017200b4063c0a701f5020603a807900f601540408be518ae304c64780b91181020602a807b00f201d406385d50b96020429240c79816314c5ed8c87049e00b405382bd1151020600f8d290d2e197c010867f0c8e01d403c807b00aa02045fd8bf7177a19c401680850f563bd441b88851dce1a34610864d0dd23072040c07b00aa093c3d687ab1d821ed441b8f49178a00b40538e9318fe34a432f80110102031c26484831dc5093e042824f00d523a6003807500f601e400f8d2918f62ff46588bc9188e32a4338802d094a3eec1278cb90f5a1eac77a86970cfe3b0441b88851d263b9c6508cbd10723e1c65d44eb89d63b8a09ec13d011a001a470c4f11be9233e42187b30111230e15e80fb81f63cf2460c02d049e029c454c0fb0f55225e02584ed1be921061f583d9037a070c07180e700920aba3dec1c10386084403d80288f73196401e8dd51b391a662ea81bd0b86070c07380e1009613e2313c05b0109060e24f869881f7082c3dc8837047608dc07d86270306003a329c4a50ce23f521c0c89707023352281c9e709f727443c789ea895b32c424e8ca4855b269c4c84137826e0ab408a8119175d0ab65cc811d17b504de5cd8bbd0246302a07ec2bf1e2a2152040c285077208ba01bc03717bd01ae01781b1177d00de01b8cad02422ec201bccad000e01ac5ef8117181d001e04080a3000e14ec01b40078102025c003409599b6348c24a8cf8800f2f7c0e181c1095a00a42278007010200dc17b8cad07b20f8404a86d7026e096c12a8443055a13ec07e828918e2319424a82f3887624da156c1bd11ba421405f8145117d04de1f581bd07c20b7c09b88bd11c241e40628920812b2f7c0e181c1095a00a42278007010200dc17b8cad0baa0fac1ec85cb07c20a1415682550a060bcc6688c7f0cde01a404a82f718fe144c4548c028a07113c6478cfd0cf601a428185131152304a281c44f0baa0fac2e583e101290bce22783eb07c20bcc16f8137117a247424a8c83180e34147a487f30f6d0bce227851305e612546418c070ce23eca179c1c1037a070c474894f017e0bca256c007010200dc65683eb07b206f41f0820f04220ab436b82df026e22f483c88df123e03145ef42f78cba011425682f6812b0b7c09b8528806f00dc68a8081012a0844460803719aa193c5ed8cad0382070c12a8e0f1f623bcc43f80970052113c67a84950cde3bba01bc081012a08444608cad0382070c2818255006e113c04b8028806f194c6708c7119fa134c01b82890cb236742498ebd08b5194e2ea85cb0b86174432987bd1d261a64421866f0f423f7463547bd99a2319c3378fdd0ca23e8a329c499093e3342281c081012a08444608bd304b609545f28bcf1786025c01e864f093e07040de81c30052113c5eb866f1f6a21fc7608ef308ba087c6cc8569065205fc5df44fb97562f4a04ac08107d60f840e181bf012a13ec16f865289f702540e181bf174e025409a808081fb17542e585c30ba22f5c1448c6a812b0f641f58ba5055a230c0408cad0a06025404d828901723f743f7884101fa3a4c84540fd922e230205ccc13057a323a04dcc61057a2fe204ac8c3195a140c09283e107d60b741ec8ba5055a06f404a890711be0a2405c8c6117f2018407e87bd0ff631847a48c70812b230c6568503024a0f841f582dd13a60f645d282ad010217540e085c30386230427d809b119e00a404a828918ce127c6384095812a266a460c1c10386113402280288137230c6568503024a0fac4e983d9174a0ab404085d5038206f42e181c309f6233c014809b012a2622281c9d31186020465681c103862f5c5e28bbd089e2304014804517a62ee42818be49183020446183e107d60b746568bc5177a047c15e809d11812ee65e9849f17c9274e2ea85cb08f2148423c80811772221a4c4c9d3131203144cf4bb9838606fc09a8ba697570a246334ba5810217540e085cb0386083c0218029089e148404081c30382083c0218029089e17542e581bf026a2eaa467c44f010232b45eb8cd1024a134c4678135089e320c1f583e105ba301c15e8920918702040e081c3174a33d422788c3041e010c01448c39186321c5ed8081195a0fac1ec83e1055a383c144813505ba302c15e809520f1230e5d28cf517b632b45db8c0b022e230a5dbc3eb07c2070c0df81110a3a0b7a5d2cbdb195a17542e581c3037e11e45d28113022e)) (q (ReplayFast.packedGroup 6 0x3bd433c808701ce0ddc142850d001a383a1f3c51d0a1632a408d8c0a858b00d4000844f0f7a011c0408fc3058a30b47a2850b186d0b16000844f0f7a00d40248fc30422115404487ad1d820b121a3c50b1951093e17189ae81fb3d14063c5d50b96170c2e8888f17fd02060008035018e020402580fd049e0d1c28e8fc30cad0d9e63386511f8a33a21a3c04b049e0124023844f1a520d1c6338c271806194402b80850f5a3bd47798885043e1a3419c866d0cd633b4678836719d10d1e025824f0092011c00b88cf07ce3f0c779864f08ba15a46948eef0d2219b43a682c5184630f410f83290dfa30ec32d8748858b1a443a68eef0cda3d14779864f08ba15a4343844f1a520b142c6821f065234a41ec85c31a62195c1a38d348b1b31d463c8c7706cf1a5c374865b1bbd0d1e34b88c8849f34a40de8113024e04746508bfd0a3a32e43358eef10fe3b04779858d06ce039a07ec0810022000407e8113024e04745db8bfc81fb022401a80810092011c0258017018e000477a888501fa093c02d8652849f3bd444287ad1d82113c6948c7f0172309434b867f058a3bbc64c866d0cb63274374864681fb319c63080fb8c9e0346338868c8103031c000844f006a34a40e081c30f7a020426484f701a203ec07e80850f5a1eac76088370b1a366c6338c7f041e21a40148075068d03f60e081c300aa016c014820f18c103ee000844f0f7a01f410b826881a334a40de81c30226049c07083671d7a1632040c001089e1ef40638035037a070c0748df5050a044c040800d0fde3bd4042805b00ae04c45fd40819bea044c69481c3037a03a41558285089e1ef46318c6100b619c407e808518ea1eac77a8837110a21a47778080818f0004227803500fa34a40de81c3005600cc018802f0f7a000c27b80d0810314741a3400398ce309c32f82ab045e0d0c1364001806a01f469480030102031c000802b006600c4017824f0cde1884295812701f613dc53a8c270cbe0aac1179067068633b46608f071f1503ee0de81c301d20aac07d8c668c4334a40de81c300c6034607482ab18d9031e69481bd0386034431086410226038c47080e10cf20a141558843018e383a320c62101a2421c32046798992117c03146419a5206f40e18cf509e2238409980e9180e0a14155805718d202143f4800c8c43034409386410f5a021402a805d00ae18840988c068c83049c69485d5037a172c2e185d103863b0477986790c82366c26480e9050a0aac006908718d519e6295807d1a5203ee25b8f2681a334a4008804b0092034407d84c901a619e4760845f19a2018c63381271145034602480110baa172c2e185d1050a034433c8ef3001a31ac843811b024e2fe42898e0e8cf318843d68847010a046c0938f4d180e144c67a4621838606fc02e805b00ae320c60382db022103ee0de80e7022603ea1f3c7ad011103ee8438cf8810334a40de81c3194a0174337808101f602143d68ef51d823bcc44283670b1a03a41f3868c8b1b132427884f71952366c65043679a520a14155800d18c503ee0de81c301f5020602e8d29037a070c0898081005600cc07184f7194102060898d29037a070c04080e311c2038426484f719520a141558ca11b36318c42180c78f420032040c1130cde06f40248c63018e012c65083e70cde3c32001c0351a52000c0898081194a32e402e83670baa172c470851e86cf0f9c7af40c781ce0a141b34081822634a40de81270102017433780c71a3613c447080e7005601241428c7506cf3f0400640c78cde34a40de80c700c637d4073802b009601241428c670ca22452063c66f00ba3c1c7a240819a5206f46828cf509e2238444b80e700560124668828518d23d14284800c800700d40408211018e000c8438d050cd60d9c256cfc31e890d9e69481c103863344226804b0052093c02a8fd480d70aac707406389e213dc66a4003842234a40e081c3000200ac0018033006200bc1b3824f00c60d1c0398029089a29d461382ab20ce01ac676424f8baa06f42e585c30ba2070c635824f19a10d9e0de81c319d2093c63a4347837a070c601824f17f1031e01a8d29037a070c06380fb80560d9a040c0351a5206f40e180810ce203ec65283471b8e0d9e01980311942318c127c4f7055603a207dc0810ce200d407d8d05049e0d1e0158dc6849f03ec5cb805b016a34a40db81bd0386221c27888e101d204cc1558c1918ea00c4161808481f719c402d82bf0c422152040c03500fa34a46418c9700ba228c630865f05560124136822f068a3264035c64d1ebd00d6003808100e6322c003808100e601ac01a824f01f601c402a80370ce20d9c4c2802d005e2f245eb8bc1095a2fac5df88151bb619345e7834717dd0d9e338800700aa00dc04287ab106e3be469682bf1b8e329207dc00700aa00dc6588be5191e34f40168a7e80d734a434b8007010201c4039803500aa00dc07d806b000e0204039801f004201f469486470cbe09a207dcd290dae19f407d8cfd17ae320c6278cf51a1a00b425290891dcd03ee256802d0b1a03ec6478c5706ce35022c6c49d010a1eac77a8d9f110a1a442c68c4318a619e462e458d8b1a34d2256cbe517822f145f9849d06cd01ae69486d7000e02040388073006a015401b86c9095a00b45f28bc1178a12743378ddb00d6) (ReplayFast.packedGroup 6 0x30b6185822104cd309e2ae8ede984b044c1034c2386160f82610c42903c13076209817117dd04360868f4a9833070418f8e98879305ec1e44c1781ee10a45e04c13817a2e64607caf5181720143ea4c078a963e72391c72306a5300e0b5817b00512ffe0ca86c8978b0c045e24bfd88c213f2529c4210846294a5fdc107005109fe1f283d707d609fa5fcc3210de52fde261869c97e70c7c014436585920d940ed4bef8bfe075a34cc5cd0a3d17562e185d50d3213fa13fceab04fe0fc25f5c423083e296a53bc2ed05de29da5f4c0491cc52f7e2108bde8173060411880b897cb20847088ea097bf107c55c4bdb83a6232a51dc44d089e12ba4c2ca3b049e2d921abc98506ad2f5e746843c97a7012c23b4bcf88c213e25e4c4610b0d2f1611f80a304d922ae35088aa978709ec7de4bc18c1607824d3c42303c1262620b80df056512d658684b517222d343c58b8f077a269c3b78b9113122abc34f83fb0e2e266c2a088ad115e20143d38b99148e17fc5b886c101821a5c57a86e506022b624d3cb91096a2d343c58b8f077a2f045e1876f148e2abc5cc87d5100a1f3c40480bd169a2e541fd87170e0e15044d386dd15b21b0c210827305220b2c10b8231014609aa5e1cb91169a1e2c5c783bd0ede2e445a684b50f162e3c1de8bc10e32180c185879897832e3c2ff8b71122a2abc35080c10ede0fec38b87071336269c4568ad9100a2bd25dfc30b04420f841a74bbd8da6149225acb91169a12d45dcc78b171d2ede0c38baf8c16077a5d5c1790b0d2e9e1278b70974b02d47b14b9b845209ba5ccc5ed20ad2e5e18086cd0dbd2e5617382ed05de2b64557822104ee3a2253fc64714ea09341c3498587ca0ad225acb91169a0ef425a898494eb1cdc39d86469157030414b44b587f61a7c3b7899b115e1e9c45688050f8622ac42d871916fa179438387170dea1db425a8aaf0a821d24523841314ea2b6457a80b502e2075a53ac97712e61b3448fc3010dc912d64bb897308221aac35c864716e21a0c39c824f170a291c2ab891f0ae215b456c815708aa0bb40eb84af096a02d4295807d0259274e36586cf0c8d269e4bb89730d9a23224cdc6f50e321dec2f28b7c932305c420981d693130ef448a4985877a1dbc38387170eda23244bb89730cfa1b2c323491586162452490c21704dd247e4b989770d9a0bf448ec5410dc924560518907844209ba47cc6110a4923a620882fd045a238613b82ae9193150436e46cd8d9a1b44323479b88521e6a35fc3010d7d195e30786568c8310b432048c38ce23c8a460c66f1f6922f624a8f0890f7013c43d45c78cc2171a454c6071d3901e6326807891471594824489f8aba411a44bc41320250c6e0308f12841b083418d47ef88061fba3d6c60f0f59223e307836687cf10541f34377880e0dda444c0691fdd221e202903090df37943a887591c9d1b2630a86c88267197c099409b8cc2026a3dec44f0f7921a6300904e908f01ec44f481580a239b23f7c5eb20ed1fa62f58f5120ed1ee620a81790e3e0d4a3dac23f1c8d1ec639b873b0d511eb625e85390a491e861fb82ef0879171e23785ff0b8d1d262f39056849f17ac12746c9886a043c0f446bf8482099a33cc6790c8e1dd41908e9887030c7c1c0467984861b447584659834a3e0a2c9c59303bd195e2a286538a4a16fc30e4641860a3a9c221462181da07822e5c4311ac1163638c901c8a6f0654219838487cf1c4c3c043e187ca0f5411082ae87030b7c17180a920190dde2f681ca86e30f7c1e9830b0d720aca1b7c0731c010d9e2f885390c390d1e35f8784858b05cc0eb42c38a763d8a127c0bf039506de1a7816b1bd904f620f82e904e610f41e8835d059104ce02482ab045d04c627284f30bad03f632d87ae818f04c477d40b986e20f2c1b7409b809e3e5a040c5f7097a3c82001c1c10386000a03cc66d0ea21a3a035c5370e59015e1af823c806b01c40d3400180022ec409e8035011e001a01acd2900ae00d2031c1ab0b41015e008803f000d015601e86591b3900d60de81c301c21ae4071400d8cb23eba000cd29006a00042488f271112348a001c20f009200a2000cd23006a01f469481bd038600042278081001a00ac0198031005e1ef4031800301d201e4035400d8102000401a800d00aa093c22784790f7a012c3d88cd480ab00d40008081001a113c02a87bd0096012466a8ca106ce046c2868c0280ab00d40008081001a015469481c10386015c6d580791c1e346c6548c870ca204ca02bcc7f01fa016c6508c030236015c04240798cba3f1a02bcca1117a02e202acd2900c602d40db81bd0386004402a807b00ea03a46fa80c70556044c03c8c67010a2e5463f82c3180500360408001006a34a40de81c308aa003402b801100aa01d406384f10a1623840748113050a0aac04287b918c6026c05c40c79952031c6434057801a02040008057049f142c643805b068e142c28e80c79816046c844886880af003432784550102000401a8cad01fa22f406380570172046c04240b98f563bd441b88851df202e2063cbfb018e04ce02d886e81fb01f40768bb7018e044c099866b190e016c1c0400d8102000422780350f7a012416283e7001a01f41f583e119521434127400d87ce044c22787bd009234a40de811b01fa21fc4428ec11de6)))) (q (q (q (ReplayFast.packedGroup 6 0x2a945a683b5036d0996458877a836f0c2c5528411022629044a0893f04ca0884355831d048a0d3c0db83e1040d06de0bd81b68d570c2c52082650442044c4578207038a1aac13748af94820c2c1f0c22107c209ba132caa5148224fc4a0830b02260884132899b07c2081c04781b7844210440db43e184422a945c88411035e07ac1aa834f144e1bd445783e097cb2fec1414a418616286e20884428d573b2411082110822044c5cb806d13363b545f28639143606de3558ea107ca06da50dcc3b13e6286c0d585a31482061c6d04c239ab235e40918dac982716ec2df852897e735646aa81191ad12fae23f86110a3d266e1108411008200fc4cd45b78c2216da459c3771d0604a219fc33f07e1064e30a8bfb03d214940c988b2915f17b4203869f0d721dec4578b368d57036435548e981da1b4c17146ab8822073c0668bf3069d19e647486ab0cf12e9e1378267172f01b4700468180da1a02552c4390079294e17e827712d523a635988e892d710d44b5499b9d420f941a7497781be25be2ff8f628f9b36cc2cf4365863a0d9474d87750f991d7618082430eba0b824b5c6d31d9d23fe20a878491971c4c3b74897882a0d1a401c34f0d6e308a3ffc25518251f3618e8e9b08621ddc53f47b98d3e2e5a36ac71902f20d5233ac67d0e9516a618582b08ab31c4c434403d807a31a41b5c713077a1dba166c6b707cd083638b822906a904f635c82b0807b04f4106803d037a104c0b8836b063a0e8c1a7820f059a10c41f8827d172218043dc81d703d6012411f87b5070e06040cc819d031e1cbc014896b119623fc4b785570c0a108c2c942cd86d60c7401e83a3112e1bd40b88413069e04f45c886010f72075c0f580b514a640bc34f82ab14ee2b645378b7d155e2bd407b82730ffe200c4008e8b1012216c41981e103b6305c16682c90f4216a42d786750f9a15c21b5c03d027a0dac2ac4699890212c2246c6d500520434246436b82e2104c5c8860110d21e1481781d703d61c2c38e869f0d6e02d45f5897312ee2ca45c78a6f155e2dc43669063072a0fdc17787a1106220cc41a8e8b103620043e182970d320f34076830105c208c4342868706d60da439881810b462e123aecef104d91a660ed81e1025606040c386050a5614bc5c28b5f08fe1a642e6859e8d33076c0f081870c0a2e1423f851e8b6f1a642cf455997be00f409e81eb0b6e29dc5948b8f15b22abc53783950ab116de5c885b38d6e40ba2acc3f704e61e84418835d9d1603dc1ae85b303c112d60ab81790392071c2f380bd154900f608984b5063a0e8c01e8b95040d08363b98b90807b12d418e835b027a0ca462e8ba718d210543dc8785171e291c56c8aaf16fa2dc40dc83f91336108405e82730bce1fa43e787d50fa61d74402885b05220a5c10b8655069e055c2b885750b6e15642ad803d104e08346de4ba7822610445d38c69827a2e425cac23f0a6d12d6594813d083e12d45c884150f0a2e3c5238aaf16e20e541fc82ef0fd112d620f841117222e3c52384b50d6e0e541fc87d110662e5421e4c5d82260bb453b8ad708222e9e3c28ba5882a0c2c11086b71bfa0f840ba834e93370fe44c2824f0e922a723c2c6b50f091afe1fc824e896b2e4452386b70f0a0fe45d34381835a1b22113c6b90a7617dc5d2413d877204f435f8c5d0ef20ca425a817108260fec3c586d312e625dc5578b8f05de0c0437286df0a5614ec34f8b71018231a463587c1025a01f41378217044e0a541c08805112e22b44cd4c6b9002229c14a899b042e4132634cb5f03ae17ec7758b7d08ae360a633c52f08ae13721c0c3dd07ca0e0262ec1130d7e04f462e820698cb1b4c29d86e498bb0c041fd843518962abc3ea82ef100a043c30a86d318ba0b8c5b882711155318e30a86d318b914062de85cd0a0131760878f2c8d7f04f413b841105fa31740b8897704423a8435f834f019a0364630c21517e5317609e8113040e0bf413b841104420abc34f80010d661aac21a897312ee19e262bc0ed05c5314e0cb86c898872ffc1034c358b764082609c3dd069d22be45787a7049d04f61fd813d063a304c53b878b15b22abc5c7842104e6310c3e787ff189622ac2098171186a2dc2621cad91d1620246298a6f086614dc0ca8231059203b41414c13827a0c742088c1302e208841a74c1395b2104409e831d07f61e2c4b98977148e2e3c1b28c1314de314c3ee87d1114e3a5c0ab8c4298a7305c5c28c478e7a1db2609c1bf086606541c48a750f7f1ddc13d83f086cb1044116871706a104f61fd87790ee20ca45ef8c4714ee1e2c25a8ad916522abc5c78273027a104c0b881eb14de03dc1ae87bf0ffe22ac5b885ff03ae02d40958af5052214ac34f8217209a1c6482c435d83763a2c4048365104d04f6557827307f61dc46258a470f9e1f443d381b91826202441983d1027a1a8421e80ed01ee2dc41ae8a6f0a7612f416586150d861492627c6111e59312e5578b99148d311e3c58b8f185f30bc3b64c4388220c2c1108355069e266c34f83e09883064c7b04c3d8a8212da09ec3fb0ee21f3c3e887a7101220cc09e4bef81be2fba61dc9f301ee282260ec0b5183930de38b876e986b0d3c2ff8217206e075a3d2c7a50fc130ce5278b9913e506360c6901497f7042c5fd4c2f86160884616900b1c01) (ReplayFast.packedGroup 6 0x1ae44c44e9788021dea746c62b0cbe01b2198c3af0f690a4e400879706620a4a741c39117ad39b620c83f09c8f054c2eb42b1844a0ac2713c22504cd37f61e2826c9ac30ffc6b08bb697733c6460b401f804a007c08843cd879a0c545dc82c896f71bf45bd4d45884a3ffa6a0c425062e1f5a66ac3ff176e3ae466a4ae39a822bb46a28ae29a8337f46a28d409bfb2d241c98b169bcb0c941c34ddb8b763daa17cc2f9047e10c47584dd98ca23f74284c5090d153756011801501c5374e2058d0886e302d41b84dc78d3e1bd43bd4dbd88fe12da6dcc6e70a261b7a6d6c7730bf21574781859e9b431f445db4d85861630ce35c8c32868f10641a34d839d462eda6bcc1950505088e111809704dd35a6112872a81f317e407c4d6182ba0cf26acc03f01c5355635a8bf89a931ad43bf4d4587220e545844d41872e2c9a69ec41f165134e61c88cf48d7717f435d4ced84ce33b41364d358e221da2698c6e90e890bfe1e1876e821f0bfc76840b98d9202e40874d2d8d3e40f2694c3c108851aee35d870f0efd346e21583a7874e110a68cc5fd0d6a0b0a1aec5fd0d6a12f41ae4d158e221dba40bc7110efd0cb6199832d102e0a42023c0471ece3c5a678c3fd19e13436374905d0e890cbe19782909a0b03b40c08d050b9534261df8a1a9a0b0f943da4d018da6190267ec391165133e619187b499eb107c3d04cf18f9e1f544138805065533b602182e486570f34195829099d3092c16e4bfd8a962ff2672c19d0c223bf266ac15d20852fe63698bf898ef1c543b74bb787fe179c0ae81c8972b109c5db436d830e182c1b6901b03bd286e1828c76932302fc132433d9d720cf24b5c7150c8d25062e785c90b3d09962f6840704ca0dda49fc025002e038a3dcc049008e0d3a3aecb29171e1cc45c2435187ee0a4a0dbc3f7052d00f61dc896b19aa00f449f89410f72264420a8351036e40bc434870b0e3a1e14366875d20c525ae66a811306a2081c4b583b9172925ae1a88301022633541dc803d1282081c3dc84150ee60dac6748783143616f44b58c5319ca0f943a386f299d325043b9870b0e3a3396180843512d6043c121827e943708a450d4ce1804e00640704cdb882a1c7c2fc87868cf303b433c4cd586a210b43dc8415060a0ed42214cd18a821a62660cea30f4132f63698f2c890b121425b4cbb883e10f23dcc7b906020d423e6c47f0c221f32087c10f19751ee61dc87b899771b4c1704ca988c23b2a3dccca90f72104c63b8350997309f481c4cb58426084416f4c4b821a312a658c4c31e41326608682dd207240b264bc24305c129fe18e87170e0e29fa63dc7771ba51ee663d803d0f72289a5cac31d17291ee60db803d151e2d2c5cc87d9116217b42028351169624fc4a08a090ede1bd438b87070f721dea63dc351081231da625c2e120ca092c0144c23882a409a504ca0917212fce5f98c23022a04746c243c98bfe104c1e4435187720d42605c5650bad2ee61188384954b149429184c3201d05f638c85fb02f92646300899094ef0d3c331835286a30d446544a0997722d3244bc4bd0a761494365889693ff29dc5528ac086a307ec1a8417d82fa3a3a3f1c7e307a101b6133826f00da3b524cdc54b0db926162ff82c286a32614658831106a2266c20a87830bfa1fc44c28a09036e27fc221842f19312a9617682eb151d26161a8841513361fc43c087850d3e2b6464b8403017a0bac13989850c53302c14b4351948e2a941a844b58d3e08d629d8fa0846708d4119862886bb3d8c27c804b1cc50d460dc899b036e0d745a58ac1151e1dc42028b99017a0bac13987cf0faa2014148821706aa05d40b384b506a20f4c49f8941022631ea25ac315063a209c2128b1686bb102456c81f3133606dc6478c9708060bac13984b5063a0d7225ac0bd080606dc1a88353042e327425a435d97220d746254cb1807a289a4cdc99b195132b670880111cc532a601e8b4c994b14ec36e4ca18bee13e2527c6151e59266e0f9899b192e2b6438f84090f0a293c64cca470856323c13982eb080626141aec7cf14de0d74594498588061d244c24a4f8622110a4cdc1f31335058e0b18086933710241888db906222b64204844308120c441ee8a4f042e266a619c53b0dcd293e0db8b29192e2e4413982eb191e101464c8a4f1866327660582909933101413982eb06ba1f3c6254c97836e2aba132c7d904c9324e05e88b2991f10a45374c8b8cb61b72527ca4f017a27ca44bc53b0a4a1b3c32386a90cc213e2401c5650b3d06de0db8897044210441dc81711005321e39885938aae182c2c94ba584ee0be41574897836e225c08981b707722e9263dcc7b040d320e70880111bf531fe076812a98f706a45f24c798a8219e21a0c3e506820aba63bc42d088531d635b8c73a00a110a638c4110e3a1af43c04c6d8d6e1b7a635c0cd016531a6203824e836f2a940db8b4c899b13342b64c5d880e3a5a33cc4810a4506de0db843f036e19e41ee84110442266e4cd834e97f314ec3714beb8ac61cd43838bf8948340945fb86468d5714ec25e8bea8cf311040dbc1b714822a94355893f128219e261dc41102e22fba520c2fd036d1aae1da86aa94370d544cdc1af04dd19e613b841104420abc34f80010cf122be0da834d0ed51aae0db82fb14350f8618e8384836f)) (q (ReplayFast.packedGroup 6 0x31546978d2b0ce23cc415f88a0826b0fa41f183850eea17242e7904f0b3e03ec3a3874b0e9a19f46648cfb0932323417b87fd00d21624624885518b504963a6868a8117349c032826104aa049482780fb011633ea092c25507d20f8c13081ab070a349c032849104be010c1f685c90b9e083c227806f0b423bb424782df0cd218ac6638fe5026a06bc0aa8029015208e42d28473193632346578cc91a6e34bc5f18361057e04944d64cc7892201bc2e485cf0b423bb4247862b0cd2113c1f685d307d214340d78155005202cc4358239999234dc3ac823899571d843aa8cce847332346578cc91a6e34bc66f8361057e193c33b823899370fb41f182df07d20e1c6908cab1912331c68e8df706c20afc55d8f9d09d208ba045c499191a332469b82f700d21d6404587fd8c9619da07dccfb092a337a032c25504be098464d8cb301f620dc6658c9100ca06ac62c406580ca16241af885519fe08dc3fe8d3e993703ec41b82610356326c3388c551f5a332264dc255191931f63ac8cc881f7097c657825504c221f407d8d2691831ddc3ba820f089a199432347fd857a147460a40fb8eee174c1f785c90b82083c3fe844f01f619946db8cc90d1f1a443ac8d3681f71a3c63e80fb19851a3e22787770ba61dd41f785c90b82083c4608db70c8e19a433f868f19d633cc3ac88228d1f193c7a2868f0eb2353a460c65f0cc622943388e49193522967918f8b1a951ff63fe904d1f12331463e8cc30c9e23046638513114a3002827c66f0ce23212826c7770eea083c22686650c8e19f48268c7d193e1d64348504d99f601a4664889b1a6d1ff667d8d2f0ffa323217bcd2b05ee344a824cc8d195e3d2460850478c9e193467750438cf60c6c7488054a06f364424a8d8ea037198480d4ef7876e286a738c64f092a39c2777c6710d1d36a625e8da8827700cc3378ef71ddd00d609d81e3006940c603482bf10aa1fce3f982f09e8700b47a14de38cf6378a6c1cd83087940b62e2861ca04f17dc2c04c73881631ca810c8630c3140762078780a03717bc747501398ba3c640ef4fbf863a0e8c7df500f8d6a205a806c40f0f093d862f089949eab185c7aa4e2d87fe0722333c667094612747164c6d861a31b2786c3c50edd30b61dd8c2c9c7717ec8234bc5875a2f12386c3f90e19389620c8f0c99e30eb4678418d82d2063265cc10919710fae1f580010d3e0f6415947e988061fa270bc6111ec1370e7da8f671adf35bc24f8d749b4f385c6d38dc3057e36ba70bce251c76385a805c403039540162968b328e1b100c38646d5877a1b527ffc01b002203a26f8c1671be13fde304860714d53fbe33084769fd318244cc4d57908e148a610c0f71841047e5598c691409045e5f9811b022e047c6ab4fe58b92174c2924fdd8c22167a6a9c127024a354a53bc5c514ed3ee600d801101c13cde34386469c6b012c2394e319f7238da5e9c4f717a5357679b8fb9024e3572333ce31092e38d2116c71704590d5e1ab8470845b08b43334a418c8e09ec5204fb99e6e36fa6b6cfb51acf35bc7dc8d749acb35b46b284951acd3f5e315848e9fab17342df85849fa30bac5494fcd85da0bbc53d4d79886635e2797cf2f0a51008e011801501c92a4630087868e1b101c548416d8ac205b2190c3210e193f162518e5499b71adc66d4fc18bc221da7ddc3f903953ed67da8e57092e39827dcc4951ae13ed624e84a31ca53ece2ee85db16693ec67e784fc9f5f277429689d49be315946f84fa58bba176c4eb43e1833a0f82780c65b1e021b0259fc5df0bb62cfa500c3f907ee28027d1ca2b167202fc4e84fa19d9209aa7ccc9ab13720ba44e84f97885610b47644a2f8bc217742ed8a2e86af01441ab434188220d027c3c5fd09f13e162ff84f89f0701dc2ce4f53841e3d4a18fc0bf13dd034e069802882db0c7c0b64df1863e3e92050c62b014128de2ef85e10bba28da386c70d1be13de6009801102213db63b1856c947b177c2f085db14793dae3e887ee9ecf397c733849d1ae53d86797851e9ebf19742374bd38cba2f4a7a8c1ad02a9280e1fc83f707f6280a7a6c7db03bd27c606080bd13e13d2e0f181b486af1044025804f06ad16562ca8f029e7b01c403983e08a0b157479085050b3d2d5e2998b569e6f046c08f8d729c4b0b0415e8e249c770b1c71d49778d7214ec4bb4f338c120772563c5330a622b1a53bc5cd0a511c8e1a986e914ee1c8a2c7c6070b1d3cb65db8f19172925ae00e801102fd1c16382896a9e3f12f406b853d0ef9205e2fc88169e37108c5374f178bf216ac3c14f158dfa3582206c3171d310dd61f8837505b90e9e20683a696f7198c3924b0396062dec5854b038df62c0a44fc5fb113d3c4e32f822e86fb0f143b640359e1e00d2106c3bb041905461be81509e1f008c00e8110864f0c9c1f84f0d8d7a1c3c3c0415182a23c2637883269df70c5c1b6c42706d93be61ff85e71fed27ce0dc81bb13e53b962de8ee499f3196c3954cf1831e33e2196c7191f7d07360dc8cf1065a07325f7c41717dd3b5e24485a29da3184c77e4b038df22c0a061c42b01853b3e18b8d609d8f103c07c4ea38e6a3a8a75ec5630bad3ae639a85630b393a9e39a873920493a8e39c86a885770aec1b44db78d0636da750c42716513a7636986de9d3309cc1fe87969313) (ReplayFast.packedGroup 6 0x349c002849d005e2304342805d005a1a3a02ec005005e2304342849d0cde01741298ccf18fa3e02017c02f093a017409d402f80ea33bc24e866f00ba11ec426884b0f662214043800b1e4600bc5ea8ce718520d340994075893a19bc02e8f071e8100160028c8c80b7049c7e140058056349c03a8005093a016c41d400580ea20dc43e87fb1dea349c338800504ba1dd43b98085024a1154068834516f61d34689808b094a208a068c665089a083c068864d1a650216042812580b6015c66f40a78c9e128c78e40858a561dd43b980a70c9602141a28b7b0e9a1a4424884eb1a55029e33887750ee6029c1a2812516f5029e0a680a719f505360a684910952230c681414d8cca0fb41ed85c10b9e3f3c435858505660a8a068cfe70eee174c1f785c90b8233dc68f8db71a421d44345407985561b0203ac05b1a4e001412e80750946127403c40858c9619346a58d1f014e342a03cccaf10aa022a03acd27000a1dd43b98075068a2dec3a6807901a221b203cc03300f101d602d8d2700ea02144428ef500ae034602d800504ba349c03a8caf10fa21547a48ceb180a14746f38cd2810b411c06840798c9e1dd43b983450cc61cac5bd85690e9a11747598eee80eb001412e8caf00b6349c338800510aa0a9416f8d1d024e01d41a283431a9a30e4326802f0d1a3914313407580b62154332844d0ce23d3c1ad87770ba60fbc2e485c1041e01d46a78db71a0e02243d58ef51b3e22146f186910b161d343a3407580b621547a48c1b11821dd43b9872f1dce1a2462d8075010a2fb47a18ef5110a01e43488d4d0e9a2dea042c05b026602a46a38dab118605344428c391dea00bc04242df854a349c460805b000a1dd43b9867d05be3bfc7a182f305ee230c03c8359073604cc1b18bf087371dd43b98d4b06c73fb45bd43598cca1ddc3b983450442352c5f884f70d810bde693800500b60a9479f82de85e73fcc69042df918219f433f8f490eea1dcc6048d0f19ee3b9c0938c5105be3bd444280790d22342c3a6834516f50b7e038805b1e8602145ec802f01523fc461542a580b621546938f4911820a9443e88851dea3d0c16f867f05e6144c60442f39a4e016c79f82a485bf19945f68fc71bce341a152c05b10aa2304693800504ba0a9433e8d2e854b230c02d885511820b7c33f82a485bf230434480a71a8d0a9646086890a264122151c343102900160028d26847b2b7c58a8ae707262cc2091c44305e5001601582a5000a1274348802d893a017479f4005854a00b4032826d1992001410782a31902016c33881231bd220dc43e889b094a335c11c86db19cd048e669877519e6048c2cd86831e7219243a5849106b608f2151c2a50946193c1518ef5110a3bbc64642a385463232152c76119910a8e02d805682471ddc2e983ef0b9217046798cd3089e36da016ccc9024600ac151802d01431d7c699402d824600ac151849d191a02840168fd91e510a8e152857f05bd0286032826d05ee23043b9864b0c9a2fc46a582a309ee028217bc1230056323424e8f8d1ddd0a9664682a5005e30c216fc4790cca014403284771f9e152c25b42a5893a2112091c665089a019466487770ba60fbc2e483e30b820fa4107812317462eb46db838717761d641b085c90cca083c22685c10eee174c1f78db70eda2caa091c8c100ca09b4664877305be0bdc6428d0300b60a9405086db09ee33dc5ec84a502461d84016890f0d210bde16f8cc900ca09b4460866508aa11343bb85d307de17242e08773041e36dc69582a5014e2054050831106260ca427b8cab0eda187417b881f1a6d0bde17b8bc70246140a16fccc919f623042e48665041e11342e087770ba60fbc6db864b0cd234dc64687590cee37a2002ccc9000a349a09ac50d1829001609a80050eb219b4015830b05be1a4434584a509461274311864b05ee0d846f487f910ce1cca17bcc89190232140538c9485bf1d6443e8883110a20dc6d18ef51bd2311402c83630736015c19488151901022e67d8cdf1a5e19fc460402b80ca2eca002c3e907c60e1403280051766323401586831a6d015e2518f568057016c22787770eea083c46086470c92198c0158d2700ae022c3a5405798be35443af80568117016c3ba85c90b9e16843a2874d00ae3152015cd270946337a002c3e907c60e14032802b1182022c6af877505ee00145da8ba317762ea41af87450c9e1d3411e400585ee001416f42f78eea316462f8c51189a413c3a587450b161d3423e8f051ce100161af80050b123cc467f40058eea1fe43fd83591dea0014043858b00661d2c67942df8eea32446428c9f19021d1432780330e9a2252015cc8d0cd201946af8135005619f46a18bbb18be343c24e8f310ff620dc77a887d0016021c7c58bf5005e35441518527187d00ae0328d5f026a0fa41f183850d1200ac1af8b9f18b2314424e89410e8e3cfc16f402b8b92173c2cf802b19f508e6325868a80571d1c3a686691e9e20dc43e87fb1dea1fe46d1862b00ca0c2c11c80650d222ed41cd8087065200ac11742df8e9a2e7c62c8c5b093a208a11ccd27093a2eca09ac06504d9022e5d98cfb092e337a032c7770ba60fbc2e485c1041e095412f826100ca349c0d5808b026a113c3418db71182197c16f850b0472332216fccdf093e344a11ccc8d195e))) (q (q (ReplayFast.packedGroup 6 0x365470a8e73051e0212091c0671b71046e03380c681f701d477880c7861636e2033c0750032009c0638067027e13c40728d5901a21b6c36b828505561adc07d851117b503ee0538075089a046c33784951b6a38bc7058e5b01f60b04328868b10fa220441b88131e920bc470c843b04b638fa08dce571c7239d470a8dc100aa0b0482187eb1c46204c12d82f108763932033c53b00cd04466cc8069835e3732033c075028a029c03a863f0c7218c4010844d004e1b6c36b811b1c72365472b8e750366393421d80690d820a148188e2304aa38547fa87e70fd61f2c40987b705e2370415c811100da06ac0d781d906b6380c6eb8067031101a6053867300ea1adc09182891c2a09547118069057e0bd406080bd127607ec4774123917e244c48680bf03f6237208dc075014e113c226866f092a40dc7178e5b02461adc0d9844d1c5e18c400c8e3f08761d8408d876f0e2608bc6ec8e0a82471134053849500ea18fc31886c1050a03ec0d98e3f087606ac0d78deb1b9a37cc70582551c320afc3f98f308237234c4b08943017e07ec47940fb8c62190c226874d0ec21d6c71f8e951cb90346227844d01f6349a063c44f089a0252053c075089e029c70e825b1c82096471982551c1a398421d87611be6031a053c44f00ea029c0d98e40814f113c0538e0d00ea39840d581af1bde373c7988e911b31031e0d78dce814f113c2268e5300ea3984338864f04c239040d58def1e62028641b887d0ec21a2a045c079028e38e424a8e2e811338541458e72810b135c489407980f2395424a8e6680f312642498e5680af015c03c839e80eb01d4226844f1f69020e2058a1a80f31e244c14075889e11346b3406587460f8202ec4091ded016e05f8ffa80b31f4c42d856e80af234401e892a806b1ba41c1874a80673a4c24f8eb4805f199c6b2402d8e3e3efa015c6831071002e39c859c80131c643b7400580ca0014004800b0d0e230466f8d2709462eca005c02d19f50026016800504a600ac0058cc519fe0024017866300ea342a017c009006a0014016800b19fe00bc67b825104a600ac01984ad1a0d00ce3bb87751bbe329c66283db07c6110c21d89370aa2231a004c00b005a0014128802b19fe094c662803500ca1dd43b9805b0012241c019869110fe22147608ef5014e01642b48c510e5606a4685856b185500ce3ba87730e9a1d7c5bd8d0a8013002c016802b000a0944653812117b2012408d8c09022600d467f864f006608bc7318e09065207140e784c91856116c41f88430f921ecc0b0800900ad016e005802d005600141288ca702422f64024811b1812044c01a8cff0c9e094c66280330cc608946858e090ebe13247e58690801700d4005802f005600141298251041e022c32f8663044a08ac02e805a80b3016402b405d80ba32cc68b811b0269017608985d30b8232bc090811b00ba13e45ee8e091819017603c805d0a1a300203cc50d183d0176019875f0d2221fc760845f09922f8c7048c1080b70014129802b041e022c3318d271992022477a888501421a4201ac00b005e00ac016800504a609441078cd319ae330c6718ca30116198c677875f0d22221477a808902361434602400b805e00ac016800504a609442e483e90b9e083c33288c10116090c12382490d0a331467f8ca719ee343c3ac859d0d22221477a80890016046c5ec8c0909da031c054803502aa36aa017c02b005a00141298251041e00bc331808b198a33fc653812700b6334c46086851a1e1d6402e405b841e00140178663011600b402d8d0319fe0944653802b024e1ddc3b980790992134c36082ab17b101e63278033119e116a02dc005005a083c01786630116094429580650eee174c3ba85c10d3e016c27c84b319a613444a78ddf0dc1016e015800504a200b4107802f0cc6022c653812719fe23043348fc31e4500be015800504a60944032820f005e01e402d8687011623043248225045608a406880830d1a21fc4428ec11dea02147f98ca2810732cc6718c59024e00cc268805901050346295868700f6174c34f85c109f2113c1f683e309723ce4247876b199203440c8819d040207ec76480e7193103460ce823c80b701e434f802f005600b4002825304a2331467f805b194d02160198f9480f300bc015802d000a094c128820f010a01e4332808b198a329c68581271f863e2a03cc085005e00ac002825304a201e432f8ccd196e016e02d88a480f30214017802b005a001412987770ee6083c0458cc51a16334c7c58033030621fc5ec8ec11b36132403c8d0281171ddc3ba844f1e6d021601680050eee1dd41078cff1a76113c343808a805f00ac016800504a6094403287770eea083c33488c1005e021467f8d3b089e022e32f8646810b00141288253005a00ac33488c100ca083c017852b0eee1dd41ed83e30cda0214093808b0cbe191c2278cc50966048a045cccd00ea352a042c02d000a09443bb85d307de17242e0820f194e32fc65b844f0cbe36da017c5d30a56170434f84f90cd21ddc3ba808509a200bc5cd8647089e12cc4a740859986338c6518cef024e01d63af805d9f861a42017c5d30a56170434f84f90c3e189401984d108b620f4760888d10ae21fc351805d0d2234cc37c86fb005d017665981270a6900be2e085cf0b022be2016c0651766) (ReplayFast.packedGroup 6 0x193200bc113002e009400f80e501c207443c2401f9a32044c3b986330b920844207842f08823aac2e1903d0db60c1400f8136842308442e4859d0226081c05081b11ea508460f585c90c6608441dc8f5284230b9c1808965122e251c10882150cda23d449687e9071e14dc2d245c9835e18cc0d9807d05ce167432f80a10b9219ec096868912ba14cc051894a8d1314c429780a312a119ee2e4859d0f821f44344867b1252242c82d88e28d13257447589110bc2402a33dc7c3106a1f043e8859d0ce6236c344867b11e11a260898211042a081c47385371a72239233dc40f085e286c46c88df0cef18243cd467387fe093a32fc215041e203a2e4c65f0b9119be0608af48cdb1084491442f837e1dcc2174667816a193628480f70f49191e81d861c8c3f191c0fa82030c3e0ef447a897f1206193446a465f817a02fc488465197722e62327c557024519361088c2d1ea61b1448b807d05ce0c0464980f71245192620f8cc11731191e4bf878b12f11916174843c8c87061c643463f8bfa352231cc78d12fd18ce35286c48c6318341b340a18c020282313c7d71ff118962a58bce885f10bc2078eaa8c3f0f1430f46238bde162230fc59d0c66191430785450c3a17bc033433d867a31722e9c31719a9172646d80c111d515262a4861c8b57005c01280e1068e24fa2d2c947072224ca2cec5f30b13151442440a785fa029a2c0c3911df515fe1c88ece82431c7c7d3411797e6045c6a98d5b024235ea1d0c0c1017e281216ec2e307420b722bdc427165515d600287770eea099c362824305ed006e00d801101c501ae308847f00d501e603c8ee30da915c618e83a306a515a63b885e51051153678c81da8a6b14f47b141658c0205940eb451388ae178c2ba44cb899620aa288c8250739143e2b2819f0b410a4e1498e968a13182461044f1817a18a482d44ef88fe3f72276c5570c3221642b8410984ee0334084903889d717cc14fc53f1091048e2f3815d0245026614f82a907e1024604c80910051135633e8ec30d2e0c6a269c6970cfe0bda256c6091e9a1862255c04b17a611dc330878680330064520449d8032318224bc0191e2d124600c8c02891b0064382447d8032310223dc0191d45117e00c8ea688bb0064625445b803229fa229c019112d064e00c819288a30064552444f8032274a226c01917c9043600c810c887700645fd43e98032123213fc01904fd0d9600c836487c300643d843a180321eba07ec01901f90e7e00c9024873700643664399803229d21c2c01920d105de00c81768707006483543638032418a1acc0190d510d3e00c9060869b00648114345803237b21a1c0191bbd0cd600c85aa863700642bd42f78032191a014c01900510bd6022806f0956123c2d2808108e5086e1d2821a85e7011423842f18eea17043b985cf0e4a1c9c330858285bf332419a8d32858f204437042c18c561d0a15fc019086209dc18e8e9b1832070c1f587b900523cf467442a589123d72069c3e507ae0d3a003c0190196034a001c0190006001a151cb390f1e2dca146c28d0546364c2688d8e8547135426b8e54851b39a46cb84d31cb10a2e2a184b885130e8c7d540338c9e00ca131c5510dc909861888d1a84bb0414170422b87da08aa124c3130dcd006600c824884b70c4437340198a820062124ca3b003300644ab423d8c121862115c005055d08a63d281e0827f102409f4189a0422eda0c1c427030e164a0b0c619029b214c43a41478f8a18620a2c7db0c3104fe1db844282771ad481741358bce1bf474f412788321adc3c0412588324022091cbb710be15c208dc8330f4104460ef8f19176d043e2fc80fb8d6e40f2068c42d081e043a053c6b711c1028620d81d6812b17f4611408b862e0e4c398836c811317e42c14085863a0e84215838480f31c645d5407585f63aea034c53f095d019e395876e80af18342cf4019889a029c00c8078807317cc013c60d0c3900860d58df88033019c01c8e73010a37042268e57014e01d40108e23003204fc0458d95051a01a200cc03900ce02146e080211c4639cc068844d089e02540538075003238e412f86d906160c0470a8e75058e03ec48440198cf639cc2268e570c620064013831b0ff2368c034828501120a3411782611b2a0ca472680e519c210ec2a6902f00ad01a633d831b0fee204c15e904305e2385421d82611c9900862268e5700ea18e4010825b04b209547268e391c2a10ec04480550fd61fb44098da305e20ae476a835b035e0e641998dd68073021403380a700ea18e4010844d0cde12546da8e590c9601a470580a10072386412d82591c7e38bc088811b05723b541ad843b0ec21a2c4418da30739044622680a7092a01d433780851b6a019c72c864b00d2382c05080391c32096c71f87eb0221046e409843b05e100e603a844d023638bc18d87f51de600e46ce411b889a1b6418583011cb60b1c48440a1814e12542268075010a36d40338e5900d2382c2278019004e0a14145828f011640dc29d80e480d3192c337826104be095471f8e2f1c32028418d4039807201a207dc67b003211442298027050a0a3c6ca80e509de175c2878e750d2a0b1c44c8888810b14ec03380a700ea113407d811b0246098c12f80851cae363c7058e591c7e19bc328821d0ec21422042c0a7092a)) (q (ReplayFast.packedGroup 6 0x5ac7bd44a78c121a4c2844447888e40bc35a8966888f132402d844508961124817905310d20e0c34f804f088e1bd44b6856d10ba214c26c89750a5614b44b88f7112a9046647b854d0232259c08c81f911ae181c25385310bba05840b9804f088a112c224861919ba33643dd41618bba111422481610141129e4c081fb0a9a16e430384a70ee21e3449c8531089611240f5861911f621c40dd882a89570f0c3b644a780b6177c2f4895e888f016c22389690bc6257a223c5db0bba256208cc1f902761534303811903f6111c25384ab0b731e3446244ab8376112422585df0ee220a443981fb0f1a186429585330d2a24d2253c54d03f60fac4a24447888e07ec253854c8233153408c844703f6129e0f5878d11f5111e0f58900823315344c081bb0c0e1dc42ef8119088e06040c3872f094e1e340fd893d0956249a253c1bb0892112c3b885df0b721f940fd878d118a24c428484a68a9b016c4ba450585de04da255c771088a112c22485e50e021caa1f5c78d1301013e20d860109560284027809b08ee19741f54161816a058426d44a78512246a02dc05b0e8d111e22584470d2d0a7e0f989048233112c223854c822b12f4790855d0386070408a819b0916404208ac177005211b42c1405b84061414447805b053e2534466895b0b1217642f985f512c623b408a81f511f904560dc83fb0ee2111422584470892108c3058119105a20ac414884f0f9e1f742538377022a0782282c60d00b60d9c4b3405b853e255428288f700b61d7a34bc6971fc1016e297805a8f3711c423780111fad1d7e10188d68eb317cc30e47518dfa048a302c69f0db90a7e14f81f5120916462de8fdc8a9b1a5c43085908a7f214c270405b888a112435f85eb00b50a7e2758981053e07f410187710376112c22488d711ee17b441587cf18d2223c4b3429f83fa080c3a384230c0a182c46b88f712e211fc29f829f111e16f444e89670b3e03b463481810a991d1e10289488a9317c42a441198376112c22485b90fca1f640f0811903951d0e04f81b48e6713040bb472ba006219238fc61320211c162048de08db30c2c36ac22504dd1b1650486c50d9b1e343c78b928d8b28245a9878916a11ab613b83d506460abc321804900511aa65ab8b6e8d330bf41cd86de8d2f112422588288d2b11842fb81731c7615d47ba85610abe0d6406780910d3118e62a584b88c672c0c5848b790e022e3230fc6b900e908de2f5887683ab1adc3714061857a018411b4017802e0752048c0170121134e00b84d289ab005c26a42bf802e0afa003c017000d00ae00b802a8033005c00c4497802e125a248c0170921123600b848c88fb005c23e447b802e11ea22fc01708bd114600b845088a7005c2294193802e064a1e3c017078d113e00b844e889b005c226410d802e043221dc01708750d9600b836487c3005c1f0439f802e0e7a1cdc01707350e6600b8398870b005c1c24177802e05da1c1c01707050d8e00b836286b3005c1ac434f802e0d3a1a6c01706990cd600b83348637005c18d42f7802e0bda014c017005115d631285cd1951005e00b8632826f0fd409b40178626005a294c0c5181e1fba283c53d01aa25ba282c5f50b11005e18880170a0a25cc4a381fd0c3d005e00b88d4841f10d410745058c72251a1b9c22517490b762ae8611001712240054151878a1b4c18086df06020df436987350d8a05442838c770aea1dbc2a2869f00021ce4629861106e60b742fd85048a0f15746ed906f078d0b76369865b0dca09fc16e8547085a081a1b9c55d0c22166c0d485291826160c26188391fa9054618086c506fa1cf439c87350e5e314c369855d0c2203b40828db90ede31dc372869f06c60e7c23d86f5091a1c642ba85450a1a141c0008ced0bae404411882d70bb217ec0c0815118f60fcc34a869706e61a8e4d589dd132a03141324373938e265c4e0831706e51a5e34b87d1114e1dec3548a17143a0c5c4fb83738c1207743ef881d0d460dca354c24f20b62a82352cb75049e292a351c42716591a5e3ee8f3314e6299c4fc83a104c91a5634a87dd14de3a840ed46958fa2229c3bd8aad148a1fbc5b7468f8bfa1e1a346c6e50d2e1b9a345c301008709b402182668d130dfc1bc83f08cf70c8c820466d8c5611ca040c081108d0e2639b8325071119ae38887648cbf157c6d4464385fa3aa21f5c41b15210dee153829d06f507560e0834d07d5011e0ea804688b710c422d4451874a1142312c5f70c4902660028098879b109c32142df85be0f3209ac15d026900d634280348c97192c79542398cd608e22e4c30d0b9104f6187813c804f17bc013464d8bde0a7a287c6130a1d00b620a802c84ff0f7c13f422b87b608aa31dc6ad17850f360028c6e839b100c0e64233841608ca1bac43106e90f2e1e583cc88bb18446d6445b996a1172228c43108b50f1e308845086af3d7c1ab4019889e0062195c3c70655172620c8c7487d318ec1f445ab880a22aa1b2c3a506c90e9e21583a6865b0ef419645a5862234a21f6c3b1188d09fe1f6827e88830c94379442f8aba13ba15ac611197908560b98bee842709dc4c4421185d6193209ec0d70279083e3b98e6c826f108c7418b94814f106405340e187221fa2012c0bf0c99005e00b84190226084c10786b7056a40bc2d5401f85da) (ReplayFast.packedGroup 6 0x38943818698852b2e1414a81db0f0a0f641f985fd0d6a1dfc09d834713ca14ec1618f93016a012c731841f0c2a114c1808bf888a7129c5218a6b15a617842298fba894f289452f8abf0bc2072c229cf190a11107e25e86eb08a50a5633c820713ca19e425387f901ce2d1c3c781db16d6290c5548b890a621afc17782370faa03b43e1880510a604b403e84dd19721b240d4847d17fe0a5420f8b250d3e1fa41c883e7160d13763568ad30fd214a434f83e7160e0e446bc8b24894f2d1c3c7867903b6279410381270dea04942fc8a53094e2dac5218b8916ee14c405f86bf059a1f5458387c30afe04ac3fb8b24852b137414a8455042e014a33cc1db13ca2d1c3c781eb205e1a7c30081250e661b4c5b58aa91fee1fb45358b890a620bbc060905307062ddc114814d0cf22d720a6c5dd08ae18640a684dc8e67180409287fa8aeb2ff431285751f721cca31dc63b05ed208e381844e8cf3150433c432f90020fd42108273065e3a6240fc0d900511fde0768d7883b7076c5c54685886240d2270c3c51d0e1dbc270876c86e31a143a541db86e208140ed42418482023c6fe45cb878a088a0edc1db05ce0dc43fb89e503b6129e5a382ed15a510b61e2876d185e1dbc7438d69174d0dc65c284a713ca076c4118371103e07ec0f98ff7085a0b9c1e187fd07ae29ac5218aa920b61f3c7458837047e33c42e5868b021920de59284270da6315c0f0481f95a60bac5544371970a208c40f89e5104620dc0f98ed315a6290c53585090fba1f44634837706e22daa41cc6750dc920de0fd8822905b0ffc0e540258a6200920edc1db1715199e43186be83b7199c102866703b61f962a286d3123d076e3338b47105a1f940ed89e4906b1ae461a41db83ea1ab41fd8545111e2dac05f86bf0f9e1f44745883315a629ac21e80f7071e1f1445981db0a5e01f40c08b5d036a1dbc04d84b8905b199c0fe8a42905302d461a482389b22e12333cb850f1a199c5a38b85103e07ec411852b060a3da2411c4a7060a10b44f287fd07ae290c55480bd11d21f1240fc40b094e1ff61e18a1a8ccf1ff45a38667094e2e12333cb85078627940f98667103e2b4c5358aa9101e142240fc1fb1485199e20586b9061a1f2c2218b5d15a629ac1ef85330cce0aca409c30b1c4d2046610880f9e32416a3fecb4703e607ec4f28b8516d614c45358a4315a602fc07b87c48ff729ac5698b6b0cee2aa23fcc7f9018202fc4fe47f9953602f451847f78da61514372441f883e2c923cec7750f391fb62118a6a82c7003c3f3405b80b6058a119c05b0465003e02d800e80ff016c03f47e58f162e223edc6b917f11f2e186846c8187102c06145e58bca1c0474b45ab85d609cc2d547c98e0e1c5c22747c59d0a0dda3ddcf9b0ac20432395c4550ad9084e17e82128d5b10845694605898a31aa2a6c7271c7914fe361860489c333b4342823f0e9504fe186813e89b31e345a344a78f122e22236c6b90f31112e1cf86ac8893180407d42bb8fba1f7c3cb881d0575037635b86150ee606fc75285fd1a3212f429d8f870dd619842bb80dd089e006423a84811eb1111e6d0887285c70e6c1714445824e1adc638870b07d7113c36e40c3861a030a14fc5f7000e11b47ba423d844240a20b0c66108dd016e14f897b00b6111c0b083eb201a259c224901d207a17e44b6872b125e1c2c227405b87d6111c806805b0a9a1784222844b12ce112480e903d0dea17e44b684a70ada0c340f987630dc62414439852b0479112602d854d0bc21114224869f0d6e14fa253c05b0a9a1784222844b12ce25b448c856d10be1fba0b0c4470c5a18ac1f5840f094e125c1a7896d02c224ba223c981053e111a253c6af20390fae14f84d90a990a7e1f584e113021dc402d854d0bc206e422584490786080446b84a712322e6414f87ce894f016c2a685e10372112c22481f3010624142538924853f0a7c41544e187d63b1c27047b98dea0bfa14fc609053d0fae1f589488f6f12343b347b1864a2e823d7c6f51e191eae5f583e70e260ef41b187390ed10fae2a683eb0f5613820b0c54d00b62edc0ae87d310b60582270c05b089625b43d8891909c2259c2fe86b518461ebc3bf47b180b6112c09382cd0f5f1bd4091892e89c3016c2a685e1088a112406287ef0faa1f4c429885b09c2058434f815d07ce24ba3d5c54d0f1a016c2f08445089226042fc8817201e049434f89670a7f246406287ef0a7e1f523d2c8170cd61abc353875f8e721cd417b4535816a1a7c29a41938ee606fc25e86bb0a7634642fe86b50f0a175c27c83d30ac61594025844f03251d1e05a8d188e57016c22587508d2f0f5c5fb4695862e0e4c78a41158bee0452349c8a7110d17a623086388bc704ec2a0804f095d036e06780db005116e62458fdc89b325ec3c7894888c712041ac41ed9d7212bc231844e82c3111422585db0add04661c187390ed9016e02d8975023225ec47b8119088e1e3c26c85fb13022524817886903da403407d869f120a259c48c81bb0c1205840ff88d682c31774222844b089214c406081611e76026c66e44d98f1e23dc08c8447088a112c2248981129225b481788690bb6403434f86f512ce15b442e885309b207fc29888d6888f15343c4897a8233046447b84471302016c4ba81fb0f1a25220b5c565033e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b4c1ee83df07c61aa407186d68d53031c0fd81f30c2e3b4c20e83df0c22239411188e3081603b464182b301621adc51b87f90c12078474588710c3214c42998b550f121aa2420c0bf10591fce5b98b9318d2292236bc0c71da6102c4728d1b04461fcc7cb86d714ee204e0cd85b88fe7031c1df88e504d9038e0d581af011e028c04b9041108623840148489098a40e447c8813003221ac2b185a11a62049c2c380e28daf18447cb8e011e5d142e44e85a2889720dc27742238446238c06388e50816346c7f5851d049606ac22544c78f122dca111c0c70816239468d82228897168c2638fdc8447184447280c708160efc221822307ba0f7c367806d044a113c2b1844b035e06ac04790410b3e00a4285851501660aac373444b8d9e07ec1258ed50036112c36b81168897102c15983df1da50bee76187810bf24172125c3bf04d9000e125844b00060fc203ac2fb04ee102c03a4037800200dc34f884088970c94126844a86bf1dcc2fc8f208113157404442bd8c5e3aba030c2bd06be1fcc03048e79fd609b244ec5630e8904563088114910b06d42dc81768cf711fc44e41a1834219ea071c60301c637d47a3407580ea221415748e3818e2394471876d0ede3a1c22f873918e6198c00c47b78f6e1dba471c3c3018d1ede25788e3096d1d7e3af87b691b31db446c876e91cb0c3406348e3808a3fba470cec91c02168a46fc6110a8211fc37286e71d721b3c1cf41458c120512033ce8700cd237680f8f7291b7115c53148d98cc61d7a46bce1100e301c4466c48b0b451efe014881f016507962ef85dd159905ae3af8f090f7d031e30b80c70a06031c0058732818f185c0b580c7068e1b12063c1e5119a049463881270e16113c00c848918261adc06341e583ca233409285f9024e1bd435b902f02d60a8c2988a2b16822bcc09185af0311079646686b703ca1e3c46681250bf2049c37a86b7205e05ac1518a491702225c5888adb0a6215fc05f87d505da007c59587c314e231fc32c48d588020ffc51448cd82d622ce30b86c482d7002c6c2816a831317840c445a788fe0a960518c3c82d705ac59c85dd054a14c42d382fd0da61c7e1e286df08be1db22d3c16b14c241545628145828a1422152c2a50aba41b452981971dc21c7c39a8ec9116612461e28812854b294c1f6830b0859067e5808a59156e235c50c416b8d5636143c6816b16260ef4466416b8f1a05ac539860916ea177429883f5033e4084352419f8f1a05ac539878d16ea1774298819f07ea1cf422f8b2d072205ec56e81e585fa3a720cfc78d033e0fb4596419f87ea108c1c8817b15ba042425681811146168c42e848b10c905ee21188d482d71e345ba8a5315ba0bb421088d9162605ac52583f90d7e1f44419843d071e23320b5cbeb02fa05ac0bd8739045a236c1ab843b092215040f287cc82f705ac0be817b087612440f2819f06ae0a920bdc17d17d6104430980d902f6075c2de88dd11b612242d381e31825236e11688db00312376367844f045a236e234835691b31e345298add08420bb45ba853107ea07ac52586a5017e1f543e887c3106604ac21e80ed0722196459648d585da235246bc2ed004923565eb850891a728ac5a98fa306ed23464318c68919f314c10341218bf20482466cc3717d61db4463c7390031231618586e6918710445df48c18d0612da1abc46f0cc20d5a45fc47f0b6d22ce16e80189157157483648a58bbe178451448a18bc2176c511489b9da2211639c884491332c4c5c18bb71495225e5888b81176e292235ec4190b7a158c3c186bd1d85083e13b820e8a3f12f429d851e91130e7c4444895837e065c22e488986161b82442c0491bf521664de8858801718440928e25024e16f4381800b00311aae35b8e25024e1c0c227830b0dbd130e1fd83f9149507b629d861108fe07b435543358bf2130c262833502ee161242cc85913bd21f60e08c0a8ba70e442e9487795ee28b40ae8b5a90db0ee448a48679c420d7c7214865882e00a440f816f03ad1fb66d985a689231fb422640b18a8211fc058448784420c2c74441a383462bbc5a787011679068e76d8af10df22baa0cfc4870346105c0cf8ee503ad121e2878613082e07a42d1829b10ba0f7c243881f03ae02cc24846058c0a227a42ec5bd1f5121664f48701137d215e34e82f68c0b405c61344c78ac63ab219fc005067d0e16059829b098e1d7a0cfc17b033d068e0668384833f068c0cf860490ab10ec2b28f031fb9213e299853116b1213624487390b45212e2b185a0908b1574246875f08d6409a1c2c0d90709010602080a08de7158c379484394ee3f72144c19d051120fe298801e906f066c41b481f819a207a2dac5b509b51af635e8728907b1adc321483b8bb620ea152cbeb045a1ce436782a4845b0e7c1168018907717745b4458d8aba17dc2c64837832200a23fdc9eb0f1227b23fcca710f1229ca058c0b1033616da3f6c43b034618161c283450c091cce4e886eb8f1a27b2364c30d1a351ab635681db052a03ec2fc830d0d6e13742078d1b1da60f7c157822114862e245bb8b250d2a2c1a356c1db024e0a547128703089e31b233cc1f3052913760fd8294887f1b3c37243b3887e0ecc7f144a79c861d847334453847e0eb46f2429583b6167414a40f9883203e21f9c6b7024e) (ReplayFast.packedGroup 6 0x3c11cc78d15b9003e375800f0f1a07ac3568607087224a42f083f91b0a2dd449d86a4843f0ef4004400f8dd6003c018c78d1625003e1de82ed087224b449181eb087224b43c68b75018214c4139897d07f60bb4210874d01ce24a435281b9129213c411b87cf0faa1e9c10b865501da03c407a88090f8635e40968b2d00fa00c410f826b0fce3bcc118800f10fe0b2c18c823917ce0f42491c273077a07ac49484f10d3e14ec4a1876e87f70fec491495783da2d8a4aac54f075e09241f087668f2f154425b429388021dc445382928def005400881a68dc735bc6b945358cb6412c360443f8cfa0bda18ac315061e151c35b86e6862b0c5420a8785087d0dd62a38ddb0a8e0dd212ec3070da6097218ac3151222080457686f715f50c5618a8535201e10fa29ac201087e17f409d86b50efe1bd429a8a470f2e2d3229ac315087e153c07e443f840214d218acaaf161a080418a85350d6a153c21f83070dc510fe5c781f9148e10fc56c46e38bf21dfc371871b0e120e6a191c32302d2405221fc1b907fa2d3429a82e9072e0fdc21f8832862b080418a47b584e616b62018628862b2c3418a81f9148e2e3c594869516f90c5658685ad03f22d345238b8f16fa2b641cb86fd129a35845c28315033a0eb43da45ad83e216b2488c6b50a9e09222d6c1f90b5921f625c881504dd1d1e308887d000d16b664783fd169a291c5c78b7d05d20e5c6c14535969a1bdc5b8443f8e8e071a1a8c547087d0cbe1a885350521071e3e8900b038e16b4197480d901a39ba024c41b0c0240cc024485f8d6e0c3c48881268f2f2ca42bf8b7c8def1bdc181c30706051bfe183809d20e91bde56c86f70dfe2abc58684150a521a7c46c87810e160c4c48746ff955e1084174827307f21fa44a48397042e40a45c746f783f2291a1b2c3b1102e0d9469a4369842e40a213ac313013a37f209acef910be04d2046c08d005108ce39781810b25059e0b38175005105662038771062e056437b83370dfe1e5c1b482750465254667e8b0c84f309e43cf494f81da23ea4a6c5570ea112ee25d84da921b09cc486494b8d661b9a2e1c70102450ece34f892e86eb0c1c20a87830e3a1c2c1cd86e4828709dc186840b0ee6112407d86b7107a050c0938a1b0b8601d46ea837507650d4e1a987dc9293031464e87ee928f17ac06281cd0fd12516080802892871f2436e4645950a2adc1fbc3f7084219124a0c5310289249618389248ecb12343b2445b8da6116a07ec313075e1b94373868d0d5e0e643b3870301fa33b249fc13302910e9638983e7074a1abc35383990ecd24f60768926927714c4810493989b22d1249bc44516650d4e3e888a706a524d64c687ef134524ce1958e9887df26743f7898686cb1abc3538398857f0d941f782be84d33bc413449318846299a497c3010dbd24b6549878d156502e618080b892570b74246492994561e34525492786021b4464b486b90d62a4a48bcf1920ad137e48b84de924b154436886e480070014001492387ee2aca48fca610f1a29ca15fc3a5057d246e538878f14c123964728a2a923328ac3c78a4886071b4c2a386e482870c0c41e86b702851fb63f7852d204119ee56d878915b9135623f842903c2077c07681810a4619ec26a87ec922f12ec38f4915940a19dc4ca491386ee1fbc559491198e21c2c487c547089e1b8a314c7ef018a18a2486c4050d421dc43f780c50f9e1f541328827100a3ff21a9c40720260ddc0ab80b506a6371c159490b965a1e24595490995621e24559490596221e24589490394921e2452547d783721f5c82b48df8372415c20187d683ab151c0ea48238a5a14c44cf41d5824e389441181d486af14b40c4422d91be2fac1ab86e50d9e08b2480c901146d1c86390858692033b1c51748fd986e113a18fc0c1063d23ee2a187cc91ef04cc370414382861b9a0d0c1a50342113247aca510fde27e2479c3a1132a03144d547bf909e3eba35ec3450f7d13b62ae86bc888b1504222423785de08da1bdc00506f5121e30384ec88db0c442434349861611b219fc349067d114e218845284830c0412045cb8616172a382c42b0e09197e3ba865e91ab0fd446a483d883220f2356c00b0d591ec639b87b0806f044c01b416588360592276c5db09d9194e307865289e3100c27842bf88220afa478c5e10c3123be66d8a1091db1c2438d88e291d71b3c39c84891c2d23a621089b88fdb18443f6434f882a0d3c3c148e58fde2a4a0b5c73d02d5238e22783c691b3105438e8780913b15443734627880606e418b862690eb17743e087c310a221d426f85b10c3121ae3c78ab0809b3f445624049845e013402480a0808300fc020471f8c220d7c80346a99406235476e40c78e1a072a005c0c708163424005400384ee000a071c48701463b2425b400b8016038a243c0a3049510b63088ec90d523f72005c00b018e0c3406183c305ba1c7c03686cb11b1038e063800b021e038c3fd400b818e0c34205800b076a110c1ef842d0d6e121a005c0e3018e102c1868d1b085a112400589eb13c6270c4ca8695139110b607187fb018e102c1868d1b08591b5e4378e768d533b247c143098eee32c2071c0c71ba6038a111d04516c104766d7811d1ad5038e07180c7061230ca071c611018e07ec20588e51a36088c4718617077e)) (q (ReplayFast.packedGroup 6 0x27e44cc88f311ea2944534853105d60c643ea87d10d3e214c4398611203a236430c870b089e16c405888db09b508b6100800a8127024c03c8353001e0804005822d03f6119e51c860913ba2044551422d8402002c1da81fb201a08b41e8c6091206242440887fa81ab2e0c3c48b80812701e400780d504020f42046c09301190f46533800b076a07ec116cc370b1a2fac308853b03da219c2278f79195a147c23a848906b213f206ac0d514cd04862a7824906a20d6206ad00d0ff101e61a98079052a048411680d503f2119c20a8713059a1e0434f8aa90a52290a06ac0d500f22daa116c36b1271048603c81210f1e2e22090cb4700f303541a9800f02421eac1e88079123e08b40fc8929078e12c611e892c878f14a434f8547049101e61e887ab077a2fac82a891f186e08b40fc8079145608b4214892d0fde1f3c2a3844f1d1618841e3422d80161ccc33b892c80f30c3c03c854704590f463d5813996721e345ba4079877a1c6403c8179013e15443a1876b0b3612da090c0d506a6185c09c812105460f4436289190962217c35644b187f210542148609096221ac13982e90fde18a43e7869f0a8e3a2c46c878103c21c2c07688e28a0f15542774121827203541a986170a0e048436245078546185c1e885210d8a217c28345218c2e1b147d982a30a0e10542a3860911ca1f3c3e88e8b10e6135480286188a0f002c25843d185460f440fc84b190d619dc27d43d183f21ab209cc00f02721e3c5384139801e298206ac0d5027202541e884678f1a2e2a1e8c095127104e606a81390f1e1e3447f8b86827303545a1878911fe2d1206ac4b106a623fc30b80d50a422fac09c878d0a7607b42c68957147a119c2a1892d0e660ba428380ed189e113c1e88c368a0f09cc214860903c21f8440582c9046209d209cc0d50a4223fc45288ff03da2ccc2a187330a7637c41de88670d92040c0808029012604e40bec8e70dc9035647f83c90a4205f4283878d0a7607b44ab8b8301aa176c2a187328d370d6436e450782fa0f2447f8609167e14ec0f680d50e66308474588710cbe2cca06ac5ff0a0e035446e45438a660512290c8ff116512c600788ff123d119e32a86ac80d714f403544658aba184423f8543013e12c4233844b098a0404290406b88fe027c03584b10206040423245a58c2214f481f4353956e0f341de800f0d3610244308201059a030c186813f00161ab40fd83dd07be10747fb821f0e1a2b7452a8abd141a2e540c38352865b10242d2832c90c329ec4308a5510fe182410085df13722e643e887d910e622c432f8ac905fe22bc37a8887159d22be20385df05fe152c37a87170e0e1dec34f83ea90ff07ec506486190c22b72433c53b077a2fac47e8f9e90c31c4c17f47e7884e1e9e0c384ac8d371a6c3c68ac488cb1194014469b879a0dac34d46c9877a1cf40ce809d115e40a20a6c52d02991a6e11c8ac281c70c4407143cd801e1d2452a867b03f6182420482010fe240343868acf079a26d4298861910e221cc74587d10d350f363868609141a26e4298861910e61f443f78a7b0d921ab455e8427030e0f342568acb0a6226c234dc69b0d921ab45ca8aba8e932b6c3c78ac48e1b17842ed8a068b4b0f742d2417584722b12007c175001e07cc562469b9416416c53c426790c6416a0bac175001e07cc579404384ce010c789446387ae3ef21f3c69b0e0905d60f8800f02ea07cc27d8eb70bc2185c1f3800b0d5a417c362834719b6049c1518b410dea14c42ab861910e61d8c2b68457126d0f9e75b85e10c2e2a4c026905b017a0c643ea87d10d3e214c43986c5082a1e143f887811d8623641518b410e16113c2988fc111e203b42d88ddb09b6150422b8b3282eb07cc0078eb70bc207144e8817500160b3482f8d85167224ec46941759d6e27441de85e11526013482d83190fa21a7c439817507ce417c5a986190d4214cc59c8b3308c61dba0bac3bd1be2065c5f587ab109a1c344968c3705ee09cc82d80bd05d6113c3ea8319100a1a7c1488bf7042e0f7c069817508991cc64338df88e573db443046eb8e622cb2366c6a10631199e17583188cbf14cc30c44638a761c1c3e48f5908c61b721cac39515c1195606b86b91f6204f2222c6cf097a197c227835908d63282007c1f1001d0f4621c83bb87761b12007c3d1001e1e3c56d43d1801e0f441fdc78f16210f4600784390c2e140c1e8800f07f61ab43038439082a1e140f5844512320a8c427866711e10fee1e8800f087210543c281eb0f1e28043f882ed084221ac48c83fb054609cc18c80bd0faa14c44a487e90d3e1f0c11b8217071e23643c08ec3025a03b4385807d1af2113c7d08c128c8b1bd439543fb970229243a48ab087a31b34007c00f07a20fec16689c287f70f4400786ad059a0fec2f08607068e2c0429890210d7d0f461e889b907a2003c4e181eb132a02541f3869f135614a44ee43d1801e0f441b58ab687a3003c1b583d107f707ac50c43d1801e0dac21c83d1052a181c2f082ed150a416c18c87d10d3e20cc4398645071e1864295853116021aec74383ea87a30fe40e282ed0c26065c54287a504e6416c05e87d50fa21f0c402883303260a443228b01042e0e3c2988237025a03b403e8659036a25ac470826a863309cc27842cb94962acc82d89ec801f) (ReplayFast.packedGroup 6 0x20544d78fb6824700bc05985f9024a048c43581f91456181c59981350546153c11cc5f9024a21ac09a82a30d6a1dfc0bec7090e360faa09ac5e10fd9048e01780b30bf2162c38883650cd6048c2a8809f0ede23043a5855f03621612091c0b3005e19ac40b83650e22403c2fc858b1ac6157c1b88274816700bc488802f03f202cc5a08557145604d443581270dea048c5794135816607e45158b4105460314579813516a1048604f84b91fb640a2059c1f9114200bc05981d50c0e0cb43e888730c3214ac04e8313078a40a407e824902fa24fa059c1f9145501660ae80591ff100c60188af2805f185c36280b3077a002430b86c5016608f426086170d8a02cc1de832902421e340fc89290bc2162c496823916ea153c0e5849b062609741a982e9013a09d481488471f9e00ba12ec6d304ba04146ab42398c2e1b1405983bd03f224a41a887ee816704843c686170d8a2c4c14580b3061e0b1c0f88b75123e08e424d8551013e098c44e84b70d1a19fc1cf87650e5e1cdc2c08b2c8473108c0fc89290f1a178430b86c50c0e14b430c84ad10e606040c387d1165a3a041d88157013a06d2059c6170d8a0a2c090878d162607e449483f90bc224b42e18b750bee02cc25e823905d209cc14f87d5100a0da4197428b82421e3458981f91252178426088990aae05743e9885b0ade115423c82c716ea115c145849a88f313040fc892902421e34589855702461bd430b85c316ea11e40f8891e88f31b1479689551659072e2ab809f0ede12dc3b684b90dea11e439784550e56163a090c1cb0c2e1b1418983c51d0e048214fc6c5058e153c716900b02ae02d414f877d1e2640a20e5c1f91252185c3628b3903960ef410f84c106a21fbc25843518fa221cc3e9885b03f224a42f086170d8a181c2ab86190a5614b424d809f0ede191425c41cb8c2e1b140fc892903e2247c57986550982170c18788d50c0e167c30b86c5061e0d742a380c91296072c296849b013e098c25b868d06a2113c28e84830eca1bc43778e8702920d340bb8f508397151c2f0861910e221cc74587d103c2072c07680b50a0119562ab81230e022d4a2e1c1f912521784303892d0fde1f4443986170d8a1864295852d0936027c43384b885772e540c381bb07ea04dc1c88317057510362ab85c280d71dc4562840d1631005600a806a858f035c18786b9046a0b1a2cfc1050a8e1b4c2cf42c78a7a035c32a86b9013e0b1c3cb4015802a112a43fc1f114e1167e81482210b3d21f635c8f1f0ca921562ee8a3711de28ba0eac30f03a9112e2b2844a819f0ee406747998bb6197a222c53b088901367e6804c853f004414f46558a9e19522d2c6b10f31068621981a086bb108c1ae4425881e286a049c58b01250f3619483cc8207040c2d24143a01a050a107c1bf041d09e61a98ab480f30ca403c40c9819209e20cfc00f033d0aee21282ba904706fc42a429f802a0a7a2f1d0530bc5064e30881928e4b208c4d08533152911862f085dd13f50d7e2308e2d105a055c05a87251792196c1af4725979232a42af872481670414059456b9c7e393c2b58dca8af706040ce857b02231824088428b813e0a2a433c815205121860d880a0901f0e0c08c81ad1099039607280ad0e3d058e11f8cec8077313c14a400d807608240b1800c8fc70f14051887c8b8b05cc44f84f701410d762148ac4864714ec1ae418f831e0c8a291c53b0d6a1b7215ac3170fc62e52059c0b30a9e32f412e86d3056a1714291880f108d06661d88199036920464098334901f32a424181768b3f167c280432d865a2a345db8a7c865b1fbc1968b350fff057457447898fa21fbc5b4459f91ee40a2280c09d062605220e0c17f03823992156ca3505590d7e2808eca866b157419a835e897f17dc0df8613032e15742cf8efd11361ddc25f85988b0705cc2fd8edf0b061c5471a4713935614c4551470d932a14c451c46f798c6003a366c8f313b91b26246876e8bd3027c2f4462988422832312c86310591886479813513d516c637b8fff1d9a03a22b8c559040d036e06d8a3c87a3203c60b42e19ed6271213fc09d20e50836180820d124e09fc1cd82e30ffe0b821a7c601205e1a9c1a743c982e2104c0de831d08620f442b840db83f62cfa067cdf102e2104c1e485ff03ae033c06d8837011e06d22cdc7130ecd16361da8a1a85131cf4144431f863e27c452642e386020b8a290c93513ad0fbe1f789ca89832d043c68b8284fb14cc13340ff93f2266482b8a508197176c25640b384fa03fc26080cb0165142e00384fc89b712f4312449b96661e345b1426784ce23c2228c49b1cc104766ae811d1c610f4663d8450865b100c2f081c88633142c2cf422d84fa3dba058c7c90dc901e603c822d012601e41a9800f016207ec100900d13ca3fdc5358c210fba1f4418c905b15510c664fe8677146108b610086ac816308040ed409380f2024c100800f06a608b4005831903f602c44d5800b0c1230843ee87d111e6244c48a40b1845a0c6400583d1076a30dc1968beb0c1219dc4ca80c513da278c308844f0d4202c426ac14d13a90c66116840903f6002c2ee8915063225044d543198c12177426487ef0f9e1f4474588730c3214ac26a87be845b0804116831903f627e4539899914a20bac36643198fe207ec11682010bba))) (q (q (ReplayFast.packedGroup 6 0x9243ee84ad1a4a33744008f9900660a5a1abc3b107321db21a8c4d513b9040e088810283ab0ad400886170a06075414f864f1e5a1bd412d832f87621dba0eac0110c2e140c07c836504b619ac5ca872f0fba16043e883ee822307ec0088999002226e400882c50222038c76384391fd21de421481d513ca1ab41f6801101ce1d344ee899513c61e444d586cd13920d5c45c82731102189c3488be683ab038c0888ec700220752163c40f04c107564ca833913c504460fd801101c60b1414c82df03aa27942148fe9058e27744ca89eb13c60d5c088875113aa060428342c78022038c162829905be075435681bb081e17e481e869f058e039c4ee899513561b344e483ff0fde09cc3e78be11a8907560fd81d485bf00444cc41d5881e004419782df0022075468d830d132a18844f1432f881e043c2fc8d2d00220b1c16fc9eb01162722163c0111a360b9c4ee89950f6a26aa0eac1d513150b160088fe901c6185c09d900d0d6a18fc2818999102e1bd4387870306ba0a7c15a864f176e0a543e78e8b03c203b42278c4e856b00444ca425b80222722071c2c7058a0a64008899908523fa44ca8f6104b6038c0ed86ad056a3a2c0ef81e1030203b419782df0c32111c14f432f8a561f341a142df80221fec1f686110e660f0c14c855d1dfa10b439a8c77089e0c446d340e38532096c0088f61133210a439982df1392061c256852b01c60d0a16fc29904b6004439987fb1ec226544cc84291fd2030c16f8619056a3a2c0ef818105fe0cbc37a864f053d0d0e00887be865f00443fd873308560f0c1c48c77089e14ac008873306221b9215ac0111ec226543e782b510590b7e00889951ec221cc3e886cd1059096e29d8011132a0a644cc84291fd21fec39983c3065e076c30882df053e2edc08887cf03023a2c0f080ed04b61da442e85a10ba2107a12dc0110ff61ccc23d825a85bf045416e8777091a0b7a197c0110e661fec4ca832f053e0ce63dc864e865f162c00887330ff60f0c29d8f61132a0a644cc84291fd20cb4188876d1d0e20e2196c5f7078612f429d842b060e0b0c27c80b508d620b43e78e8b03be06041c483ea860f0f843b642c7802207cc39942c5802207ec39942b580221b3214fc01113c50a6600889b885170c4436f427b8bf60b1213ac50901ee10a440642639d0a20b212ec2730fad09260dd82b484732edc54c41d593b625344eb417d88160c34694414185fa3ac209ac53b0d35040e0088596805f0fd465d4011840200bc30b80110d8a05043c78b8902060504008802f0f1e2e2430b86c5054607e4524823902fa07c42fc8a71024a108c43587ef0f9e3a2c73f813503c105f600881410f1e00bc11c86170d8a07540be8b108473182443f41d582821e3c008802f17120a8c0fc8a4917022edc3e78e8b06ae2d840f88a71084615ec4a781e08283004430b86c5005e2d1c0a081038bfa1dcc68c84bd02061d1a0a0c02f0022185c362814115e605f603c81050da60dd20a0c02f00220a8c5a386170d8a05040fc8a2b02fa07c482a854708ca08e4599417d94562d0434a8751163215542d7819d06ae13bc599414180222d4209ac0ed030215742fc854711f623b46b1877e824702d40a640118606048c008830f078a027436a876d1d0e117c4874011805e01e409183ed04ea0f14814876d0ede380400882e4824700bc09a8911024504d60178123026a2b4c5b581f914860f1c0ea8aa8826b00bc5a3412389b22e2a07ec7711d3100be100802e80db05643bd404380da010c746822f0167004476a402f805e02cc47f80fd0fe207e4517860702461e3c48c8b810aae05f43f8878f170223fc1518415026a1fbc5b087d10aa2027c4398619028209243c085bb0b7e1a7c81585290799048e01780b311fe03f43f881f9145e181c5a08a2b0aae048c0bec85f10d5048e3f88b4111fe0a8c2018135018a1fbc59987d50fa2154404f880510e6186409181418fde1f4c42d87cf03721bd4385871d0ada132c227845509a20f3c66885ad06c63f22091c09f082a1e0c3c085bb0b7e1a7c81583cd04e60a6418983b9124103f6017836b016700bc09180b30d6a18fc38d87091a32050448740b381fa00bc09185f9024a21ac0fc89190bc2181c15187ef0fa221cc059852b0c3102ce091802f016603f40fc89190546181c2fc812510d61e3c09a8b6104921c240be869f06c614a44928ada84931e0c3bf83d307ae1a7c58d852915b5048e05981f901fa24642f0878f162200bc3038b81112e155c327815d0faa1f4c3e886f5100a216c43981270ade1864435863f0a561e3c5c082a3024603142688b6115ea2b6c18381cb8da6247207ec02f01fa04861e28d1481fb03f42a785510a5607e401780b30396178430382490c320c3c7128419024e1adc43987030fa23eec05a82b304f61b7c1a1827481fb00bc488802f03f202cc0e5812103aa181c2c5824904c614b45b48aa316022edc12e87d1159e20cc1fb839101fa2c82131c5e10b162d645ad8af7152e155c02c825d09a214a456442498bc2186443987d11d0221dc1248b01026a2a12124c1890f122a9a0e5c5471432244451f85570bb6181c51c8123145a0f140e541238bb614b422b861910e61d8c2b7856d0672383c7ed8e54816700bc05981230bf204942a8809f0626247425c84b70da6) (ReplayFast.packedGroup 6 0x1f4434f8833102e016421083f717c2073202cc0bd04e60ff42f090570faa2014148821904121f0c59c8791168214c445b88bb04c604b43d980f101ea021c03f84570ab6016201dc0e1004600cc0268053002218fc35d870301fe00ec0be89f88077008c0298033009a038407f863f0e061bd435d900f002200ec0bec323089e293a01dca690c9e0c8c227803a81ff403c35a86090a1209d43ee8e8b0d861f44438905b147e1e6436e854b145903860118033009a014c194892d0d5224a413985e120ae02f433387cf0faa1a7c74587c3100a1424148891f042e038409c85ab16a610843f483910a6208dc3fb8b2c81c30f142f08033004614ec36e86cb01c214cc24d876f014612dc3b6802b0c71038630a8263025a03b403e8d791f421cb2029c0330e9200cc43586170d8a008c029813b054619dc0f5891a80db1854191841e80a7008c019886b123202f413982eb07fa178482b87d5100a0a4410b87cf1d16142442987c309e21a7c008806d0546039c2988263025a03b403e85e10c2e1b1448d8d7900a603fc5a88b2b0842038207fc78f16321a545a040538c2a1dcc2fc8ec30efe0f4c1eb83d920720a0c23e81a900a6115425d857680db185c362878507b217f431f80110646107c30a891a8067004403680ff0066043c22481270d5a056637a8a0d0c9e2b42019c1fb006504463b7876d19da2e9c5cb80770a4e06d2019c0ff141a03fc0f98a550c12008c0198a7b159e14c413340ff80da00cc01180ff021e112409386f500221ab43038a2f022207cc29890210ce6047e0a289f881ff01b4019802303f60044073840f04c20c441df81f3088610740be8ec7120203fc51c8531023e05144f7411f8cee27e207fc0ff023e05620bec01101ce05f451c8a0505d619dc0608d8114ba0e4c4fa417d8bc2047c551867302b31f3c745850914a1047e1758273017a36045e581cc822328e43278b6881ff19cc82d8238816702cc07f85dd147103fe0598941147102ce008802508cd01b60198023002201b433d81e503e62954059800b0d5a3b4c061841d016e2af456387a6816701b433d831107860ca407f83ed01fa1db43b782e50e7202cc67640ff804601b433d8033062207ec50681e514f6415c3e88873065200440ed80e3159215043f1406d83f607cc0198a370622008c00880ff0016102c3568ed304c20f7c20e8111016e01b44fc8a6714c619cc05dc86301c501b600886ad146e14243ee87df1d161f4440e887101c605640368a2c816f12ac17f82b708d901b60c387d103760ffc4168e2d016a02ec05b82b30d3e1a941ff88a700d904463fc89031216142404587dd0fa219cc5b940ff806628dc1888439004604440be811f078203fa08fc11104e60bac1fe801101ce28dc08f89f9063e29740dc90571796350207fca3702fa1d34175801101ce0d6c1f681db01fe27e418f90571b02361c3e8839d10e6368c07188830d2105f63fc8903122e14220acca37143e2104590411f802219dc233411194a2040e00885090fba1f4408f846681ff0f4433b8a3881fb2e9c3b640ab902a14ec7c981331ee500ce0fd81f30066403401180110156076c35680fd14aa283430483ed14f62af482d84270f9e1f44745887303be07840c080ed03da18446278ac90d961e6456888451df903f61f6802301fe27e450f81bb0852142418b87dd149603f450240ff87da008c07f83ff0bc206e408187cf1d1614245288a5d14e609cc0884103a0ae2edc55340ff87fe17840dc83ed0022040c52880ff14ba29cc13987cf02231dc46a241038bee0ffc2f08023002214243ee87d1114e20b471682cb016a055c74786f5020502ae0558a0d015600cc0ac811106722b420acc5e10066008c205830d02fa1f2c35c83df15920acc07180b50c4904460558a5500660f0c01185e1002229ec82d87cf0fa23a2c4398b9501c62af456483070ae902ae019900d004602ac51e811113f2305c3ee8e8b10e2038c0ac87cb14590566453900d1496281451f8a2d0bca0bac13a854b0a7d04468068a3d022205641e88a73081a29a20accaa7081a2aca055cd850046403405589f9182e3a2c43887dd085206ec0088a4b140a177c175827301c60a4c516869f0ae902ae01980230bc202ac088c40b061a05f43e586b907be0acc05a882d0f9e1f4474588730a12298c071c6070cbd02ae1ff85e1037240340118011015629445598c1708521f743ef87d1114e20744168e2d016a02ec05b80e31512061c0ac8103896a1dea071ca510bc200cc303832c8157181c1e886670d3e15d413e8a628067403401189030cf600cc0f987f8806714243ee87d1176e03542f083290a121f743e8835f0a86088a011c02303d6038c011803303e60ad414c80110c2e140c4ee89d111d202ac14a86ad07da26ac7cc80e104b502ae00889dd056a040c14f8bb70fa221cc3e9885b02ba3d8430385570c9e18642b786f509a2049c05589aa82070ad400886170a0603e440b89ab0d3e02ae4ee852913a100ce07180110c2e04ec80686b50c7e0ad428188170dea0a7c327829500660fb412d40338afe2742011c0e30ee60ca40088617058a044428189990e9a0a6408181bd0706414c20d902f0b66013c33486370c5618d47d2869f135609cc1ab843704b600cc14a811910c2008c055832680670ff41ae8b95030e)) (q (ReplayFast.packedGroup 6 0x3e64678294810f00440118025006e019c30b8711010e081a078c0bb056a03c414f80230da600444ee8301125e247434f87bf1bba2752078c0670176008c012803700221c443d2829503aa2664043c3810edd00de0338025002200dc43586ad024e1adc09286f5205e17e448c80870c9e1e3c5c040378022019c27d802500460ca414280bb05460304180803701e2180420d8869205e01240f5865b0d3e1a9c07c905d0e520c6c2298067028e177400884fb0a620094194861910e6214426f80fe828f182448d40ff8bba004427d8531052a3fdc30c88711d16246c5ca8b190f1e2caa07cd02f0d4e106c180827b092e249c121826881e3019c05d8023002213ec151853101a3004427d891904ce181c304829518a6246a05dc025004601ce1808d5480cf008c068802480a700444d5403b80222772012c61700761b1401280230652014c18083c501463c34039806680a7009401d84c100221ccc011849b0176014c36981eb18ca24bc48f81390d3e18240a68799018221c44968e8b0d5a0be406acb95006502ee00887330a6624a40c486070c12076c629891e80e7198c137403b804600ec01283c10652019c3b7865b0da624ba035c6070c3100ee008802501aa1fec011830503f607cc48187f9176e1824369891d0fa2088c439879880672c643c68b2c804b185c01986c5004a17ec011803b05fa105c109827b019a072c2c185610482219201dc0230c2e00cc36280110076014c30b80330d8a008c194858b09c1014e1808022806707ec012c023004a0fd401980110d5a0bf421c89290bc21ccc3c6805300e61a92019c0250f1a004421c873305961f4443989290bc2185c36280230066126c071803a806700943c6801108721ccc49682ef05961f44419802f165a2f140114025804a00cc49488a500221ccc356802305fa01ac59c867300e71f4443980e30396126a035c02300a70bf43ed40338046102c17e80110d5a07cc3fe8d1b0ff21fec481890b0bc2022c5ca8b930fba1f44634882d098e02d430f4025804a004430b86c5004600cc01dc15103b500ce012892900221ccc496905b0fa221cc452802301c6126c18081ca804b00cc00881db004600940a88902804b008c00881db004a05440f98023060a24243fc86090da6247400887fb0686099a019c60700460c14008803301ce28dc01d8903132a2814525870d14721ff41e180c107ae1b4c65c8641200201cc0bb86191b1a35fc43983370d2500ee51b860700460c1401d86d300a6016629586e480a7099c30c8ab311a22a8a01dc0110ff627744f686cd13561a843dc82648067008c012c30518c9008e008803300761ab4011874902ea16cc07c8159024d008e008803b0d5a181c011805907ea10841768053024e1adc09283470dea40bc2dd85d90bf2009451f870d1472155c0a284870c3227e40ab887310f21d8c3d4856d005e10f422b8a1f071e28b4219819501463d2c0f4402585da193c5b485310ce602fc01287d104c629a441980ed005e35e459140538046016401d803300a602ec26085db12ee01ac09c40bb882e08540f5827b0272247c05a883e80a7008c02c878d002200ec3568033065224a42f080bb00a622643e8834910e6038c24d40bb9252178417683f50f1a04e43528531017e00943e88263123e20cc076802f1af22cb2029c5e100a50166008803b0d5a00cc02c81270d6e049437a902f0bf2021e515864f168101ae2988145010d016602c81c5006600ec0118b530bbe25dc59c8531028a3afa02cc033002200ec3568607004624a44528059167214c4810867280b300ec01988a5125200443568b53081a1304029c03b0d7200443568033004608d426d80b5093602ec416403b8066008c0088053007629ec0ba806b1f9a01645069053027640bc1c1804f15a22b3c34f80c101e2203c14a40f18a62181c0a68875159204b403e8cd080b300ec03580231f9a00cc53d85e120ae1f44419802f157a014c008805907da2b3c14a853101c100be1c8802e81c3181c133405980d600cc01d817500a6004431f900f0dea2b442bf864f00b22af2035c033158a00ee029803b006601ac496813b20a6008c008883b0e2607ac0a28a5080d709cc01182eb0076014c03580e1027621a4817870f0d3e1a9c07881eb0706414c5338a69018206dc403882f18ce298c07ac4810bc503c61fe867702f60e441ab8b2081c300ec019802301e2038409c40f1807600cc043806b0f1a008c17583fd00a609d40bd86c3071e0e445968307194901ae011803b006601ac09d80f1038a3afa078c6771671038633b808783d6247a035c02300760714019806b167219dc75f406b80662d4c01d81c500a601ac75f406d890e0a52035c5df04e6008c1758033002206ec1ae850904ea1f7474586c300d60a4c43883ed0d3e0a54071899b093501362fe806c8077008c019804d0022038401d8a93140a0fd421085e1010e2a8c3898673017e009413187d114a203b4419843d1af20e44544408780662a4c02980110c7e403c37a8aa70afe193c544805987da0a5201dc0230066013402980110076039c02c8a2b0e1a28e431485dd018219dc4fc8087143e0c5c1c88cf510660f145e68bd11d31021e00883ed1af219e40768607028d0166008803b01ce09cc0708779004600cc02680530e9a178482b80bd0cce) (ReplayFast.packedGroup 6 0x14c00883bd0a66002c24d813903da00243b7876d052a130474387c90e5e04d439d8183006500c6029800b004600c458086b50c7e1aec38183ea80a7002c01186170d8a024c47f82a28077002c00886170e66140c03382cd012a0e942ac87f104b61eac1de82950b361cbc029401f83b2002c00886170106007c2b88083003e23fc02e800b00460a8c2ee803b10d6049c35b8c710e16051434c83528077002c041801f11fe0a8c3f8805d0c12008c33b80c106a600ec817834f0d3e1b44035878f08460bbc5c08229029a03b463c8b6080d7020c01d902f0d3e007c47f87f1009e01741a7800b054603043048b41029a2ccc2a08481095d007e041805d0c12002c0118093003e0fcc02c806b007640bc829869f16022c14060814d01ea2bda035c08300e6007a02dc0231431007e011808300ba0d4c042801f050a16cc02d401f80460d4c042800b0126020c02e806b003e067c07c8a8481270fec579408580ba14243ee87d1010604ec1a3802300b2416c50c40838016008c01886170d8a024c008805d010a076c1448033084e020c09c86ad125a2fac2ee83bd0c12099c30c84ad125221c40c0841302e23a2c0da81e101da0832042c0930016020c09c85dd004600c430b86c50c12021430c892d10e20bf474582bf01a9024e005808302721774011805d028a0d4a041c00b004600c430b86c5002201740418093125a1ab461d821f05fa28f415f87e70065024e02e8083002202140ed800b004600c43048267019e24a2042c00b004600c430b86c500ba182413380851252108c1e4821f006613040c380ca810b017400580230062185c362860904ce24a41e4821f0066036c3f340838016008c018860906a614247458871010624b461d88f11251020e0058023006201e41a983d104223074494405d8016004430b87330a06019c1668095074a15643f889ab1f4a096c15a84270f56017414a406b8016008c574867714f9014e2138011010900ee0088f550017002c806803b0106008c035800f076a07ec03c860705be299c29889f904ce014c52840838076020a042cb95030e1f742c987d10a4101763048619095a21cc0c382e08077002c806805d0fe201ac0fd83b500460d4c01d8053145e02cc1758941154500ee02e83b5001600ec029c2210b9100ee02e800b00d607ec15a900d007601e400880530fde1f3c7458b95058e272202ec06700164034011805d028604941a985d9028a14c4580405d83f60164033800b081e008c50c905b0f9e3a2c2848d0906a501660118a84801710e4011800b0812017402c806b00f2003c3fc821f01b6021409f830d07be07ec4fc8093016221b453140b181c621cc3e8837714e5024e05a80bf05661ae453340858046002c035800f00b207ec528805d0046002c035800f00b227e421c80930ff2087c06d807920b61f4443980e3010a02dc531408580161024130406b8812163202cc1fb010a002c02e84390812008c1da8a1b0162087c06d83530a123a2c438807900d60c3405880c30016008c20483b51436024c02c84ab05fe1c1c33a408580ba008c0058409076a286c1a9850900f202c410f80850fbe1e8c255872f01762a240c388a9154d02ee00580b1002201740118409076a286c1a985091d1621c403c8439043e036c0718085152e0bfc38b84ab06ae040c2a5877707c21b742ea83e68163021402e8023001610241da8a1b06a61424745887100f224240fd89030bc2038c4368222810b0174011800b08120ed450d83530a121f8440580f7085201e4175827307a20b2411881fb1206087c51f8085143e061c2c980878e5e0df2042c42b010a08cc10d405d801600443fd805d00f21024011821f053e10e406d800f13320d4c21483b7062209844e481870b2612b4397852b01621d9a005c00b010707cc036c02314b1002e01189050786019c008806d150a002c06186ad010607ec1a98a190a121784745887101c602dc57b406d804601b40fd8a1880db019c3048023120a416c3e78e8b0a120d4c18287fd07aa0f5c369900101da07840ee842703020cc45724067804600444e1405b8a123a2c4388609028a23c442a8460806f176c08f8a0c804b31dc3af402380ce00940118011006e0fcc02d808720a604ec434902f03d61bd434f80f5101e1c947fb8aa3154e2a5c091806c810f008c012803707e6019c008805b13561b4c2918461010e1c4c5028aa30d7e1f4443986190c0e182414a8c5314a1021e1f98a9280b7008c012803700ce00440439053027621a4817838303d61bd434f86d101e202ec07a880f052a03fc7fb82ef109e051c0ac8487029a21d40af815b12a6298c095812d01e603bc02d415985de29a4211813704522c8c0a8c0ed20a1051e177893114ce24f411440ffa0aa2d0459c814d166502ee0788383016a03e40508165017503e643486f50276414c00880b5018201b45b440f1a05e1a7c43486f50276414c008829f1fd203c405a835101eb03d41c140f1870602840b2806d017732e40b7852b07d101b6050886102ae046403640878046009401b83f300ce004405d80e701e2021c07f8a3f0e1a28e406080f90a82364a07cc6d30022185c51680f90182181c1d9814c81ff02ec07880110046019c30b905b0fa220cc0a382ef005e03fc6218b20828f008c03380110c2e2ce407fc53101c2)))) (q (q (q (ReplayFast.packedGroup 6 0x1bfc02c8ad9121a2abc06485cb005102860048203148d021e00483150d89021604282030d8902160048203062901c600481fd13ce07f402980a10bfe021400184dd037a02c400481eb03fa3c6c04380a100061374042800b012a01c43d083ed012501c6004853b03da12f42ff81fd1066229c0598b0d16fa2d7c38085e50d3e0b0c7c281d10b8e01c405bc1b30edd02ce0048b908143021400184dd037a02842fd80b1984e0c2449540a183fa00c400480a1010e07f400580b1151e2bb459d8b2f16962cdc38080c10d42221c6e48c668163002404381eb03fa000c26e808500162a0c78d809505de0fb4049843d1066229c0048b0d17222dc45be8701110d029e0048a6e8143021400184dd08fe150461e81b30f6d02560048aae812700244a840878006137440780848107020c36b408583fa0102041c6f50ea621bc73c40418d8a01040d6800309ba21848178085113e17140258082810b21a4817865b0082106c30081ad000613740de905d1fa6021a038cd771cee1294735404f8dc6013c73384a11cad013e2528fc4809300245a48aed0dfa2cea020c6c50012000c26e8869205e196c0248ae3033a04ec02781b50082028c3028084809f002481780490d4e000c26e8ae3033a21a432d841b0c0206f40494049809206bc050804110d240bc32d800b0c02000c26e81bd02760392024c04f012a06a481780a11e4e012436d8070812b40bc35388690cb6106c300800309ba06f40da809382e64174043c31b05361c7a038c0710039013e81786a70276106c00184dd00921b6c24284b9092e013a024c00b009209ba042c7290ac61ba47ad4013802600244ff40718dc639342518e3e802700244e689a505d226ca005c1fb000613740428417037a002c009807108be0bf4321822b03a6036406688370c2204342ca880280e3004c005800309ba021403881910b960432038c00309ba01c442e80868027000c26e808500261cf4005836f037a105c0f58f0f086e12440b5401d80122d7a009c00b03d63c3c00184dd010a105c0de88d700e22084009819d035a06a421b81d70b820fc43768768802718442d1884d0b42147428685631111002e042841700061374009873508be0074049827705fa190c00581cf032241041ee837305c5024e00e801300061374042873d1c021cd439c8491003100760428241010a0f140098085037a105c00e800309ba1cf40f5843702d6023c36c4013800613740428093082e004c0d48191103e075c2df85cb0d79004e00184dd012618440094093800613740cd88cc8027168414d885d0aca004a043c10911462192042c1fd0b661b12041c42f0c09000e004800303fa00f4033400383fa000a036c75b1cf1003e30785d6800700cc0fd800900a6003c00181eb14de2ca44a88317010e0db2007c00f00da000a03cc2f9047e12441cd4003800601ce3bc86c480db0ec41808cf1047e1a2c22d40038012000c0298b9103d600244f3860114de01b45948505024a2aba036c869205e1c3c3538356800707ac004800f0062000c5c78b4d14de2abc1cb8f1b0c16022c3d08b2910623a2c4d380ed0da64142001c009001e06f420b8b8f172229bc053883d0116089406680031651003e0fe800e80d71e2c588400f8012003c019803d006101760118502806700245864023801200f2007c1eb001d007e3c58b80801f07f40048a6f03fa002456c805d00d6007c01981fd001205cc2fd8423037610043b88329006203dc1768037182e0e3c3ee87e11002202c4a8800f155e1dbc3b685ab1cde008c38a8b710d8602d41cc830708c6075a035c1fd00122b64004801f00ce108c30581bb006610041768037182e1f744538b7d0aae15a42f280090d3e200407b81bb0ee201ac55785ab00462dc405a898480d7002434f8977118a2dc429584cf0451019e0fe803080bb07f40198779003e10e4362405b80121d7202cc08f048a37f2007c41704f605cc0c7800f103d014e0048b4c806707f4019803b80122b62019c1fd006500de176842117ae305a019c0091722007c018800914de0024176841b0c0210841fa8c17026e1f74745878510d240bc092880110621a7c32d86a7087a0e5c0198357165100ce0048b6d0cde2aaa018c00913cd008e4008932803f00240fe81fb1699004e43280130d79000e13b84310f3a0e6c17e827708621e740a0824d00060e7c1574011832a0e2a007c08f0331002e20b881f1d51002600581eb0011002e018803b06d600c401d800f0012007c005801110d5007e09386b7041e0bf41a040118066014c298800b01a2003a004c031007623fc01980090016004402c878f14e2299c16685590f5614c4528801f13f1003e018803b0fe223fc01980090046003c03c860700b61e3c5388a6714d20b342ac8531006e099c528405b8046003c02cc0090016298201dc03b03d600cc03380230016024c018803b001e0fcc02c84350022016c02e8b010a6208dc07680eb003d019e011803b001e00c4005809307e6004402e81eb00b600cc02c8ae90a62314c00f405d80461bdc01dc00900d900ce018800b0022185c281836b00cd00c6011800b0012247c00780110e6600c409c853103d6294c6298929003e24b2018c00b0046002437b891e803f038414a4009803e14ac01d853100a600c41de88cb003e14ac01d85310062) (ReplayFast.packedGroup 6 0x3d9c0e581cd1ae1037631782c081af17cc004400f8be212f400740c580260a52060c0c102fa031407740c1818202f407a4089850a06b4366405d9666012e5b1878b16c101260298421007501063b880b2804b028406e401383ea004a00ccafd07222c7a009c025002606bc0f9801903e2012402e804101fe04d401280130142012c0cb86130112057c0ae81b31b950126024802583e607c400c805d008203e4012805d03e600640f880a118a6065c30981bf0062036c06e878b0aba4044059881309120cd2012cd7903e607c400c805d0082065c30981bf02e240442448024802707cc0f8801900ba010402581970c26004c0da804901120eb40b840498026012402e81f3003207c4050804b18a6065c309850301ba022677e90110112161c725850d0a3a322a024c1f303e2006402e804101f1004e0f3810b020e07cc0f8801900ba01040d88177002603ac0b8401383e6006402e81f10142041c08581770d8a03b40208c53032e04f4072813501fe01240af8d61176e035c3e7801310120f2a09ec1f3003201740f8804101d703e40f981f100320174083810b02ee140c0508c5301bb0fe401d803302b60bb42108d8280bb00640f881f300b9012e0fa861303e6065c00c813d027e03746bc8165091203ac1e9804b037e0504012c0250d8905063628d191ebe11bc33082bd10ba1e1a09fc4ef08d2158c2a0844f117d037630981f3032e006406e81650a3a145c2868141030204fa0c4c0f90d7e03820b8c13501fe05c40af86950275060632e86dc827f184c0cb801902ca122409e804b019611bc09f885d1dc213fc2b18358827f00640f9813e82cb40442d18319057a19f428f846e81bb0eb406e4141912a1b1209bc3f90d7e072409b815d02c904fe0e786c4827b037400c8197027e041c21d856508963f74244813d0362068209ec50f1e1604f209fc019032e07cc3098d7901d60f4c1f1813f08fe10bc3e68ee90631037600c8197036e037423f84ef0b4616f42e78563104635e4756884281bb07cc00c81f5032e06dc30980dd1af203ac1e983e3027f04fc77e8115057a11ca09fc18b0d8904f6287818d057a11d206ec1f3003207d40cb81b70c26041c21d85650a1e095c7ee851d01ba04f40c986c50ee6073a06ec197036e10ec2b28fdd0912143c00c81af1eee0a843a2404d81ba0132012c55d102100661f681f50302008c0f583c5032e21340f88c5303e6184c0df813f0f4a12fc77e873518ee009400c830900261aa42ec80f9012a008c82b87d50fa22014419818901ca05042d5814283130624049843c836f0114788419385a211c402281b4827f07d40c0802303d607cc09f81930186014a09fc3c503aa06040f581f5032e21340f98e870ede04fc1b1870f05ee113c5fb86dd07be0f5c1418ec30a1a164209fc76f0dea03e40ad8023027e030c09a413f80462edc0ae87d50fa6214c42d80c3027e06dc0a041d588fe15040f687b6834b07c4018418183e207d401840d78302008c09a81a50cb206fc06e845d0282057c339815d0fa6216c06b80490a2604fc27684ee83a32fac1de8c37003106060f88180839f06fc25e85fd0b323d620e6c4991ae9072e2528450837b0e8c5ce418ba03e11c40c5868e836f179c2978457017e16d42b941ad91e602f451c41a98b96113206bc4190d6e38943c08703003218d41ab407980f21cdc22940c98082081a050c05300ba036c1cb8032810b0d6428540178cba1b9a00ac00904021b1411e820100121b1400a8547062607e410080d70352028200ac201002a005c0a081f901fe17ac09a8009019a151c189815f0e022edc3ec88b11d2e1a7c37340178a8e0c4c0fc820101ae005400480850d8a06a4475894b0c06006430880c90eea1cd42b18eb91146204c046834d002e3c0c0a441a992960b743af863d003104f62ae888481af08040fc80d700120eec05040d7861e06b410080090d8a151c308884d0dce027e22f884b073d005643e830f01ae14f404f82010292005435c8f1e802b04040d4813d03f23f3c00a8221014106a606b86b90a9e13f2004c0090629067e0048632833700244f9419980123a820c8c0091a7906260048bde830f002456b418380122dba0c0c009139905f600489d882f700243ca417580121e4a0b9c009157105c60048b1682df0024593416b80122ca20b2c00916c9057e0048b3a82b700245be415980122e120a6c00914b5051e0048a56828b0024536414380122d2a0a0c009166d04fe0048b2e827700245a4413980122a0209bc00915f504d60048aec825f0024585412380122a1a08fc009155904260048a9c8207002455540ff8012289a07cc009148d03d60048a3281e3002450940ef8012263a072c0091581038e0048ad481c300245b840db80122e3a06cc3190d9e16da06ac7270de5034635982b0819f02a40978d58819b00241018b4a81971dd43bb82f6818700245c88a4716522c342e98b7c80df01bc24740b180122e3c5948393161900f60048113001607f401e40ab9dc602047e740a180122d34042c00904060c545c8800904062c340048203010a291c5c2840d16f902160508203010a00248148b710bee17a443e80aa814300240428203062a02840588b90817709cc4a340b183e200243b88f1b06262c345c28a6f01622ca415d830315b102c600481b9031e)) (q (ReplayFast.packedGroup 6 0x17bc018807b1d92037e0c78944807b001402887bd015612a412986650d0e0bd4128811301be045c07e8477020600f4088810f11163c0a088c10300f6014407e866508ee00143de868705ea094c05584a90226094406f8117007a0444764818f068a157c2bc82f70a3a06d45fb82a90d1104463de82db0f76043c0da81690219043e0f18f030bde002c10341038cca014400287bd015612a4081410785ae0dfc76440fd800a01443de80ab0952199407e8103902a008c6ff884881fb001402887bd0156199412880df0f7a1a1c17a84a9022e147460340df822601443de868700f6199400280fd015200a408184f501be2fa478185670a3a18ea06fc05101fa040c27384f509ee01ec0548029022600143de86870cca037c43d8815093a03ec011815503de14742b387c710ad040e0898e09007a37ea07ec0510f7a094400286650d0e0bd405584a9023903ee0a98f0281e3074c073408981122a8a027c04f09720072077c00900b9035e06b85f300b9005600a803081971ac41ac80cb1d7903964f680e393d61e2c4e8407380e60092070c4b701ca007205fc01708e9022e2598dc30039017601180308097115c00ec0e31666007402e804a803b167400e405d811600742a2801116c6007402e860d06ce2d644ea80bf1592009c30e8b5b0bea28b435f87d5100a16ac54b88eb00222d8c02e83ed03a22c742e98af6817f1f9400e408b84060072036c08b0e9e01b2045ce770eaa39f202ec01d03ea2d740718b3314c603bc0708a2d003a080c4ea80bf16c203c458e808b00b903c60718b3314c603bc00e820313aa2d740708a2d017e2d841d680f1072e017657b88ff00b903c659983f90846007401b8ac9060203c474588310f42017480c8a9681e32ebc6828bc0817f0fe42118b59017e093c3e78e8b0da62e545e08151163903be0718b3316ba0074101800313aa28b453180ef08460074078888f16b103c60088b630c16007463487cf1d16183c2c48bc1184216fc0768bbd159103be2a2801c81c7081400e40e183fa007206ac5bd20590306306864680231de4008859d0049004600886a70d5e0d5a008c011018200242a986dc8023038406080110d761e141ea83d307ae3ef407182f680230354197870f073200441d5876c802340bc0778ec30be60354070832f0e1e0bdc1cc82470022081a077c0d501c20cbc38782f707aa0f4c071c3990762091c1c340d581821b7407185f301de205c316846f0b7e1a741f2902f01aa03c400e83af040e35e429b850d04b235b2078c31101a903be06088c881c7030434b8ec281c31c0c3d885bd0efd035636f80c18ef2167401283b10ede3a1c387844e817f2b2435f87d110661f543e187cf1d1602fc1fc84230872044c17680f7182e04ac21e82950a56028401c805c817311cc80d847080eb087414787eb111a192a035c40f1a35002e04981fb0226002c205830d1a3607cc03a806b0ffa00ea035c40b1a12038a005c40b061a346c0b5811303e6102c1868d1b00ea036c1e1840b061a346c15c8025001617b420381f3014e01ac0ac8b950fba1db417f88a71d0e1bd43bd86750d3e0a2a005c0930226008c00580f881270804018402f806200943bc802301f207cc02980930186192404a802f14a600ea017c0f90062014c324809505da00bc41987d106ee089c0c440b18e9a01d4012877903e61b1203ac0f9014e05ac0cc819b0e9a00c401180250ef200cc36280b101160c5c37d81590172055c37d869502b6101c3b880310e9a008c03a80c901c202fc634890d04ca1f3c3e980950d3e351440c840b061a09c406040c98aba04541788f3480eb00ec18886d318ca00c407080bf04ca1a7c350809500ea138a060c2af042e0cea05cc3ff067901ae743876d027e03f200fc06b003e1c045c9401f8172068c00f8b7e80d72c3c05c806b034502e6102819e80c7067439f83251dfa035202dc05b026a0fe4078405b87ea0ffc07f404d83f601c2012c0b3027a009402d81eb037e044c026863e80c300ec077809480b704f408980b3004a403407a4025804a04f4089805b07720efc1e280c880b70094059813d01720c44212802300b61aac088405b827a02cc012805b01720c440fd805f0226039c011842500c6363403082eb024604e41c9810280c7017c08980e70162360202fc1130181016e09e80b3004a02e4011840f0622110c1ef842503f6044c142810f01f61adc2e48127056616f42dd82fb1a1a006c7088ed500be041c715805b00c6092a083c02300c2041c07b814d028e0e4c0a241079b4a04646d8405f9daa11b47ed83110872041c02f824a82330d843ab816e80c305cc071839304f1017e0d5806300b6123c7028dc500c2017c70f8e1b1c520b3c45e4107820e018c02d8e50820f0c4412540b9822602e408380230191041e0898119040d02e608982950006081a012c13d022602cc0f98013052a000c0a080f9004607cc009810702b6179c09b87cf1036048401181130142016c01280b902d5048601186ab006605740b5410783e6064401181130bf204940908165020e04e405087e901c105962fc812501c205ac35f815d872206443e888330f4202520a0c1f300a504fe11288c6827b02cc085c0090061041e09a82ef027103061d080c1021103d601180ea81df06e41fa80bd038d03ae038820681cb) (ReplayFast.packedGroup 6 0x7642a380d680830ec4364401183e600443628041006203142fc81250fe20284029809501f607ac07c8bff0092018408d404183ee021c008c1f3002203140ca818f086606a2008c0c503e20174455800300b603e40188079002201045ff804901d6017c074812f023e050c0c380bb030503ae06283b1037e185429d8445060e1b72074c07906ee1f4441987d5100a17b4024803300a600ec04a843d06560972030c061006503160d2811303e6030e02e80d70062019c07c80e9004a00cc061815f081a0312061c0e9004a1de402e803100ce030a074c05d0062019c06b80eb006603a407f80c481d30174018807900ce016c07480eb0066028402480f9087a20cc3e88bb702b503ae02e815b00660174018806701f20fb414a87af0c9d03a65ff80d780ba03aa057c0790046067c2a6404d83fa0174026408589ae0a3c0428a8a80f7344403d8d22811b3f6c135408581d22a7a00bc01d01c9001e00385ef033a186c2f883a30326005c02740659c5e38dc0578d6a802f001c30d80d70bde06742de85bb0b421cf42f883a3063a06bc39183d30822019412a83551e020964373400780ba04546f885bf0a8e122c00388f9020202340b381bc800f0454245854701ae06746f881110b76147400b8efd0c06001c2804017891612242a38df10626035c39f844f002e021430181790e4104560ce8590822307e42fa805c821f0384002804e821b38e4717808b1c65042608684390e9a0f0c6c08109004a05ec1ad8511117504360fd80f88213044c02e803303e6029c005809506ee1f5440285ed03f6002c06883c31b021d3421c8bcb065605d445a88bb112220941ce842704ba00ec36386d31b110336008854102120bfc25586e50d1a169406641098a820f0c17f86e70d1a037c63b853481fb01e401840fb80a60bbc04a40cb8912032a03cc10900f203ec0fd80db822602c406d40fb821a04241d4803b047e340203cc10d0226017417380fb00f200ea07dc0fd0212002c0fd8f0d0dea03e40cc80250ee2044c02e85ed006602540b580bd062e03ec13240fd81fa029a086c2eb0212002c04a4079876201e40b18f0c81ff03fc09d894d02bd000e00184dc805b0efc125826f108e00b2084c11301fa03d2083c113020b019c10341038c1e040c7768f7e8207183c3968f7d13c103f60fa81f301fa0bb402940fd807607d4089805d009a2ffc017c16b005e00ca07dc28711bd015e06a805681d304243c58aa10be6162408440e39ef2194a06fc76f0eda033437240d1880e101450240cd8dd210fa00ec52f003902be250801c815b127c00e40ab88b20072054c4990039022e24a801c8113124c00e407b894a007203bc8f3011101c618580d080cf044c0384051819a273a026c1f9009900f65b9878b16e900b67e7808a802b1cd4425400580a21994002807b0d0e1ef412880ab05ea12a405480151d92037c0a4806708ee00b40c7834c805b019c01e800500a21ef405584a904a202a4332868705ea037c0a480151d92205401681ff0e0a0a04074402d802a3b2440a866500a2019c23b80df04a609fc016820300ee13a43624067800a01443de80ab0952094405486650d0e0bd406f814904a601ec00384f70dc202bc28c8f24807b001402887bd015612a412880a90cca1a1c17a80df02920054764807b05ee00f4033800709ea159c2eb851909ee1b82033c25300a2199423b8067102a0c8403b907280cf199402884770abe001414e837b054e1104344809b0e8500f6343866505ee001402887bd015612a412880a905ea037c0a480151d9201ec2e684e7015a00a428a86e10cca014423b8133007a01dc0b6403d864a1994028847708820c8404d822f1eee0dfc04c40158cca014400287bd04a202ac254803d01520054071868705ea037c0a48133055611fc03384a90f7a1a1c17a814903e211dc11f85b120e5037e01e80df0061038e3de868705ea01ec27b8149045a00c4014860f0262159c26987ac81bf183c33280511bfe00143de80ab0952187200ac0050cca01443de82510156094c01e80df0d0e0bd403380e3045e00546ff860f01f606d407e8515038103f63de868705ea06d430785150af903ee002866500a21ef412880ab047e037c071822f002a37fc0fa807b01f5005601e801481c7001433280510f7a1a1c17a8253015600f40338251015208fc06f82d905aa12a403d8907067e06d407e81f1029211fc2d884f501c503f63de807b006237fc0fa80fb88fe038e28c85151c8e069a033c1f900cd037e25486e0815302a43328051000a1ef401e82db01c60b4c06f8fdb1f7a1a1c17b810d020a159c007803081c702a406f8fdb000a01443de82530cca1a1c17a84f31e060434057c15301f502a606f80050cca01443de82510156094c7ed80a9015e1a1c17a807b1e06038c080802901f7053c0da40e3800a01443de8251015600f406f8fdb015e146c254861d006102be25484f30a3a1b82054c0df1fb6001402887bd015612a412880a90a3a03ec27986e0815301443de80df1d92041c1bc80771fb600f400280ab0952094c03d8665005202a405786891b7603f440a870506961dac041879f01c627a207ec0a901323d942f881010061037e00280510f7a02ac07e803d0952037c424803081bf014403d80df020a3b2207ec03d0bde00c40828051007a))) (q (q (ReplayFast.packedGroup 6 0x66539878b14e1005e02c804505e611cc38a80b6802b1bac5c94013802e00f2006c00d1b2500466c780ad1b2900366c880a91b290006000802d0002008c0238024800300bc0d780a3012e01cc0498007011e06ac0d9804d006200ec00a80130022000400c8df10052029472a8e431ba237e40a584a714ca2c7c398818504aa003470740198126390c6e88019166a1ffc5104019803a0062000c0a3002600e40d7809700e6024c00880150002001c04781b3009a00ec020801f1be2230c014808901ce008406990390a3a00cc0568d8f1c16396403a8e5a806700cc70a402184be1b9a00fc7270142007c0d1801d0ad61e2c5b3401d872e0e52009c015000206bc051809700e6024c0d9804d008227740098039051a039c461872710b239742688e7a802706bc04980131ca9005600081af0146025c039804d008200544ee86e70616039c1464015808e01a40d780a3012e01cc0498007009a00ec008801516422da451c8b3916ea174c58040158002250c78640138022028c025809d13c5004605184c905e6000414680a30022132417980490026013400a80070042028c00e8e548043027426480e7050a35640528dd50146007404b80ab009629a46df80f301ee0144710820b0ce208ec3fa8ef300fe0154707822102fe37440a5802080a31b4c34040498146007473340158a3a0222008c0a309920bcc000804d008e004404e84c9000201346ac828c8023007426484c50a4a033c6c983a10b52097c370400180b600ec020869f009a011c01c808b0356000402e806b00ae1a0c008809f0ede1bd400a89dd0d46264c02889a90a520c044db4015811606bc000825f00b600443b78053012600e40d58047002a33e40698df10cb61bd4012805d008201ac02b8683013e03c42ec82e700761a7c026807d16ea0e8402487c10fa2031c525407d81a21dec45687c3009228e403b8264809301f41d0812d025200740768385012100460238001011606ac035805d04be06bc02980930072016c01d80410d3e013404a8355014e0124008801f15fa2c3c4c88a148023384c04c8aff0022007204cc78b0131029e01c803b0082039401c808b035e000412f805b00a6024c0d5806b012a0d54023805d0022028400f86fd1c261bec00e8b6681332ba40d18991141d01264df89c10f1626ea000c05300b601240088000812b196c76240498ede196c02440938aba024a000c007012a1a7c000808b035600e402d80310076011c02e806b0d1a1b943698437057a1d1436086f101322e9a04ac08b0356025476b40a19cd639dc0568e5c812b014c7b88007011606ac02387390d060362029c08b008e011432e80530049022e0278dbd004e011c02e8f5e800b09b4002826e80b706cc6de81b3004e013c02d80e1008e3d7c77584e5019502260448e551ca602a472b40898112397c0458e66811302240568e608013038c004405780ae0022049cf8f0011021e0818008810b13ac00440818c62002203dc549001101e606a800880e702e4004403980720022035c0c10011003e007800880d31d6400440679f220022032c6230011009e013800880c7193400440618b12002202fc657001101761b3800880b3223c00440539bfe0022023c60d0011010e2f780088083080c004403b840a0022018c1f5001100be2a28008805b14e400440258c3a0022011c5f100110046004847f00d1002e76c800980160024049400b8012042c362800900620c4c2a3800b1bfa043c814400b8012027401840098016008c008831102260094004804301fa1a3437283ed019a0164367848f008200b404b80bf0219002601780530b4e0022017c04700a600bc008800b0622044c0ed8095074e098407c83d700ba00ec32880b280bb1b4c3424047808e029a029c04d01b5011e0f9801080870f0437286e70da61b3c0214025802207cc01280a6805f0b1c008400b80160046011802f020e0044039402f8226030c786871900ce3094008802e800f00242a280068067395c6ca80851ce5001e0038097000e067402783ad036d001e00480d5001218440ce85a10e7a011c1028033111e187423885f3000e1c9c02781b301ca014c01e801d1cd500f601e8b3880a7039439381a3003e00f400e8e12808f00240138545001100ce1018009808e002404e80528013080402381b3188e00c40308009015e0024030805d0c22018c02381af006201e40fd800b0366032401980e700be36046be8333066e381c5bd8d8a80c30c4c18880538062004c07a4009802603bc0048031020a0c44004803101de004c0358104808f0fb40098047075201340438206808f011c6728741033a15742dc86112022004c0da817703860cd403d84c5038601340da8031040e0c4403c842b0016346c44983d707b602042be80e700ca143481c40478026067403081b5009a03e4050803100a6081c02e8311058e01e4005819f1a36011c04a80bd1b150286004807b84021b12030c3a9010e030a026c1f90099016e03d8bb080a7030c188805d00d61c9a024c68d01bd00962a38545004a013407c40258a8e151429d8053009200943b880310016008c03c81bb0a560714203805f01ce1f141bb810901da03dc3e7803300761b4c800827100b606640588827062e05ba02dd00107ae346a012c02500d602ca024c5450091014e2a283110093) (ReplayFast.packedGroup 4 0x2c004804d098600145c98a490026182c2a0865118422ac43ee87d10fe60ddc03d86b91051001600580090026182c001804d0a821e2c03c800515ba308401b87dd0ec21f446918d27001e1a92002c0030a82028c02780070016004c5e2830100220ee4002401380620062008c015165a1604589400b800200ec020829480130104005803b01ca000c2a080a3009e001c78683c500621db4002802b0602018c02c86cb00123fba006c0ed0da6017a005c0850005001e1528003805e00040018007002e06cc044838d0ed9001e000800b01c1000e00080030366001c005c04f00b20184021879a800f000c0d980e0800700040058003108e0164771826b008a19b4037400380b2002c0708045001a00040208003000e11cc330807100260ab2006c0070019002e00080410006001c04480410016013c037867f003601dc0088d9280370c2c372401381ba020a003c059000e00fc02080010006006c0678086800f0384000804100060164020801b091e18ac71a804f019e00fc0434001808e017402685a70002007c23781610026007400382bd00d9004e00f80010b4e11bc7ef801d0082004c03882ac8027169c000801d02c23d7c0338fdf008200bc01d80131b2500060178001009d007e0178026803b02042d38065005e00047868161009d)) (q (ReplayFast.packedGroup 2 0x2d4a007c60b037601340898fa31672003c0318b40801f0ddc3e9885b0f9e17b43b885570df220ac2668264801b00ec02680051455001e002803b16a100160018085001601342618005000e2b6c0098423001e1f3c745800d1781003e5c980030012013452485410fe60ddc5cc807b016a20d455840078006) (ReplayFast.packedGroup 1 0xc0028541000201640518f0d078a013c3b6809b036a00d4032808c800b00c401d800514c201640038005000600ec0058009001a003c001803b010a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29200 : (runProg 6 (evenMask 217) (s29200,get4 s29200 0) p29200).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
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
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h20 h44 h63 h64 h76 h80 h84 h103 h108 h116 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29200 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3528,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u80 (R u76 Z820 76) 80),Z5099,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u29 Z1507 29),Z6128,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2365 109),Z7374,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z3795,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u93 Z1088 93),Z5438,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 Z1797 103),Z6412,(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u113 Z2614 113)⟩,⟨⟨(R u103 Z330 103),Z4247,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u120 (R u84 Z1234 84) 120),(R (R Z5624 u63 63) u127 127),(R u120 (R u84 Z1234 84) 120),(R u120 (R u84 Z1234 84) 120)⟩,⟨Z1975,Z6582,Z1975,Z1975⟩,Z2965⟩,⟨⟨Z512,(R (R Z4731 u63 63) u127 127),Z512,Z512⟩,⟨Z1404,(R (R Z5851 u63 63) u127 127),Z1404,Z1404⟩,⟨(R Z2183 u108 108),Z6971,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R Z3206 u128 128)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3582,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z920 84),Z5139,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1555 29),Z6162,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2491 49),(R (R Z7605 u44 44) u108 108),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u84 Z186 84),Z3861,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1131,Z5479,Z1131,Z1131⟩,⟨Z1831,Z6454,Z1831,Z1831⟩,Z2754⟩,⟨⟨Z365,Z4388,Z365,Z365⟩,⟨(R u93 Z1287 93),(R (R Z5679 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2025 103),Z6624,(R u103 Z2025 103),(R u103 Z2025 103)⟩,Z2992⟩,⟨⟨Z554,Z4804,Z554,Z554⟩,⟨Z1440,Z5974,Z1440,Z1440⟩,⟨(R Z2238 u108 108),(R (R Z7061 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3639,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z968 84),Z5178,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u80 Z1640 80),Z6238,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2517 113),(R (R Z7698 u44 44) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z263,Z3994,Z263,Z263⟩,⟨Z1158,Z5537,Z1158,Z1158⟩,⟨(R u109 Z1906 109),Z6494,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2785⟩,⟨⟨(R u80 Z393 80),Z4536,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1342,(R (R Z5737 u63 63) u127 127),Z1342,Z1342⟩,⟨(R u120 (R u103 Z2062 103) 120),(R Z6666 u116 116),(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,Z3045⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4836,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u84 Z1457 84),Z6038,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u109 Z2316 109),(R (R (R Z7152 u44 44) u108 108) u116 116),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3718,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1029 84),(R (R Z5267 u63 63) u127 127),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1749,Z6350,Z1749,Z1749⟩,⟨(R u113 Z2556 113),(R (R (R Z7776 u44 44) u108 108) u116 116),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z294,Z4136,Z294,Z294⟩,⟨Z1197,Z5589,Z1197,Z1197⟩,⟨Z1949,(R Z6546 u116 116),Z1949,Z1949⟩,(R u120 (R Z2889 u116 116) 120)⟩,⟨⟨(R Z480 u12 12),Z4612,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1369,(R (R Z5787 u63 63) u127 127),Z1369,Z1369⟩,⟨(R u109 Z2116 109),Z6770,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u64 Z3070 64)⟩,⟨⟨(R Z748 u16 16),Z4887,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1491 93),(R (R Z6075 u44 44) u108 108),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2333 45),Z7334,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3536,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5110,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1527 93),Z6136,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2386 45),Z7514,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3810,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1107,(R (R Z5453 u63 63) u127 127),Z1107,Z1107⟩,⟨(R u103 Z1808 103),Z6420,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R Z2626 u116 116)⟩,⟨⟨(R u103 Z342 103),Z4316,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u84 Z1238 84),Z5644,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u103 Z2008 103),Z6590,(R u103 Z2008 103),(R u103 Z2008 103)⟩,Z2978⟩,⟨⟨(R Z533 u12 12),Z4758,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1409,(R (R Z5861 u63 63) u127 127),Z1409,Z1409⟩,⟨(R Z2188 u108 108),Z6978,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u64 Z3276 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z924 84),Z5146,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 Z1567 29),Z6196,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2505 49),(R Z7621 u116 116),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3875,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1139,(R (R Z5498 u63 63) u127 127),Z1139,Z1139⟩,⟨Z1845,Z6462,Z1845,Z1845⟩,(R u120 Z2763 120)⟩,⟨⟨(R Z374 u16 16),Z4450,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1307,(R (R Z5701 u63 63) u127 127),Z1307,Z1307⟩,⟨(R u103 Z2029 103),(R (R Z6634 u44 44) u108 108),(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z2996⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4811,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u76 Z1445 76),Z5992,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2297 45),Z7108,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3645,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z972 84),(R (R Z5191 u63 63) u127 127),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6248,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2522,Z7708,Z2522,Z2522⟩⟩,⟨⟨Z276,Z4010,Z276,Z276⟩,⟨Z1169,(R (R Z5550 u63 63) u127 127),Z1169,Z1169⟩,⟨Z1924,(R (R Z6508 u44 44) u108 108),Z1924,Z1924⟩,(R (R (R Z2812 u39 39) u56 56) u63 63)⟩,⟨⟨Z402,(R (R Z4551 u63 63) u127 127),Z402,Z402⟩,⟨Z1350,Z5744,Z1350,Z1350⟩,⟨Z2067,Z6678,Z2067,Z2067⟩,(R Z3050 u127 127)⟩,⟨⟨(R Z694 u16 16),(R (R Z4848 u63 63) u127 127),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1470 29),Z6054,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2320 109),Z7240,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3737,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u84 Z1038 84) u116 116),(R (R Z5297 u63 63) u127 127),(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨Z1754,Z6366,Z1754,Z1754⟩,⟨Z2575,(R (R Z7798 u44 44) u108 108),Z2575,Z2575⟩⟩,⟨⟨Z298,Z4152,Z298,Z298⟩,⟨Z1203,Z5599,Z1203,Z1203⟩,⟨Z1961,Z6554,Z1961,Z1961⟩,(R u113 Z2921 113)⟩,⟨⟨(R u76 Z489 76),Z4655,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1381,(R (R Z5801 u63 63) u127 127),Z1381,Z1381⟩,⟨Z2136,Z6821,Z2136,Z2136⟩,(R (R Z3101 u108 108) u128 128)⟩,⟨⟨Z776,Z4901,Z776,Z776⟩,⟨(R u93 Z1495 93),Z6082,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2337 45),Z7354,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3546,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5118,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1531 93),(R (R Z6144 u44 44) u108 108),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7540 u116 116),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u76 Z176 76),Z3818,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1116,Z5462,Z1116,Z1116⟩,⟨Z1818,(R Z6428 u116 116),Z1818,Z1818⟩,(R (R Z2653 u20 20) u56 56)⟩,⟨⟨Z347,Z4334,Z347,Z347⟩,⟨(R u120 (R u84 Z1245 84) 120),(R (R Z5651 u63 63) u127 127),(R u120 (R u84 Z1245 84) 120),(R u120 (R u84 Z1245 84) 120)⟩,⟨(R u103 Z2012 103),(R (R Z6602 u44 44) u108 108),(R u103 Z2012 103),(R u103 Z2012 103)⟩,Z2984⟩,⟨⟨(R u76 Z542 76),Z4765,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1414,(R (R Z5868 u63 63) u127 127),Z1414,Z1414⟩,⟨(R Z2211 u44 44),(R (R Z7002 u44 44) u108 108),(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u64 (R (R Z3286 u56 56) u63 63) 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3614,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z936,Z5159,Z936,Z936⟩,⟨(R u93 Z1590 93),(R (R Z6208 u44 44) u108 108),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2509 113),(R Z7646 u116 116),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3879,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1144,(R (R Z5507 u63 63) u127 127),Z1144,Z1144⟩,⟨(R Z1866 u108 108),(R Z6470 u116 116),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u120 Z2772 120)⟩,⟨⟨(R u80 Z381 80),Z4471,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1316,Z5714,Z1316,Z1316⟩,⟨Z2045,(R (R Z6642 u44 44) u108 108),Z2045,Z2045⟩,Z3009⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4819,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u76 Z1449 76),(R (R Z6002 u44 44) u108 108),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u45 Z2303 45),Z7116,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3672,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1016 84),(R (R Z5221 u63 63) u127 127),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6260,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2526 49),(R (R Z7716 u44 44) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z285,Z4032,Z285,Z285⟩,⟨Z1180,(R (R Z5571 u63 63) u127 127),Z1180,Z1180⟩,⟨Z1936,Z6534,Z1936,Z1936⟩,(R u120 Z2820 120)⟩,⟨⟨(R u65 Z446 65),Z4570,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1355,(R (R Z5751 u63 63) u127 127),Z1355,Z1355⟩,⟨(R u120 Z2075 120),Z6704,(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z3054⟩,⟨⟨(R u80 Z711 80),(R (R Z4858 u63 63) u127 127),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1483 29),Z6059,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2324 109),(R (R Z7265 u44 44) u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3758,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1042,(R (R Z5311 u63 63) u127 127),Z1042,Z1042⟩,⟨Z1760,(R Z6378 u116 116),Z1760,Z1760⟩,⟨(R u49 Z2579 49),Z7813,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z303,Z4170,Z303,Z303⟩,⟨(R (R Z1223 u20 20) u56 56),Z5606,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z1966,Z6562,Z1966,Z1966⟩,(R u113 Z2934 113)⟩,⟨⟨(R u76 Z497 76),(R (R Z4691 u63 63) u127 127),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1385,(R (R Z5810 u63 63) u127 127),Z1385,Z1385⟩,⟨(R Z2159 u44 44),(R (R Z6849 u44 44) u108 108),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z5064,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u93 Z1499 93),Z6092,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2357 109),(R Z7364 u116 116),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3566,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z900,(R (R Z5126 u63 63) u127 127),Z900,Z900⟩,⟨(R u93 Z1535 93),Z6154,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z7590 u44 44) u108 108),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨(R u76 Z182 76),Z3825,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1120,Z5474,Z1120,Z1120⟩,⟨Z1824,Z6438,Z1824,Z1824⟩,(R u113 Z2714 113)⟩,⟨⟨Z357,(R (R Z4367 u63 63) u127 127),Z357,Z357⟩,⟨(R u29 Z1266 29),(R (R Z5662 u63 63) u127 127),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u103 Z2020 103),Z6610,(R u103 Z2020 103),(R u103 Z2020 103)⟩,Z2988⟩,⟨⟨(R u76 Z546 76),(R (R Z4783 u63 63) u127 127),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R (R Z1434 u12 12) u20 20),Z5954,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨Z2232,Z7055,Z2232,Z2232⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z958 u20 20),(R (R Z5164 u63 63) u127 127),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1606,Z6220,Z1606,Z1606⟩,⟨(R u113 Z2513 113),(R (R (R Z7667 u44 44) u108 108) u116 116),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z255,Z3889,Z255,Z255⟩,⟨Z1148,Z5527,Z1148,Z1148⟩,⟨(R (R Z1870 u108 108) u116 116),Z6478,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,(R u120 Z2776 120)⟩,⟨⟨(R u80 Z387 80),Z4519,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1327,(R (R Z5724 u63 63) u127 127),Z1327,Z1327⟩,⟨(R u103 Z2058 103),(R Z6654 u116 116),(R u103 Z2058 103),(R u103 Z2058 103)⟩,Z3033⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4825 u63 63) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u84 (R u76 Z1453 76) 84),Z6014,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u45 Z2312 45),(R Z7139 u116 116),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3708,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1021 84),(R (R Z5246 u63 63) u127 127),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1725,(R Z6272 u116 116),Z1725,Z1725⟩,⟨(R u49 Z2532 49),(R (R Z7749 u44 44) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z290,Z4122,Z290,Z290⟩,⟨Z1192,(R (R Z5580 u63 63) u127 127),Z1192,Z1192⟩,⟨Z1945,(R (R Z6541 u44 44) u108 108),Z1945,Z1945⟩,(R u120 Z2876 120)⟩,⟨⟨Z465,Z4595,Z465,Z465⟩,⟨Z1359,(R (R Z5760 u63 63) u127 127),Z1359,Z1359⟩,⟨(R u45 Z2089 45),Z6736,(R u45 Z2089 45),(R u45 Z2089 45)⟩,Z3061⟩,⟨⟨Z724,Z4871,Z724,Z724⟩,⟨(R u93 Z1487 93),Z6068,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2329,Z7311,Z2329,Z2329⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3764,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1076 93),Z5428,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1765,Z6394,Z1765,Z1765⟩,⟨(R u49 Z2590 49),(R (R (R Z7821 u44 44) u108 108) u116 116),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z314,Z4194,Z314,Z314⟩,⟨(R u84 Z1228 84),Z5618,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1971,(R (R Z6574 u44 44) u108 108),Z1971,Z1971⟩,Z2958⟩,⟨⟨(R u76 Z501 76),(R (R Z4726 u63 63) u127 127),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1400,Z5844,Z1400,Z1400⟩,⟨Z2171,Z6889,Z2171,Z2171⟩,Z3158⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R (R Z5072 u63 63) u127 127),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u29 Z1503 29),Z6114,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2361 109),(R (R Z7370 u44 44) u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3530,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u80 (R u76 Z821 76) 80),Z5100,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u29 Z1508 29),Z6130,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2381,(R (R (R Z7377 u44 44) u108 108) u116 116),Z2381,Z2381⟩⟩,⟨⟨(R Z163 u12 12),Z3797,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1091,Z5441,Z1091,Z1091⟩,⟨(R u103 Z1798 103),Z6414,(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u113 Z2615 113)⟩,⟨⟨(R u103 Z333 103),(R (R Z4250 u63 63) u127 127),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1235,Z5633,Z1235,Z1235⟩,⟨Z1976,Z6584,Z1976,Z1976⟩,Z2973⟩,⟨⟨Z524,(R (R Z4732 u63 63) u127 127),Z524,Z524⟩,⟨Z1406,(R (R Z5852 u63 63) u127 127),Z1406,Z1406⟩,⟨(R Z2184 u108 108),Z6972,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R Z3207 u128 128)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3585,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z921 84),Z5141,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1556 29),Z6178,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2492 49),(R (R (R Z7612 u44 44) u108 108) u116 116),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3866,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1133,(R (R Z5480 u63 63) u127 127),Z1133,Z1133⟩,⟨Z1834,Z6456,Z1834,Z1834⟩,(R Z2755 u56 56)⟩,⟨⟨Z366,(R (R Z4418 u63 63) u127 127),Z366,Z366⟩,⟨(R u93 Z1292 93),(R (R Z5692 u63 63) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2026 103),(R (R (R Z6630 u44 44) u108 108) u116 116),(R u103 Z2026 103),(R u103 Z2026 103)⟩,Z2993⟩,⟨⟨Z556,Z4806,Z556,Z556⟩,⟨(R u76 Z1442 76),Z5980,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R Z2239 u108 108),Z7086,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3641,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z969 84),(R (R Z5182 u63 63) u127 127),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1654 u128 128),Z6242,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2518 113),(R (R Z7705 u44 44) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z265,Z3996,Z265,Z265⟩,⟨Z1160,Z5540,Z1160,Z1160⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6496,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2787⟩,⟨⟨(R u80 Z394 80),Z4544,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1347,Z5740,Z1347,Z1347⟩,⟨(R u103 Z2063 103),(R Z6668 u116 116),(R u103 Z2063 103),(R u103 Z2063 103)⟩,(R Z3046 u127 127)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4837 u63 63) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u76 Z1458 76),Z6046,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u109 Z2317 109),(R (R Z7154 u44 44) u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3719,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z1032 84),(R (R Z5276 u63 63) u127 127),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1750,Z6354,Z1750,Z1750⟩,⟨(R u113 Z2557 113),(R (R Z7778 u44 44) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z295,Z4138,Z295,Z295⟩,⟨Z1198,Z5593,Z1198,Z1198⟩,⟨Z1950,(R Z6548 u116 116),Z1950,Z1950⟩,(R (R u120 Z2890 120) u128 128)⟩,⟨⟨(R Z481 u12 12),Z4615,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1370,(R (R Z5788 u63 63) u127 127),Z1370,Z1370⟩,⟨(R u109 Z2121 109),Z6809,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3082⟩,⟨⟨(R u80 Z755 80),(R (R Z4888 u63 63) u127 127),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1492 93),(R (R Z6076 u44 44) u108 108),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2334 45),Z7335,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3540,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5112,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1528 93),Z6138,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2395 45),(R (R Z7524 u44 44) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3811,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1108,Z5455,Z1108,Z1108⟩,⟨(R u103 Z1809 103),(R (R Z6422 u44 44) u108 108),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R (R Z2650 u20 20) u56 56)⟩,⟨⟨(R u103 Z344 103),Z4318,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u120 (R u84 Z1240 84) 120),Z5645,(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,⟨(R u103 Z2009 103),Z6592,(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z2979⟩,⟨⟨(R Z536 u12 12),Z4759,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1410,(R (R Z5862 u63 63) u127 127),Z1410,Z1410⟩,⟨Z2189,Z6979,Z2189,Z2189⟩,(R u64 Z3277 64)⟩⟩,⟨⟨⟨Z35,Z3594,Z35,Z35⟩,⟨(R u84 Z925 84),(R (R Z5147 u63 63) u127 127),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1580 93),Z6200,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2506 113),Z7641,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3876,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1140,Z5500,Z1140,Z1140⟩,⟨Z1848,Z6464,Z1848,Z1848⟩,(R u120 Z2764 120)⟩,⟨⟨(R Z377 u16 16),Z4452,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1309,(R (R Z5706 u63 63) u127 127),Z1309,Z1309⟩,⟨Z2030,(R (R Z6636 u44 44) u108 108),Z2030,Z2030⟩,Z2997⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4812 u63 63) u127 127),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1446,Z5994,Z1446,Z1446⟩,⟨(R u45 Z2299 45),Z7109,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3649,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z979,(R (R Z5192 u63 63) u127 127),Z979,Z979⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6254,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2523 49),Z7709,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z277,Z4012,Z277,Z277⟩,⟨Z1170,Z5552,Z1170,Z1170⟩,⟨Z1925,(R Z6512 u116 116),Z1925,Z1925⟩,(R u120 (R u103 Z2816 103) 120)⟩,⟨⟨(R u1 Z408 1),Z4554,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1351,Z5745,Z1351,Z1351⟩,⟨(R u120 Z2068 120),Z6680,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R Z3051 u127 127)⟩,⟨⟨(R Z695 u16 16),Z4850,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1473 29),Z6055,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2321 109),(R (R Z7241 u44 44) u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3738,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u84 Z1039 84) u116 116),(R (R Z5302 u63 63) u127 127),(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨Z1755,Z6368,Z1755,Z1755⟩,⟨(R u49 Z2576 49),(R (R Z7800 u44 44) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z299,Z4154,Z299,Z299⟩,⟨Z1204,Z5601,Z1204,Z1204⟩,⟨Z1962,Z6556,Z1962,Z1962⟩,(R u113 Z2927 113)⟩,⟨⟨Z491,Z4656,Z491,Z491⟩,⟨Z1382,(R (R Z5806 u63 63) u127 127),Z1382,Z1382⟩,⟨Z2156,(R (R Z6822 u44 44) u108 108),Z2156,Z2156⟩,(R (R Z3102 u108 108) u116 116)⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R (R Z4902 u63 63) u127 127),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1496 93),Z6086,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2338 45),(R (R Z7355 u44 44) u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3547,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5122,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1532 93),(R Z6146 u116 116),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2421 109),Z7542,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u76 Z178 76),Z3821,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1117,(R (R Z5463 u63 63) u127 127),Z1117,Z1117⟩,⟨Z1819,Z6430,Z1819,Z1819⟩,(R (R Z2654 u20 20) u56 56)⟩,⟨⟨Z353,Z4336,Z353,Z353⟩,⟨(R u120 (R u84 Z1246 84) 120),(R (R Z5652 u63 63) u127 127),(R u120 (R u84 Z1246 84) 120),(R u120 (R u84 Z1246 84) 120)⟩,⟨(R u103 Z2013 103),(R (R Z6604 u44 44) u108 108),(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z2985⟩,⟨⟨(R u76 Z543 76),Z4766,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1417,(R (R Z5872 u63 63) u127 127),Z1417,Z1417⟩,⟨(R Z2212 u44 44),(R (R Z7009 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u64 (R (R Z3289 u56 56) u63 63) 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3615,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z953,Z5160,Z953,Z953⟩,⟨(R u93 Z1591 93),(R Z6210 u116 116),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2510 113),(R (R Z7653 u44 44) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z244,Z3881,Z244,Z244⟩,⟨Z1145,(R (R Z5508 u63 63) u127 127),Z1145,Z1145⟩,⟨(R Z1867 u116 116),(R Z6472 u116 116),(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u120 Z2773 120)⟩,⟨⟨Z383,(R (R Z4510 u63 63) u127 127),Z383,Z383⟩,⟨Z1321,(R (R Z5716 u63 63) u127 127),Z1321,Z1321⟩,⟨Z2048,(R (R Z6644 u44 44) u108 108),Z2048,Z2048⟩,(R Z3021 u63 63)⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4821,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u84 Z1450 84),(R (R Z6004 u44 44) u108 108),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2304 45),Z7119,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3359⟩⟩,⟨⟨⟨Z87,Z3675,Z87,Z87⟩,⟨(R u84 Z1017 84),Z5230,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6262,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2528 49),(R (R Z7734 u44 44) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z286,Z4040,Z286,Z286⟩,⟨Z1186,(R (R Z5576 u63 63) u127 127),Z1186,Z1186⟩,⟨Z1937,Z6536,Z1937,Z1937⟩,(R u120 (R u103 Z2823 103) 120)⟩,⟨⟨(R u65 Z447 65),(R (R Z4585 u63 63) u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1356,(R (R Z5752 u63 63) u127 127),Z1356,Z1356⟩,⟨(R u120 Z2076 120),Z6713,(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3056⟩,⟨⟨(R u80 Z712 80),Z4859,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1484 93),Z6062,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2325 109),(R Z7266 u116 116),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3759,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1044 29),(R (R Z5312 u63 63) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1761,Z6382,Z1761,Z1761⟩,⟨(R u49 Z2587 49),(R (R (R Z7818 u44 44) u108 108) u116 116),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z305,Z4180,Z305,Z305⟩,⟨(R (R Z1224 u20 20) u56 56),(R (R Z5607 u63 63) u127 127),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z1967,Z6564,Z1967,Z1967⟩,Z2942⟩,⟨⟨(R u76 Z498 76),(R (R Z4706 u63 63) u127 127),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1386,(R (R Z5815 u63 63) u127 127),Z1386,Z1386⟩,⟨Z2161,(R (R Z6856 u44 44) u108 108),Z2161,Z2161⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z5068,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1500,Z6094,Z1500,Z1500⟩,⟨(R u109 Z2358 109),Z7365,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3572,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z904 u20 20),Z5133,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1536 93),Z6156,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u80 Z2476 80),Z7595,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨(R u84 Z183 84),Z3830,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1121,Z5475,Z1121,Z1121⟩,⟨Z1825,Z6440,Z1825,Z1825⟩,(R u113 Z2720 113)⟩,⟨⟨Z359,Z4379,Z359,Z359⟩,⟨Z1278,Z5669,Z1278,Z1278⟩,⟨(R u103 Z2021 103),Z6614,(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2989⟩,⟨⟨(R u76 Z547 76),Z4799,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R (R Z1437 u12 12) u20 20),Z5958,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨Z2235,Z7056,Z2235,Z2235⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z959 u20 20),Z5173,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u64 Z1624 64),Z6222,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2514 113),(R (R Z7669 u44 44) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z258,Z3892,Z258,Z258⟩,⟨Z1149,Z5529,Z1149,Z1149⟩,⟨Z1871,Z6482,Z1871,Z1871⟩,Z2777⟩,⟨⟨(R u80 Z388 80),Z4520,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1329,Z5733,Z1329,Z1329⟩,⟨(R u120 (R u103 Z2059 103) 120),(R Z6656 u116 116),(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,Z3034⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4827,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u84 Z1454 84),Z6024,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u109 Z2313 109),Z7140,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3710,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1023 84),Z5253,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1735,Z6280,Z1735,Z1735⟩,⟨(R u113 Z2553 113),(R (R Z7750 u44 44) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z291,Z4130,Z291,Z291⟩,⟨Z1193,(R (R Z5585 u63 63) u127 127),Z1193,Z1193⟩,⟨Z1946,(R (R Z6542 u44 44) u108 108),Z1946,Z1946⟩,(R u120 Z2882 120)⟩,⟨⟨Z469,Z4599,Z469,Z469⟩,⟨Z1360,(R (R Z5773 u63 63) u127 127),Z1360,Z1360⟩,⟨(R u45 Z2090 45),Z6740,(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u64 Z3063 64)⟩,⟨⟨(R Z745 u16 16),Z4873,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1488 93),Z6070,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2330 45),Z7312,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3773,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1077 93),(R (R Z5430 u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1788 u39 39),Z6402,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2591 49),(R (R Z7824 u44 44) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z321,Z4211,Z321,Z321⟩,⟨Z1229,Z5620,Z1229,Z1229⟩,⟨Z1972,(R (R Z6576 u44 44) u108 108),Z1972,Z1972⟩,Z2959⟩,⟨⟨Z502,(R (R Z4727 u63 63) u127 127),Z502,Z502⟩,⟨Z1401,Z5845,Z1401,Z1401⟩,⟨Z2179,Z6893,Z2179,Z2179⟩,Z3183⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z5093,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u29 Z1504 29),Z6118,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2362 109),(R Z7371 u116 116),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3531,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u80 (R u76 Z822 76) 80),(R (R Z5101 u63 63) u127 127),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u29 Z1509 29),Z6132,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2382,(R (R Z7381 u44 44) u108 108),Z2382,Z2382⟩⟩,⟨⟨(R Z164 u20 20),Z3799,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1095,(R (R Z5442 u63 63) u127 127),Z1095,Z1095⟩,⟨Z1799,Z6416,Z1799,Z1799⟩,(R u113 Z2616 113)⟩,⟨⟨(R u103 Z336 103),(R (R Z4251 u63 63) u127 127),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u120 Z1236 120),(R (R Z5637 u63 63) u127 127),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u103 Z2004 103),Z6586,(R u103 Z2004 103),(R u103 Z2004 103)⟩,Z2975⟩,⟨⟨Z529,Z4754,Z529,Z529⟩,⟨Z1407,(R (R Z5856 u63 63) u127 127),Z1407,Z1407⟩,⟨(R Z2185 u108 108),Z6974,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R Z3208 u128 128)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3587,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z922 84),Z5142,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1564 29),Z6182,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2495 49),(R (R Z7614 u44 44) u108 108),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z194,Z3868,Z194,Z194⟩,⟨Z1134,Z5489,Z1134,Z1134⟩,⟨Z1837,Z6458,Z1837,Z1837⟩,(R Z2757 u56 56)⟩,⟨⟨Z369,(R (R Z4419 u63 63) u127 127),Z369,Z369⟩,⟨(R u93 Z1293 93),(R (R Z5697 u63 63) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2027 103),(R (R (R Z6631 u44 44) u108 108) u116 116),(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z2994⟩,⟨⟨Z557,Z4808,Z557,Z557⟩,⟨Z1443,Z5982,Z1443,Z1443⟩,⟨(R Z2240 u108 108),Z7095,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3642,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z970 84),Z5185,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6244,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2519 113),(R Z7706 u116 116),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z267,Z4007,Z267,Z267⟩,⟨Z1165,(R (R Z5541 u63 63) u127 127),Z1165,Z1165⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6500,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R (R Z2810 u39 39) u56 56)⟩,⟨⟨(R u80 Z397 80),Z4547,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1348,Z5741,Z1348,Z1348⟩,⟨(R u120 (R u103 Z2064 103) 120),Z6674,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,(R Z3047 u127 127)⟩,⟨⟨Z671,Z4840,Z671,Z671⟩,⟨(R u84 (R u76 Z1459 76) 84),Z6050,(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨(R u109 Z2318 109),(R (R Z7156 u44 44) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3733,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1036 84),Z5282,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1751,Z6358,Z1751,Z1751⟩,⟨(R u113 Z2558 113),(R (R Z7780 u44 44) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z296,Z4142,Z296,Z296⟩,⟨Z1199,(R (R Z5597 u63 63) u127 127),Z1199,Z1199⟩,⟨Z1956,Z6550,Z1956,Z1956⟩,(R (R u120 (R Z2891 u116 116) 120) u128 128)⟩,⟨⟨(R u76 Z486 76),(R (R Z4618 u63 63) u127 127),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1374,Z5797,Z1374,Z1374⟩,⟨(R u109 Z2122 109),Z6819,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R (R Z3099 u108 108) u116 116) u128 128)⟩,⟨⟨(R u80 Z756 80),(R (R Z4893 u63 63) u127 127),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1493 93),(R Z6078 u116 116),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2335 45),Z7344,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3542,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5114 u63 63) u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1529 93),Z6140,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2409 109),(R (R Z7532 u44 44) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u76 Z172 76),Z3813,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1111,Z5457,Z1111,Z1111⟩,⟨(R u103 Z1810 103),(R (R Z6424 u44 44) u108 108),(R u103 Z1810 103),(R u103 Z1810 103)⟩,(R (R Z2651 u20 20) u56 56)⟩,⟨⟨(R u103 Z345 103),Z4328,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u120 Z1242 120),(R (R Z5646 u63 63) u127 127),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u103 Z2010 103),Z6594,(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2982⟩,⟨⟨(R u76 Z539 76),Z4761,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1411,Z5866,Z1411,Z1411⟩,⟨Z2209,(R (R Z6985 u44 44) u108 108),Z2209,Z2209⟩,(R u64 Z3280 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3595,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z927,(R (R Z5156 u63 63) u127 127),Z927,Z927⟩,⟨(R u93 Z1581 93),Z6202,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2507 113),Z7643,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3877,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1142,Z5501,Z1142,Z1142⟩,⟨Z1857,(R (R Z6466 u44 44) u108 108),Z1857,Z1857⟩,Z2770⟩,⟨⟨(R Z379 u16 16),(R (R Z4466 u63 63) u127 127),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1310,(R (R Z5707 u63 63) u127 127),Z1310,Z1310⟩,⟨Z2041,(R (R Z6638 u44 44) u108 108),Z2041,Z2041⟩,Z2998⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4814,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u84 (R u76 Z1447 76) 84),Z5996,(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R u45 Z2300 45),Z7110,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3651,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z980,Z5213,Z980,Z980⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6256,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2524 49),(R (R (R Z7712 u44 44) u108 108) u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z281,Z4015,Z281,Z281⟩,⟨Z1172,Z5557,Z1172,Z1172⟩,⟨Z1930,Z6516,Z1930,Z1930⟩,(R u120 Z2817 120)⟩,⟨⟨(R u65 Z434 65),Z4555,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1353,(R (R Z5746 u63 63) u127 127),Z1353,Z1353⟩,⟨(R u120 Z2070 120),Z6692,(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z3052⟩,⟨⟨Z696,Z4854,Z696,Z696⟩,⟨(R u29 Z1477 29),Z6057,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2322 109),(R (R Z7250 u44 44) u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3741,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u84 Z1040 84) u116 116),Z5304,(R (R u84 Z1040 84) u116 116),(R (R u84 Z1040 84) u116 116)⟩,⟨Z1756,(R (R Z6374 u44 44) u108 108),Z1756,Z1756⟩,⟨(R u49 Z2577 49),(R (R Z7801 u44 44) u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z300,Z4155,Z300,Z300⟩,⟨Z1209,Z5603,Z1209,Z1209⟩,⟨Z1963,Z6558,Z1963,Z1963⟩,(R u113 Z2928 113)⟩,⟨⟨Z495,(R (R Z4671 u63 63) u127 127),Z495,Z495⟩,⟨Z1383,Z5808,Z1383,Z1383⟩,⟨(R Z2157 u44 44),(R Z6823 u116 116),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R (R (R Z3103 u108 108) u116 116) u128 128)⟩,⟨⟨(R u80 Z806 80),(R (R Z4903 u63 63) u127 127),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1497 93),Z6088,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2339 45),Z7362,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3550,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5124,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1533 93),(R Z6148 u116 116),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R (R Z7546 u44 44) u108 108) u116 116),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u84 Z179 84),Z3823,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1118,Z5464,Z1118,Z1118⟩,⟨Z1821,Z6432,Z1821,Z1821⟩,(R u49 Z2682 49)⟩,⟨⟨Z354,Z4352,Z354,Z354⟩,⟨Z1254,Z5653,Z1254,Z1254⟩,⟨(R u103 Z2015 103),(R Z6606 u116 116),(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z2986⟩,⟨⟨(R u76 Z544 76),(R (R Z4767 u63 63) u127 127),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1420,Z5915,Z1420,Z1420⟩,⟨Z2229,(R (R (R Z7016 u44 44) u108 108) u116 116),Z2229,Z2229⟩,(R u64 (R Z3290 u56 56) 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3617,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z954,Z5162,Z954,Z954⟩,⟨(R u93 Z1593 93),Z6214,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2511 113),(R Z7654 u116 116),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z247,Z3887,Z247,Z247⟩,⟨Z1146,Z5516,Z1146,Z1146⟩,⟨(R (R Z1868 u108 108) u116 116),Z6474,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,(R u120 Z2774 120)⟩,⟨⟨(R u80 Z384 80),Z4515,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1322,Z5718,Z1322,Z1322⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R Z6646 u44 44) u108 108),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,Z3028⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4823,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u76 Z1451 76),(R Z6008 u116 116),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2306 45),(R (R Z7130 u44 44) u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3373⟩⟩,⟨⟨⟨Z88,Z3677,Z88,Z88⟩,⟨(R u84 Z1018 84),(R (R Z5234 u63 63) u127 127),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1712,(R (R Z6268 u44 44) u108 108),Z1712,Z1712⟩,⟨(R u49 Z2529 49),(R (R Z7741 u44 44) u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z288,(R (R Z4046 u63 63) u127 127),Z288,Z288⟩,⟨Z1187,Z5578,Z1187,Z1187⟩,⟨Z1940,Z6538,Z1940,Z1940⟩,(R u103 Z2832 103)⟩,⟨⟨Z455,(R (R Z4587 u63 63) u127 127),Z455,Z455⟩,⟨Z1357,Z5758,Z1357,Z1357⟩,⟨Z2083,Z6719,Z2083,Z2083⟩,(R u64 Z3057 64)⟩,⟨⟨Z714,(R (R Z4867 u63 63) u127 127),Z714,Z714⟩,⟨(R u93 Z1485 93),Z6064,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2326 109),Z7268,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3761,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1057 29),Z5422,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1762,Z6386,Z1762,Z1762⟩,⟨(R u49 Z2588 49),(R (R (R Z7819 u44 44) u108 108) u116 116),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z306,(R (R Z4186 u63 63) u127 127),Z306,Z306⟩,⟨(R (R Z1226 u20 20) u56 56),Z5614,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z1968,Z6570,Z1968,Z1968⟩,Z2946⟩,⟨⟨(R u76 Z499 76),(R (R Z4707 u63 63) u127 127),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1388,(R (R Z5816 u63 63) u127 127),Z1388,Z1388⟩,⟨(R Z2162 u44 44),(R (R (R Z6863 u44 44) u108 108) u116 116),(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5070,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1501 29),Z6096,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2359 109),Z7366,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z906 u20 20),Z5136,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1553,Z6158,Z1553,Z1553⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R Z7598 u44 44) u108 108),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3854,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1127,Z5476,Z1127,Z1127⟩,⟨Z1828,Z6442,Z1828,Z1828⟩,Z2731⟩,⟨⟨Z360,Z4384,Z360,Z360⟩,⟨(R u93 Z1281 93),(R (R Z5671 u63 63) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2022 103),Z6616,(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2990⟩,⟨⟨(R u76 Z548 76),Z4802,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R (R Z1438 u12 12) u20 20),Z5962,(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R Z2236 u108 108),Z7059,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3635,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z960 u20 20),Z5176,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1627 u16 16),Z6226,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2515 113),(R (R Z7670 u44 44) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z261,Z3990,Z261,Z261⟩,⟨Z1154,(R (R Z5531 u63 63) u127 127),Z1154,Z1154⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6486,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2778⟩,⟨⟨(R u80 Z390 80),Z4527,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1330,Z5735,Z1330,Z1330⟩,⟨(R u103 Z2060 103),(R Z6658 u116 116),(R u103 Z2060 103),(R u103 Z2060 103)⟩,Z3035⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4831,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u76 Z1455 76),Z6030,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2314 109),Z7143,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3712,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1026 84),(R (R Z5257 u63 63) u127 127),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1736,Z6286,Z1736,Z1736⟩,⟨(R u113 Z2554 113),(R (R Z7751 u44 44) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z292,Z4132,Z292,Z292⟩,⟨Z1195,(R (R Z5586 u63 63) u127 127),Z1195,Z1195⟩,⟨Z1947,(R (R Z6543 u44 44) u108 108),Z1947,Z1947⟩,(R (R u120 (R Z2887 u116 116) 120) u128 128)⟩,⟨⟨Z478,Z4602,Z478,Z478⟩,⟨Z1362,(R (R Z5778 u63 63) u127 127),Z1362,Z1362⟩,⟨(R u109 Z2110 109),(R (R Z6741 u44 44) u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u64 Z3065 64)⟩,⟨⟨(R Z746 u16 16),(R (R Z4875 u63 63) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1489 93),Z6072,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2331 45),Z7323,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3462⟩⟩,⟨⟨⟨Z141,Z3793,Z141,Z141⟩,⟨(R u93 Z1082 93),Z5432,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1789,Z6408,Z1789,Z1789⟩,⟨(R u113 Z2612 113),(R (R Z7830 u44 44) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z323 u39 39),Z4219,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u120 Z1231 120),Z5622,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z1973,(R Z6578 u116 116),Z1973,Z1973⟩,Z2962⟩,⟨⟨Z504,(R (R Z4729 u63 63) u127 127),Z504,Z504⟩,⟨Z1402,(R (R Z5846 u63 63) u127 127),Z1402,Z1402⟩,⟨Z2180,Z6905,Z2180,Z2180⟩,Z3202⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z5096,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u29 Z1505 29),Z6122,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2363 109),Z7372,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3533,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u80 Z827 80),Z5108,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u29 Z1510 29),Z6134,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2383 45),(R (R Z7505 u44 44) u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3800,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1099,Z5449,Z1099,Z1099⟩,⟨Z1800,Z6418,Z1800,Z1800⟩,(R u113 Z2617 113)⟩,⟨⟨(R u103 Z341 103),Z4314,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u120 Z1237 120),(R (R Z5642 u63 63) u127 127),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨(R u103 Z2007 103),Z6588,(R u103 Z2007 103),(R u103 Z2007 103)⟩,Z2976⟩,⟨⟨Z531,Z4757,Z531,Z531⟩,⟨Z1408,Z5860,Z1408,Z1408⟩,⟨(R Z2186 u108 108),(R Z6976 u116 116),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3209⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3589,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z923 84),Z5143,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u29 Z1565 29),Z6194,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2497 49),(R (R Z7616 u44 44) u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3874,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1138,(R (R Z5493 u63 63) u127 127),Z1138,Z1138⟩,⟨(R Z1840 u44 44),Z6460,(R Z1840 u44 44),(R Z1840 u44 44)⟩,(R u120 Z2762 120)⟩,⟨⟨Z372,Z4427,Z372,Z372⟩,⟨Z1304,Z5699,Z1304,Z1304⟩,⟨(R u103 Z2028 103),(R (R (R Z6632 u44 44) u108 108) u116 116),(R u103 Z2028 103),(R u103 Z2028 103)⟩,Z2995⟩,⟨⟨Z564,Z4810,Z564,Z564⟩,⟨(R u84 Z1444 84),Z5990,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2241,(R (R Z7100 u44 44) u108 108),Z2241,Z2241⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3644,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z971 84),(R (R Z5186 u63 63) u127 127),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6246,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2521 113),Z7707,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z270,Z4008,Z270,Z270⟩,⟨Z1167,Z5542,Z1167,Z1167⟩,⟨(R u109 Z1917 109),Z6504,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R (R (R Z2811 u39 39) u56 56) u63 63)⟩,⟨⟨Z398,(R (R Z4550 u63 63) u127 127),Z398,Z398⟩,⟨Z1349,(R (R Z5742 u63 63) u127 127),Z1349,Z1349⟩,⟨(R u120 (R u103 Z2066 103) 120),Z6676,(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,(R Z3048 u127 127)⟩,⟨⟨(R Z692 u16 16),Z4847,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1469 29),Z6052,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2319 109),Z7180,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3735,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R u84 Z1037 84) u116 116),(R (R Z5284 u63 63) u127 127),(R (R u84 Z1037 84) u116 116),(R (R u84 Z1037 84) u116 116)⟩,⟨Z1753,Z6362,Z1753,Z1753⟩,⟨(R Z2574 u116 116),(R (R (R Z7797 u44 44) u108 108) u116 116),(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨Z297,Z4146,Z297,Z297⟩,⟨Z1201,Z5598,Z1201,Z1201⟩,⟨Z1957,Z6552,Z1957,Z1957⟩,(R (R u120 (R Z2892 u116 116) 120) u128 128)⟩,⟨⟨(R u76 Z488 76),(R (R Z4619 u63 63) u127 127),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1380,Z5800,Z1380,Z1380⟩,⟨(R u109 Z2128 109),Z6820,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R (R Z3100 u116 116) u128 128)⟩,⟨⟨(R u80 Z758 80),(R (R Z4897 u63 63) u127 127),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1494 93),(R Z6079 u116 116),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2336 45),Z7345,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3545,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5116,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1530 93),(R (R Z6142 u44 44) u108 108),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7539 u44 44) u108 108),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z3816,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1114,Z5459,Z1114,Z1114⟩,⟨Z1815,(R Z6426 u116 116),Z1815,Z1815⟩,(R Z2652 u20 20)⟩,⟨⟨(R u103 Z346 103),Z4332,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u120 Z1243 120),Z5650,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u103 Z2011 103),Z6596,(R u103 Z2011 103),(R u103 Z2011 103)⟩,Z2983⟩,⟨⟨(R u76 Z541 76),Z4763,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1413,(R (R Z5867 u63 63) u127 127),Z1413,Z1413⟩,⟨(R Z2210 u44 44),(R (R Z6994 u44 44) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u64 Z3283 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z934,Z5158,Z934,Z934⟩,⟨(R u93 Z1582 93),(R (R Z6206 u44 44) u108 108),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2508 113),(R (R Z7645 u44 44) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3878,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1143,(R (R Z5502 u63 63) u127 127),Z1143,Z1143⟩,⟨(R (R Z1865 u108 108) u116 116),(R (R Z6468 u44 44) u108 108),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,(R u120 Z2771 120)⟩,⟨⟨Z380,(R (R Z4467 u63 63) u127 127),Z380,Z380⟩,⟨Z1315,Z5712,Z1315,Z1315⟩,⟨Z2043,(R (R Z6640 u44 44) u108 108),Z2043,Z2043⟩,Z2999⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4817,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u84 Z1448 84),Z5998,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u45 Z2302 45),(R (R Z7111 u44 44) u108 108),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3656,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z988,Z5217,Z988,Z988⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6258,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2525 49),(R (R Z7715 u44 44) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z282,Z4016,Z282,Z282⟩,⟨Z1175,(R (R Z5558 u63 63) u127 127),Z1175,Z1175⟩,⟨Z1934,Z6528,Z1934,Z1934⟩,(R u120 (R u103 Z2819 103) 120)⟩,⟨⟨(R u65 Z441 65),Z4556,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1354,Z5750,Z1354,Z1354⟩,⟨(R u120 Z2072 120),Z6696,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u64 Z3053 64)⟩,⟨⟨(R u80 Z708 80),Z4857,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1481 29),Z6058,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2323 109),(R (R Z7258 u44 44) u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3756,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u84 Z1041 84) u116 116),(R (R Z5306 u63 63) u127 127),(R (R u84 Z1041 84) u116 116),(R (R u84 Z1041 84) u116 116)⟩,⟨Z1759,(R (R Z6376 u44 44) u108 108),Z1759,Z1759⟩,⟨(R u49 Z2578 49),(R Z7804 u116 116),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z302,Z4156,Z302,Z302⟩,⟨Z1215,Z5605,Z1215,Z1215⟩,⟨Z1965,Z6560,Z1965,Z1965⟩,(R u113 Z2933 113)⟩,⟨⟨(R u76 Z496 76),Z4676,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1384,Z5809,Z1384,Z1384⟩,⟨(R Z2158 u44 44),(R (R Z6841 u44 44) u108 108),(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R (R (R Z3104 u108 108) u116 116) u128 128)⟩,⟨⟨(R u80 Z807 80),Z5058,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1498 93),Z6090,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2356 109),(R (R Z7363 u44 44) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3553,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z883,Z5125,Z883,Z883⟩,⟨(R u93 Z1534 93),Z6150,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2435,(R (R Z7571 u44 44) u108 108),Z2435,Z2435⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3824,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1119,(R (R Z5472 u63 63) u127 127),Z1119,Z1119⟩,⟨Z1822,Z6434,Z1822,Z1822⟩,(R u113 Z2708 113)⟩,⟨⟨Z356,(R (R Z4366 u63 63) u127 127),Z356,Z356⟩,⟨(R u29 Z1255 29),Z5658,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2016 103),(R Z6608 u116 116),(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2987⟩,⟨⟨(R u76 Z545 76),Z4782,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1426,Z5939,Z1426,Z1426⟩,⟨Z2230,(R (R Z7017 u44 44) u108 108),Z2230,Z2230⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3619,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z957 u20 20),Z5163,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1604 u127 127),Z6218,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2512 113),(R (R Z7660 u44 44) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z249,Z3888,Z249,Z249⟩,⟨Z1147,(R (R Z5520 u63 63) u127 127),Z1147,Z1147⟩,⟨(R (R Z1869 u108 108) u116 116),Z6476,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,(R u120 Z2775 120)⟩,⟨⟨Z386,Z4516,Z386,Z386⟩,⟨Z1323,Z5720,Z1323,Z1323⟩,⟨(R u103 Z2057 103),(R (R Z6648 u44 44) u108 108),(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z3029⟩,⟨⟨Z618,Z4824,Z618,Z618⟩,⟨Z1452,Z6010,Z1452,Z1452⟩,⟨(R u45 Z2307 45),(R (R Z7138 u44 44) u108 108),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3691,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1020 84),Z5242,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1723,(R Z6270 u116 116),Z1723,Z1723⟩,⟨(R u49 Z2530 49),(R (R (R Z7748 u44 44) u108 108) u116 116),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z289,(R (R Z4047 u63 63) u127 127),Z289,Z289⟩,⟨Z1191,Z5579,Z1191,Z1191⟩,⟨Z1943,Z6540,Z1943,Z1943⟩,(R u120 Z2869 120)⟩,⟨⟨Z459,(R (R Z4588 u63 63) u127 127),Z459,Z459⟩,⟨Z1358,Z5759,Z1358,Z1358⟩,⟨(R u45 Z2084 45),Z6723,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u64 Z3059 64)⟩,⟨⟨Z722,Z4869,Z722,Z722⟩,⟨(R u93 Z1486 93),Z6066,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2328 109),(R (R (R Z7272 u44 44) u108 108) u116 116),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3763,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1070 93),Z5426,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1763,Z6390,Z1763,Z1763⟩,⟨(R u49 Z2589 49),(R (R (R Z7820 u44 44) u108 108) u116 116),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z308,(R (R Z4187 u63 63) u127 127),Z308,Z308⟩,⟨(R (R Z1227 u20 20) u56 56),(R (R Z5616 u63 63) u127 127),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z1969,Z6572,Z1969,Z1969⟩,Z2953⟩,⟨⟨(R u76 Z500 76),(R (R Z4708 u63 63) u127 127),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1394,(R (R Z5842 u63 63) u127 127),Z1394,Z1394⟩,⟨Z2170,(R (R Z6866 u44 44) u108 108),Z2170,Z2170⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u80 Z811 80),Z5071,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u29 Z1502 29),Z6106,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2360 109),Z7368,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3581,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z907 u20 20),(R (R Z5137 u63 63) u127 127),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1554 29),Z6160,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2490 49),Z7603,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u76 Z185 76),Z3855,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1128,Z5478,Z1128,Z1128⟩,⟨Z1830,Z6444,Z1830,Z1830⟩,Z2734⟩,⟨⟨Z363,Z4386,Z363,Z363⟩,⟨(R u93 Z1286 93),Z5677,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2024 103),Z6620,(R u103 Z2024 103),(R u103 Z2024 103)⟩,Z2991⟩,⟨⟨Z551,Z4803,Z551,Z551⟩,⟨(R (R Z1439 u12 12) u20 20),Z5968,(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R Z2237 u108 108),Z7060,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3637,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z967 84),(R (R Z5177 u63 63) u127 127),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u80 Z1638 80),Z6228,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2516 113),(R (R Z7690 u44 44) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z262,Z3992,Z262,Z262⟩,⟨Z1155,Z5536,Z1155,Z1155⟩,⟨(R u109 Z1905 109),Z6488,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2780⟩,⟨⟨Z392,Z4534,Z392,Z392⟩,⟨Z1341,Z5736,Z1341,Z1341⟩,⟨(R u103 Z2061 103),(R Z6660 u116 116),(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z3041⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4835,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u84 (R u76 Z1456 76) 84),Z6034,(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨(R u109 Z2315 109),(R (R Z7145 u44 44) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3715,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1027 84),Z5262,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1737,Z6288,Z1737,Z1737⟩,⟨(R u113 Z2555 113),(R (R Z7769 u44 44) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z293,Z4134,Z293,Z293⟩,⟨Z1196,Z5588,Z1196,Z1196⟩,⟨Z1948,(R (R Z6544 u44 44) u108 108),Z1948,Z1948⟩,(R (R u120 (R Z2888 u116 116) 120) u128 128)⟩,⟨⟨Z479,Z4603,Z479,Z479⟩,⟨Z1368,(R (R Z5782 u63 63) u127 127),Z1368,Z1368⟩,⟨(R u109 Z2115 109),Z6766,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3067⟩,⟨⟨(R Z747 u16 16),Z4886,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1490 93),(R (R Z6074 u44 44) u108 108),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2332 45),Z7324,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3463⟩⟩,⟨⟨⟨Z148,Z3794,Z148,Z148⟩,⟨(R u93 Z1083 93),Z5434,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1796 103),Z6410,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u113 Z2613 113)⟩,⟨⟨Z329,Z4236,Z329,Z329⟩,⟨(R u84 Z1232 84),Z5623,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1974,(R Z6580 u116 116),Z1974,Z1974⟩,Z2964⟩,⟨⟨Z510,(R (R Z4730 u63 63) u127 127),Z510,Z510⟩,⟨Z1403,Z5850,Z1403,Z1403⟩,⟨Z2182,(R (R Z6910 u44 44) u108 108),Z2182,Z2182⟩,(R Z3205 u128 128)⟩,⟨⟨(R u80 Z817 80),Z5097,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u29 Z1506 29),Z6124,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2364 109),Z7373,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3527⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29200 ok29200)
