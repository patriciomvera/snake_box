import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s23508 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 116559171977246) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390243469) (lf 918828887084433452) (lf 97318390243469) (lf 97318390243469)) (node (lf 7583948877) (lf 9298276023513268551766) (lf 7583948877) (lf 7583948877)) (node (lf 7584194609) (lf 9076897043945958047764) (lf 7584194609) (lf 7584194609))) (node (node (lf 11476787339) (lf 1116998271643877440) (lf 11476787339) (lf 11476787339)) (node (lf 93091568025198314593222676) (lf 1080959575597367342) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5973401685) (lf 1062934734277804054) (lf 5973401685) (lf 5973401685)) (node (lf 16577781975) (lf 8560172056890246201400) (lf 16577781975) (lf 16577781975))) (node (node (lf 954862087049461892) (lf 7896026204447548293148) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564861) (lf 9298023804341949300790) (lf 1564861) (lf 1564861)) (node (lf 1843423) (lf 7969669054559328321544) (lf 1843423) (lf 1843423)) (lf 3293443)) (node (node (lf 10773348927598900822020) (lf 1116992771199516702) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97926681115941660810297348) (lf 1008918473160097864) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15503777959) (lf 7969876222341210996748) (lf 15503777959) (lf 15503777959)) (lf 3293509))) (node (node (node (lf 1089541) (lf 918841537910636588) (lf 1089541) (lf 1089541)) (node (lf 61026049777679) (lf 1116987273641574444) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430150867) (lf 972862740790706184) (lf 14430150867) (lf 14430150867)) (node (lf 16443662547) (lf 7969876227838769135638) (lf 16443662547) (lf 16443662547))) (node (node (lf 112710479093893) (lf 123158389325902) (lf 112710479093893) (lf 112710479093893)) (node (lf 9002857885867424645268) (lf 819754093060210740) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1117015867454570708) (lf 882802294390292528) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 66528306077785) (lf 9076843027138708570180) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5972877333) (lf 8265060165114212745244) (lf 5972877333) (lf 5972877333)) (node (lf 4094074925) (lf 1008906378532208694) (lf 4094074925) (lf 4094074925)) (node (lf 1925351) (lf 7305793433487435923464) (lf 1925351) (lf 1925351)) (lf 3473693)) (node (node (lf 12282290311) (lf 112155421147166) (lf 12282290311) (lf 12282290311)) (node (lf 1035945575395639430) (lf 1117010363385823304) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 109412288176133265261412394) (lf 9002686725987477143566) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3539291))) (node (node (node (lf 13221601413) (lf 954858789453594670) (lf 13221601413) (lf 13221601413)) (node (lf 62125695688749) (lf 8264952088618760306734) (lf 62125695688749) (lf 62125695688749)) (node (lf 134705007239381) (lf 1098963530625744908) (lf 134705007239381) (lf 134705007239381)) (node (lf 136905641320661) (lf 6789194542823244169252) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 95667109314694) (lf 1117024659922944112) (lf 95667109314694) (lf 95667109314694)) (node (lf 9076626847213796245654) (lf 1116991671688036404) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827019) (lf 1071964473856475204) (lf 1827019) (lf 1827019)) (node (lf 1121531563521933496) (lf 9076870070726705397868) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1286299) (lf 819749693805658142) (lf 1286299) (lf 1286299)) (node (lf 1564735) (lf 918839882200711232) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 9003074032256896827400) (lf 7315693637) (lf 7315693637)) (lf 3309863)) (node (node (lf 15637880997) (lf 1008923970718318622) (lf 15637880997) (lf 15637880997)) (node (lf 7047159881) (lf 8855446073854818779212) (lf 7047159881) (lf 7047159881)) (node (lf 139104127639725) (lf 8707655914397899292686) (lf 139104127639725) (lf 139104127639725)) (lf 3424633))) (node (node (node (lf 11208302727) (lf 100066497462326) (lf 11208302727) (lf 11208302727)) (node (lf 1466419) (lf 9298023799943902789678) (lf 1466419) (lf 1466419)) (node (lf 65426780905495) (lf 698140415546802196) (lf 65426780905495) (lf 65426780905495)) (node (lf 9298276040563618382004) (lf 8707755005684329529380) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 12013707411) (lf 783712101901647900) (lf 12013707411) (lf 12013707411)) (node (lf 136901614297269) (lf 8265105214304626065460) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101305045) (lf 6493893499862860808200) (lf 15101305045) (lf 15101305045)) (lf 16510730430)) (node (node (lf 10551960982613777399822) (lf 1116988373152940062) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575609) (lf 1135012667535769664) (lf 12953575609) (lf 12953575609)) (node (lf 7047274567) (lf 7305577262904345001996) (lf 7047274567) (lf 7047274567)) (lf 3408183)) (node (node (lf 15772000427) (lf 810742496161595436) (lf 15772000427) (lf 15772000427)) (node (lf 130306960629957) (lf 1135030259721961550) (lf 130306960629957) (lf 130306960629957)) (node (lf 1957999) (lf 7305649324896429572116) (lf 1957999) (lf 1957999)) (lf 819744752848519196)))) (node (node (node (node (lf 1335429) (lf 123151745310750) (lf 1335429) (lf 1335429)) (node (lf 6936768500368374268044) (lf 1008900880974020652) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7584096335) (lf 9298276037806919712880) (lf 7584096335) (lf 7584096335)) (node (lf 925745) (lf 7305649325995941199894) (lf 925745) (lf 925745))) (node (node (lf 1946263563) (lf 13086867528) (lf 1946263563) (lf 1946263563)) (node (lf 134702322573461) (lf 9150539919346505515054) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510288981) (lf 792723704772952100) (lf 6510288981) (lf 6510288981)) (node (lf 2039929) (lf 8707908139066776682552) (lf 2039929) (lf 2039929))) (node (node (lf 3691241495) (lf 8855301932278463594524) (lf 3691241495) (lf 3691241495)) (node (lf 1564851) (lf 963870381587365942) (lf 1564851) (lf 1564851)) (node (lf 794713) (lf 8707601867903835865096) (lf 794713) (lf 794713)) (lf 3547567)) (node (node (lf 15369347237) (lf 1008911876090232862) (lf 15369347237) (lf 15369347237)) (node (lf 954875284410613892) (lf 117653516173384) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13282196226605860044900) (lf 9076861010750892507148) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3293511))) (node (node (node (lf 4630585349) (lf 1008900885470511148) (lf 4630585349) (lf 4630585349)) (node (lf 131403519221927) (lf 8855401020266358947884) (lf 131403519221927) (lf 131403519221927)) (node (lf 16309182611) (lf 1107970729612066824) (lf 16309182611) (lf 16309182611)) (node (lf 16309182643) (lf 8560181045397803286550) (lf 16309182643) (lf 16309182643))) (node (node (lf 918820095354028164) (lf 963886879429279828) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 65424767508519) (lf 9297978767246163886132) (lf 65424767508519) (lf 65424767508519)) (node (lf 778333) (lf 1062946279485440048) (lf 778333) (lf 778333)) (node (lf 8120901689) (lf 9002983994349209714758) (lf 8120901689) (lf 8120901689))) (node (node (lf 3825377289) (lf 954848888547295260) (lf 3825377289) (lf 3825377289)) (node (lf 8389107757) (lf 9150539923744552026166) (lf 8389107757) (lf 8389107757)) (node (lf 1990891) (lf 7969885227341442498568) (lf 1990891) (lf 1990891)) (lf 3408159)) (node (node (lf 12416508069) (lf 1117004865827602462) (lf 12416508069) (lf 12416508069)) (node (lf 40136939708425) (lf 1135030259721961544) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943819) (lf 6789140487533087719438) (lf 16040943819) (lf 16040943819)) (lf 3309923))) (node (node (node (lf 7231862348606289805445) (lf 1080959579020197934) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7583834161) (lf 819750794927980590) (lf 7583834161) (lf 7583834161)) (node (lf 134705007206597) (lf 738675560569667598) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104933028069) (lf 8560081973902582349860) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1006739465) (lf 819740897712521244) (lf 1006739465) (lf 1006739465)) (node (lf 35737953558581) (lf 8265060178308352278580) (lf 35737953558581) (lf 35737953558581)) (node (lf 1663131) (lf 1071965573368102982) (lf 1663131) (lf 1663131)) (lf 1024123)) (node (node (lf 10478020865789331144716) (lf 1080958476085461022) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4228309039) (lf 1080969471201968192) (lf 4228309039) (lf 4228309039)) (node (lf 15906709733) (lf 6124958620587021942796) (lf 15906709733) (lf 15906709733)) (lf 3457325)) (node (node (lf 15637815433) (lf 1080987063388209182) (lf 15637815433) (lf 15637815433)) (node (lf 5302231115) (lf 9298239989218691383372) (lf 5302231115) (lf 5302231115)) (node (lf 132507057823917) (lf 7969876223440722624526) (lf 132507057823917) (lf 132507057823917)) (lf 3375485))) (node (node (node (lf 13355835527) (lf 1080963977066709046) (lf 13355835527) (lf 13355835527)) (node (lf 16308936883) (lf 1008901980485648430) (lf 16308936883) (lf 16308936883)) (node (lf 119311441748167) (lf 792714906532446228) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023543) (lf 7305793449980110340134) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 8855220867485170778140) (lf 1220629) (lf 1220629)) (node (lf 12953526453) (lf 9150593965840568942644) (lf 12953526453) (lf 12953526453)) (node (lf 14832804045) (lf 7969633025762309292040) (lf 14832804045) (lf 14832804045)) (lf 8389599345)) (node (node (lf 1835164) (lf 954862082686615582) (lf 1835164) (lf 1835164)) (node (lf 12953526449) (lf 9298113881832055013440) (lf 12953526449) (lf 12953526449)) (node (lf 7986798663) (lf 7305586270103599759372) (lf 7986798663) (lf 7986798663)) (lf 3440955)) (node (node (lf 1417261) (lf 8855247897879028072492) (lf 1417261) (lf 1417261)) (node (lf 990904631520952460) (lf 8265105231896812109908) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175194343) (lf 7305703368091958116372) (lf 16175194343) (lf 16175194343)) (lf 1008913529384468508)))) (node (node (node (node (lf 1335431) (lf 138549404860446) (lf 1335431) (lf 1335431)) (node (lf 8707709974640019669132) (lf 7822338316140471222316) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7584096333) (lf 698139315229851656) (lf 7584096333) (lf 7584096333)) (node (lf 132507057856689) (lf 6789194535126662774806) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3020136461) (lf 131952334995528) (lf 3020136461) (lf 3020136461)) (node (lf 134702591025301) (lf 9298122879135705120814) (lf 134702591025301) (lf 134702591025301)) (node (lf 8120967257) (lf 828753601303609382) (lf 8120967257) (lf 8120967257)) (node (lf 8121147497) (lf 8707755023276515573828) (lf 8121147497) (lf 8121147497))) (node (node (lf 47832447049751) (lf 963856087936204828) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466523) (lf 1135007169977581622) (lf 1466523) (lf 1466523)) (node (lf 843877) (lf 7305703361494888349704) (lf 843877) (lf 843877)) (lf 3457297)) (node (node (lf 30239724199943) (lf 112155286896670) (lf 30239724199943) (lf 30239724199943)) (node (lf 47834058006599) (lf 138546787237960) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282196226605860028488) (lf 9002677718788222386190) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3424597))) (node (node (node (lf 4630683653) (lf 1135001675037114412) (lf 4630683653) (lf 4630683653)) (node (lf 8781505959783715651750) (lf 9150593961442522431532) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972254741) (lf 747682759690207244) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727597867093) (lf 8781623039076013375510) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 918828892453707908) (lf 1117010366271782998) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 93696104730989123407855638) (lf 9150449850652492824628) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1007711) (lf 972878684984377400) (lf 1007711) (lf 1007711)) (node (lf 136905775554777) (lf 9076861042636729712710) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1261038683465875464) (lf 1134992876326469660) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 12953559197) (lf 9150548930943806783542) (lf 12953559197) (lf 12953559197)) (node (lf 1990819) (lf 9076689871766028861448) (lf 1990819) (lf 1990819)) (lf 3522847)) (node (node (lf 11879637129) (lf 131948912164894) (lf 11879637129) (lf 11879637129)) (node (lf 57730333745223) (lf 963882476215320652) (lf 57730333745223) (lf 57730333745223)) (node (lf 68727060930637) (lf 8560027918612425900046) (lf 68727060930637) (lf 68727060930637)) (lf 3342697))) (node (node (node (lf 4764803079) (lf 819754099167117364) (lf 4764803079) (lf 4764803079)) (node (lf 12953460911) (lf 9150404811357684154414) (lf 12953460911) (lf 12953460911)) (node (lf 8117540287063797563540) (lf 828747553117241358) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905641205941) (lf 9076590807967389319204) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 122889) (lf 1008892084880654364) (lf 122889) (lf 122889)) (node (lf 66524816023607) (lf 1008905279020580916) (lf 66524816023607) (lf 66524816023607)) (node (lf 8389402717) (lf 1108015258624950299) (lf 8389402717) (lf 8389402717)) (lf 8389566525)) (node (node (lf 85837127663780156267462668) (lf 864786790262095902) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953575599) (lf 7896125303430559924288) (lf 12953575599) (lf 12953575599)) (node (lf 15906676933) (lf 8559928838321111941132) (lf 15906676933) (lf 15906676933)) (lf 3506479)) (node (node (lf 1044931881714614408) (lf 1135039055815114782) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1679437) (lf 1117009263874179150) (lf 1679437) (lf 1679437)) (node (lf 139104127590605) (lf 8560262105793049591822) (lf 139104127590605) (lf 139104127590605)) (lf 3473789))) (node (node (node (lf 7305658333200028598407) (lf 107215269199936) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8929043885775664726162) (lf 7822338317239982850094) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804116066455) (lf 738675561106538518) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775538359) (lf 9002839867066505691184) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 5704687637) (lf 7527082315773431414812) (lf 5704687637) (lf 5704687637)) (node (lf 1116998273120780468) (lf 9298276004821570879540) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 14832738461) (lf 6051198663690790535176) (lf 14832738461) (lf 14832738461)) (lf 8389533761)) (node (node (lf 303139) (lf 1135006070465789982) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 8855446067257749012544) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 7305649320498383061004) (lf 16577798375) (lf 16577798375)) (lf 3375425)) (node (node (lf 59926672416781) (lf 7896026213243641315372) (lf 59926672416781) (lf 59926672416781)) (node (lf 1062970472097415308) (lf 9298167936022699835476) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16040911023) (lf 7305793440084505690132) (lf 16040911023) (lf 16040911023)) (lf 94568939094046)))) (node (node (node (node (lf 1597579) (lf 819749701120606252) (lf 1597579) (lf 1597579)) (node (lf 26941189349391) (lf 9298077842039919706156) (lf 26941189349391) (lf 26941189349391)) (node (lf 925769) (lf 792718755695558664) (lf 925769) (lf 925769)) (node (lf 132507124957360) (lf 7231952421693516349462) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 95118293049483) (lf 1008918477656555596) (lf 95118293049483) (lf 95118293049483)) (node (lf 9002857885867424759972) (lf 9150666020136072118318) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 136904298930391) (lf 1071947981182058534) (lf 136904298930391) (lf 136904298930391)) (node (lf 66528440295481) (lf 8707836088069808390212) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 963870385950048390) (lf 1134992876326420508) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575925) (lf 8855355989767643299894) (lf 4362575925) (lf 4362575925)) (node (lf 1925349) (lf 7305739390291907379208) (lf 1925349) (lf 1925349)) (lf 3490073)) (node (node (lf 10847144912192639614982) (lf 123151745351710) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 126458200121538) (lf 1117009263874179144) (lf 126458200121538) (lf 126458200121538)) (node (lf 16175145189) (lf 6789077437138304417806) (lf 16175145189) (lf 16175145189)) (lf 3424599))) (node (node (node (lf 11074084997) (lf 95668450951214) (lf 11074084997) (lf 11074084997)) (node (lf 8781505959233624260750) (lf 810743595270570030) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311307530437) (lf 891797947766325260) (lf 119311307530437) (lf 119311307530437)) (node (lf 64328208916533) (lf 6494001601647080685604) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 5301985295) (lf 1117015863829921888) (lf 5301985295) (lf 5301985295)) (node (lf 135801968418967) (lf 954862082686779444) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810643) (lf 891820488761327684) (lf 1810643) (lf 1810643)) (node (lf 136905641238745) (lf 9076861052532334362712) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1261056277933621256) (lf 9298113862040845713436) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 16980091061) (lf 9298167919530025418806) (lf 16980091061) (lf 16980091061)) (node (lf 7852597349) (lf 8707908112678497615880) (lf 7852597349) (lf 7852597349)) (lf 3309861)) (node (node (lf 15637733513) (lf 1008922871206674462) (lf 15637733513) (lf 15637733513)) (node (lf 7047028805) (lf 7896161338824648720460) (lf 7047028805) (lf 7047028805)) (node (lf 139104396091627) (lf 9076536752677232869390) (lf 139104396091627) (lf 139104396091627)) (lf 3195253))) (node (node (node (lf 2617434119) (lf 1080962877555081268) (lf 2617434119) (lf 2617434119)) (node (lf 16174686381) (lf 7896071250339426730030) (lf 16174686381) (lf 16174686381)) (node (lf 9003002018649834291348) (lf 1062934733740933134) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 139104664330421) (lf 7969876235535350530084) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 401421) (lf 774704903049543708) (lf 401421) (lf 401421)) (node (lf 8120639541) (lf 7896161325630509187124) (lf 8120639541) (lf 8120639541)) (node (lf 6241820701) (lf 6493884492663606050824) (lf 6241820701) (lf 6241820701)) (lf 139104597278908)) (node (node (lf 8117414155484147122316) (lf 954858784151683102) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564847) (lf 963875879145553984) (lf 1564847) (lf 1564847)) (node (lf 15369543845) (lf 6124985642184786214924) (lf 15369543845) (lf 15369543845)) (lf 3424565)) (node (node (lf 1400875) (lf 7895990184446622285868) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 1117010363385823310) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298240007368016167116) (lf 7969669061156398088212) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 10939334723))) (node (node (node (lf 9195012228) (lf 963875884313002048) (lf 9195012228) (lf 9195012228)) (node (lf 64325255864341) (lf 9150503890549486485550) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002144061472918) (lf 828747553654112278) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775440055) (lf 7969885249331675054128) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 117110136348821) (lf 9150395794262824747036) (lf 117110136348821) (lf 117110136348821)) (node (lf 516147) (lf 7896071254737473241142) (lf 516147) (lf 516147)) (node (lf 6376054863) (lf 8559955857719852957704) (lf 6376054863) (lf 6376054863)) (lf 8120967233)) (node (node (lf 1400995) (lf 100060793061406) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 9298239982621621616704) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 7969786150348663422988) (lf 16040911047) (lf 16040911047)) (lf 3506497)) (node (node (lf 90673421238059478307651596) (lf 9297978762848117375020) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7449731087) (lf 9150593984532266614870) (lf 7449731087) (lf 7449731087)) (node (lf 62129856913457) (lf 8560181044298291658772) (lf 62129856913457) (lf 62129856913457)) (lf 100066497314846))))) (node (node (node (node (node (lf 1106053) (lf 117658683621406) (lf 1106053) (lf 1106053)) (node (lf 130304007577741) (lf 94563235069996) (lf 130304007577741) (lf 130304007577741)) (node (lf 647245) (lf 9150666047623862812768) (lf 647245) (lf 647245)) (node (lf 925801) (lf 6125057705276382412822) (lf 925801) (lf 925801))) (node (node (lf 13624500363) (lf 1135012670153392192) (lf 13624500363) (lf 13624500363)) (node (lf 101716973740197) (lf 1116988373153202222) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510288983) (lf 1071941933532561430) (lf 6510288983) (lf 6510288983)) (node (lf 16577781943) (lf 7969885253729721565240) (lf 16577781943) (lf 16577781943))) (node (node (lf 954862087519248516) (lf 864776895194464284) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1548467) (lf 918834384642572342) (lf 1548467) (lf 1548467)) (node (lf 1827031) (lf 8559964864919107715080) (lf 1827031) (lf 1827031)) (lf 3350935)) (node (node (lf 88255274414894044026257412) (lf 1135007169977434142) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115943859833552900) (lf 1117004865827602504) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9076870068535266164902) (lf 7969885229540465754124) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342661))) (node (node (node (lf 872488965) (lf 94568939372588) (lf 872488965) (lf 872488965)) (node (lf 91276186993368266130636814) (lf 1135001672419491884) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16309199059) (lf 1044920334828765192) (lf 16309199059) (lf 16309199059)) (node (lf 16443662515) (lf 8560172038198548529174) (lf 16443662515) (lf 16443662515))) (node (node (lf 112711552835717) (lf 131954482479182) (lf 112711552835717) (lf 112711552835717)) (node (lf 1499191) (lf 7896026217641687826484) (lf 1499191) (lf 1499191)) (node (lf 136354006221012) (lf 891809493645049904) (lf 136354006221012) (lf 136354006221012)) (node (lf 66528306077753) (lf 9076861041537218084932) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3825393673) (lf 8855355975473992138780) (lf 3825393673) (lf 3825393673)) (node (lf 4094074909) (lf 1080963973643878454) (lf 4094074909) (lf 4094074909)) (node (lf 1990887) (lf 7969876220142187741192) (lf 1990887) (lf 1990887)) (lf 3490077)) (node (node (lf 15503646887) (lf 963882476215304222) (lf 15503646887) (lf 15503646887)) (node (lf 4899528773) (lf 1135024762163740744) (lf 4899528773) (lf 4899528773)) (node (lf 16040960235) (lf 9076473702282449567758) (lf 16040960235) (lf 16040960235)) (lf 3318163))) (node (node (node (lf 11074183301) (lf 963865988708352046) (lf 11074183301) (lf 11074183301)) (node (lf 4362477615) (lf 9150395804158429397038) (lf 4362477615) (lf 4362477615)) (node (lf 134704738771141) (lf 698139315632504846) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664576213) (lf 7231916400593078714404) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 11678113930) (lf 1135039058432458864) (lf 11678113930) (lf 11678113930)) (node (lf 9076653869361651826838) (lf 1135006070465953844) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826971) (lf 972886381565771846) (lf 1826971) (lf 1826971)) (node (lf 1121531563521802424) (lf 9076897092324469669996) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1269907) (lf 94562832187422) (lf 1269907) (lf 1269907)) (node (lf 4362592311) (lf 105558351347776) (lf 4362592311) (lf 4362592311)) (node (lf 7315693605) (lf 9076861008551869251592) (lf 7315693605) (lf 7315693605)) (lf 3326247)) (node (node (lf 15637717129) (lf 1080981565829988382) (lf 15637717129) (lf 15637717129)) (node (lf 5973286921) (lf 9150593979034708475980) (lf 5973286921) (lf 5973286921)) (node (lf 130307900154029) (lf 9002803819577788989454) (lf 130307900154029) (lf 130307900154029)) (lf 3449251))) (node (node (node (lf 13355786375) (lf 100066497511478) (lf 13355786375) (lf 13355786375)) (node (lf 3691421747) (lf 95662746697774) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151126) (lf 738671711003901972) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9150688575524852891828) (lf 8560262117887677497380) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 14161191059) (lf 7527055294175667142684) (lf 14161191059) (lf 14161191059)) (node (lf 12953526455) (lf 8855401024664405458996) (lf 12953526455) (lf 12953526455)) (node (lf 15101305037) (lf 6789041405042750504968) (lf 15101305037) (lf 15101305037)) (lf 16510599358)) (node (node (lf 86441664369572064459407374) (lf 1135002771930857502) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575601) (lf 8265096213702441074752) (lf 12953575601) (lf 12953575601)) (node (lf 7047274535) (lf 8559955859918876213260) (lf 7047274535) (lf 7047274535)) (lf 3424567)) (node (node (lf 11745452171) (lf 7822230229749414133804) (lf 11745452171) (lf 11745452171)) (node (lf 121509793800333) (lf 1117024657037197390) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856700463) (lf 8560027921910960783380) (lf 62129856700463) (lf 62129856700463)) (lf 864780749122306076)))) (node (node (node (node (lf 1597573) (lf 123158389325854) (lf 1597573) (lf 1597573)) (node (lf 8707709976289488486564) (lf 1080958476085690412) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 794703) (lf 698134917183275016) (lf 794703) (lf 794703)) (node (lf 132507192107241) (lf 8560027923010472411158) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3020005387) (lf 116559171977288) (lf 3020005387) (lf 3020005387)) (node (lf 103916265447573) (lf 8265105211006091182126) (lf 103916265447573) (lf 103916265447573)) (node (lf 5973385289) (lf 828752501791981604) (lf 5973385289) (lf 5973385289)) (node (lf 8121147509) (lf 9076861034940148318264) (lf 8121147509) (lf 8121147509))) (node (node (lf 5838725143) (lf 918820090991411228) (lf 5838725143) (lf 5838725143)) (node (lf 1564843) (lf 1008906378532159542) (lf 1564843) (lf 1564843)) (node (lf 15101321433) (lf 8707610875103090622472) (lf 15101321433) (lf 15101321433)) (lf 3383707)) (node (node (lf 15369412773) (lf 1080969471201902622) (lf 15369412773) (lf 15369412773)) (node (lf 1026932878448541828) (lf 123151745400904) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13282160193960349040712) (lf 5534689832924518449166) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3342663))) (node (node (node (lf 2483134469) (lf 1008913530458210348) (lf 2483134469) (lf 2483134469)) (node (lf 131403519221903) (lf 9150548925446248644652) (lf 131403519221903) (lf 131403519221903)) (node (lf 8929188018558074372242) (lf 698136016963354636) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1108019665060905138) (lf 8707754997987748134934) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 918828891447050372) (lf 1008922877850550356) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 30239992635415) (lf 864790089736650804) (lf 30239992635415) (lf 30239992635415)) (node (lf 761939) (lf 1071953478740197424) (lf 761939) (lf 761939)) (node (lf 66527500640313) (lf 8707908146763358076998) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5972860937) (lf 963856087936253980) (lf 5972860937) (lf 5972860937)) (node (lf 8389107741) (lf 9298113876334496874550) (lf 8389107741) (lf 8389107741)) (node (lf 1925315) (lf 8560181037701221892104) (lf 1925315) (lf 1925315)) (lf 3440927)) (node (node (lf 11208532105) (lf 1135019264605519902) (lf 11208532105) (lf 11208532105)) (node (lf 5973286983) (lf 1117024657037197384) (lf 5973286983) (lf 5973286983)) (node (lf 16040943787) (lf 7231862345302922264590) (lf 16040943787) (lf 16040943787)) (lf 3178857))) (node (node (node (lf 1105927) (lf 1116988376039227438) (lf 1105927) (lf 1105927)) (node (lf 11879702701) (lf 7896026214343152943150) (lf 11879702701) (lf 11879702701)) (node (lf 121510330671253) (lf 747682759824424974) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104933028053) (lf 8707655926492527198244) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 3288457229) (lf 85766739050524) (lf 3288457229) (lf 3288457229)) (node (lf 3825655861) (lf 8855355988668131672116) (lf 3825655861) (lf 3825655861)) (node (lf 999920077649821850) (lf 1044953871208480856) (lf 999920077649821850) (lf 999920077649821850)) (lf 1007723)) (node (node (lf 10478164980977407000588) (lf 1116987273641295902) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4228309023) (lf 1116998268757803072) (lf 4228309023) (lf 4228309023)) (node (lf 16443580645) (lf 6493893502061884063756) (lf 16443580645) (lf 16443580645)) (lf 3359023)) (node (node (lf 15637880969) (lf 1117015860944044062) (lf 15637880969) (lf 15637880969)) (node (lf 15772262603) (lf 9298276018015710412876) (lf 15772262603) (lf 15772262603)) (node (lf 139104396091597) (lf 8707745986390446866446) (lf 139104396091597) (lf 139104396091597)) (lf 3391869))) (node (node (node (lf 11208417415) (lf 1116992774085738550) (lf 11208417415) (lf 11208417415)) (node (lf 12282388627) (lf 1080959575597318190) (lf 12282388627) (lf 12282388627)) (node (lf 135804250415303) (lf 828747553519894548) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528440148023) (lf 8707908129171172032550) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1946329107) (lf 9150368772665060474908) (lf 1946329107) (lf 1946329107)) (node (lf 136902151184565) (lf 9298167918430513791028) (lf 136902151184565) (lf 136902151184565)) (node (lf 16980353237) (lf 8707502788712033533960) (lf 16980353237) (lf 16980353237)) (lf 8389599329)) (node (node (lf 15033958556) (lf 963869282075574302) (lf 15033958556) (lf 15033958556)) (node (lf 869299194305118384) (lf 8265105220901695832128) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7986798631) (lf 6125057699778824273932) (lf 7986798631) (lf 7986798631)) (lf 3473723)) (node (node (lf 26941055131685) (lf 9297969755648862617644) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062962225558880396) (lf 9150548947436481200212) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507192058031) (lf 9002803822876323872788) (lf 132507192058031) (lf 132507192058031)) (lf 1080953531236483100)))) (node (node (node (node (lf 1597575) (lf 783720904101576748) (lf 1597575) (lf 1597575)) (node (lf 8707709976289488437388) (lf 7896125292435443646508) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 794701) (lf 698140414741495816) (lf 794701) (lf 794701)) (node (lf 132507124990184) (lf 7969786155846221561878) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5167620109) (lf 136350381572168) (lf 5167620109) (lf 5167620109)) (node (lf 103915996881045) (lf 8855446057362144362542) (lf 103915996881045) (lf 103915996881045)) (node (lf 8120901705) (lf 882796796832153638) (lf 8120901705) (lf 8120901705)) (node (lf 8121147481) (lf 9002902928456405270596) (lf 8121147481) (lf 8121147481))) (node (node (lf 100065692762246) (lf 1008892084880998428) (lf 100065692762246) (lf 100065692762246)) (node (lf 1400987) (lf 918834384776822838) (lf 1400987) (lf 1400987)) (node (lf 942181) (lf 7969786148149640167432) (lf 942181) (lf 942181)) (lf 3375385)) (node (node (lf 56628540203047) (lf 5235081246) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217785703672605851654) (lf 963886874261880904) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803303) (lf 6051207674188580175886) (lf 136905372803303) (lf 136905372803303)) (lf 3539285))) (node (node (node (lf 4630814725) (lf 810743601377476654) (lf 4630814725) (lf 4630814725)) (node (lf 8781442908838841073806) (lf 9298167914032467279916) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 51132995510293) (lf 792718755963994124) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727597867061) (lf 8707908120375079010326) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1171471) (lf 1135024764781297750) (lf 1171471) (lf 1171471)) (node (lf 105015777091735) (lf 9298023803242437673012) (lf 105015777091735) (lf 105015777091735)) (node (lf 614427) (lf 1062950677531951160) (lf 614427) (lf 614427)) (node (lf 136905775554745) (lf 8707908156658962727000) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1261056275651919880) (lf 8265096193911231774748) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 16980123837) (lf 9298122883533751631926) (lf 16980123837) (lf 16980123837)) (node (lf 8929278100447367282850) (lf 8560262102494514708488) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178789)) (node (node (lf 15637815463) (lf 136347495546910) (lf 15637815463) (lf 15637815463)) (node (lf 48933166964745) (lf 1080976068271784012) (lf 48933166964745) (lf 48933166964745)) (node (lf 68727060930605) (lf 8707601871202370748430) (lf 68727060930605) (lf 68727060930605)) (lf 3539307))) (node (node (node (lf 1543626759) (lf 864790095440904244) (lf 1543626759) (lf 1543626759)) (node (lf 16174686383) (lf 9297978763947629002798) (lf 16174686383) (lf 16174686383)) (node (lf 9003002018649834406036) (lf 882790748645785614) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905641074869) (lf 7305739405685070168100) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 401423) (lf 1080949679992324124) (lf 401423) (lf 401423)) (node (lf 8120639543) (lf 1080962874132250676) (lf 8120639543) (lf 8120639543)) (node (lf 6510321693) (lf 1108015261108060268) (lf 6510321693) (lf 6510321693)) (lf 114852565098911132447113276)) (node (node (lf 10537312397) (lf 95662343831582) (lf 10537312397) (lf 10537312397)) (node (lf 1581247) (lf 8855355995265201438784) (lf 1581247) (lf 1581247)) (node (lf 15906676901) (lf 8781289767206029213708) (lf 15906676901) (lf 15906676901)) (lf 3522863)) (node (node (lf 1044936279761125512) (lf 1135043453861691422) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 7315497029) (lf 1135023662652096590) (lf 7315497029) (lf 7315497029)) (node (lf 139104127590573) (lf 9002983963562884136974) (lf 139104127590573) (lf 139104127590573)) (lf 3539325))) (node (node (node (lf 1122313) (lf 918839888039215168) (lf 1122313) (lf 1122313)) (node (lf 1482805) (lf 7896125293534955274286) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571270) (lf 747680004065943574) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130791) (lf 7305793455477668479024) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801187861) (lf 810733700068573212) (lf 46732801187861) (lf 46732801187861)) (node (lf 516157) (lf 864791188845625398) (lf 516157) (lf 516157)) (node (lf 16980353181) (lf 6124985639985762959368) (lf 16980353181) (lf 16980353181)) (lf 8389402689)) (node (node (lf 319523) (lf 864791188308672542) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 9150593972437638709312) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 8560027917512914272268) (lf 15638257863) (lf 15638257863)) (lf 3408193)) (node (node (lf 59926403915789) (lf 8264961094718503436332) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302214727) (lf 9150666041026793046100) (lf 5302214727) (lf 5302214727)) (node (lf 1080995317913796782) (lf 8560172037099036901396) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 107213926793246)))) (node (node (node (node (lf 1335443) (lf 864785697394393132) (lf 1335443) (lf 1335443)) (node (lf 26941189316623) (lf 963864884029276204) (lf 26941189316623) (lf 26941189316623)) (node (lf 925793) (lf 828747552714588168) (lf 925793) (lf 925793)) (node (lf 132506990739632) (lf 7305739397988488773654) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 112710479093899) (lf 1008918479804039244) (lf 112710479093899) (lf 112710479093899)) (node (lf 9002857885867424759956) (lf 9298239972726016966702) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136904298930389) (lf 828759092217905179) (lf 136904298930389) (lf 136904298930389)) (node (lf 8121131113) (lf 9002983993249698086980) (lf 8121131113) (lf 8121131113))) (node (node (lf 117659959222406) (lf 918820091125661724) (lf 117659959222406) (lf 117659959222406)) (node (lf 4362575917) (lf 9150503894947532996662) (lf 4362575917) (lf 4362575917)) (node (lf 1990885) (lf 8560117987306438590472) (lf 1990885) (lf 1990885)) (lf 3375389)) (node (node (lf 12282355879) (lf 131948912115742) (lf 12282355879) (lf 12282355879)) (node (lf 117661100425350) (lf 1135023662652096584) (lf 117661100425350) (lf 117661100425350)) (node (lf 16712016101) (lf 7305586271203111387150) (lf 16712016101) (lf 16712016101)) (lf 3359067))) (node (node (node (lf 13221568645) (lf 918841538044854318) (lf 13221568645) (lf 13221568645)) (node (lf 1450033) (lf 7527082325669036064814) (lf 1450033) (lf 1450033)) (node (lf 134704738771155) (lf 972862741059141644) (lf 134704738771155) (lf 134704738771155)) (node (lf 112434528969722038816768052) (lf 6789149506826970382372) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 43433863667727) (lf 1117015865977405536) (lf 43433863667727) (lf 43433863667727)) (node (lf 135801968320663) (lf 963869282075738164) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810635) (lf 972885282054144068) (lf 1810635) (lf 1810635)) (node (lf 136905641107641) (lf 9076897081329353392216) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 237595) (lf 9150666010240467468316) (lf 237595) (lf 237595)) (node (lf 12684992669) (lf 9150666024534118629430) (lf 12684992669) (lf 12684992669)) (node (lf 7047258181) (lf 9003056017858387312648) (lf 7047258181) (lf 7047258181)) (lf 3326245)) (node (node (lf 12416589989) (lf 1080980466318344222) (lf 12416589989) (lf 12416589989)) (node (lf 4899512329) (lf 8265096220299510841420) (lf 4899512329) (lf 4899512329)) (node (lf 132507057873101) (lf 6789194530728616263694) (lf 132507057873101) (lf 132507057873101)) (lf 3277173))) (node (node (node (lf 4765048839) (lf 1116991674574110772) (lf 4765048839) (lf 4765048839)) (node (lf 132504104607917) (lf 8265006131814288850990) (lf 132504104607917) (lf 132504104607917)) (node (lf 1761367) (lf 1071941932995690510) (lf 1761367) (lf 1761367)) (node (lf 134705544077493) (lf 8560172045895129923620) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 401417) (lf 7895981168451274506268) (lf 401417) (lf 401417)) (node (lf 8120705081) (lf 8265096207105371308084) (lf 8120705081) (lf 8120705081)) (node (lf 8389369933) (lf 6789032397843495747592) (lf 8389369933) (lf 8389369933)) (lf 139104060407996)) (node (node (lf 10551816850382935736334) (lf 963865983540641822) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1581121) (lf 1008911876090347584) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 6493920523659648335884) (lf 1892455) (lf 1892455)) (lf 3473717)) (node (node (lf 3154485291) (lf 8855220876281263800364) (lf 3154485291) (lf 3154485291)) (node (lf 130305886871749) (lf 1135024762163740750) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007368016167084) (lf 9002686729286012026900) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 774708756574732316))) (node (node (node (lf 9597722763) (lf 1008911880586788928) (lf 9597722763) (lf 9597722763)) (node (lf 64324987297813) (lf 9298077843139431333934) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798001593970114710) (lf 891797948437413910) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775308983) (lf 9076861030542101807152) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 810733704834072708) (lf 9297969746852769595420) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 516139) (lf 8265006136212335362102) (lf 516139) (lf 516139)) (node (lf 6376054815) (lf 6789077433839769534472) (lf 6376054815) (lf 6376054815)) (lf 7584096321)) (node (node (lf 1466531) (lf 963870381587218462) (lf 1466531) (lf 1466531)) (node (lf 46734412161093) (lf 9298276011418640646208) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911015) (lf 9002803818478277361676) (lf 16040911015) (lf 16040911015)) (lf 3547567)) (node (node (lf 97318390292621) (lf 864785691287486508) (lf 97318390292621) (lf 97318390292621)) (node (lf 61028197523471) (lf 9298167937122211463254) (lf 61028197523471) (lf 61028197523471)) (node (lf 7584194665) (lf 9002983966861419020308) (lf 7584194665) (lf 7584194665)) (lf 105564055535646))))) (node (node (node (node (node (lf 1138821) (lf 123151745048606) (lf 1138821) (lf 1138821)) (node (lf 130304812884133) (lf 954857684640268332) (lf 130304812884133) (lf 130304812884133)) (node (lf 7583948873) (lf 9298240000213807661152) (lf 7583948873) (lf 7583948873)) (node (lf 7584161841) (lf 6493992586751244533782) (lf 7584161841) (lf 7584161841))) (node (node (lf 7453250302387237781643) (lf 112163272884296) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716973740181) (lf 1135002771931119662) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973401673) (lf 1107970730551590934) (lf 5973401673) (lf 5973401673)) (node (lf 16577650871) (lf 8560181064089500958776) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237015) (lf 864776895597117468) (lf 1237015) (lf 1237015)) (node (lf 1548459) (lf 100060793208886) (lf 1548459) (lf 1548459)) (node (lf 1843297) (lf 8707538817509052563464) (lf 1843297) (lf 1843297)) (lf 3449251)) (node (node (lf 12148121765) (lf 105557948629022) (lf 12148121765) (lf 12148121765)) (node (lf 125908377247941) (lf 1135019264605519944) (lf 125908377247941) (lf 125908377247941)) (node (lf 1908841) (lf 8560181039900245147660) (lf 1908841) (lf 1908841)) (lf 3162439))) (node (node (node (lf 1409359877) (lf 107213927071788) (lf 1409359877) (lf 1409359877)) (node (lf 91277957880799342247591950) (lf 7896161321232462676012) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 16309215443) (lf 1062934733338279944) (lf 16309215443) (lf 16309215443)) (node (lf 16577880275) (lf 8707745990788493377558) (lf 16577880275) (lf 16577880275))) (node (node (lf 112711552966797) (lf 136350381572174) (lf 112711552966797) (lf 112711552966797)) (node (lf 31339772796967) (lf 8264961099116549947444) (lf 31339772796967) (lf 31339772796967)) (node (lf 136354476007638) (lf 972874286937866288) (lf 136354476007638) (lf 136354476007638)) (node (lf 8121032793) (lf 8560262136579375169606) (lf 8121032793) (lf 8121032793))) (node (node (lf 5972877321) (lf 9150503880653881835548) (lf 5972877321) (lf 5972877321)) (node (lf 8389107765) (lf 1116992771199713334) (lf 8389107765) (lf 8389107765)) (node (lf 1892547) (lf 8560172030501967134728) (lf 1892547) (lf 1892547)) (lf 3522845)) (node (node (lf 8486322024707295297670) (lf 1008918473160097822) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964805) (lf 1080987063388209224) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906726091) (lf 6125057700878335901710) (lf 15906726091) (lf 15906726091)) (lf 3514795))) (node (node (node (lf 13221666949) (lf 1008901984982138926) (lf 13221666949) (lf 13221666949)) (node (lf 4362477613) (lf 819750794525327406) (lf 4362477613) (lf 4362477613)) (node (lf 119311307415701) (lf 675618011243266062) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104664576181) (lf 7305703376888051138596) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11678113926) (lf 1135043456478969976) (lf 11678113926) (lf 11678113926)) (node (lf 9076653868811560468630) (lf 918833285265195060) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728715) (lf 1044943975603830854) (lf 1728715) (lf 1728715)) (lf 1121531562716496056)) (node (node (lf 1269899) (lf 963864884028997662) (lf 1269899) (lf 1269899)) (node (lf 4362592303) (lf 963875879145504832) (lf 4362592303) (lf 4362592303)) (node (lf 7852564517) (lf 5534662810227242549260) (lf 7852564517) (lf 7852564517)) (lf 3375405)) (node (node (lf 12416589961) (lf 1117010363385823262) (lf 12416589961) (lf 12416589961)) (node (lf 7047028745) (lf 9298167931624653324364) (lf 7047028745) (lf 7047028745)) (node (lf 139104396091621) (lf 7969822180245194080270) (lf 139104396091621) (lf 139104396091621)) (lf 3187075))) (node (node (node (lf 10134610055) (lf 963870386754863158) (lf 10134610055) (lf 10134610055)) (node (lf 12282405043) (lf 954858784151896110) (lf 12282405043) (lf 12282405043)) (node (lf 103367511405016791359471638) (lf 747682760227078164) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 9298262528114529304756) (lf 8707908128071660404772) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12013723795) (lf 783712102304301084) (lf 12013723795) (lf 12013723795)) (node (lf 136902151184567) (lf 9150548929844295155764) (lf 136902151184567) (lf 136902151184567)) (node (lf 16980386013) (lf 7231763262812585050120) (lf 16980386013) (lf 16980386013)) (lf 15973728446)) (node (node (lf 15101075613) (lf 98960878764062) (lf 15101075613) (lf 15101075613)) (node (lf 12953559225) (lf 8855392024062220468288) (lf 12953559225) (lf 12953559225)) (node (lf 7449927751) (lf 6493929530858903093260) (lf 7449927751) (lf 7449927751)) (lf 3359035)) (node (node (lf 15772016811) (lf 7896017206044386557996) (lf 15772016811) (lf 15772016811)) (node (lf 130305886822541) (lf 1135039055815114830) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194347) (lf 9002758786880050085908) (lf 16175194347) (lf 16175194347)) (lf 89620667236380)))) (node (node (node (node (lf 1138823) (lf 131952334995486) (lf 1138823) (lf 1138823)) (node (lf 8707655931444491223180) (lf 1116987273641525292) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 925775) (lf 639585915689353224) (lf 925775) (lf 925775)) (node (lf 132507192107185) (lf 9002749780780306956310) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 24740957888523) (lf 117658683621448) (lf 24740957888523) (lf 24740957888523)) (node (lf 134702859493557) (lf 8855401021365870575662) (lf 134702859493557) (lf 134702859493557)) (node (lf 8120901717) (lf 1062939682415673380) (lf 8120901717) (lf 8120901717)) (node (lf 66528440393833) (lf 7969885260326791331908) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3691175943) (lf 85767142047772) (lf 3691175943) (lf 3691175943)) (node (lf 1564827) (lf 1080963973643829302) (lf 1564827) (lf 1564827)) (node (lf 15101305049) (lf 6789194527430081380360) (lf 15101305049) (lf 15101305049)) (lf 3375377)) (node (node (lf 8412526040113556504708) (lf 1116998268757737502) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026937276495052932) (lf 131948912164936) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13282196222757368004680) (lf 6051198666989325418510) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3375445))) (node (node (node (lf 4630618117) (lf 1080958479508570156) (lf 4630618117) (lf 4630618117)) (node (lf 131403384938639) (lf 9298122878036193493036) (lf 131403384938639) (lf 131403384938639)) (node (lf 1744981) (lf 698139315498287116) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 9002902903167637831702) (lf 2007157) (lf 2007157))) (node (node (lf 918828892453707914) (lf 1008923977362178134) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 65424633159703) (lf 7822284277342989189172) (lf 65424633159703) (lf 65424633159703)) (node (lf 1007709) (lf 1098975076504469552) (lf 1007709) (lf 1007709)) (node (lf 113643491687329514818043960) (lf 9003056051943247773766) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 5973155861) (lf 1080949679992717340) (lf 5973155861) (lf 5973155861)) (node (lf 12953559221) (lf 8265105215404137693238) (lf 12953559221) (lf 12953559221)) (node (lf 1925283) (lf 8707754990291166740488) (lf 1925283) (lf 1925283)) (lf 3473695)) (node (node (lf 15637733541) (lf 117653516173342) (lf 15637733541) (lf 15637733541)) (node (lf 7047028807) (lf 1135039055815114824) (lf 7047028807) (lf 7047028807)) (node (lf 1071986469458493610) (lf 7305649321597894688782) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3211625))) (node (node (node (lf 1006706695) (lf 1135002774548742190) (lf 1006706695) (lf 1006706695)) (node (lf 106114751783085) (lf 8264961095818015064110) (lf 106114751783085) (lf 106114751783085)) (node (lf 134704470204565) (lf 792711602964226062) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104933028021) (lf 8781442902787499622436) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 122893) (lf 85767141703708) (lf 122893) (lf 122893)) (node (lf 66524279136309) (lf 9298077846437966217268) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810525) (lf 1062977065811017832) (lf 1810525) (lf 1810525)) (lf 2072701)) (node (node (lf 10478164998020038606868) (lf 1135001672419213342) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4228243487) (lf 1135012667535720512) (lf 4228243487) (lf 4228243487)) (node (lf 15638241477) (lf 7231763265011608305676) (lf 15638241477) (lf 15638241477)) (lf 3408175)) (node (node (lf 828759099600830600) (lf 1135030259721961502) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13758980235) (lf 1008922871206674510) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091565) (lf 7969885230639977381902) (lf 139104396091565) (lf 139104396091565)) (lf 3416479))) (node (node (node (lf 13355901063) (lf 1135007172595253302) (lf 13355901063) (lf 13355901063)) (node (lf 16308953267) (lf 1116988373153153070) (lf 16308953267) (lf 16308953267)) (node (lf 119311441649815) (lf 891797948303196180) (lf 119311441649815) (lf 119311441649815)) (node (lf 113038991888536552793096246) (lf 9076861025044543668262) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 3557007381) (lf 7084360458003596869660) (lf 3557007381) (lf 3557007381)) (node (lf 16711622837) (lf 9150666023434607001652) (lf 16711622837) (lf 16711622837)) (node (lf 14832803997) (lf 9002650693891923230728) (lf 14832803997) (lf 14832803997)) (lf 8389599297)) (node (node (lf 1835200) (lf 1008905279020367902) (lf 1835200) (lf 1835200)) (node (lf 565315) (lf 8855401031261475225664) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 6493992581253686394892) (lf 6912794663) (lf 6912794663)) (lf 3506491)) (node (node (lf 26941055082509) (lf 819749695013699628) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062970472097464460) (lf 8855446078252865290324) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175194287) (lf 7969822183543728963604) (lf 16175194287) (lf 16175194287)) (lf 1116982328255512604)))) (node (node (node (node (lf 1204363) (lf 878297596391964716) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 8855355984270085161004) (lf 1433647) (lf 1433647)) (node (lf 925773) (lf 738675560167014408) (lf 925773) (lf 925773)) (node (lf 1085498367919587504) (lf 8560081966206000955414) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5167751181) (lf 138549404860488) (lf 5167751181) (lf 5167751181)) (node (lf 134702322458773) (lf 9150593962542034059310) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709622509781) (lf 1044926383417786406) (lf 123709622509781) (lf 123709622509781)) (node (lf 8121147449) (lf 9076689904751377694788) (lf 8121147449) (lf 8121147449))) (node (node (lf 117657878806662) (lf 1080949679992668188) (lf 117657878806662) (lf 117657878806662)) (node (lf 855787295240175770) (lf 7896125297933001785398) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 106994141370981130044981282) (lf 8707655911099364409352) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408153)) (node (node (lf 10847144912193109418018) (lf 116553870278686) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 98531217821732469624815622) (lf 1008922871206674504) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175145191) (lf 6124994650483552600078) (lf 16175145191) (lf 16175145191)) (lf 3359063))) (node (node (node (lf 9463472261) (lf 819750800632234030) (lf 9463472261) (lf 9463472261)) (node (lf 8781505959783715651726) (lf 9150666019036560490540) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 64327135043605) (lf 828747552983023628) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528305913909) (lf 9003056025554968707094) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3154370575) (lf 1080987066810892384) (lf 3154370575) (lf 3154370575)) (node (lf 101717107859607) (lf 918833285130944564) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608356753915930) (lf 1098979474550980664) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905775456473) (lf 9003056061838852423768) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1261056277933637652) (lf 8855392004271011168284) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 12685058221) (lf 8855446061760190873654) (lf 12685058221) (lf 12685058221)) (node (lf 1876069) (lf 8707836055084459556872) (lf 1876069) (lf 1876069)) (lf 3195173)) (node (node (lf 12416508041) (lf 138546787237918) (lf 12416508041) (lf 12416508041)) (node (lf 57729259986953) (lf 1117004865827618892) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129722466349) (lf 8781388847497343172622) (lf 62129722466349) (lf 62129722466349)) (lf 3285391))) (node (node (node (lf 2617368583) (lf 98966985834548) (lf 2617368583) (lf 2617368583)) (node (lf 132504104607919) (lf 864786790799114286) (lf 132504104607919) (lf 132504104607919)) (node (lf 9002984002601856041108) (lf 891797947900542990) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664461525) (lf 8560118002699601379364) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3288440841) (lf 774704902646890524) (lf 3288440841) (lf 3288440841)) (node (lf 4362543157) (lf 1116991671688085556) (lf 4362543157) (lf 4362543157)) (node (lf 6241820749) (lf 1108015258960576620) (lf 6241820749) (lf 6241820749)) (lf 139104597410012)) (node (node (lf 12684861581) (lf 918829986595848222) (lf 12684861581) (lf 12684861581)) (node (lf 12819292335) (lf 9150503900445091135552) (lf 12819292335) (lf 12819292335)) (node (lf 16443547845) (lf 9002650696090946486284) (lf 16443547845) (lf 16443547845)) (lf 3375413)) (node (node (lf 1044936280432230536) (lf 783720897994670124) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 5167947789) (lf 1008923970718318670) (lf 5167947789) (lf 5167947789)) (node (lf 130307497500845) (lf 9076861011850404134926) (lf 130307497500845) (lf 130307497500845)) (lf 3383707))) (node (node (node (lf 73733) (lf 105564055650368) (lf 73733) (lf 73733)) (node (lf 31339638464533) (lf 8265060175009817395246) (lf 31339638464533) (lf 31339638464533)) (node (lf 8191327264458147414166) (lf 747682760361295894) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130775) (lf 7969876242132420296752) (lf 16712130775) (lf 16712130775))) (node (node (lf 99516339626117) (lf 7896017197248293535772) (lf 99516339626117) (lf 99516339626117)) (node (lf 499763) (lf 864791189248278582) (lf 499763) (lf 499763)) (node (lf 1826911) (lf 7231790284410349322248) (lf 1826911) (lf 1826911)) (lf 8121098337)) (node (node (lf 1351843) (lf 100060390408222) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 9298167925027583557696) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 9002749775282748817420) (lf 15638257831) (lf 15638257831)) (lf 3440961)) (node (node (lf 90671650296583557193433100) (lf 8855256905078282829868) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7449731143) (lf 9298276022413756923988) (lf 7449731143) (lf 7449731143)) (node (lf 1974385) (lf 8707745989688981749780) (lf 1974385) (lf 1974385)) (lf 95668450738206)))) (node (node (node (node (lf 1597587) (lf 94568939323436) (lf 1597587) (lf 1597587)) (node (lf 61026184060967) (lf 1008900880974069804) (lf 61026184060967) (lf 61026184060967)) (node (lf 1728595) (lf 882790748243132424) (lf 1728595) (lf 1728595)) (node (lf 7986913395) (lf 7969822184643240591382) (lf 7986913395) (lf 7986913395))) (node (node (lf 112711552835723) (lf 1080976073842098252) (lf 112711552835723) (lf 112711552835723)) (node (lf 9002839869819446395028) (lf 9298276001523035996206) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1117015867454570708) (lf 828759098861748272) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 8121131097) (lf 8707908145663846449220) (lf 8121131097) (lf 8121131097))) (node (node (lf 1543675913) (lf 7822338307344378200092) (lf 1543675913) (lf 1543675913)) (node (lf 4362575901) (lf 9298077847537477845046) (lf 4362575901) (lf 4362575901)) (node (lf 1876163) (lf 8707691939896383438856) (lf 1876163) (lf 1876163)) (lf 3391773)) (node (node (lf 11745419399) (lf 136347495497758) (lf 11745419399) (lf 11745419399)) (node (lf 126457193447558) (lf 1008923970718318664) (lf 126457193447558) (lf 126457193447558)) (node (lf 16712081641) (lf 7969669057857863204878) (lf 16712081641) (lf 16712081641)) (lf 3391835))) (node (node (node (lf 10000375941) (lf 95668451000366) (lf 10000375941) (lf 10000375941)) (node (lf 35737416622125) (lf 810743595673223214) (lf 35737416622125) (lf 35737416622125)) (node (lf 134704470319301) (lf 1044920335097200652) (lf 134704470319301) (lf 134704470319301)) (node (lf 112434676557187076642734132) (lf 7231871364596804927524) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 95667109314694) (lf 1135030262339436640) (lf 95667109314694) (lf 95667109314694)) (node (lf 7010591510958326464662) (lf 1008905279020531764) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810587) (lf 1044942876092203076) (lf 1810587) (lf 1810587)) (node (lf 136904835801273) (lf 9076861061328427384936) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 253979) (lf 9298239962830412316700) (lf 253979) (lf 253979)) (node (lf 16980091053) (lf 9298239977124063477814) (lf 16980091053) (lf 16980091053)) (node (lf 7047258149) (lf 9076842994153359736840) (lf 7047258149) (lf 7047258149)) (lf 3162407)) (node (node (lf 11879620745) (lf 1117009263874179102) (lf 11879620745) (lf 11879620745)) (node (lf 57730333745221) (lf 8855401037858544992332) (lf 57730333745221) (lf 57730333745221)) (node (lf 132507057873069) (lf 7969786151448175050766) (lf 132507057873069) (lf 132507057873069)) (lf 3252619))) (node (node (node (lf 9597689991) (lf 1135006073083625524) (lf 9597689991) (lf 9597689991)) (node (lf 16174817457) (lf 8855301942174068244526) (lf 16174817457) (lf 16174817457)) (node (lf 65426915254343) (lf 1098963530759962638) (lf 65426915254343) (lf 65426915254343)) (node (lf 9298276040563618513108) (lf 7969885242734605287460) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1225005487863463944) (lf 9150359765465805717532) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 106115288719541) (lf 9150539922645040398388) (lf 106115288719541) (lf 106115288719541)) (node (lf 6241755165) (lf 7969624018563054534664) (lf 6241755165) (lf 6241755165)) (lf 1139544861982818492)) (node (node (lf 10551960965571011592206) (lf 1008901980485435422) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362543153) (lf 1080969471202017344) (lf 4362543153) (lf 4362543153)) (node (lf 7449944167) (lf 6789068428839538032652) (lf 7449944167) (lf 7449944167)) (lf 3506485)) (node (node (lf 11745468587) (lf 810742495758942252) (lf 11745468587) (lf 11745468587)) (node (lf 112713566560397) (lf 1080987063388209230) (lf 112713566560397) (lf 112713566560397)) (node (lf 8855504637150434525356) (lf 6125057704176870785044) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 878296495806578716))) (node (node (node (lf 11476770955) (lf 1008913531800387648) (lf 11476770955) (lf 11476770955)) (node (lf 93089501971846011145191444) (lf 963865983540903982) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1777753) (lf 972862741730230294) (lf 1777753) (lf 1777753)) (node (lf 16577880279) (lf 7305793459875714990136) (lf 16577880279) (lf 16577880279))) (node (node (lf 954848892909928580) (lf 819740898920677404) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 417835) (lf 8855301946572114755638) (lf 417835) (lf 417835)) (node (lf 6375989279) (lf 7231799291609604079624) (lf 6375989279) (lf 6375989279)) (lf 1729450434685173856)) (node (node (lf 1351717) (lf 1008906378532012062) (lf 1351717) (lf 1351717)) (node (lf 97926681115943860034904130) (lf 112155421147208) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16577781959) (lf 9002839847275296391180) (lf 16577781959) (lf 16577781959)) (lf 3178821)) (node (node (lf 130303739125925) (lf 864785691690139692) (lf 130303739125925) (lf 130303739125925)) (node (lf 5302231113) (lf 9150666042126304673878) (lf 5302231113) (lf 5302231113)) (node (lf 62129722695729) (lf 8707908119275567382548) (lf 62129722695729) (lf 62129722695729)) (lf 10939334686))))) (node (node (node (node (node (lf 1204357) (lf 123156241842206) (lf 1204357) (lf 1204357)) (node (lf 130303739076749) (lf 963864884029227052) (lf 130303739076749) (lf 130303739076749)) (node (lf 647241) (lf 9298276029010826690656) (lf 647241) (lf 647241)) (node (lf 7584161841) (lf 6789140491931134230550) (lf 7584161841) (lf 7584161841))) (node (node (lf 1155085) (lf 10939383880) (lf 1155085) (lf 1155085)) (node (lf 99517816152213) (lf 8265096203806836424750) (lf 99517816152213) (lf 99517816152213)) (node (lf 8120901719) (lf 747687708499165220) (lf 8120901719) (lf 8120901719)) (node (lf 9150697582724241866934) (lf 8560262128882793775160) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 2080563219) (lf 7822284264148849655836) (lf 2080563219) (lf 2080563219)) (node (lf 1548443) (lf 954863182198407222) (lf 1548443) (lf 1548443)) (node (lf 794717) (lf 7305649318299359805448) (lf 794717) (lf 794717)) (lf 3514795)) (node (node (lf 11611185285) (lf 105558351282206) (lf 11611185285) (lf 11611185285)) (node (lf 1026937276964839618) (lf 116553870327880) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 66528037642313) (lf 8707908114877520871436) (lf 66528037642313) (lf 66528037642313)) (lf 3211591))) (node (node (node (lf 2483101701) (lf 963864889196724268) (lf 2483101701) (lf 2483101701)) (node (lf 91277957943850287122169870) (lf 8855392013067104190508) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430134419) (lf 1071941932593037320) (lf 14430134419) (lf 14430134419)) (node (lf 16577880243) (lf 7969885235038023893014) (lf 16577880243) (lf 16577880243))) (node (node (lf 774704907278172292) (lf 138549404860494) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 31339772698647) (lf 9150404814656219037748) (lf 31339772698647) (lf 31339772698647)) (node (lf 136354476007636) (lf 1044931880975925296) (lf 136354476007636) (lf 136354476007636)) (node (lf 8121032761) (lf 8707836089169320017990) (lf 8121032761) (lf 8121032761))) (node (node (lf 5973155863) (lf 9298077833243826683932) (lf 5973155863) (lf 5973155863)) (node (lf 4094009373) (lf 1135007169977630774) (lf 4094009373) (lf 4094009373)) (node (lf 1892515) (lf 8707745983091911983112) (lf 1892515) (lf 1892515)) (lf 3359007)) (node (node (lf 11879637157) (lf 1080976068271767582) (lf 11879637157) (lf 11879637157)) (node (lf 57729259987013) (lf 1117015860944044104) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726059) (lf 6493992582353198022670) (lf 15906726059) (lf 15906726059)) (lf 3162467))) (node (node (node (lf 13221798021) (lf 1008913530592428078) (lf 13221798021) (lf 13221798021)) (node (lf 7583703085) (lf 7527091332868290822190) (lf 7583703085) (lf 7583703085)) (node (lf 134704738771093) (lf 698140415144149006) (lf 134704738771093) (lf 134704738771093)) (node (lf 134706483601589) (lf 7969786163542802956324) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 95667109314694) (lf 783712100156686364) (lf 95667109314694) (lf 95667109314694)) (node (lf 1515577) (lf 7896125296833490157620) (lf 1515577) (lf 1515577)) (node (lf 1728667) (lf 1062958374113345606) (lf 1728667) (lf 1728667)) (lf 1121530463204868280)) (node (node (lf 1286173) (lf 1008900880973791262) (lf 1286173) (lf 1286173)) (node (lf 4362592287) (lf 1008911876090298432) (lf 4362592287) (lf 4362592287)) (node (lf 6778560549) (lf 6051171644292049518604) (lf 6778560549) (lf 6778560549)) (lf 3391789)) (node (node (lf 15637881009) (lf 1135024762163740702) (lf 15637881009) (lf 15637881009)) (node (lf 57730333745161) (lf 9150666036628746534988) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507057823949) (lf 7305793436785970806798) (lf 132507057823949) (lf 132507057823949)) (lf 3219847))) (node (node (node (lf 11208351879) (lf 1008913531129298998) (lf 11208351879) (lf 11208351879)) (node (lf 12148170899) (lf 963865983540854830) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215052822) (lf 792718756500865044) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9298276040562678857908) (lf 9076861023945032040484) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14161436819) (lf 8264925057125391384604) (lf 14161436819) (lf 14161436819)) (node (lf 16711622839) (lf 9298122882434240004148) (lf 16711622839) (lf 16711622839)) (node (lf 15101304989) (lf 7305550239107557474312) (lf 15101304989) (lf 15101304989)) (lf 135255903944894)) (node (node (lf 1573020) (lf 98961281417246) (lf 1573020) (lf 1573020)) (node (lf 12953559217) (lf 9150539929242110165056) (lf 12953559217) (lf 12953559217)) (node (lf 7449927719) (lf 7231799293808627335180) (lf 7449927719) (lf 7449927719)) (lf 3391803)) (node (node (lf 8633859947400709554314) (lf 8264952087519248678956) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1062970472097464516) (lf 1135043453861691470) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507192090799) (lf 6789194534027151147028) (lf 132507192090799) (lf 132507192090799)) (lf 918841536836894748)))) (node (node (node (node (lf 1204359) (lf 136350381572126) (lf 1204359) (lf 1204359)) (node (lf 8707709976289488486540) (lf 1135001672419442732) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 630857) (lf 698136016694919176) (lf 630857) (lf 630857)) (node (lf 132507192074417) (lf 7969741119849947774998) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3020005381) (lf 123158389325896) (lf 3020005381) (lf 3020005381)) (node (lf 134702591025317) (lf 9150548926545760272430) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510288969) (lf 792724804284579878) (lf 6510288969) (lf 6510288969)) (node (lf 66528440393817) (lf 8560181070686570725444) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 5838921751) (lf 954848888547246108) (lf 5838921751) (lf 5838921751)) (node (lf 1466539) (lf 1116992771199664182) (lf 1466539) (lf 1466539)) (node (lf 123709958095064) (lf 7231916385199915925512) (lf 123709958095064) (lf 123709958095064)) (lf 3408145)) (node (node (lf 1368103) (lf 1135012667535654942) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 136347495546952) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13282196226605860044872) (lf 7305577264003856629774) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3391829))) (node (node (node (lf 2483200005) (lf 1116987276527599660) (lf 2483200005) (lf 2483200005)) (node (lf 7010555477762724118670) (lf 8855446056262632734764) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 46734814781461) (lf 738675560435449868) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727329415253) (lf 8560262110191096102934) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 7527046286980775231620) (lf 1080981569252753494) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93694038668630720082395158) (lf 8265006135112823734324) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778323) (lf 1107982275759226928) (lf 778323) (lf 778323)) (node (lf 136905775554793) (lf 9076843028238220197958) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5973155849) (lf 1116978477548552220) (lf 5973155849) (lf 5973155849)) (node (lf 12953559213) (lf 8855401025763917086774) (lf 12953559213) (lf 12953559213)) (node (lf 1990851) (lf 9002902895471056437256) (lf 1990851) (lf 1990851)) (lf 3490079)) (node (node (lf 12416589991) (lf 123151745400862) (lf 12416589991) (lf 12416589991)) (node (lf 4899528713) (lf 1135043453861691464) (lf 4899528713) (lf 4899528713)) (node (lf 1941613) (lf 7969732108252646506510) (lf 1941613) (lf 1941613)) (lf 3228009))) (node (node (node (lf 2617319431) (lf 1135014320159031342) (lf 2617319431) (lf 2617319431)) (node (lf 132503030849709) (lf 8855256906177794457646) (lf 132503030849709) (lf 132503030849709)) (node (lf 9003002018649834406084) (lf 792718756098211854) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905641205973) (lf 9002803831672416895012) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3288457225) (lf 963856087935860764) (lf 3288457225) (lf 3288457225)) (node (lf 4362543159) (lf 954862082686828596) (lf 4362543159) (lf 4362543159)) (node (lf 6510321741) (lf 1071986464089030764) (lf 6510321741) (lf 6510321741)) (lf 8389566573)) (node (node (lf 10478164998020038606860) (lf 810743593928343582) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953575607) (lf 918839882334961728) (lf 12953575607) (lf 12953575607)) (node (lf 16443613413) (lf 7969633027961332547596) (lf 16443613413) (lf 16443613413)) (lf 3457327)) (node (node (lf 1044936280432230564) (lf 1117024657037197342) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1053954476615417994) (lf 1080980466318344270) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132507057627309) (lf 8560181040999756775438) (lf 132507057627309) (lf 132507057627309)) (lf 3441021))) (node (node (node (lf 13356032135) (lf 105564055601216) (lf 13356032135) (lf 13356032135)) (node (lf 16308920467) (lf 1135002771931070510) (lf 16308920467) (lf 16308920467)) (node (lf 135804250415255) (lf 972862741596012564) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130803) (lf 8707691961886615994416) (lf 16712130803) (lf 16712130803))) (node (node (lf 5704491029) (lf 810733699665920028) (lf 5704491029) (lf 5704491029)) (node (lf 16711688377) (lf 9298239976024551850036) (lf 16711688377) (lf 16711688377)) (node (lf 16980353229) (lf 5534689829625983565832) (lf 16980353229) (lf 16980353229)) (lf 8389533793)) (node (node (lf 15033958556) (lf 1116991671687872542) (lf 15033958556) (lf 15033958556)) (node (lf 581699) (lf 9298122889031309770816) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 6789140486433576091660) (lf 16040927463) (lf 16040927463)) (lf 3350935)) (node (node (lf 59926672416805) (lf 7527091331768779194412) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854107422429315212) (lf 9150593983432754987092) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943791) (lf 9002839851673342902292) (lf 16040943791) (lf 16040943791)) (lf 1134996726765027356)))) (node (node (node (node (lf 1335435) (lf 810742501865848876) (lf 1335435) (lf 1335435)) (node (lf 26941189349415) (lf 9150503889449974857772) (lf 26941189349415) (lf 26941189349415)) (node (lf 794697) (lf 747682759421771784) (lf 794697) (lf 794697)) (node (lf 132507124990128) (lf 9002803823975835500566) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 42334217805837) (lf 112163272900684) (lf 42334217805837) (lf 42334217805837)) (node (lf 6936804533563976614036) (lf 9298167915131978907694) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 136903762043093) (lf 1062940781927301158) (lf 136903762043093) (lf 136903762043093)) (node (lf 66528440295513) (lf 8560262135479863541828) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 117659959222418) (lf 1116978477548503068) (lf 117659959222418) (lf 117659959222418)) (node (lf 1548349) (lf 8265060179407863906358) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 7231952413996934955016) (lf 1892581) (lf 1892581)) (lf 3424537)) (node (node (lf 10847144907794593103878) (lf 117653516124190) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217821735768159698950) (lf 1080980466318344264) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136905372803301) (lf 6493929531958414721038) (lf 136905372803301) (lf 136905372803301)) (lf 3408215))) (node (node (node (lf 10000343173) (lf 864786796906020910) (lf 10000343173) (lf 10000343173)) (node (lf 8781505959783715618958) (lf 9298239971626505338924) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 102762974726248130400632852) (lf 882790748511567884) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329169461) (lf 9076861016248450646038) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5301854223) (lf 1080987068958376032) (lf 5301854223) (lf 5301854223)) (node (lf 135802102669463) (lf 98961281581108) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827037) (lf 1107986673805738040) (lf 1827037) (lf 1827037)) (node (lf 136905775325369) (lf 9076843038133824847960) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1261056277933637640) (lf 9150539909450900865052) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 12685058205) (lf 9150593966940080570422) (lf 12685058205) (lf 12685058205)) (node (lf 7315726437) (lf 9002983960264349253640) (lf 7315726437) (lf 7315726437)) (lf 3260709)) (node (node (lf 15637880999) (lf 963886874261880862) (lf 15637880999) (lf 15637880999)) (node (lf 5973286981) (lf 1135019264605536332) (lf 5973286981) (lf 5973286981)) (node (lf 68726792233005) (lf 9002749776382260445198) (lf 68726792233005) (lf 68726792233005)) (lf 3482023))) (node (node (node (lf 4764852231) (lf 1008913530995081268) (lf 4764852231) (lf 4764852231)) (node (lf 12953460909) (lf 864786791201767470) (lf 12953460909) (lf 12953460909)) (node (lf 9003002017000365523092) (lf 1044920335231418382) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664461493) (lf 7305793448880598712356) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 106505) (lf 7527046286976412385308) (lf 106505) (lf 106505)) (node (lf 66524816023605) (lf 1135006070466002996) (lf 66524816023605) (lf 66524816023605)) (node (lf 8389369941) (lf 5239505895649074839560) (lf 8389369941) (lf 8389369941)) (lf 139104597409980)) (node (node (lf 14832345229) (lf 95662746484766) (lf 14832345229) (lf 14832345229)) (node (lf 1564855) (lf 954868679756595264) (lf 1564855) (lf 1564855)) (node (lf 16443547813) (lf 6051198665889813790732) (lf 16443547813) (lf 16443547813)) (lf 3391797)) (node (node (lf 1044936280432214152) (lf 783720898397323308) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 7315496973) (lf 1080981565829988430) (lf 7315496973) (lf 7315496973)) (node (lf 139104127393965) (lf 6789077440436839301140) (lf 139104127393965) (lf 139104127393965)) (lf 3244417))) (node (node (node (lf 598025) (lf 954868685058244672) (lf 598025) (lf 598025)) (node (lf 64325255864357) (lf 8855355985369596788782) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076770979996205891734) (lf 792718756635082774) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712130743) (lf 8560172052492199690288) (lf 16712130743) (lf 16712130743))) (node (node (lf 117108525670533) (lf 8264952078723155656732) (lf 117108525670533) (lf 117108525670533)) (node (lf 499755) (lf 7822284278442500816950) (lf 499755) (lf 499755)) (node (lf 6510338079) (lf 7305577260705321746440) (lf 6510338079) (lf 6510338079)) (lf 8121098305)) (node (node (lf 1368227) (lf 918834384642424862) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 9150666030031676768320) (lf 1728707) (lf 1728707)) (node (lf 16577847527) (lf 6789194529629104635916) (lf 16577847527) (lf 16577847527)) (lf 3473729)) (node (node (lf 90673421238059478307651620) (lf 9150404810258172526636) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5302181903) (lf 8855446079352376918102) (lf 5302181903) (lf 5302181903)) (node (lf 7584211049) (lf 9002893894868871446548) (lf 7584211049) (lf 7584211049)) (lf 98966985670686)))) (node (node (node (node (lf 7158066364012550996100) (lf 918828892922937388) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 25841409253391) (lf 1080958476085739564) (lf 25841409253391) (lf 25841409253391)) (node (lf 5839167571) (lf 891797947497889800) (lf 5839167571) (lf 5839167571)) (node (lf 16577896691) (lf 7305793441184017317910) (lf 16577896691) (lf 16577896691))) (node (node (lf 95118293049477) (lf 123156241842254) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002857884217955877012) (lf 7084369478396991160372) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123159866687700) (lf 828759096714264624) (lf 123159866687700) (lf 123159866687700)) (node (lf 8121131065) (lf 9003056050843736145988) (lf 8121131065) (lf 8121131065))) (node (node (lf 3825393685) (lf 7896125283639350624284) (lf 3825393685) (lf 3825393685)) (node (lf 8389140541) (lf 963870381587415094) (lf 8389140541) (lf 8389140541)) (node (lf 1876131) (lf 9002839845076273135624) (lf 1876131) (lf 1876131)) (lf 3440925)) (node (node (lf 15503581351) (lf 138546787188766) (lf 15503581351) (lf 15503581351)) (node (lf 1035945575395639430) (lf 1080981565829988424) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1117024664621465828) (lf 8707538820807587446798) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3440987))) (node (node (node (lf 11074117765) (lf 107214061289518) (lf 11074117765) (lf 11074117765)) (node (lf 3288719405) (lf 7896017207143898185774) (lf 3288719405) (lf 3288719405)) (node (lf 117112149942421) (lf 1062934733606715404) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104933028083) (lf 7305658340891777351716) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9597698182) (lf 1135030264486920288) (lf 9597698182) (lf 9597698182)) (node (lf 9076653869361651925158) (lf 1080962874132201524) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827027) (lf 1062957274601717828) (lf 1827027) (lf 1827027)) (node (lf 1121531563521933528) (lf 9076897090125446414440) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 221203) (lf 9298275991627431346204) (lf 221203) (lf 221203)) (node (lf 16980091037) (lf 9298276005921082507318) (lf 16980091037) (lf 16980091037)) (node (lf 7852630117) (lf 8781713103371979554824) (lf 7852630117) (lf 7852630117)) (lf 3211559)) (node (node (lf 12416491657) (lf 1135023662652096542) (lf 12416491657) (lf 12416491657)) (node (lf 57729259970569) (lf 9150548943038434689100) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127639757) (lf 8560081961807954444302) (lf 139104127639757) (lf 139104127639757)) (lf 3342711))) (node (node (node (lf 10134560903) (lf 864791194952532022) (lf 10134560903) (lf 10134560903)) (node (lf 1080969475564880044) (lf 9150449847353957941294) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 48934106488855) (lf 1107970730014720014) (lf 48934106488855) (lf 48934106488855)) (node (lf 9298276040563618513076) (lf 8560181053094384680996) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10134659219) (lf 6715398554930970476572) (lf 10134659219) (lf 10134659219)) (node (lf 12416639157) (lf 9298113875234985246772) (lf 12416639157) (lf 12416639157)) (node (lf 8389369885) (lf 8707493781512778776584) (lf 8389369885) (lf 8389369885)) (lf 16510730462)) (node (node (lf 10551960982613777399830) (lf 1080959575597105182) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11806208975238779568176) (lf 1116998268757852224) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7986815079) (lf 7231790286609372577804) (lf 7986815079) (lf 7986815079)) (lf 3359031)) (node (node (lf 11611234443) (lf 7527082324569524437036) (lf 11611234443) (lf 11611234443)) (node (lf 130305886871693) (lf 1117015860944044110) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298226494919463764140) (lf 6493992585651732906004) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 810737553593761820))) (node (node (node (lf 13624254603) (lf 1080969474624847936) (lf 13624254603) (lf 13624254603)) (node (lf 93091568025198314593337364) (lf 1008901980485697582) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526426882133) (lf 1044920335768289302) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577880247) (lf 7969876246530466807864) (lf 16577880247) (lf 16577880247))) (node (node (lf 954862087519248530) (lf 819740899323330588) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 94905178124558540946620442) (lf 9150449851752004452406) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101321431) (lf 7305586267904576503816) (lf 15101321431) (lf 15101321431)) (lf 3187075)) (node (node (lf 10773348923200854310916) (lf 1080963973643681822) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 97926681079912863791333380) (lf 954875276826345544) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781927) (lf 7305793435686459179020) (lf 16577781927) (lf 16577781927)) (lf 3195205)) (node (node (lf 130303739125901) (lf 7896071249239915102252) (lf 130303739125901) (lf 130303739125901)) (node (lf 6510207053) (lf 9298239994716249522262) (lf 6510207053) (lf 6510207053)) (node (lf 925805) (lf 9076861015148939018260) (lf 925805) (lf 925805)) (lf 10939383838))))))
set_option maxRecDepth 524288 in
private def p23508 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3e42145c55105151dbe13981008e871dbc3a1473d82e60dbc39e878503323f441ca47c7806e3d823e2c0370f33018403c477f807610ce02e8078885f0014060439382e608742fc8f72870315dc2d1853286ff00c41b787ad0f561f1c3e2877f0f0a0dfc1c08395072610cc21784f9079212d43cc84629ee33dc42c64fad9f62162a7cfc57d1f3d1e3e3e6878e9dcb0db429d8fac88973b941af443f889610fa289c55f0a253fde1b683809fdb1aec7fb4fc182e606621f1c1730ac60f8a3d8c33906291e7e0b98fed04423f02289c7b10f7e144a350c5390d423e4223cc17308f11e663cc87c30f3d3ffe2b18fc49ffb14ec2ae85f90b153f860368fe09ff70d6c0b34ff986b605b27fbc44309453fd62a68fca9fe700ec03c4fcb888a3f2a3b2c7d50eca0bfa7f8c6cf14313f160b98fc49fdf029407e4fed8aca0fec3da4feb854e3f2222cc67b0581115622a84b908b13fa601b8078871b0dc41c64fe78a3217ca7f2c03500f10f8e153819885170dc41f1428585160a1418a4fe382a6059a7f0c5731e093f7e2928527003d0e7e1b782ad073e3f247dacfb50f113f761b9854907c701041f2838a87bb0f8c1ee84ca88930dcc2b884489fb7054c01e80a89fb30ccc36b4fd78cde14ca0fdc03d02a601f40fd80a69fab168c2f94fd38c1615bc2f94fd188b60a8c08c4fcf86b21b927e5c3711f953f3638e87288ad705cc2b582ad03313f2e022838c9f9305cc2b681989f8f0dc42a6838c9f8b086c0cb4fc3842a031a7e0c7891f6a065a058c153007a02c22b4c5690e853efe00180130aaa110c1c64fbd82a6000c007844501f93eee78387869f73111c14881009f6f1a1c2bb8f4c9f6b1e8c3a04fb389820f9a7d8cf670f5511e610e819688ef11dc25f84789f5f01bc78a4fad88620e027d5c55508863db23a9c3710ea515a63b787b10b110e7e2b4846107290b0e2be8063073d0b06160830905853d660b88f589f4705cc7d14fa982e60aa40cc8f710b1d3e9e003800302253e9600181149f47158c02c81989f43187c359868687330dcc1cc439d80d20e72150c6750cee045a14ec2a106060a727cfc46b07313e7618f8319063627aa7cdc4b702370d5c37141178236003c08b4f998cee3cd27cbc0df01f5199e31b8633126d1986333851b0cc13e563e887498f6e1d227c9c6330c6a2da27c8c5610b193e3e0ed8226887f10fc2654f8d80f6029a7c5c61f0cbd3e261aa82bc9f0f037c08a4f858aa23bd20bfc171005607cc0bf4f8380f602f27c0c07b01553d2e1a88f4a8ec71f0c3b14f7f828a05040544423884618aa3dcc7c70f713df603d80be83bf05e40ef801e9ef7004429947bb8ada1ed61b783928e6f1cdc3da87ba9ef3099418a4f77808a03f27bac1770af614ca7b9c58b032e3dc606287aa9edf077411747918f861e427b6c37100760e327b5cbf708162f5a3e0c2d305b62bca382c7050f813da61b6837e9ecf1f143c24f65897a13241f44f6382e205fa7b0c05f00f13d7e11785f29ebb0db429d83b906fd3d6e2f981dd0629188631084ca9eb309d429e802f03013d5e32c86d88163037c07e40ad815a001405846858a061a143714f55827a0d2c084815e9ea704f41a680bb02c13d461a986558cde1b8a321c6550c8614ca7a7c3530a021b8c2bb833309ca1b6c2d181029e9b14047a44f4b83ba093411a4f4986a61b927a3c4fb027a042c0ae8f4588c63c0c3954f4389de1b6a081c6d90db6187c2a7853281ff03fc00381029e8301141c44f3f802a003c05f4f3d8b520f3a1d0c06d07411c5e33786e3097e18aa238c7c30e2d0e861b984710afa0e8279dc3590dcd3ce62a683869e6f14f40bf4f0586e63c1279ac3570dc11126235839e887b10f422484ca9e670cc40b445138cda144c2c64f3182da139c0b34f2f84da0c52274c4e907d93cb61b98573073d3cae13282be9e531f143d54ec78282132a46ecec7124a025446e439b86e60e6a793c37102ea011c00f4f258aa20f841c34f2398b6132a790c7350f591e063d187808e6b1f1c39a439b88da0e6a78fc5731e353c16236839e8e77038418a47038e061cea042c14501091c9e78287269e3b0dcc1cd4f1b86e60e722c0c5790b0208c278ac3731e293c6677b8c4e9e2f0d441b54f158b020e720d2c17703493c4e319865f1ce13c4606f81129e1f051c0b44f0d86e60e82785c3730b020e82784c61f0cb91f5e27183e88f7b1ef43eb4f078f8e1dfa3cac7d50f291d1e3e687469e0b1f543e44f038e0a1e62780c25106d53bfe3c087a30e713bf61978ee89df71d643e1871e9df31dfc3e387ac9def051405f4ef58b46176a779c1dd04613bc62b8859e9ddf07742ea818904153bb6162830f04713bae0bc817b06293ba60ee820e9dcf09241228a0a9dcb1dcc38ec7cd0e393b8e0c2833504111d5e3e687569dc30dd41bb84ca9dbf107c2314edd85063b5a76dc5b303f13b6618f831d12313b5e0ee833506293b5609d84df02991c2e385879508c53b4e1a2834314893b4611382fd05611e9e13182b08ea715541c640c58f8a1cf2061c0c3001a0312384c7090ea51bfe37f87a70a291d3e3db874e8e971f543a54ecf8842114a3e5c7cd0f953b3602e80be9d971dc4764c7d50e4d1cbe3d2872e8e470cd410547078e0e1c8a387c71d0f9a1c3a763c0910126285a762c3cb07cd) (q (ReplayFast.packedGroup 6 0x1ed26c9c63f0a6507fe0ff85a70f99363613282969ae709b42114d7183ca14ca226c44d071d35ae2d587cd80fa079a3e1c50508363daa3dbc35706291ece28281688f4326b40848b1e8d47139436a46a180be3e1a34cc291089d14fe02a8de28a6f054c07f45118d4e0662161c2c30a2201840d88da71fca03646a34511858606e480d853f0586144402980611e1606d40d8853707ee034c72081271c92390472385611fca1ed46b687871ece3c1c3d585691c863eac72785390d4616322b4c02d1e6d14460d887b6858714fc80d82c30a2240846d68da50ada364c02c81cb073e36a46dc87a10e821e241ca845f1b5e1ad4251811f021636342238db70d3e2672288c2c30a7e406c28881cb0ad20fdc72d869901a638e234cc0571dca39647204569a04214de0698e448a230724161436d86da265c0848b0886db043c08589748587144480d8d931b4a14fc6d882c31b4e181c8118dad073e36e42b18059039e14dc06c84031a8e00d403c800f06da117c09083951b1a3d9c0a980fb0f560a442b4436d9b5e1adc7f684a31b5610b429d90111df20db22b4c6a11b6d14de30390231b5a158c3dd80d91ece351c3d590110b1636ac29b828b1b650b0e2888db1203614fc6c98da5058636b42b18059038a36a41f18e590e8203143c487ab072a117c6d7811f1b1a00dc20690110b1636ac29a844507190b0e02c80630586403c6dc8db50bee1a640e28da88a23408c29f901b0a2215a41fb87c3202d15a62b48053039e034c7248e451c7215843cf8f4f20120e7c72682a31ece39443d585771f42393c29c86030b1515a670483f71cc51446811853f2036071428880530ad20fdc72f8e3f1ca6158c1f180c50f5603342068e611ae115a60e2853f0ad200d403c800d1712042c4cb810f0b1e054c3d98f4f0f9a38ea3d9ce53023e37822c7c16704ae029a2b4c0cd1ad635c472c8d6e8a2307147048e0b1c06381c1fb90091e9e3d9c3d582d30c06144229fc53f0ad236940308f0b037240322b4d01b0a7e364c2c78569204240647fa8d8d0396047c6d44569a01a36c47da80630586403c2b18fab1b7236d46db82ad0d1a17dc29c85691f4514fe29f81b90f651ee601d863d8a9a0e2a29fc7b32046163c80d81c903961edc6b980cd01a635b47208e4507461e84721873f1f5615347fa828b0f72393c7b68ddf1c961a7c21682790a7e1b3c31e4d73839638fc71d83a31c7a3fd43e6c11f1bb91ede0698e048f67408c3d981c501a63faa3d9d0230b1e3bbc01d901b00f203343d98e55203e3bbc7de811f0f6d1ece6b983ad1ae1163e2c78fa91b5e40841d58dac8b1f163c3d981c901a61f32796c78902160e5a2c7c58f0076401272dc0571cb6380a731ce0300aa382472dcee51c0939661538f4e8f9b391c1d58e448b2312fc287458f8f9a018c7968e5b1cb20ee473145118b2214442c75025889a1d4a811c0631e391ea64ce8ba102222c3a34cc6990f5140860318f2c879b14042874085879a021280fce0b075a3822776c3551dd940767e080010e81406e02f8f61000e045280ccdad074636aa80bc0d3019a35b26b5c0d3019a35b40d88d6aa02b3be48084eef9dde397c1dc8e569cb70f041db8e5a9fdb369c6d8860705163fb46db861b0d362eaa3e1ce5f1b5a38fc72287c30ac63ffc06287ab1cc3162c80885371cae0a2c7304fff80aa3ffa809c563032d404629d858aa01f15e47864e559caa0eb4729500d9b620eb46d650018d1a16227f5ce45075a39227dacdb1077236aa7d4cdaf078236c27a7c7bb1f6a150a79bc3d51eb93bbe1d683a31cb53b962b6821b0f171e2c3dd4edb8aa20e2a72ec59b0d6a1ae431585329bc740242b687d584361e2a3d9c7b31cba0eb4731478b8f161d0c0cb47cd8f9a39741d18e588f9b0edc1d58e568f8739143038e5e8f6f378c1d68de08f670f041d58e5e8f53158c7d447a5807a40021c9c56307251e7e2b2879e8f470ca476d46a187621a821cfc05b073d1e8602d8fea8f3b05c479b46d39e9e3d320a6c13b0299056e09e815a82c304f40b0437d8d921b4a0c1c171030506060b88180829f04ec0a74151827605420a4c13b0291052e09d814a86db0db41be438386da0e0a0b1c13d02c5057e09e815e82bb04f40ae439586de0e520cbc173032d06560b981948f37092c777439786de0e5a3bdc3bd1dc91cc63bd87308e4b1dec39247198f4a1c62000c7a300011e263d187888e231edc38847598f861d623b5c7cd0ed51c063e687008edb1f543b6475f8faa1d7a2d0c7b30b4114563d48514896b1e8425a476d8f3612d23b5c79d09690bfe3b682fe8ed31da417f47678ed60bfa380c76705fd00063808000a01714a42ed50098ada016c1fb87b49f9315e41cc454380b63f22161c37305850e761b9839c82ff150c0bf47bb80b61eea79ec3751e793d4e27e8f529e830dc47a0439b80da0e6a792c3711e493ce61b88f389e0b01b478241e782f2079a1e7c375079d05660a08158831b05d40c6438986e20e221c7c371071d09c60bd827088570ddc215438b86e20e2a1c3c371070d1a161ab86849ee31084239421380be3fca0ccc56302e63dc40cc420d841a0c141095007806e40160318078a007018c78d4ee580623b92800c15301f63f4600a80a69ee7018c794c5791e351e161b9846b05851cf62b0873d1e52) (ReplayFast.packedGroup 6 0x1d9a1cac40d082a0e52294c5010dc50fc605c80b512f10e567b48fbb0f7501362ac804c8527151c1f84287862a07ee3118270838f01041c441bd8ab2011c1c741bb80fe3cf20d7c5ab03cd015e29485190cc50136023838c804b014c6a181c700ae3af40298d43078a00940298d43009601347be8dd4804b06f475880531a86009473d80cf0f15009602b8ebd0376399c29e8025037a3ac4760855d00a6350c2fb80d10b1637543d687ab00d21cd4062879d030207a413987a51bfe04a47458f83035e1cf2058c03d02a602c47cb842d04e60e547fb41bb80a6350c0fd8dff050e375409480cf1d1606ec73d4287837a1dbc75841fb837a3ac43c5828703f639ea143c053019e350a0fdccd30402054c0fd87a505260a1c18a836302cd00960298d430042009c0128e671bfe014c6a180d101b6375473d815304023e323c5cdd50edf01a47be473d842a404c73641bd837a08766ea805301a2350a0dec0531a86014476080571d7a06f429e80db1cce39ec0dd821d1d1506f62ae85f707ea06f202bc0531a86015c355c0db1cf51a9e2a38f691ec60f440f48f8080f701ec03380be8c0b011481245118a8a144223cc56708f1163e0368f1e885f151c7b4437f8ae60e7202bc0531a86015c0e3c0d71b1106ce1e585ac80af3b040298d43038e06cc7458e6d009e048c097821d1c6e3ae46ea8fe11d62015c3cf421d80f6014c6a181291bfe00f40a9858e81bf08543c5405780a60ebc6a1405380a6015c75880631fc9015e06f8e8b00ae158410e405781be3a2c02b821d83963af202bc0571cf6181410e806100ba39b46ea8fff018a1eac0d8421d9fca014e06f8e8b036a39b402b8e7b00a638dc02c81cb1d7a158c0df8e671b1200ac0f6879d0e6603147e28dd500ba065c10a842f00f106c630383ad0b15014e6c480df1d16015c73d81bf039606d47338ebd1cda14f42b185110e6603147ff8dd500a60dfc1cd8eb081bf015c73d80df01b2362206fc05301be00d47b08e3703623a8c7fa811f1bfd06c606f81c31cce00cc2a381b91cda06c410e873f0e6a3d8c018818103d237fc13987a484f30e8c29f41bd9f5a1ed206fc0df0d4e3af20d8c1b11d7a15742b08ec11ee63ac20d8c1b1037239b206fc6ab1cda06f475e80df036315b40d840df84f2037a288c02b03da3d8a13cc05304f2399c2a285470a2109e60de81c31d79037e0de8ebd0d5639b406f8e37043a1cfc39a82790386399a13cc1bd1d7a014c39e8ea31f563fd47618dff04f21dba39ec0571cf6014c019803103023d8c6ff827304ee07b47618d89088e14da06fc1bd1d7a015c73d86ab1cda014c7f08eb100b61cf46ea8fc50e7e1cd43cc8ea30386399c01880331bfe060401b80df04e609dc6da4031806209d40c04799837a3af40298fab1fea3b0c6ff81c304f2399c3b7c02f03011cf60de8ebd00a63f8475886ab1cda0dfe02d805f00ae39ec03c8005004200e401a8e671b1207b47b18da90e65087602c82a71f8106f602b8e7b0d5639b4029856306fe3ac403181bd0c0a16243d580c5043a016471b846d20451816029853b0a7214467518fab1d8508762b18197043a14421bfc6ab1cda158c02b8e7b00a6016c1bf8ea31f563b0c29c8db7018a1eac302858886ff1aac736805b0ac6014c23e8cd119aa14ec1d38f9103320a9c71b837f00be1cf406f8dfe8d5706ac73386ab04ea1f146ff46ab83723af43cc803b00723a8c733853b00c21aac78a8eb08d5700cc1d381811e423e422fcc5171e350f8e01985470bf209d41cac7830e060602029ceb900ae39ec1f18eb100a6399c1ca8021007600dc01a8ea31bfe36241d2843103da1dba2fcc4311fed014e02980391ec10f8e029805f1d72015c73d8395004200ec01c8037006a3a8c7338dff1b1210c40f683e31e3e3af21f1c3bd0edd0e567b08052837b17e4288405380a63ac403181bd1fca3622029ce371b5a37540298eb908be0f8c73681b91d7a06d40d5856107623a2c73383950d5614f46d743e380a6015c73d856d0faa0f8a6d7cfb11f2136b60de8daf1b110f8e22f83ab072906f671b8eb907c606f46ea477f807201e20dec05d03791dbe2a38f631dfe3fda1f1c057019639ea0dec079006e04846ff40579b5a071474583e300ae37fc0e481bd1d7a399c2b18f590a7a36ca1f1c76f1baa015402b8dff0efe07147458db91d4600c40de8e670a8e09d40c08733018a072475e856307c60e9c0cb8e371d62088478285791d8136e66dc81bd1ccd36e602b8dff0efe07147458fab1d8609e43b78dd500aa00bc2a281810e6603146db81c91d7936de7f983e300be38da3bfc76f1baa015402b8dff1d72072475e83b10ac63ac403181c5037a3a2c7338f590e6603140cb82210a233ca476041b19d62018c78f405780ae401c75840578ede375402b81b11cda3fa40e2805f039206f47458e371d7a399c29e83ad054e14423b7c05d0392071475e8e8b0efe3a8c3b783bd074e3ae47588fe91bfe0e6c08f8e368edf1dfc75181c91d7a36dc3b784329b6f158c6d64db59d86111c0804db38e6a1eb4353858c9b6300540804daf80ba3f926d6c1b11cd91dbe01a8d890c06369a1f8c0331fee0604216876e87d70fac25d83f09b5715b402d821d07ea1e2a6d4c0c51f86065a6d3d0150ad136962b087ad0f563c1c7b38f5d0806))) (q (ReplayFast.packedGroup 6 0x22630585a31cba167a024cc6718320c4c18681450ab615bc2ba85731956323c1188ca3009e047463b804908b63e9c15185430e821e241cb83fb035501260a18114805b0c1c189820f005a06b46548c33009232840c18047008a319c01d80210752329c644817f0e7207cc0b88c1902820efc1478ca306de01441da88d501d60224000428f9e0a0a3a1dfcc1902860474758811318ed0ea60238045186632a464481f318ce0c1c189820f099212f418883ed1e720f5c2218cad053e09ec4ef428f823a31da0c1c03b183201141478c66809306b46198ca9005a15041ec804903e6322401c80431832319c0c1828f825632920c1c039183200840c18f690efa03140218c67007230640a1811d025231dc64e8fa7022a06a4151846d191e150c6514183877e0ea43f38ca6809312f4264837907de06b46198ca907b200b41838313041e012401c80431832319c0c181291939060e0c18c67051e20544ef418398ce0de425e84c7195a115c3f84049897a13241bc83ef035a30cc65483d90a8200b401083070626083c644818300921e041e982910dba3fc46564781983232241ec854102fe1ce40eb87811ed20ea43f3cf1f19450f4e1ec8541028203fc21683830f061c0c0bf41839912050446b8021006e319c076814103061ce43c083d3070517f646a8093140106b60d68c3f01963bdc62c43d381de235a0d6c3070626083c01687dd103e036401084c9060e12f41888c0b007600e401b83ef186e06b461785fd187a1f9c1e988230d72072c50b8c35052e0b644ef4823985a30dc25e84c7187611442188a108fcf30b46178c37060e12f418884c718820a7c22b87e69043152c35c859e8bfb15042fe879d0e6a1eb47948c39074e15842c5481f81aa3bdc0678c2a902b050407688d68fe71bac50b47f1886a28423f3c43504f6278a3eec4c3061a1b920d6c1ad1df230fa0d6c1ed03e23232063c145018d06ae0638c4e805b0c1c189820f0992050c25e8145005a32a461981ab191207cc0d683ef06e2007c0bb85270fe2323c78d817f19461ccc2b6805b018a065c10a80c7104602ec62741ad991207cc0a181450fe60f646508371003e147c1c541ab986632a41838313041e13240a18141097a05140ba8f27003e0fbc65083d9104202443f3402d805a0c1c189820f0356050c0a281ad03de07c46178175003e07c40a2814303de30bc79384bd09920fbc6188313061a3bdc1178c2b0fba086c2db883a8fbb30c41898307061a12f41178c2b04361b6c42741ad860e0c4c10781ab005a06b425e84c907de3bdc3ee47f38286051440f8821003d0f4e1eb83d28fbb0c4c0a1830d028a08bc40a87f3003e208c3f887dd103d1fce41288210fe61f7605d8c5307b230aa0d6c14502860dc400f851f099212f43ee402d8992050c25e8145005a007c28f81ad197e1f761f6838a835b0c1c189820f02ea323461f81ed02821f6c26484bd06f20fbc049881e805b0c1c189820f0356325c61f814506e20dcc65f8cc7005a15b402d87dd191a07b42a38f63035a1cca3eec7dd199a070c78a41ad818a3f140d647dd992e0dcc6638371197e1f743c085688fbb016c2b681450e823ffc0d6c1971f8631620d5c4c9028612f40a28177003e0dc41f781ad187e1f7464681ab1e2b035461247dd828207b478a41ad897a13241b883ef035a12f4264837107de07bc41087dd07a70f4c61b47dd828207bc3ee41ad86e60dc40a081ad03e23c5641087dd81261f720d6c143028230dc61c8c2f0a8206a40d581ad186a302c61e8029077e17f42b0858b0f5a3c1c7fb842d025203f461648158286051440a8813003d3be60f78c2e82bb042c0ae4eef89d60ce47ab4ee5812e053a761c5bb0b8e14ca760c33f09e6393436d863f1d153af62d484ca9d7305e40bb822e9d63068c0e84ea386e20dd41f34e8b8b8a16e42994e7b8c8a195c2994e6d8a46145c3314e678b960fba731c5550c0a0e34730c0a102b139461298e509cb70c9c048814e9cab0e8c1dd8d189ca713b43258e4c9ca3066c1194e4d867e1b62725c41f090210da724c1bb0995377e2798dde9c8f155c0c64e4586b2390e33a82378a061b8a119c237061608ca71fc3390b5e1b6a3b6c41f0ed90b5e2f68fce85a30b5c56082d115410b5e16b82c9161d38f633486e29c7714047e7416384c6058a71cc4e50db538de19986da9c170e8478582be9c13140c7a441f5810e07d22d5c6270b55381e70182269c0b19dc37147618e021d841574e038e5e1d426ffc5570aa61b726f1c1db048207e26f0c5b709b60df26efc33f0db537762f68f9885f30be413f4dd58c9a1b6228ac0010a29172633f86830b7b17242de853299ab139419e850106ae1b6c37186e50b8233526c4c33d1b1136e60c282969b6f099414d4db589820fb26d9c551071936be26283ec9b5b0cf427286d882c70d2c27d81110cd6058c1588da98ec61caa6c4c4e50f89350e2aa838a99ab15dc08147938e4a1e4a669c4fd0176058a668c18505311f5621084748f8b173436d47bb8afa0e623d8c0ed029910ee21d84ca8f33043c158478b84c61d9239ec57d20051aae1e784ca84571c7438a421d833608ba029c06d1e3900960298d430d56087411580248bef198c32e82650f6108ae11580c3043916ae0708270835f06bc18a455d8456030a2acc2270e9e) (q (ReplayFast.packedGroup 6 0x2c6058806901a2313a058c373008e0f6401480df02860514016801f004e3f7465083bb058a3294058812518ed02c66528ca102ea32242a3802d020e32741f180b118cd041e652810702fd0b16647830d062211247f08caf058a31dc1568860808f011c00183d6808f00a40238543036e15740948003005a00f4218455d819e31422a1c0030a833df401640478a82000c01680df005215240238003018e033c62545418a82000c01680df005215242ae8569008f168c305856f0a86168c004800b008d15a60c78003018e033c62a8dab18b51576001802d00820eec1d78cb88a87176405185da8a8300a4289c0031e3d117635e81cc805300a406d8ca68863319c0678c42885f03c40c040298052000c06d83d781a23c62014c42f02e210c406f8141028a036c05380291dfe0f5a218cf7f02e110be0b880df01b6009a1f7c207014d0f5e1e883e51eba3282014c0df03d2081c3ce8c88804f05040a280210052009c6508c8907ca081c0574047860e12f40818046832f159c23c81970442313a11cc141028a080c0534121824232c20d5c4c306260c3411c84c708ea31f46238c7518f6320c642845d044206aa1eac143028a14ac296801e8707130c08284c708f60c34189822f189e328c6478cab195e0e0c110846114f90efe2bb85f2877b00cc1d4c42f0f061c0c7b140ad86260c1c0a08145015202b401f820a874b110c33140df828605141d28c3f01be31641eb837100820efc1f78cc707ee0ef41ea801f110e07241d443d5877e0ef41ea81c919990f561df805f1902018464b83bd01be31641f78cc707ee0eb472c81c519650ef61d28c3f077a0c4c18383d487df0f5c1d28c3f00820efc03180491e350efe06f83be87b3050c0a2817700de007a1ebc4bd09920f9c06f8c59074a30fc7bf803501a2309206fc3d91dee019c64b83d719521574663856d00b63bdc02e8c25075e333c1fa80df01850f661d28c3f07ae32a41e9814500d2092c05e43d7877a0e9461f8313060e08ec1eac20b07a713240a084bd028a02b4053804107cd0ef61d28c3f0992050c25e8145007e0ef41d28c3f07a631641ea80d319510f5601f8141028a0f521e9c3a5187e00fc0a0814507a632a41eac201014d0f4e02e80db18490efe61280d118b10ef679383e71efd0e961d280d718490e9606683a518b10ea61d68ccc874b017477b439787ea328a1c9cc57075a31521c1c3f907ee33221bfc7490eed0dbe0a08166856f1aec36c42b5828205a2044c5490022004c18884c70ade02220d5c3fb14f905c60d58171056a036c60542b581b205c20d5c171005a017406980d9185505c60168c33035605c2151c95b017226b20d5c05d03550a3e151828f074e0ef466142a3997232f41d88cba851f33141d28cca8333168c7e9402d805a3bdc0cc80d31855031e189830d018d05ce2a485a30c1615bc0b985da835b18fc315416b860e0c341b584bd0986143c0a0816a8333036401641958c7e1b62063c231018d05ce18384bd035903ae60f83a7183902361e283b91839013e02d8392808f130c18686e28063168c7ba402d805a0c1c0a0830d06d6059a016c02d0062329c0a1808d022a044c15182b5056e323c65781730706011c34b819906de013c3d68c191e0e03aa0b9c4c708fa130c2398373195e1a5c2b1845b028605141e0801f02ea322429e81990a2601543a18c4f1f860652046c02d0286051463b828f02e60dc4046801f02ee323a0b9c47d06fe041e0a18141097a131c07e869901f5023663b8031194e158c016828f078230cc1898143060e05141b88f27003e0824644802b00b205cc0a087d90fca20743fe808d020e042480e428f851e00b21c1c3c7077a306401d8ca0851f31dc147803706ff0484633428f851e31da1b7c55f0d2e1632147c125183103ae01d803719421dec633402d8062329c01680eb051e0f1460c428f80760ee465040eb8062329c0168047004230cc2648141097a03ac01d8039006e32846448c6707d215a41ea87830e060604076890a81d706ac61940478a7614f46508047191100b66528031194e30cc016831302860c1c0a280eb003e05d40bb851f0a5a08246448c8f005614f42b1828f06de0dfc2c587ad0e6a06041c18f6d03550e0e222844318ce09ec656437f82ea322428f8049060e0c441e283ad071a3064651844508861e147868c67053e32b4657849704f61a3442d436f8062180c653428f9866132425e8ca107d20ee46d385f50bb903ae0188ca718660dc41b98ca11946180c2b48f070f5a15841dc9010806330cc2648143097a051401880eb003e0dc41b98ca119460fa41ea83a3110906b641086d881d700c402480eb005906ae06b8c1881d705d41838313041214b42a484bd01d617742ed859f1eca0e340c1c64b0db103ae261830d0c161b92024c143028a3f7a018c04919420084016854906260c1c0758ca50fba182c2d18183183200e401b82091912319c2ee854708620f441c187830e06072c0188c9c830703ac6528c330256319c65281430986131c0648c4f025e04941bf8c9d18ee045478882b708e505fe0958c6681d730cc189830d01d615bc2ba8231030605fc60c4183828a03240d540eb81d600b20bfc313061a05140dc8231017a05c60668c4e809300b401d804503060124075c7dd0012002c2a48311098e) (ReplayFast.packedGroup 6 0x144e084815a8a131dc41af42fd8e620bf226ac11109f6057a263c4c507cd12d626f8e5a88f319c433c853288bf02540fc445d830a075a226c5e70bd614ca1cac419072911261d18da4873f15541cf40478a8a011a0aec4fb02b910c62778e66885f0c8c3d843fb866a3342032c0650229015602a8fc487ef1b2c2d043e184960f821ecc32707b10b1619c82c485170cac14543f586523782144c3731f3d03ae2a980ea81630a2405840898aaa02221f7c3331c710f8e2798e4c80df01bc785438186a63d241c086e287c30d642f8819f1de50f6626e8ee487af13742258ee48343068402e81d081ef03dc0ac43d589ae03bc195814c87a3066c7c443c98ce219e4761411b8a02046a1dec4e30a1d0ea618d824506bd0e7e1c384f11cc50e5e26c8e5a835713740d5439386960b4c084815b0e5a1cac3a787631da10e0e7a2815e85ff13ec085815e843b0d5410e42fd8792135425a42c58c9a1b5a145c4df029d06c61a9835914aa26141458b4716863d4c394871d058a133427384e309ca06c2162c353130a0d6452a8b431ea61cac238872d0e9e030c1458b470a0202d41ab8af310e20d04162816702120bf42018b4105fe351405289fb047e076c11385e107ea1b7c7cf8d9a85ff11f41a9835715e62614084850106b2295405a83410602045c23784990dbe2d2c2f087c1026e04d406d80e9044e05640ed80a513f50bf61a9828b079a2d1a162c35305162d1c1ac8b43130a29547a9872b08e214041ab8af30602021c06b850f08fa059c0ac80e9021204ca149cb43081a2d22147c045087e36ca145c353036d09e62eb8f42836f14140b641b1969a240c5a0832b0357024c0a7419786b217b4370417f8ce63f5a0b9c2fd0686041c1af416b868608f40ed835f05fe041e152822281d700fc103818c81c30f6c1f084ca818f0d6406140b181c207ea046cf070e6a0a4a044c04508990126085810f1301011e13d81808053000c78d40278ae21b9a010c0270052306401080d3181d008601380290a8201a460f802118420194609845f0986131c23a84bd0756143c2848b9c805305c40b9802101be050426184c7028a029c058828b03d200a4024804b00c6018402e805f08ea0b0c023828f0ade15c40cb83830355011e0a28141014e07a47bf83d101be02c4023808d018d00a606f8173051600a40448078811b151c1de408982e63dfc06f81450282029c2e181e901620b14010804b00c6018402e828f020e065c02340298042072c0b54021804200a403181b680430084013817101be0a2c0148089011a308a044c17106e615242b9851307b20b14058845d0b3d008601381710052037c0108c230ede144c6078c1906e60c4c0a1830d028a0f6460b822f043620e400f8089184e0fe45314021804e037c0b8828b183a306401485850c0e03ac29d800300421eb47fe858b184e157c807846b185103ae0b8837301be0f641cb402984f2009c0bf80df02e20a2c0758c1d0a76307c2b08c19005206c43d687ab1ece0e4c010c7351e0e14ec010803d007e3fdc608842f18290e4e013817101be0e4c02587b507ee303c0338397816207421c9c39307ee3df4607427984f206da1c9c143028a221c444801e84f305fc02e82790726034c62a439382fe09e418680610626017411784c30992017c008801302e6037c25e8311098e15841c98c4b188e0eb43038dab073e3c8c62f85a30aee0efc1628c2b1b4e314c2a88fab0a66317438b867d0cfe1a6c3d4439382fe034c13cc30d00c20c4c02e822f1946313c1d683f714c602d44c9417f805233140138c23194e06dc02e817f01a60e4a0dbcfe5005905fe030805d192a14fc62b4173800600d401640c79972324c29f8c52808f3224650803302fd00a606f854909860c340db80290aea167c35a86e2805306dc06f8549008e15bc01481730b3e00b410386bd1fca0732023c171018e000c0a08145008e07a4053404781be031c00180270a9206dc023804b072e0a2c02e819784f2037c0a08145014e081c0cb42798992130c25e84c71932330466482791e45065e1d483d5032e1ccc062847901a6312a1eac0d318a50ea60698c48872f009c06f817105160e5a0cbc0330a8e3d8a063c0df005a0a2c01383d6808f0c4c18682310622131c60c8ca31956323c0238197005a031c01a8c4f07aa01241fd82210b3e20f441f8e5c832f328c02d8cab00ba017c627819718ee0fec11087411e5a255a0dbc0df0c16009c1d4802d05160f5c1628035036d0f5e06383d7194632ac6478ca1189e016c1d1879e87af00b47f28396836f3064183830d183e309c60e83f5074606dc60d836b06ba2d0a1d4c0df00060b140b84397983e309c60e8c17074636aa162c141028a029c092c5cf0151041e189830d1ebd02c60a0814507dd009e06d802680a3004c7bd40478aca15b464c40298022004c2a485a30c1615bc299859f09860c3432a40278052037c0588ca3075e01446558027005a0494083402781be009c02380b119460ebc1458ca102ff037c0a081450152029c1e881e9040e32242a383a880a3037c01380470162328c1d78051028205142b2839701ae1ed461980d10f0e0a2c0538c4f1e0e1cd465082070d4e3222092c5710022004c2a485a30c1614cc337859e804f008c0138c32820f32bc0688c4f00ce0194647839f18ed)))) (q (q (ReplayFast.packedGroup 6 0x7d62468be881eb13c419b80f4800330fc00041a78cd61e620d1c72b032711c409a41919132226c00f413f86ae3812086c2970aae0a6a047c37f03f1012e2ce86c0800305b40b48337028230940008eef1bbe0f8c2a7864d0c8a0d4c77580c3027e181c025880b1372272c4be8381091a0b4c28184a11b89012e0b48337028200041f183531dd6181c6128eef1bbe0dac647813f018608ec0258c8103b60434047413f8c8a19342a785f70b4e079c00c81a2821b02d41a6810d021214fc169872d1b321d3c08b82270a0617847a4410d966a178c590408f8c9a300c2f18c1a8117076c2f1404b8c8a19342a78eef108e2a1c54a8381091a140c06186070942012c34a8dc480972a1c54a87dd151500060b48337191e0d4c1b5823b0f9228240ed8001139a0fd4602400194121f246128c8f02d20cdc1a9836b0476089430381930efa00041328299034e28ba000c9c90b66201440483290d92076c19b814104e625f41a482270e9a1d3c38487470fa2208c40f81f7010e022c047817d0a8a09842b2829d03021d9c4dc87330e7212cc09f862f07ee00040c886ff009604342ad8f11034a31ca0c9c169191e08943e48a09066e0d4c1b5823b0c0e0ca436481db027a0d340c987290e0209840fa4193869a1e240b084f5032507d63e48a0903b60ca40b4833706a60dac11d8c8f044a181c3a58745028207dc2d986cf03e928266478c83152507de14c831502fa07640fb448189f6120462347c9991e2822112cc8f02d20cdc1a9836b047628241128a97139a30140ed83f5816a178c5f0422582d20cdc647835306d608ec504862d184a0ca41fa81db0f9227243be85b30c0e1f443a68227044a0d240c7897d145f307461747d1866e1d1c3e5882306fa021c26b856513711f260ed8329066e0d4c1b5823b0c5a02d43a587450f9207d42d985e31bc60df404384d70aca2f320fac33706a60dac11d81db016a1d2c3c6834d027a0ca43c487290e5a07d43a780e901f2089c5f685e109ae3d24725850317ed1e261a6853f0a862cd43428bf687eb0ca40b4833706a60dac11d862d12ba2a4c2d98c930f9e1f443c88749145e0bec1a583f503f2293453a80870d0a13c42b2815915161e245434a2f9526324c3e48ec912ba181c5174c938c5a0df426b86e9150e194c54a4a2f85fe056c54581090d0a2932504cc25145e30945044c8f82d20cdc63b478981d21e22646c1cf03ae01840d24c3183b60fd228ac7d903f1064e1a6813d06a60cb4364832903b61d2c7a487450bc2207c113817d0e9a30c414c41918326064428a4c89892e3b3a641c41914d132065178a098832282260dc64d17bd0fd619483f51f2a117a2f1c5e30d2d1d2e1a68ec90e96058411384f5183531de12e8c5e98cf167430d41078e521cb4380874f020d30e63928c3898bf0d4c1b54c2b812230aa62ec54f0a96184a62dc5e90dc1316625b8450804f15bc01341a386ae099432b8e7b0992068a1c1c4fb0705315e0ee824b041508ae1158138852b1364077814c840f0cd414a820702b13156148815898a703bc7254c5186a209341b5414b8126052a627c32b035530f661e872a984b3094625c35302d931261958ed4988f107c1c14c438a063f3a2c6c5af0b19310613282bc984b309461fc2e902d930f62388136987719a411b4c398fa60df2092c125041130960b68c25066a0daa61bcce101ae352a61acce1019a3362619c5950a6530c61308700985f272c37489c8985b10ac2654c2b85161c3c06e4c298ebe1c6a613cced0d9e33aa612c25702d930761328677057d306e2f086e49833017c08c4c179af2344c0648dbc8347068c15f4c15813e0822608c4811dbd303e08482b093c717841134861814a278a39bc49309162fba2b2c4ed0ac915a62b488608c771cdc31d4c0b84ce0a625b9c7490e592dc619c885a969b112c0a44a0185ee0d7a4f1c18504b208323dac64d07c5194632887b4930309640c288b78b9e08323bec95d0efa272245ac5cd1bbd221e7e681aa90e33b840814861980e1bdc602485b8b963d0a427c31d035520fe1a38574907712dc6da483986120a5a412c1e1062919e609e8ec90e9619e43b2482393921e8c4a341f5866e1b243a3870108be09840fa8bc0903f16cc0ed81f68ce3029433841f5852e13c40be81f502b11e0e3c1835e902b167412c8185039d1fc61a681608fcf2dc43748b728fbb121c20f8f4681eb03d47304543816a0d342a147d98e921c823dac18b0539055e0ab80a51c9115762ae87288f6312045f747a981ae04da3cfc65d05351e763a5871a8f13135c725478789fa3d523c1cecb02b51e062d1820a8efb178c4d7477b8a2e3f9a3bbc10f026900f601e8fee8edf021c1454741830a0a72398c30f060a0c4c32a4703965a042c4be46e784d218aa365c829105614ca353c8b5116e14ca34cc267003d1a5e7a9834d1c0d19e611182ab02b519c627881588abb1c7425a44c98d0615721e9c4bd09920f4c1f646559dd635c418a462584d20c52141c3350505181e3038a7f016e2572303c0b5017226ba2f3cecb06bd175e020838e8b431894299458d83ba0cd40108edd0411020604081e68aeb02dc27e81608507082c14183148ad31bb43788c028acb03e40ac45618be214ca2aec67f0a65117e2db845e8a8713ec0b0454186760294107453f816a) (q (ReplayFast.packedGroup 6 0x399e005801300f2399a17ec4fd027a107c17e8cce9ccf399c77ecefd0fd1399e0748e6705723bea733cefb1e0203a41b9837106ee13b424b8457111e22b435c80771cce34aa780c0e90a3a14bc1b883771c92000407888ab09da115c32f833f02b205b477fc5db0016006466e88b501553bf60768e489df722ac0788e4885730dc41bb82b89df30cfc0ac4edf865a3b7a77bc4eb08ad208641081d29dcb098c166866b0f313b7e13282dd05353b7613282dd069e0af23a0c2ed0e8122161e68e5d11123974271840311093b56009800b1efe00b2768c3ef02cd3b3e0a084e71c713b361268efc88e713fc2394ecb89ca0f3223ac4ff08e93ae61a88f6e98b30dcc1b888ab18b222b2758c4e509fe143a72ece4d1cb93a8e1748e6f865a317a733c3911141397672e837306e2399c69183a31a51399e1b98371075e0eec7464e6384ba2722730c4e31d4539761e1837306e20edc1d58d209b73099419a8db89cb30cbc12b8bec9c9b004c00580789147100c4514e498002215a723c50d1c7314047704e0b8a020ef22eec5170a4217722c5c53d0b1531662108c590fa9350e2288d4308a5381e27289b89c0b102c5da4cd1888a33426f0cb0f059e2d2a6eac5551a8937163578f8a843f0d1c18c826306be087c3b8408b8176022a6d8c33909ca37526d5c3530dc536a60848f550596068a6d3c3351dae20942f9467b8cf6044a6d2c0b716c1364e33b8675161135c61968cc906d51cce00787329a9f138c7d9850e9a97139c0ac4d4589c212547674ced98923f340af4ce9885e3f3417f4cdd8666216a40ac3590dc116fe2b98398836716fc0d945e38176178a3a8c49902d1052e26e814a8ba70bb440a4313867a174a023c02f008d0c1e18980210b5e0c1c107416b8ea205aa1ebc32707ad01b60368e0a84df050c1374cdb9a460ee46994cd98532181414b4cd7864e053a668c4430535333e1a382fe8fe302d43f84ccd81a6089260bc0db01b2335a2ebc00d0006029a1f2c0d901a6036c66b40cb982e032c67480d51a9d033e1f285d68197032c0678cdc99930c241808298998f005400380aa81c7038c07e420b82ea082a660c4f30db9159619b8564997f01dc09b442384d2108a105c179041530b62d78020924f336c06c8d0c84cf099c1348c2c902705d40bb81d289a705d465f44d1848a090c40944cf8cb60a62220c4d109a6133c49344238c8e108a21dc441087532fe0bb81cc973315441c345d78aa2175a3dbc30906020a7a248c2650f6d12262488489091e2e6252cc23f14b132f67648f548d330cdc0a08eeb0d320c5265dc5230a2e197265cc29b0c3e1e7e086879e9967120c248848917d532c603b8d00843f0d3409e821e995f153c2ee4cad89d6190c36c4cab890e042c0d182fe8ecf18d43b3421f9d921d7c3b2815b043e0aba438c14110e12026198880890e313cc4384c838696320a654c5f31e9132861698136980b32846028aea994318cc6504051983a01442994c1586622fb2135c2cb1b3106be00a826b035d19461768650830f061c60a42b989da1142072c2b901c9329e0028003017d168677085a10995014602880190179174e2e986490dad03960728ca58c4e09c2651c2630f330d2c3cc4671867619c2059c109016504c609885f702b503de276833b013e03da499c0ed126532863188ada993b19ec08a4c9986660b961a782e4992f0c6413f4c958406097a649c7091fc9085e10b82ae991f03c47254c838e561d8c6074c818b9e1502607c2630596303a639c32506f90f4617383d0988f0b2c13f4c3f800a36c261cc09f02b1028e0c380a2910f221c2ba4195867a065261bc2c90bcd156e00b80110ab530d617382be98670f2c1df4c2f8b3230ca612c2090b46154c2ec476786461d9c0a64c1d802e004405e4c1b85960ac2602c63517e11e2e1a4878a8eef121c3bb4c039df610ba051c0a304112fb61a989c897bb18a42138270979b092c0cd83551de52e9603c81cc84df09bc18a4b95802a001c0544b35865e2822499c0f1126509e619e8278952705d40bb81ce85cb0b941b5418389d6060a3b3c0f30ecd2a1e12b8a75865e207a064c0c9026120167648804945f005c00480a68ba313bc2e8464f839e193c0ea4a0986a209444e4c2ef06d526e619986d88ba3174444cc6490da9208e2778f430db216fc2e88d92903f0d3c404c2e306d51da63ac8768900b1dc41d4430f861e0872059c34b0ebe3b24157815b031e02cc11747e7816e0572187c30f07a1064e0c9871e8fbb0d0c1d441eb83d61d92327c0391c8d190632786410ac11f4626f842e8f93193c363414d86461364079814c89ab0d2c26a4799822213ec1588da902bd1e2612a8f168efb152c32f47679df609fa3a6c4df065630e41454739802e0024054473786ee0dc422745618bde1582399c00301f91c26006800301551c0e1a88f008dff006400580a68bb7176c5ee84191715176e20685da8c5f1cdc5ca848d174d0006000816c89670d0c1af40018966094400044b382da0ba425941e3846208cc0f18ecc8c0f1c0c0878109138117de238872a8bb7101c5d242358bda08d2259c4b302d915a67378e4103e635da03dc23500f608c22adc0bf1d71155e29085da896700041fbc32d1e2d0fd619c8dd486ff15a43f38b74811b0ee4808808d0f59089661a80d1186d) (ReplayFast.packedGroup 6 0x9aa240c10b090108163c8872a83fb07f41028314897b1b6425b84bd0dc63bac0bf45c1867a065418986db0b8214ca447c5770db6168c08148898cee046a034c0691e391c3e06e870f029d22162ce86188d3313fc7b8468789221a1a2d2c041019e0e3c2aa86dc80ff169403f83ce8017002c34c487d801632b2411c00b1045158600585608c83002c320465580161952398c00b0e61132600584c88b93002c2e4417f801605fa1e4c00b079100c600580308b7b002c2de444d8016113223cc00b08f10e06005838090cf002c760485780163a2a423c00b1d8520e60058e7a9057002c66a41df8016077a405c00b1ee9190e00586428da7002c36941038016040a299c00b0a65007e005801e803b0cb400e458b84063e022b6cf1b0a420f3a224c55f0a72400202dc56d00b60e54224858a8b6f00ec1c445b1901616dc4ef85b113d116de2db85b31595202e56689eb0b6a2bba269c00b09a630ba227c421092a113a3f4c0071f491f3e28086de8f8b111c1f147939dde128237fc3570dc91b8616e8f2a8863097440f437586a61b821b8c25d0c31004e1d683c51a41002e21880131d9e10c4009800b06ea0dc43c984e31cc20fa42e786fe8f27002c0b3825d0862004c4428ed51c8d1dae2f38cce847302d411f8d968017002c218801280171dac005837506e2138c7308e3907d216bc11c80208ed71dac451889c8ed7103420a889688bb095c22e4737849a3ae2393c1291bb10dde19683768e0f0fcc3b546cb852a03bc115452f865a0bac62f452b9d921352292c0f11b511476196843689b70cc421bc25d17d910c6205841711110dee1a68ce886ef0bac1b542b985ba39ba11ac0ed026907ae1a9831481833b243f8401d90720daa00cc5cb1bbd004e72482730026176c00e800b00320304279833f1bbe0f8c42d85cd0156056408084471cba223a060ce490026176c15c837506e21fa4060832310fa07ac16a82350ee61c740a481ab010e10c444d4373867a1f12135c14d0f2610da11ac7e9018221f41af823b0fd2030443e80130bb614ac292851d001614bc00c82430752211c36581dd04f20cf42e680a9041d07b6667810b034507ae1a3880a82c308f409dc1db01ab02ec34b401382da176c28e800b01821fa41988e4904e60354415818d04ba004c09d81610596207c433416184ba09cc45f82b90a3a14bc6f382351e2622ea09dc0c10fd20cc42ed882b047e1e244234013901604f445f832504e61b2415c851d003a004c29782c705de0b8c45d865f10ce044c31982630696042413f8e171c1a07ac3aa40d58276176c12d88bf01821fa4724832504e6202c0a082b90a3a14bc0b084ed1dc213d40f68153046a22ec32f863305b21cdc140847d0eba36a438c886702720b8c73880d51af908d606087e910160cc4009801905de28241728847017a219c78880b5021209aa0f6c0c10fd213b42ed825b04e60cc415c837106ee115c22881ed08fa36a4172886682c309cc45f82b90a3a0074009800b0a5e0dc400c8160832302f46c8413b81821fa47248273117e0ae428e801d0026002c2978371003205f409d81619156199408086370ce237dc0c8837b111d04ee2ed825b01821fa4724827310160cc4292837106ee13b409d815308ae11440f686bb0b3a28241728c8c8277176c12d80c10fd20cc40a0801d0026002c00c8209041a0c2c0ee85af0b9e27247708847032222ec27a834d016a136c31981610e4e31ca060c0c105de1494295813b01820b1c11a884706e6215c1918147057222ec7268c6305c6219c131834904fe1d543af81a7115a140c654413b86e6051c00e800b01f603041b9885705c6219c131813a83db1474297865f0cc613ac0a8c5cd1c6d04ee06082c706e6215c19182b9027609fc63181508277030409d815185de22ea09dc7590f9e1d74383837310ae0ae4631813b189210bc45f84cd1c6d04ee09d837310ae0c8c2d785cd117e137c1be413b914203041638235108e0dcc42b8323028e04ec15c851d003a002c415818d03b60bbc17180fb1176219c131834918b2318c13f87550eba1d9438384ad18d207b40a84c6386e20ddc31686330c6a22fc77b88aa98b3318c3b4c76904f922861b480c18bb6097406088bf0f470ccc62f40c1818222ec3d18c5f06023bea3d1c7a304b6176a3d1c82b012208d442381db0476137c1b9885706460ae429585250a3a14bc0a887210e921e8c12e86a681831b3411a884706e6215c0a3852b0a4a1474009852f00321a24319865f0dd21a9c4508c5904b61bfc060882b012202e46aa4c5986a6147426f837310ae0c8c0a382b9003a002c1b5832f189220ac0c687250fa61bfc07d80911ab508d6733835118b20dac1828013003202fc11a85da98b30b8c77e88bb028e0dcc72682c71142215c43382630ece219c15c801d0026202c08984fd1dca316423e8da89dfb399c1a88efb86e6215c19181470572147400e800b05de0dac199832f117e20ac0c686ff09be312404887250fa603ec6adcd5d1ab6355c13b81ef06f9399e12a85da9c9b007400580fa892f0d4c721437384e6392215ccefd057213b477d42b985723fe443e42b981d20ddc1b88e4901e222ac22b82b90002399c28e8373003a004c297880b1c9a3bfc32f8497111e22b408a8077021633fc1d38cfc9dff03a41988eff02b1))) (q (q (ReplayFast.packedGroup 6 0x220431c851f02f214c40bd8c631106197c319855b106e08fc0ed86eb062a21ec0aa85010dca35ec3fd85e110ea033434b4365805a059a0f9c05b05be0d940f942318bda08c21b2c365085a13421b2c02d02ce0b1c1ab8c631f3a0d941a3835f0ee23b242ba845888ef02d46e144598dda229a1b2cc630dda20420f9c05b058e20bc407834707521dc440783471d9215d445241f189e63be20f7c47710fe091c40d40af8dde21fa016c353001205e4008817b002e07bc1998c63062a008401685af1e8602ba0f7c1ef02f200440bd836503e107be3c181ef08b220b4418832d03e620bc01986ef105107ce418832d0a3e14c43448c1b0cbe07ca22cca93065a20c428f85310b3a197c4178c2f03e70cb440b83310dd620a422c87db05b237ba0f7c1ef0f0507c618a8141145e00b20f7c331065a19ec0bb817b02ea28bc0f78033152616740f887df0d5e1ae461a81f3091e22f420b8894891f0cc4196852d0a4e147c004801b0a6216cc42c86a70fd6224407d80ed0596123c6f641f390da16cc43441f1865a07bc549859d066207c436780910fdd07c62d7817503e215a46b686cf04ee21720f8c6cf0c02230a0f7c51f0a6205d432f87df03e207cc0f787e51add07ce2d781750fca15a20f8c17503e607c472087e58d9e1a7c46247df8fbe07cc0f88e4e8fbf35d40f78d7a8f0705e40bd8639062919ee010867b1dd51afe004801100f119ee1b2805a8c73002400880170282029c016458b82f205ec197820b185a0c522a3c32f001205e40ba801704b60496092820a88ef0914124882c88b3002400d816501f510b61aa855a872b02d44244121828e059a019c17902f600cc1ca836906ce0d8c0908314872b00cc0f5c2ef00b705dc004801102ea2e92019c05b093200cc28f8011003614c40f58665111219d408986bf1e3e11da0f5c05b03d6149c0088f1a83d7126427f801100361f5433d869880b707ac02d8167072a21dc24d89e887a318b413f405b8066059c1e883250d920e5437888890a020b5400d8011022a016c40188af10ca0b5c08486391085016e44480090022016c40087f90936043c3fe8079090a32c202dc2d5068e0bfc764877106be08ec121805b06b2156a02dc50109ce016c42043d18036004408a817b10ba3064441881111660c641a38ccf1d921dc41af82430492213446183d110da12ec3348196872b0e54004801b085a040428f85310066199400881eb0b16220c3fd86370a8e11646ed8115093237ec245886e88b305dc082810b10f20b9c22c45478ff6004400d81130a8e217a2c5c0110036005c2c588111112044c4368109114e02fc05b8d8a8c73090c10f458b8c6e162c0bb8de50022006c44481130ff2376c08782ad100619d4700458b8c6e135c2968527068e22842c586f1115e390c33a889b06b217ca2c5c0110036140444482d7022630746ed8d91021202d441a45478212376a1cac0f103d7214c019885d063e1fdc280888910a204240f5854705ae0e522a3c7f7068e20cc62c82430f050e56378885880eb138402dc49b0a1d00ce7658009002201e4402852709323c3424d851f071a006c080803310aa222c07788210fbd00ce004801100f2149c24c8f0d0936147c1c6817702ea03c4445807519ee33d46788cf30066151c1ca889100b6167467c40758932126c28f8009071a00442938f0d00f203c4445888d083e142c298801b085611f427280750b1620843f2873901e618e40bb817501ae357c6ab8d5904ee016c6ae86bd1ac52086004801100f21394293817702ea0cfc1f181590f0a1aec410458b801231b426580d701b603446b08de91b1e1ce46ef83df0b15222e44583af077637c2445ccf7074633d2402cecb0936126440088a90022149c786801b02160454445851f00120e34008807900ee33f41d18cfe8fc321fc20688748f0b002400b8d8910b602aa3a8c48b0d951ce60048017014e09e439c430d900a15d215ec4e5077a172c6da42a78aea218a13ac3e31c0e059a0f5c2cb059e214a093c17902f607aa090c1770012004400d814118d203ec15e8113024e04843fb810918f231d463082a9025204b46428c1318fa1e1435a8c7b18fe0eb442a41218036004415e811302ee05d413a8c91191631e463582ad04f632dc65a86b1024109d60bb8175061a09d463882a7190d0c3663282a718c1049e00d8011057a044c004814118d203ec3fc87e110a203b46358c61024e042c637875110c90af618681770022006c0bd82bc98d3002400d817b02ea0a6414b865301f9318e0a0833f1dd531663fb80b5106530be4178c1b902e18cc41847db902e03b43ed42bf8a020b5a15ec2bd193a0afa60cc85d05aa220a60bc7ed012220ba5b9c5ad11061bac44045ad8de61be446244c184c6306a25dc2c919450c162dc84bb0dca12dc26086db060a16b225dc30106161b6c25d85ac9647132479a4acd8d02226a565c19b1e5508961128ccd182d27ae006800301511e9e08882cd0cd60d2c3d341e5816a076c0ad8b7303f106ce0f281b293d314044e4c4e70a1d22fe2a58f08911f223c37148bb8bc23d32456c6810cfa14ca455cc19000e3d82451c4f70fe12286725820505fd22762808daa9137140c36f41a389e6377c1f185c1195d057e0d1815e912f2c8c2038b0c84d7140427286e3111e1b92079c4d901e6) (ReplayFast.packedGroup 6 0x149c02884c30de2203405e82a48987204405a82a4815f044c111808d0bb6130c37980ae8987220c37d88c2855703f412b84c3055605ba261c0fd02820cec22ac3571dd50aae444822301fa023412b828588aa21fc44186e91101088e12c80fc8407050419d8eea81fb03f4089c367024e130c7a4852d0a4e09742f940fd811a08ec12f80fd110605b442683451062204445385750bbe3b24462877105b60ea207ec52d0a4e147c008801b0a62088c41b86f30dda211442580331112014407e82ed106a080c08982cf1b31088e12f808d0476088c1558739050a1fea39cc177001200440ba859d00660bb403c81d28557201c37987fa844714b4293851f0a6202d402882230022006c43a86f30dda227c452803311120bb44318113054b0b3c0848d98844705b41a685750e5611c4396874f0e521cbc05a813d0d9214042ef873903b60ca420180d50e02088c2f086e506ae1ddc42f887305560a941de847d197e21ba3bbc3290d921bb40b5886a8e73206c376882e8bbf167401982ed080e177c2f080d503b620722efc0330a0214b428f81750c261b9436f85df19921ac41de442d96e610b443d47318312315a2d1c6190b46186a370c59b0f911a9e1278ee88d330cfc66042418a96152436a4119800e000c08c408b8482022a0f7c4e103dd1a5e24a86988cf70cbc6284679869e1b82227c4e1089d18e62a58dc48c030c2c398407f87be01fa083c349020d0c461a4867882d71de40b541578282055a0b9c2f502e506be0a181ae84cf0c4413341a785a6069a2d6c2d30eed117e194845e8b170d3c40445698696303a2b3c503115a1b8a2adc50308b30ccc1a984588a7f09b431544d18cd23d1a22cc88f1e910e961ac8314872b213441b86f110910af615e839511061ba43778881051a21ea1cac4550de21bec176803311790af629685270a3e14c4461887f0de6115414686a6819321a4064885e805b162c01642a7868e30dc26a42918592098c64b423182ee05e411840fd81fa02e405b87f481fb20f405a87fe811b0234625808d18c605a205ec395101902ae12e816e811b03f419f808d09ca36246ef83e30f0a056424781770012006c0ba80ab0c223b2c35f8fb903a5023607e8c6306b2006c00880fd18c60d5c089808d091e0a9c6ef8c1d017a0d6c19f84e5057a092437b886b101e212c08480b505210af600d801102260a9c60e835b112e20344248109072a090c148cd991b2e0bc464a8c5484071fd40848834817b0f8c07e408d81fa0cfc27283e31bbe02f415e82030bea36243c2885b0c1a184440d815910e6022404a82530ff605dc004801b02ea20dc60e80b51aa6351c6a88d491a9a159c046420381fa318c1ac80bd057a1fec247888101fa377c1f1833f18c61394008883704be307405a820302b20d5c42f8f1105a604246cc829105e10af60b280fc817b03f40b280fd067e02f43c287e0817b03f419f848f02f205d410480bc81fb0af47fd80fd0fc10af607e8739074a123c14bc5270a3e0024008859f00f2204a07ec73901fa097422c40fd9ff61ce407e82bd09a103f67fd873902f605d419c8eef10b603f414b83a509a321cc2018874874b0da422c40fd8012006c07e42bd891e139428f85310b960af41f583a50da9123e6d8803288b305e40ba8333041200b2229cffb10a508c61ac823086cb05ec0ba8335052d0a9e16d82cf10d50a361768032850b1bb4407423d85be2b2a11cc669090107ce11e835e83df13fc24a850e83cb016c01680ab05da00cc0b640c98de221b2055c05b058e00b40f9848f017a02ac14880c902ce079437683e310610796016816701f20b1c064829101d218e40bc81e506861f743b887751d9211c4142835907c607bc400853f108107be376848d026a042440841e58ff20d1c1d487711d920a9a0aac09102910326074882f10d60c6c12287dd06861dc43b987751d921c74238815502a621ac008801b0226203c0848d650192056a0aacc1702921fb2055c0bd00b607cc1638155015620bc43587dd0eea11c4435880f021232fc44940ab8c7208e424783391dd60d0405e805b03e60b1c055881907521dc476482a70ff102ae31c8239091e0ce477580bd005a002400b836509e6056404380ab03ca216c0f741e586820ce437b8ddf10b616bc416831b06b22034424810903c908e602d82c7017a07cc11c886d10621f743b88ec9091e0d0c2d6845500020afc408853f109908e602d82c703e602f411c882f10d61f743b88ec908b108e637680bc82ab00b424780bd04720a3423e815508a6059a22ac455118a1bdc46144558dda1bc44604453866e352a0aac51f001214c40bd8175002e029c0aa829f1d961972146c51f001214c40bd8175002e05bc0008337053e1974279815901561bec37c885b118108e6247802d02f605d411c816f00020cdc14f865916e508e623e84e10472115422984bf0a3e0024268423989c211f405e805b091e0b1c28f8009051a08e427f842108a213461de838a847318e411c855b1dd60d041d487790e5e13422adc8b109262232268c48705fe203a11cc82f090e209a05ec48f03e600b442f881b001205e4008801b002e059c08987fb0212002c1ac8837017a08e2247c1f300b600b41784459901e1e1c452442d8b5a22e437688bc83e7016c16f81f306ca0d5c016881b10a6)) (q (ReplayFast.packedGroup 6 0x117e11f81db08bd1a9e33a81668d330d2c084868781de33b233ac10702ca19d233bc0b5016e29f233acb59080e2d1232fcb5108062d6232ecb6d08322d12321c40116b119061a18a4a89830d24260463b814a22da113ca01044d189e17786c688bb0ba422e462585d2317a308c6250d0d17e61968a08820f041c0b644f5848a2962083c169020e17e42ed800115c2270412a82d7032e13d4334856b0b162cb22fcc1070bb6041c54580c304ba041c4e08bd51ea602d45fd800115c20c9436481690662317c163858b13820d3409e8b2d022e181c320410782d217e4083861104a2190a308cbff04a20cc45f686f51801041e2fc81690c22189c321823b06d2095c377863b027a1b245468a29114602d41a6832903b61cb43a782270bc20dd47cc82a101862cbc08481071b31190e1988bed0c771bbc3758bfc8c4f1bbc4e14611938e2a445ff86f518023964516808b17b517e60b483310bf2189c308825518be065c33484f706622fb42c582e90dd62cc42b58ae48c2309545f686108c4f095419889c709ee317c0cb86690b160ba4599856b15cd17e60b485f90c4e0974375863b0dd604f43648331114602d41a68c1518be030c163858b05d2045c5988ae502120c94320c263042e365a31dcc15151d189e12e8c150c231bac4e245f988162f6a2efc4a51b3917660848b308ba7251411f895a8b9313cc0a845c19bbe016c30685bd8ce61f3a10bc7290e561c043b18216867b0cf410145a585de126c370423380d208ca2d0c4db02d115ae6418f548ac3001c215424f89360ef203dc1dd06b217b412781971de601ec313857f02061a9a29fc25b05c913ae19981e4897f17147ec44bd89d600b436a43f58ca63b7a136c6c10b2e14fc00b41ad8cee04fc25f81ad1f363e642f485e500b2226400b41ad84da06b2184c3f5058a0ce432684b9096e17142dc84bd024e0c2431586df0bd201621cfc263059a1d9a186c5e50609033e16a83470619028619f8561073e033c0f8409b8136028400845678a96152434c4561808a18146d98698819f033c34c455b9bbe0f8c2dc802d0bd22b320b9c1730561002627580088a8f17b45e6438f867e13cc2d281f1008a02241c785510d3114ce12682b88a63021c4c0452d8796005a013c0270b3d149e19c83c88a3f0e6478e851700060e2a284c38b089d130e1cc87bb098513261c48387000617e2261c5e90f9d123e223843b00fe07c223cc4e7028213fc1f18ddf0a9e16e411187cf0bd2016401e862100fe0f3c61f81f088970c7416a844b085d11de1ac820288b30d6c09040f38c6a03ca17cc2f906bd115638e876e88a71e543c6444d867e080a216c85b067e059a1fdc34105fd0f261ab8202872b0cb47bc4381865e398a1b2c42f18521302188c4e50d761adc36c83010a510af616582cf15610aae27286dc8553332462042a7980a2ba45f78637180d0876125821c854b0c7c3648347059e0c44284429980022af214bc29701da03c4487429791de03bc55c428d84f618ec0c0400980121162142c0090ab509ae0048566846300245914223801222b2105c0090b81068e00481a28407002413541eb801216820f2c00910f90646004887082ff0024411417b801215820bcc0090c8105de00484c882eb00242e44127801205fa092c0090791040e00485bc817b002422640a9801211e2046c0090701016e004886680b3002442b40518012211a01ec009107100ce004882a805b0024321401f80121b4a00dc0090205005e00485328023002400f400b80b215aa004c12502da023400581e5005a00240b285468013147c29880170066197c008800b03ca14b4293803d1102220c429822305b239c4178800904061fec1aa883700a211da004c00b0012006c05e80fb01da37aa01ec01700660a94016401780160794016817502f21c8c2e78ee3002e0024054803d05d205dc2e98298807b05e400581e51dc6005c7ed8364805b002c01e805b06c200b201ec29700160794296851f02f2006c0bd817500660a3401e83fa8023002c0f2852d0a3e05dc0bc801b02f605d40088127091e00cc14683fb0ba600f639183651dc6194c01e85d8824f05b4008800b03d50046008812580160794197820b0b5e00840934011811a002c0f2851f0a6210b41428231054a220c14c8125066a114c32f82230fc620dc0bb80090022006c00b80fb01da379410d8190824b002c0f2800902f205d400b812485330a94440800b046220dc28081e502f205d40a0833b09ce080c3fd820b041211542878341016a054c42f847d053204241698073187a056a152c501001607940bc81751ff6050419d84e70416082428781530d7e0a6622a85010016149c28f817702f214c40bd8175039a0744178860b053e1b7c32e84950d0d088e440863310a5016e046800b057a016a089c6111bbd03f611d80d481930c6415340bd9ff61f8a057c4ff09320ef2005c0af04a6002c04680bd0836230a05ec0bd00161bbc057825110fd02f6379800b815e176c12880af06b2023400481790022005c142803300163fec3f040af8556088c0468113019202bc155822301fa023429685270a3e0044298817b02ea0a1415e8033066a0a641b2862d0ca603a47888051072a0d2405e88830ff621dc05a84d702ee04244508d951b3221e415486751b4502f6298851f0a5a) (ReplayFast.packedGroup 6 0x1346d9821087d3078410743a583ba0e921e4c67d079209c441282228793145c28d851904e23d6a15ec3e9057a0f2457f4233846626f2225c3bf0dc90fa615e83e8885b2a1405b896287d30b6c16a8aa687930b6454f431386262ac45bd863716cd0c4e7c98ab30c622ab215ec2d305790a8e2ea85c3002d02160428010851f0fa414783ec83bf145c332408583be021204fc1dd0496027a143c03703e1005600a84270d55061e002810103e1027e19d81868133026404f42338c6e18c44b741ff83fe274c37a89d083ff1bbc37589ce832b1414058c169010306541198107032a05cc2798e3707c6054466e81410666097440f8081198e07fc14387a28103041c0b98333032a097440f84f31c6e16e41f18151028207c405882a306c20c540f38081000a003403c8224846705cc083833309e638dc2dc8197046615c400d428786c20ba414342a384ba1e8a148c177032d08ce12a85ed0c31003e00780030201089e09385e906e906560b981650329082e01b8101001e01e20fac4f30415067e65981f517f106563e1872317ed05ce0838195085a059c083816d032a362415f84f50546030c19f83c90a0205cc32f8ddf0b720f8c0a0819f0d0e0bc46dd860d0dbe3b2c0c8848f1cd9067e083817307c61964083816d09463b2a0b9c65f020e05b40ca83e31b1236c402d859302e608ec27a85eb033e193c11986b30b0505ce0b98106832b189c083816d032a19744e18bd7068e16947648771044e2ff416d83a904f228a2113cdb104f22b8c0678a2883f30b540768b4c82e70f8c316833f08ee36c47298172832b17e43218195082a1bdc5df41958bf2041c0b68643052209244448195162a0d0c225419582da041c32182910aba13940ca88891b620c4c0fc888906260924113835f0ee21dcc764871d109e19d20fcc24905f60d0c48089f1109e1f640fc455d84922224320844b111209246d886410626089c1af87710ee63b2438e8767109e233a148c10702da0cfc23b810702da394c1f1862d0c8636c412481738aba0a8c2808889044e05cc18c835f0ee21dcc76487570ece26dc4bd80f1052105ce1138a3f12d605cc5514227859e0b545514173868a04240b9822702b5112e6d88ac7123e0c7422580ed05aa13641af8bb90ee6192c38e8dad0d4e0522113c72d1d9219a43a78771044e1b7a321cb6d0c862d42182c5ed060a0b5c25b81970ce619bc32a8059113119560938814813f027c0084313863a0c6447a420b832a0d6419f81410f6a082c1f18ddf0c7e19242ee817b0caa3e640588271198e07c2105c33f07c617440bf863f0e710656189820b032a1ce60bd867310291c8e2068bd48b6b19bc0bd41f9812a16d40fc44f589ea1c8a370c6e1024d1c8e4ec824313fd1c0628d900a8d7f27ac7be46778d7e18cc33b46bf95b218c45724641868a190233bc63717d50a8e33b82a28d4f1a9c04a809311b51a9e5098091123d041e0838bdb080e2e8a152c17302b619a43968ec90f9e1d3c3b882278bc2089a0b9c347059e04240ad872d0e563b243a787630ee205ca083c457020e0a9437882bf0f191a1e16d82d515c919d64678575125517e639c8bbc8b4b2f5c2ba89c2854b115c08385a5054a1a1c53e42a584860c7c28086ed0bf227145158bd9016a076c09d82a50bc21bfc59845f984860d1444485f906be0b3c58f8407161117e63b88ec911121d9c4d68407132d16962d28457020e19d42fc4687880e299a33ac5cf06b6382c0b380a50ce20fac7fa86be8bf317e422b4627883210345c445f98de21e322b0c5610719169608384570b4a17e43768bbe8bf31bb43bc45a5863e15742d28a731346090c4448b150ece174e16785e68b4b0c7c2d2840314f9169644482430aba1dbc3b38ec90ee20d7c1678403163d15761a3834512b5115e08386750d4e169415f8456822b3f4408a4457820e1c043bb85a50aba17e408384e31e9a227470585e90bca174c251825d0c4e1c6c76487670cfe0ae40bb8051070a186c1f383eb0efa13143d284568c4f137c21784b51d4627922fcc5cf04b6186c197889d1c16317c061866903820834043828b0e361c7c76487050bf219dc39187c88bf3030c4ad89c5135a02e4391455d8c4e174c280813f049e17e42ae87668ba7256c4d68997128a174c05c80771855189e12d85cf18cd169608387010f061e143c685011ea23d340bd889d0b3604fc19585a50d0e05e424d86268d0f10641b68b891b262e4c27e834b0d0d17e650d8a2513e213f434c45a5932e25ec03b85f90ea216944db45f9859617e44b547838e02041c3c187848f932a3c7a98bd88f0b1e14374878d97ae101c5cf478597fa10345ec47838a0204fc3c2828b0e363b243b387828f0b024472c8a290832281a3c1c9c30832265a3bbc701020e1ddc15f878314e6268c3c2828b0e363b247a98bb08f0b137c0488a1304b60cbc62f8bb11ea61ca438e842f05d22b1a3c1cc4f0e421d2438d8ec90ede1d9c2018a7d08be097440f832f143514fe197853e8ecf19dc3b384fd14fa2c7c1a685128ef3100c5ec47778eee2ef42068bb08eef105439c476f880626b23b3c7f11eaa292a39cc40317ad1c06380892a8e4711f4197825b0b9e317c30d82c703961614356862d0d9e309c06d8dc08e03101c48846dd83b608fc0fc46d384b6317a35fc2590c35))))) (q (q (q (ReplayFast.packedGroup 6 0x5d433f86830bca09ac30d42918bc21bfa111c17702350846653843283ff17a42de41bd8ab611e203dc32f00f506be0de8210830f377c2e288b509e60c3419f814106ae195c1488186816300240db404f8b2e005a004c7b30826002428280b109061974186828509e607fc0d781170cb2088c777830908220e3c2f48e2106ea38c42bf857d0ae2383c7138e2f074e14ec027825d1c25088e111840b1341088e1118e051dca102c562422388162c4a0d7c223035d197620987b306620d4c731865c8ce7042c0c9465d88161a1a0c9c193085d1516255870a851b15141464659821e042c4bb4657861a1044326c5170c9906be279833f052206ba326c5e9046108de11b871a89d70b5418c835e83e70c6c1a281f2846f1e54608419381da064a0f3c32f0da507962b88618835f377c2e2830d116a0cc40a08353046217a40d784eb00b219640f38005046d061e11885e9035e079402c8f2f1ad6061c0f3430986121e4a321ca530dd62942308cb270dd62c922f5c10f021625ca2e4cad50dd62b5a2d3c33108610b160788b2a8097193416282e10b8a16e4054804a8acf18dc647455d85be3102148c30d0522171436d44c185be36da220c10f09810dfe16e8d8c850b17240b4407b80f60e92111c3e30cae377c0a0832d09220ae42d382850c1a08c20ffcddf09e626e42a7822700b506362bb86108013088c0ff80091c8a140c16b85670319088e24b822303fe0dfc33986850bd613dc7aa87290e3a11042ae86f50c85110601084410cea197437a8e5b142d197672d8a148c871bbc2668bca86ff269c37a89a8844713d400441ff80121414111850306b2391427a8c430dc607fc2f785f1032205a2111c0210012141428183591c8a13d462186e30bde17c4321837f0322088a321c00909ea141428183590dc619a4722868507fe190c325c32d05d21c0a204cf3305c90ffe2668168850b13cc6ef85dd0821088e1428223139e1be44c542858df61bd41ff8b5e844713dc34282230e363b247aa8afd0df22cea111c4090df224ec1ec8a34801306dc14284970a060d4c34286e31e921a042098a79148e1bd43758a7714f617941118009032228ec538839f11c5141e4b186eb12c112fe1998430850b141c0db8021092e140c1a986850dc63d2434085e1082619f4142800909e6192c25f840b0cb912fe14284f30aa6088c25f862d0d56102c48d46ab9cb6102c38f8b13158a1d64182464b8d0a27bc46b8a1714221bd41cf864b142919f633e823f03b61a1c06a89ab0dd626a2343cbb70dd62ed233ec7f3143119ee4da86eb136519d649186f5124917ae58c86f50bd5057e08482d302bd19ce37786eb178d025e1ec80970a29190e27b86730cea1bd43218b3c8ceb2bc42b58b3e8ce713dc37786eb167615ac5764665929a1bac4a5465f93f21bac4fb44cd89e60a12220c4cd050a11022aec55d09e62f2232ecbb30dea2ed2325c22313bd17ae3428b1a8abb0a145e4451b858e04da11ac2d904690c16191855c83eb0c140fa42278a42089a22bc6cd08ad0e561a7839486ff146c1bf41958042065210ec1dd0439175635788be847b0d5411e43f7849a0fda2e1c2ef05d2198210fc2c9043d05ae18d816a8347016c0d14191867e06422b3c6f90df62f1a111c30d0672104401e84b90dae171402c82230dcd104619c803d0db110262048b5307fe2d72204c40908222d3a2a0c6f90df62a621e4ca5f0dea2972143c0ef155906365a986f516a9010e0c68043007e07c2137c035050d08de080807d03e1077e0e7877f03a906a60ef86c0820719742f940ad8ace167a010c10309ea00840db8103049a077419785050f3605a42a085c30ce5028e197824d03ba028c3cd83511e961cdc056857b035209bc32e8016804306dc081824d00420f241a881dd065e3cfc18a867b05d20cbc126881f06a2329411b43c9865e0934010881f03ba0d4433d82e90bd63d2c39b81b5044a140c1e481571729154e2f2867287931b8c1e486e48207040c2a981b70a0a05a412b8c810c7607840c486728aa706dc08185051c12030c12b864b044a02940b44103836e040c70442838baa2a0c05b89608207030c081426b8b32005a081c553036e0cbc40f81030ade06642a981b705060d4c2f2859904d50a0e010832f0be60d4c32581e106d6197c14186648207154c0db832f103e040a339c35304d5040e282810302d11996010832f0a060d4c3718225172a0f22081c553036e1994081864b865e0d4c1b5864b037e1972332c1b70aa6197c081c50306a61b8c2f4867d0206186a32fc021065e140c1a9822506d6192c0ab82e917ba209232ec1e10f0119661a78f2e8c970efc11b46438ad62bba008c1dd014607743cd819d02f609bc00840ad8e6e06740084021804205c42d780ac88a318d44df43e99faa0fa202fc421006e017c03c4037807600dc22843e987d217ca02fc05f00c61f52033c06700ba0752320c1430e75189e4f58fe48aa7095c0db420f841e154c10445f99e5e0a8a2f5cbdd0629175605c80b51365169653086eb14bd160e2e788608abb098c0768c468a37146c37c86fb0de6302228dc51b0dea1bbc5bd451b96ee1bac5bc409d8a3602744c3451b816e02e44a844f58a060b5a263c4b9098d105e12c8c66813b02d452b40858816105c20d8b8c8023021404e8010891f) (q (ReplayFast.packedGroup 6 0x3d3412e83530a520efc2d485b304ae14b406f8501065214ac4ab8959118e258404884b508020bbc24b874d0e42255431686370e92138c4a7832d04ce07da295c25103661b3437481650a0210344728a83096a04fc24b871b149214ac08345578a2e155a0d9c25104ba095c4ed816511d2007c54d8a81096a06cc38d8a4f1d921a1408387e712bd06ce128825d1502095c0b2801f1536276c47484b50e363b243c3895e825f0d3405a81b30a8504b66fe8e33023e3a22095c12b0b8e04bc0968cee825733ec70e812b1bad10de21b82328ed7042c087897e8ed3010c0e847679c7a15a23b0c54d0aa2186a1fec01f16ba2d4c1fe8b488ea302d41a68e5b0f3a147239dcad3080e2afa004c00912650a9e00482a68533002414c46078012181a39cc00918091cde004895c8e63002454b47278012301a391c00917891c5e0048bc28dfb002437e470b80122fa237dc00914991be60048aa48deb002458b46f380122c2a377c00915f51bae0048b368dcf002459c46e180122eea36dc00916c51b660048bf08daf00245ce46d580122daa369c00917f51b0e00489988d7f002446846b380122692357c00912f91aae004896c8d3700244c446878012272a340c00916e919f60048b468cf700244f3467580122b22332c00915b5197e0048aae8cbb0024574465780122baa32ac00913e519360048a328c8700244a3462f80122872308c009146117e600489128be3002449045ef801223da2f4c00917c1179e0048b208bbf00245ad45db8012239a2e4c009151516f60048a7e8b6b002452d456780122a522a3c0091781151600489ae8a830024568453b80122f7a290c0091399141e0048ba88a0b00245c544f780122e0226dc009174d13660048a6887d3095c1f44155864e055225ec2e70d890a961678109068e090c05a82a487c319a4252421d87c22ac20c4c24b0312151c5e684b706760cbc0b341a18342242c203891a8343103c201890c831312f41aa833b03ba0504797824b179a08740bd8f7d03121cc42a481a0897b1afc10e44b783ba309477444b385b212c20afc48d02bd120e24184a586b214a2241c5b51c751146376899e886f10dc4b4863112e110de3198450885b151429d83c507763a5a06bcd0d01ae35da205c0d301b6338a119c23313a50f8657886f115d90d9e34d8eb683530e642b981a880b313cc0a083e31bbe39b403f80588003002400040598c42016219ac243068a179c2a1430f8012176a151c25105c60c3a10dc335030a0f841518c5684330774126832f1d9a0c1c2fc41b7885a02e405a89b4801306dc2f4821b0012086210dc5e904361ecc19883531cc6102c00485c880cf019c0ef42c9859212ca042c5d71fc90026004808482f317bc0bc86e10d85065605b80b51505032e26a8b24801306dc10d8008804310241b3843680131ecc0db8331096e00240cb84f508621e2416381070cd2120c651840b0c2100260db83310862002425b81b706a6008428186e30cd2120c27b819509ee06dc1a985030dc619a470485e10fe2032c395823f0ec615a432f4483881619ea0cac56b0c85032e27b87f1069a02d4396874f1f1e102c2f84021801206dc06184b7020e045c12e80210196190c77285408197141405a84830216177a010c10701861414332867b0906141c05c823f094a36f2004c1b7096e079c01081950186096c28280090906029431d81bf094a032a25bc4db036d06a61cc87bb0a4606a2259c319096512262cc85bc809f014430b861b0bca013a143c287046303b40788906838f0d5c18686e5097a08c425b85c50da906be0e381ae837b00640de430989b2314a0cfccb3033d0a366c4830884e3135c2b3422d891218ba113c5210c99050e28b8226816302c452040e781ce09c2008c22d002100560a18014805f00bc146464f9ea62f9a31cc041107510462798ddf0b721042314c70903e11456193851519ad18961d78ea48c2b12e46d744238846005a2f4c1b7079202122e3c7271a0116f62e3861a8a3b08fc7c743c9865a0f22058c0b1081628f210dccdd001102c60db80b10a3a16f2058c0b1043615040048cdd0dd6102c54245a58476189210dc21b0dea15062058a8287930ba463b40b1816215041e440b181622dc42d286f90bd109c631482708837024c04889de8433106c10c4237846e0a52267c2e90535062e0c584ce8be328843758a228bd31bcc54e45bd8836086e2058a808433102c5694217827a042410b815b043608643b0457f868e1daa2bec6830cfe01442744571869a334a2adc26306921da22a7c6391f16153c30a452d9faa145c77a442b8e0210aa274c3eb09d20e14296454599b614ee1db83c10786349227cc045071513be2bb8016835f2e640d7419f833e121c3d8412789de172c36a863f10b60c042e8830d024e316c00b4097864e025a25ecc5d046100b6186864d005912c607681350326151438944799eaa15ac6d487290d1e1d5c18241b39c063e3a0bfc3590ba211e40bf8303096205ec0d98016896318fc38b44798a4217c432a44138ee212c465e4043867e13cc6ff804280370c340cb82d7096e006a016c30d097a00b42e2805902ee35ca079c41f08fe03ca1d3c4f90ed90ce62b780ac84070ce4101430987de381c31f80590b2616e42e28db105de0974327880b110905d61ab811b0dca) (ReplayFast.packedGroup 6 0x2442d982470e36145476482fb160a15d44ba4127857e1bca04bc32b0de6025c58181ab0e363b243748b0d024e0afc522412792ea3d4c582409781162bcc37989751e9a17840d189ed024e291404b81e704b6173c58280c30c363d4c0e5872908aa0892093c1270de5068e26f86f30ea22914093c2bf012f1ba4586408b81162c4404b86ed161d025e04b8b0308062c1204bc6f301162c4428086c912ea04f43788897057e382c1278a4501862c1424c82f5160e3d4c05a84fd1612045c1b684d7083e1ca43838d9a811725d41a386f3012e2c3c6d88aa10632022c186812703fe2c1458181a3110e23f2045c097161e2c340458a4502fe2c0c2008b0481172c340fc89ed12ea022c58241f98de609e46c48b03082a2c3204bc6f309ca0d6c37b8b0d06e627b418d8245012e23f43e081bd12ea15fc58440978de6139437b8b0d06e627b415f8a4503b60914769868903f22c0c1eb80971c7e0b420fcc6f309ca1bdc586837313da024412282bf1da62dc40fc8aa086c30e2c6ea838883cb051c14b8c491585058e344827306c2079437d83530b7a1cdc14284fd02c615ac61d85c886c31a142e485bd0e6e053c3f387290e3a1f442c585da864317d418742338862006a10fc32d06fd0876119821d054e087c190863702ca24fc19182950e363b24327837a8643087c153836102ca24da10fc313043a0a9c1b18bf5064219dc10f82bf15110d8e189821d054e18dc1b1837b857e2a721b1c347048613ac3b88ec90aea2f9a10fc243043e1a145944361854e08745fa84df085e1c6c76482bf15122f447a9823286430a9c10e8bf5064a0afc54483610cce05941904361854e0afc5448bf509be08741bd843686430c4c21b82d50669087610e83610625087610e8af1054e140415f8321148608cc56e82a5154e1a1408d82390ced0d8656a8af10da22b741b088f9052a10dc38d84fd1d921a643f38362843b2bc421b821d11f20cac56e82950e363b2456a87e70f0e0d8e33b8685154d087610e836182ca0a9a190c34505ae290a142c4cd0e6e02e42a2427f8c8608fc39b425583ca08fc32a867b059a18420f2c6fb0ace0b34058401b803605b2080c00d09e6377c00c85b90e120f3c0f881010995060e19f81830032003c31441cd839a09bc03c401b83ca1484000801a83f7300c182401b861e0a140f286430d5e0794355830f19ba006c04a86b280373c3c0f2832105960c3c66e83330d7e05046ef83e30b5e16e412a8cc703f6006c39b87cd03b608fc36e83150e8a0d841b18c9b193e1e2a12ac6bf07c618b46ef85af06420b2c131830f03e203a413f875b0e921b7400d873683cb0c3c0b6838107fe006e12a83330bda065c0f2801a899b02d405b85bc87ff0ccc12e83ff099a2fb429543ff87fe181a266ccdd099a16a637a84030bcd133612e80c30b5216f405a84cc8b53097405b84cd800205a445a84cd0102045c7728d97016208fc33d452b99ba1c5c201853a87031b9c1a580010cae0d4c2f484fd0f0e02dc2b5872d0cd21d3c0cb83750dc61cc42f085030a3a1b4c326866b07021c9a229c2ef0b5205a2059c34b027a1d940ec80b28843114c210852b1a51171e085810f12f1112e2258659162916a619887028a1307a4049809112150a1e227850884630a1c11888ec889f113c0228d4489631cec07684b084d7165413545a58f823782072c4950d2e03943ea4579867630e22aac0ef0cc9024e049809503650b7e16f8db88a8f17fc69c412b822e0db4095452d971a29ac05d899a8a57114c1d68d3288a710841e083ab1a5510861e283c30c49004e21083b90025112e32c810913450aae2aa82aa86170c2c4e786f113a5108621083bb074634aa210cd25075e3a3a1c9c98b0dd22632185c6f70dda274217ac2891f921f3a133c4531821069e2a3803316a60594491889d0cd2007c5e489a7034e1cec3e8871b0ebe15a458c868511122ef45e384fb021610820d3c03316a6069c3258a76834f269c2a3803316a60594491801f1792137c2808f490bc21d4450a81a71cb22f1a0d3c267016a151c0198b53113a19a42808f490bc2069c1c98b1884cf00cc5a9832d0b49069e2a3803316a60594491801f1792137c2808f490bc21d4450a8257057100ce2a3830b177a099c53b834508962f1c16d89a7199e0cd439582f506360c7c3b181a7142a2f240198b188897099c53b85471112112c4d3426786162ef422c89230282151c1ac844d17920c7c37684a5178e19a44448b19134e0b3c3cc84bb0afe098439d82451dae099a185c4591246151c2958a771c8a0d645e3844d061514ae2a389a70d0a112e1528b1883f30c740fc430b8dda2f220f0c501061607740f0844b0a5112ce1cc87bb0af21f3a258c73b01e224d2213c4b10952064a210c4870965104e334889c820310842138100859329ac1218b4885431bc437b8bae84cf287c2038a0a843f04241648413043d07de27e85248367235420388d8829f09741878251029e007c0d9840d1509053e0a7825704a206cc4eb840513a9053e0d986e904ae0974128816503ee138406185b30d9a3d341a985290a0214b41df80df1d7a1084083814f081a255a0a7c5010b66053c47288eb016e04fc46f82a10222367a0a7c3290122137c0a7871b1d92103426a8a83027e29220fbc251036608ec36686e902ca))) (q (ReplayFast.packedGroup 6 0x1c47fd808f0156006416d899f02c205fc0b9408f8172266c03880ab08b2025c05c82db13221144019895304863fe46c48ddf128616bc18d81db012a023c0f940b980e202ac1ad8ff908b2025c16d8033068e04f40ba81730dda333c7648771075202e40bfcccf0e5a1d3c7fc8501068e090c05a82a5066a022c17b89e30dfd05d60ba80aa827b01c409e81a682eb00cc7fc81bd02c2049a038cffb1ff200cc0ba8a6b0062013c0388a6e82eb3fe40278ff91112022c0d0803100e20a944cf40719ff2139c28080710a1d049e3768a6e819314040ba409b857e2e32019c0331ff20afc06481e91dce049c1a3831b06b605fc0b9809b0116174c26a409b9ff2222404d417f8066391404dc6ed015500ce04d803306b23fe47fd844d009e0a8204dcff9057e0d641ad8bad089a059a019c3591ff20afc093834701920c6c0bf8033034e2eb4226809a8067049c019840d16f905fe7fc82bf0de2069c2018b8c824f3fe415f899b13261bdc37880ab133e05fc200899081933fe406482bf06b2049a064c1ad1ff20d6c28082bf06b20cf4371866901922eb45c686ed01563914444866f02e6022c20184bb034e086c39d40c986b23fe428086e3035a0cf41ad82490de20a840c18e45111219bc0b9808b0192086c56141ad9ff20afc505840d1405060e0198b84824f3fe44a1899b067a049a09ac5cf0c35033e2e78416817702ec34e868b06cd02ee05d8ebf0d263ad205dc6910d4a3aea055c135133a2e3c26d850103062d2c1a3883f1d921dc40678baf0d921bc45d582bf14da059c12180bb09d602aa067c99d171e060c5a5883f1d921dc41a384db04f2283406783a91582149c2d2418389b6007c5c7899d03061e1c3f3808b0d0a041a0c1c99d09b6059404b801f175e2274334818315820d4c394871d096a0a2c5068087035a0fdc126858d1d9906b626d8165012e007c5d787290e3a0a2c04384b5141a267444e866903062b041968f4d0aee06b41e48baa835b17d41f4416b816a0d342a1815b020e04240b541838fa21c6c764875f0ad2022c3428ba10fce2e3a0b7c165052d02ae09a8ac1141a160c5d540a987a2381a049c387071a18e41de405b89721642025c09311e1010e049891d01222842018c0310d9a06b400d8885051a059c36681ad0b82006a018c6cd0062006c02185930c1e016c0e84043806202ac36680310036183464c85cd0152012c0b784f3067e010c0c1805b056e15ec0e640a98d9a00c400d81f70b8a16e405484bc83ef00c4055cddf0156186a004c0090aaa17ba018c1f90c1a17140fb8d8903fe09d431f8031051a36c43b4816683ff07fc19f833302cd07fe0fc85cb1b1236c4649828d02ce060c7f48d4a83f30fbc6ef816683ef164c305805b1da107b628485fc83a332640b7409b83a2025a019c5f5027a07b419083470de217d401980971db2026a0f6c32103da0d6c444808b054a07d60b38889011636c472981f513d2299451c8a6308fa07da0f6c5f5027b04d437686f7061e2eb40f68097089a0d641ab813d14d507b609a86f7068e0c740e8c887171904d65c18403171d02e64ea8d8914dd026e5c2899f110e2e42038c6cd006607fc28082d709320204444811706da126c23e831f01160b3c273834300e215fc17f81ed04761cac074859d18ce11c43b18137018601cc04d86b705da1b8c1808d4b01d6083c0e8409b81a63662038c31f01160b3c1a18991132a254c121835f0ee61dd43a3878f08e2117c13881351286259407484170e82081c2ce82ed04b23232027c04f0de2013c2fa8889011627a424c8081021e126c167835b022e068c0fa831104f2092412f8e10809f222404589e909320204087849b059e045c02781a3089a07d41888019018e14b46cc404f863e1b244f484990102126c444808b059e0d0c280811706da013c4cd899505ae07fc26b89530732264c061824301720d7c6cd8c450ee20fcc1d3404f9112022c08482cf09ce05041a1835b0a02116c2bf82ff022e08ec39584710ec607e416481ff1c1616741cc80c308fa013c63381ed026e19bc07480730dc60c046a583df0996188421486c101360bb4038820f831e0abc1318243147107e611d82bf09063b9c05281dd0676083a019c9e90932020424d81a30d921bc4019899b172e0bf45c641a39112022c1a1899f17360a9424083e114dd0686444813f81160a944cd41278de2267a04bc097123217e400f8166812f068c47781a11222049c48185f90a02227433488cb09f6042c04b856b02ba022c395813f08e2245c374848705b2245409b82bf00e6030c12e82e3081636ea0d1c1a11222049c48185f90a02227433488cb09f6042c04b815d0e563c0c608890f034601d448b41a3824e240c37483c9122906862fc81a10932245c24a890f0c62232c09389030d9a1ba448a889d0d0a0afc237808b11c2030c08482d3016a36642e18da0834317e470581a082d71a1404541618d0a04f6152808a824f04f409385f9057e2384444808b054a232a09ec6f11229049e376891681773d4c39780bb027a05ac0b082910115025e05b890c8117022c57986f3012e007c588409781162bcc379809702ca23f204bc08b15e61bcc26f8127148a025c4f6897511761d4204bc08b15e6025c72c8b0e824f022c5798097161e049c59a89ec824f049c58684df096a) (q (ReplayFast.packedGroup 6 0xc8c3e8842f029a03b416c84ad09ba2e6c0a48b85010e0554507832f011a29bc1a8824d03ba3b340b8820902fa07f4130827d0eaa1d7405987190116020c10c84ff0b020392046c0150066025c03e87d1029a2e6c03a80ab05b203b4033804f069a32ac0f78ba280fb00fc0198097002a2b0c02781e500fa11f424a8abb156e019c085803f0066025c00a828b0122277419787e70e5611c41a9825706d60b1c3d4407d807e00cc04b80151586313c55a8e0b009d01d601f80150066025c03a8ac3051601f401f8e5913b901f60198091012d01d602780b90066025c00a842f0952019c02784130ad500fe027801f00ce00fc03e8033012e005403a83d506a612d41bb8257140901f60198097002a01d462480e9065a013c03e808b04ca0b7465c889c80fb0d2c0558033012e005403a8c4901d20cb402783d502120b4c44e866900fa3d543958763056209841748cb880fb13f45c34075802a013c019809717360a54077839705ee0bcc50780750116227433484811746125c055815f09fa2e4203ac53314de0ae411d825b175a178c5c8403f811e01d477782b9002a00cc04b803f00fa087a01fc0751dde023c15c80150066025c01f808d00fb03a40aa809a807f00fc10080a7028a01f41ca408d80ea3b7c323832d05ba0994086808f1dde0ae402780af011a2e12057c0150066025c1ec809b84ae283a047c07505ba099419680150066025c624828b01d23b7c10f810d0c8e023c0c281ec811f00cc04b80150516021c027808d8a022274046868309d101d60198097002a026c0748c490116013c7778501011e1cac0a58471170a02bc5d185ad00ea02aa057c4951c15026e027809b03de22741968fb70c8e09a42674067809e0054019809700ce267c3e88965189203a41ea89950516021c19581ab012226444a182df113a02bc04d81ef1f6d02be44e8f4d0aee0d4c196864704d20a7c14d81c106d204d41838da68137138432982eb07ea126c64486c7053a070c0954067802a00cc04b806712ca3bbc4ca80ef072e250c13c814b1321019e00a8033012e0c8c21780ed09ba05244c882790122250a00ac04f003e019c05580150e363b2404786e9015e1c6c764808f00ce02ac37480fd009e05ac05d809b14c503f6027868501163d5427e8b8d02d60afc531408f933e2e4427e8f550fce023c04540bb8e363b243f38106815f04f44b240a9997602ea033c04f002a1c6c764806701fa2594027871b1d92019c07e871f0f22267c05481271286192c4a980af027b0f244cd412785d603ee12b81851ae102be019809706561c843a485b30122378a054c033012e18b432980ae80cf125c08340158e363b240278067002a02a407d810701fb135405c40fb802a013c38f87910152267c033899704e2265424d871b0ebe22747a688890cd2022c220895305de05e205cc889011502be18489948153007c027401580ce013c38f84710156005400f8082802b019c00a8033012e137c3748b9f05b2121c339899a810700cc04b8ba3090e08d4085899e80cf00cc04b871f0eb21c6c76486850116125c0558305009e18b43198e07133e1e1c5c84015802a1a1403386cd020e005402780830066025c0768067002a0c8c38f87050eb211c4027863305b2121c1408139113a05f403986690d5a161412e82e303ad023e3428ba2810722240554067802a12fc033407181060f3a033c71b1d92013c4cf82bf17223d4c53740158e361d7c027808b002a00c4038401580ce022c1318033012e0c8c139871f0eb2013c05582cd073e00540b780a91735005605580670116013c139871f0eb211c438d875f0066025c270808f01da0c142d6862d1c0e2e8c27f8d45089e0a1c07d85190029023e66e81ef133e1e9c5d1406781161c7c3ac8033012e019c05586330609019e033808b009e1c7c3ac871b1d9202bc047849b1c162df43c38990815f022c01980970c6e0c12047c04f16fe02bc4ca84d51725019e033808a80e3227415f84970cd2041c2b4844112a5019e027871b0ebe227433485690806264a027c169006700cc0b2830f00660974198804f103e022a027c6c300ce136405a834d009e01c4055406785321b0c02780ab00ce022c77284f50dad019e2d38032809f023c019804f05320cc405c885b0a0e0c9436486c304ba114c03384d881730c3c027c165006700cc33e850103621b940198985009e00cc33e82bf052502563cd817a809f00cc5a180b7036219f429485e1009e023c278814114aa0d340b5872d0e9e14744fd833b014a19c42f085010a1e0a3c1e583bf0b9e0fac22280451fea123c09a81d901f9023e019808f1682100c5a1408f82ca13dc201850480e30a6401981091dca056c36b872b0a0606c43b1876680cf02d414c834d006619f4172808b04c60424165815b042e1cac3b182af031e0bbc2ce80671b75013e01981b1089900ce0198ff900e21bdc05586f106b6013c24d8499034605ca027cff913d23fea019cff91d963fe403886f701562224045808f054a00cc20a899080673fe403886f7015622240458db106220b3c24d8033049217d41ad8279009e097c07f82971bcd023e019895300e200cc7fc835b0de21bdc53781f5015501c601980710156023c7fd809514d60064093409580e202ac3768ff91ff602545d6844d06ae04fa04ac35b1ff2) (ReplayFast.packedGroup 6 0x3a40be81bf03b230342ad42338a8a100c35941fd80e205ac09c409783fa025c16986f8845b0cc4366816504660c3a113c28b0e4a1f4c19584df0d3e0df2102c16f029a023c69041f7848e3bc20fac7331fd107a6013824706b23bc413486de8323168c0c84027848e009a0f1c34b0a2504061928263059604020e3c24f0505067e16782db1649065e084817b1941050e3768a84816f02ac12a823f0cf607d432a408d88760f8a010c3190e2a11c43ab877505f10026000816d04d60084366808d016e12741a9825d00e20a9c33080091a6e0cc4116836b0bda06d40f140b7816e04460fb816c816f09ac24f80011ff20234010826b0222377406182851b7a097405b4111811a0084366826b020e044432f86db0d361bbc27d85248223023401086cd04d6041c12e8143073239e405785450bce044408b8e12811b09ac046816b0e1502de34d86db0daa197c2ef85b50216135c31b8c8f040a15c2004c2a70942067c0044021804202dc45a8168816f006c7fc802104d6148436c86810bd2097415c81690a7e02dc153866102821284393848d00f6030c6e9402180363fe40cb803100421a020cbc01b1ff209ac0e385210db2041c32686810bd21c9c20f825d057202dc23f87390cc207a4268819683d314842f480b70e62030c11f8dc2838f089c13581c70bda030c142826f073212740f4426f8c16377c0b4426b84d61a1400d426b80021b342818067054e198416b822d818608b425382851ba509a62b7877b0b3d0806037820084c309840b8814b1d55098674e81551d21096e0bc8015034d093e0db86ed013909363e784a50ef5091e0bc8599061e15242a5854d0b36161428c8247049a005402c81a717c60fac6a7808708fa059444e8f4d125a19a41df828b0c961c7c39d870505b218cc356424d80b209265f186ed16b9091e18786a300b22f92120cbf30dda2d9211bc2370296056c69342379d2205d4696420989f210fc28b8209001a3c6a11accf902aa33da115c22b02ea05c468d422b9a2e0514740421f82ea388a10cc10b09f60c9c11b83970cd21c6c2948ec907f5068616d81a083f7086469a401787d61f5c2ab870107960e640fd8016843714043e786e50d62332210cc15b1d4d032e0658bd880a71eec7e480531dd9085e0ba8d38841f05d40b78e98841314641c283ce831b06343714207927203b4101cadf01de23ea0f2c1e51cea05d468942019dba0e8433c417784ca062c0bb40a99e3e02a478d4075815e05ac03a41ff80e204da0f5c1eb0c421b020fec2d9012d0026330800901fe37ea0fdc549002507e62a084030ce907de11d8c1502d107d61318325020107ce041801309360e320f6c62b002d07a60f4813f029a373a0f4cdcd02aa3742058c2230bca1bfa055c567015602c20f2c16f011e343a0e8c05b08e9054e2b182ad0d1a187433687bf0e86002a079c1530e650356001838c805b0d6c37686f7034e0354391801b000222d4342802d0cea17c40b980f30dc1035637b81a71b121bb44d586ed0dee069c15f8a7b048614041ad82db054a2c7434286ff02e617845db857f05ee03520e6c5ff1c65070669d815b1d5906c62a78374822b1fa42eb8114818318c461840b5816a0374387870d095203020c8c6c70d8a064430c41ad811e34d20d1c32b065206ca0d0c31b0afd05de0bb8422832718347c241918c3e13ba0c6c18d0dc9063e15f8a84830700ec0c18388830b06140a6814b1d350616754808f1d25060e2708d42802b103c00a417f880a00520bdc493002905e620c801482eb0eec00a4171877200520b7c3c3002905ae242801482c70ed400a4161876600520afc3b10029056e1d7801482ab0eb400a414d875600520a5c3a3002905261e38014828b0f1400a413f8782005209ec5870029004612580108117099404540c984b20322097c23f025d03ee17480fa8257019c259412784060002089cdb1000104061a4821680230d6400840d7a04616fc07e40ad82e6007c083406780ce140c24c89c9092e059a047c3b700290236245801480ff03b41a5810900fe12a423c407f85b207ec0c9868f06c901de0b98e37020d01c603b801480b3101c00a405781ae036c493404b8836012a01ec4e50482142c19f83e30d7201fc01e85730b3e104402c85731a96003c78d403d9bbe0f8c35c805700fe128c27282410a1600f41378079159a377c2cf85cd0822040202bc60b067100f603f83e30d72128c01e8113159a02b201ec07f071e005401e8077011e02341ae860900fe0f8c35c8ddf067e059427282410a1601c433180570176188402c83cf187e352a038c64507fa16e4269403d80fe0f8c35c84a31bbe0cfc0b2850b09ca049c09585b90b2a00f4135819105e21094311862108f60acc03883148257177405641279b1202b42b78acc80ff0f8c6ef833f0a16111c21d807f1a9502e601d80b8821b39b478d40fd885a0052072c98b02162db205dc73b05b20b545bb40b99db60aac1c540b38aa23db2057c391002902ae0b18730813710bc076822a812f1bac165865c811f395468b83af1cf9023668883a31a1d022e1708cd88107108400a407d8ec20e32009c013002901d623384af08c9019e24b816c809f169c0b440338afa046a00ac0150066059a01fc439098d0056027801f007e019c00a804f0066025c03a80ab00fa)))) (q (q (ReplayFast.packedGroup 6 0x1411b800d1a5a05340fd80df004601047e3803f013e0f72011c01b001a337c41d80cd01b233ac68a81e90c1e031c372401b800a08dc0068d2d029a07ec2a6863d1e72096c00380410272056466f8077013e00540668ceb00ca3414085810f016225da006c005001a34b40aa8d38801b05140ad8eaa800b00340028171042d0036002800d06f2083c0d6400d8b7e15cc1ce82890276006c00682250c1e07e2006c289033a0a2410e8f1f0ae616fc09d80df02020594002846909960034001839d038e05d4675400d803606ec38482590c2d002e07380ab13d5000e001800d1bbe09e40534005800a00ac014806900a63ebc73580df01a20e6c1448e33004a002c39f8735021a05942348159023a0f740268dfd1b0e39947e580230a6a145c0c08f1b04e6003a086c0d1073638cc06a8445023a37f2068c16f1d65014e0348053000901a601580291d3a163c712806900563a7478f85bf000a00a41f5820f02b203ca002c02b0052037c0028e9d0ae60e740688dca80d304746fa40058a3e05941048263000a000c78d856d0a2e0e1c21e824e805300ac6938d390a9a15cc02980290715014e055854d0b7e3c7c0b28003071a0564088402b80e2349c015813f1a6900ae02981590992014c0ac804d1a1214f42368d0508d60094234813b02ca116c06f83dd19be3ebc0158d0b00161cfc39a818104e6054c6a08fbf0219014e0378d0b01aa055c2218d4100d233ac1cd82891f9234140128d3f055a1a3411083f9164a014c541420984123d0206acf1d0732145c06a4299853205540b88df0853337e40a58df2852f05540a28d30833f067c5af82d315e90a4e6e4814b1b990a466c0814b1b050a3e2b7801a83db1ae42cb81ec851b1d841c5428781fa147c0414285850a05c40a58eac850b3a4c0aa8e9e850339dc0aa8e7284ff387c0aa8e2284fb359c0a58d6884eb33f40b88d0284e33cc4088426f845a026428f422d9e720e1c2db83890a2e00a4041405f82ca04e402f421984de0862102c205045a348c0a58d28845b056c0ba8e8c812f04c4116809681a7034c0668d7884df04fc0a6808f1d1d09ae185804b8726263a021c04311ba18d402540a584d60534052426b9d06052c73f421984323a340aa8e968433052c0b88ea480030864000421b84360002126c24d000100ce0198000802f005c00041f383e600020e8c1d1000102c605880008307060c000418f831e000205cc0b9000100f601e800084d31f5c000422384460002056c0ad00010326064800080b7016c000409381260002131c361000109567588000849f0a1c000424b85ea0002095c12b000107860f0800084671134000422f854a0002116c48300010876252800083f31f3c00041ef898600020eec3110001076e1e68000837b06f400041d9857e00020d8ce0b000106be4448000833b2274000419b9c0e00020cccd4b000106261de80008237046c000417d9b1200020b6cfb70001007e00f800082d33d34000416589fe00020acc4950001055e24d800082771264000413989c20002098c5010001044628780008203143400040e789ce000206dc4e5000102ae2718000814b023c73e409f8a16000204cc1ef0001025e1ac802680f70004271856f03323b142f9405788e60002016c5290001004600082bf000200b40cd833b02820e9407380111a9638ec000850102ad0046000801102820cec1d283590a0211dc016819d0496066c0ee86410b56026425b8f3a802300040a0833b074a1404016819b002219c42d58f3a805b00b44f48000805b000404f809700f6013c12580a5057a0bc402b86710156125433080711a3e096c00a8313005a0872055c671022e02ac00a844a815733ec06d8e1080af01ec02780a505e20af4125809f1fc6015a052c001013e029435b84a4814b02ac00086b509490256000849b0676025402280a5091d02de7118ea108c23a3a04fc24b013e07742198359045d02ae12581d480f701ec04bc001067611da04ac001093606ba03dc14103ba0d5419d8f2f031202545e6404f82ca000200dc2470b3d002614e86a10551000602c8097001200040b6835b061e151429d85410036013c2f38ee509ea115a00dc1010bd1002600480b70d9a1b240558737003601ec000830f02da097432180c3050a1a1c35581db065231343198dc302221abc1a482630ab217840d841118d0e0c3c0b6825d00021aac16c82e31b7502de080852081570c3c0b6825d081202ac000800902da1aac165830f00360974061828505de36ea055c0090d5d006e004807b04fd002603d800102da013c00d86c90d9a002405b81110013002404bc30f0b4205b2004c0c302da1334027801b0d9a01ec00080ab00120164317400982da0c3c12e8353001200040ed874b0e1a1c4c0b4833100e213b404b836b19c2037404381cb02b218646df80e90bc204e409d86a50a7504060b6822d02d101ee03d804f861e013c0b6407b861e01ec0b6825d065e2fb203dc16d056a0cbc187825d00f6317c0808169018618ec05281bf044904062d4830f00361b340b68001056a01ec0558009012e1b24197834902fa0424266816903c601c4276872d02621c44074867102b2021c06e810103f105f6187801b0d9a05b400082b500f602ac197825d18be025c36486ab064a08cc038816901860a14338863b1902) (q (ReplayFast.packedGroup 6 0xa042af85390b121eb43d58735018a00440da84331cd201546e34011806a00e46bf85111cad001600686b702ae1af40038021003a019402685f50d761a24038801102aa157c6978d070a72112402387af00d21ef40228db3000a1b3c37e4011800e007400680710d7a055c0108d2b001a1adc0ab86bd00420194018813b020e00440534021838a02cc30d4007801a077409d824b004200ac00686bd0026055c6d980451e4a014c09d809f000e003435e8013008a01a40ab804d0d761adc0ce80510f6e00b2003c0070af210ac763402b8042003435e813b02ae02cc083800f05ce0bbc020810b021e00aa028c4b101be1bc4118402182560144030800d038a1aec35e813b02ae041c007801705da0b9c0df820d004200ec142826100820a641f586cf0b62043c162406180a204ac01a80218042003435b86bd0d7604ec0ab801708660bb40df873b058601841268f6c80c30a1413d82988043003400782e70276003435e8021020d014600686bd000a01442fd80710a8d0146095800d0d7a001435d807100b22f9436781c102aa34ba01fc92d179e2f9419586ca802f00340ab82ed0415003e006813b05ce22aa006c00d001e167402886b5048e025c03d81f8801f0034007812b0025003e006813b2046005c0078040804b03bc14c40178276408c09d800d00a2005c0ab801b023e0a64105811300e60184079817307d6042c087803f035e0094037403f820a033401f4073801a006c08f8fe9053101be3b58b2f0212270a028c13b049601442ce825a80db386c0a58e1880a300340088017027605cc02c8041021600544d04041822a09fa015c897004b00ac2f54011827606bc08b400f835e22aa006c157003a00342db8f391e820102006c017027605cc0078031001a00740ab80111eda3eac01d84331ec215443b080cf04a6184c2f081af00b2171c012805100da1b3c0aa8e3280db26d4035c18f025e288a028c1551c6900967158e2d1b361b3c0db4011801e003401280110c2500960078031001a055c02680250b9e064c0eb4025801a055c02681d3001e003430d8017027605cc114857b035e06940358024807f01642e34011801e0034080809f007e04ec0ab80530aa20044291856101c100462dd81eb00a1003e0068157009a005c0088fab0d8219a4007829d199203a40ab8f6d0aa200ec039813b08fa05cc03c8f6100c21574010876b112e04cc3898ec90f2a135403a89b080571bc44c1402182fe180c2e381cc801f00340ab80111eda154401d80211ec2003a010c1570022082c0068f6d0ba2007401d813b009a005c39d817300f201640368b5d179e2f940e782d501e218dc11d802103f9003e03c800f0c0617fc0964011801a004401580c7003a005c0ab80770a6e03fc61f800f017e089412f81e1012900ae00e800d02ae013409d802b053a01dc3f48752805700ac008800d0202027c01f8157009a011430280e30d82132c619821a8023005c00881670057003409d809f02ae013400b80f5066e031c0b9875301163324372802580e201642e3802a80230074006802502ae005c037804501fe36cc0508011000a034416a873b0de2016456b40d180b22d745b085b313f901be00e800d0083031c03b400d82ae3fd47e380410d6a005c0b3800d033101b6030806b00ed00fe00b836e803b04ec0ab80d4802f04ec0ab806f01aa034400e801700da00fa068c06f027616fa036c01d02ae01b40cd81130d7208ac08f812301a233d40b88cf881a3013c07f406d80da097409d810701a205e43b540d1827601bc0ab8201035101be00e806f01a2004a037c0d102ae013400e801700ee181402780ff1eee0cb4605406d803a005c0ab804f01a201b403b801301fe18140268d7080db0074068813b00de075200ec13b02ae043402781f5023a01b400e81c3023101b603680d18d6a0672036c13b021a04740ab804f03ea005c0928061039e013403682990036319c08f80d101d60362092cfe500f200ec14c801b023e034406cc27d02e2036470a411d80c6408403781de821b04ec0ab825d04a2072408e804f021a408c036411d809e04ec0e4815703ea408c08cc01702ae19447b682990036047c068811582e2052c714406d81fe0a640bc84b0802f04ec80d801704b6031c09d8117069e0974172830300da16740094017818e04ec08b834f009e005c12e82e50a7e0c0c08a806d04d20fac00984c5079604942c981ec802f031c09d8117150e04ec3f4804f022a005c0cd864907361ae40f940c782761fa40ab8fc7018d04360ab8f6d0ef605a206fc20304e603c410340d18532047c13f40cd824a0b0203bc07700d1031e0ab804d03a61fa408b82bb0ea61b02012c02502b60514742407780ee0474094815b1c35029e23081551a0501de0348025023e340c0aa8cfe808f34ac34485890f5a1cd47ac8047004a1aec6974069846a01a40ad8df880d3051411a4065852e34f40ad8eae80a70f6c5cc403f84ea051410f402b9a0605547e48cfe805304c40c640259a32055468d40239446288437689fc8037006c0a581711d09006e74081551cf900160388004801b0c040164005803602ac0028237001a34b40a681fb1fea05e4011813b02ae1af435c86b500ee01347e38d1d053a350401284611a12010413b8d050c2a0fb439d81190796164c13640238036) (ReplayFast.packedGroup 6 0xcdc07c85650922062c16f86011ad50066344826b003a1ba41208b6d01ca107c26b84fb08c600643cb89090f1e0cdc72580e90f3d00765b78b69083e36947a3401b80161a2416d82d901761ba4559401780160b1c00f82d9003a0ae411d8265065a041c02781310dfe046c354869f0d2a005c0bc89d111a62a1c325814f09be252472d809118621c7c11381a70f2216bc0558c33061204441f38cd11375005e00f81070572013c0bc801709f6042c19682b9009e04c437f85e102361a0c543814f03461fc41a6812f0e5212041c181b30e3a1f2c513841d0956313c1be813902ee3af40d385af07a5005e11d893d150e053c00b8a368033099c18440138dee2d82006c013001a057c0b18c208027332c6118161198900366618149183d001630f816c8007002c12d80ad0432004c80d804100320014251810f0216000c185800d0096013c0b4819d0aee2a1c33f808509d208441518fd4801b01bc01086e91305000e10c8013013e00142518003001a1f140f8400384f23f94001808507be05040464019805a006c7f2805d005e009401a8167003207640e3402f9b9e05c46e3401b804a00d410c84a3005e15940198035057a0bc400d402f82ce0096012802d04ba168c80d8041002a04d4244804f010a00bc111810b021e250404888c8804b00b40408173020e0094313817d06661a9c05c802f9b0a05c46bf402d815a02bc000402582e63374083402382f607fa00ec00b02f21cea00bc091064e01c405a401584b6002e02c8000801307dc14781f880030054005825d001200043448169033a007c251855305121d841e48247002e19840178284802f002c12e8009002a000434484a302d2154c3b0819d0512013c1e4824701fe2b3c01288f2802b002c004847d013204c416b8169079202b42f0801512ce28f40858071025e150c4f0872b03ce11c428d4015801606743348099009e00240f780ad08fa000416c8017002a109c4668ee511fd005e098825d01620b8c1238761003500562e387a08017059c00b801501322d6400481d914ae01c4098847d00021a244c3854302161cac23881370266067c00580e901620cdc32d84c0802b005400b81d900e20024000868909461a1457a801d120a00640e3898703c617dc0cb401d802e0004344800909461a140cf8b57002a01c423e86cb062e0cac42d8b60802f00540b38019026200043768017136a00b437f80c9010217840354017802a00640114015801200043448167002e076406181c7003a005404084a303de03dc0648259051a045c0cf85c700da01240e58040802b059c00b8015005b1a14011c1d9005a000200ec1670002005c0ec801d01321a14011802d8dda050c4da822f164d008e0238b5716c22d3c52b80c113f9007602386890102008c00e8015802a2d3a00ec6ed034226d200bc3e3028200240008689030e06f40f7803d022e020425185c708860102005c2db05b22aaa004c001001205940c48099045a044412a86891e62097400b801d007207942b98f1f073a002c1f2401d8d12018c39e80a8802f05940888f3101ce026402d81d100ae08641028f610f8e17540e581c30c4e3e9c14e8185002e2a1c0214009800200c42df801d036208140e581c9038606e40bd8247014a08441498009009e189c069400980020b6416d8689033e2aac01680091ca202f430f823c803b007401881690a9a182c0298092806304c40888189027200e41169023043100060008031028e019c01b85bf1f920dc40b34037800200c40a3806700be16740028083007604e401b838502ce09741778190806b0014028403180020014018804d01ce044401a8001000a116c02a800100ca116c002804d01ce001c01b859d050d00de002805b030600dc3dc808900c20a32032c45b00be03542ce803b800a020c01d807d0ea601860e286c680bf001402ac0d700a3167410c404d82ce0014018825d009e019c083804d00a224a4029c13903b50146078852f11e501360278071119a042c0b581330e263b242a181d911c900060268b5f0002013c497400180a2000402980550e5203b438e8ad503563bbc5da8be7096a0a2c2988a2080ab01440268b5f00a61ca438e81ab18922ed466e8be680a7000404c8bd9136605740ec8282800301444d98bd1052a1c6c764805300aa2884000868517b101560268b5f04ba2f4402882950e363b2453a805393662c9406581e302ca0b5c1414051809a2d7c195832717ce288406d8150809b26cc0ec8a83068a01345e88051045e2c92028c685023608e45ec404d83b22a0c04c8bd9199e1cb4388819500e2090c11780dd002a2c94043803317690126024815b02ea371a024cce702963392023c04713fa090c4eb4047848a08fc52b404582b2017a01cc0fd04de020a01ac165020d00be31a863317a500b614182db013900ae1698af712e6120457c4021809217644e2401d826209c200bc291029a023c6bf4011838205540a28d2e801f051c006c01f02cd001e0d880058276092c002800d0d7a004c00b829900221aec14286b70d12001c0a584351d5e1874017801c800f003435e80050026003c008800700621adc09d80b7020d00760088005001a1af4009800700621adc09d8107001e02dc0df814b1cbd00460aa800d0d7a1aec00282850026071400385f50d6e1a240b880131d2a))) (q (q (ReplayFast.packedGroup 4 0x5a40ce857706a60cbc00880090062001400c817b00e2137c01a809b004e00ac08383990052042c001800d18f900ae022845c8027001c00980330031004e009800a8023051c008816680271ba4009401180160d4c197825706d60ba4543800504f205e4005847d004e01c403f809b09be00aa005c00b000f001c00a400d84260032005c00b002100d6005803e8013002c004403380160922018c00b03c100be0058102805b002c44b402b80162cf2013c00b0e750096098800b027a009c0028e86800300044d840218002287a00ec0011501006e000892c803300045f2401780022d72008c17900b22f8a002c0050132002c00286850d521a7c34482d305b200640ce801f02d2005c10a877b1e12006c2358009050a3db40084017802e1ba439d864b149d005e00b8aa8803708543bd80c31e120fc46e9401985a60b6c00580050d0a1a2457e840d033d005e3258a52800b002c34480170032067400f8169000a041c16982d90bc2006c3748aa901f6192c4fc8a53025e260a00dc1690bc21cec07d864b13ea293c097897e80330b6c00b8689057a006409383411dde1a54015401980160b6c1698b010dd22bf200bc019002e0d5c00d823302cd0066005801706ae049c13281310dfe046c341867f0d521a7c34a82c705b600640b382650282) (ReplayFast.packedGroup 2 0x7c49840038016048400781690bc2000c004800502f601c4003801909be026c3a880270c960072003c00b001e1ba40034009801600843748a22800f05e400c4003802a001c005827900220024009832f06a606740b48577000604f40bd8071004a34cc1b48211037e028c01740038016001c13c81470026)) (q (ReplayFast.packedGroup 1 0xd64002802d002e08bc00e400580161bdc0058003000e013c002801304660d5c57a810906b202740f1872b08e2008a003c00b00361bdc3748905009e) (ReplayFast.packedGroup 0 0xc0bc80590001000e02c8003000e013c009823306ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23508 : (runProg 6 (evenMask 217) (s23508,get4 s23508 0) p23508).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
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
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [12] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [12] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [12] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [12] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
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
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h40 h64 h72 h76 h79 h80 h84 h100 h103 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s23508 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4226 u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1133,(R Z5464 u100 100),Z1133,Z1133⟩,⟨(R u40 Z2033 40),Z5860,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u64 Z2855 64),Z7290,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u65 Z232 65),Z4542,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1333,(R Z5562 u103 103),Z1333,Z1333⟩,⟨(R u12 Z2246 12),Z6274,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u127 Z3042 127),Z7691,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R Z509 u76 76),Z5132,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1484 93),Z5661,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6772,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3325⟩,⟨⟨(R Z907 u20 20),(R Z5255 u79 79),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1736,(R Z5756 u100 100),Z1736,Z1736⟩,⟨(R u113 Z2617 113),Z6994,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3639⟩⟩,⟨⟨⟨Z35,Z4336,Z35,Z35⟩,⟨Z1167,(R Z5485 u103 103),Z1167,Z1167⟩,⟨(R u109 Z2110 109),Z6002,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2927 113),Z7355,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z291,(R Z4632 u103 103),Z291,Z291⟩,⟨Z1359,(R Z5588 u100 100),Z1359,Z1359⟩,⟨(R Z2291 u76 76),Z6454,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3066,Z7757,Z3066,Z3066⟩⟩,⟨⟨(R u12 Z569 12),Z5160,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1505 29),(R Z5682 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2511 113),Z6839,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3455⟩,⟨⟨(R u84 Z970 84),(R (R Z5277 u79 79) u103 103),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1817 u103 103),(R Z5776 u100 100),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2705,Z7065,Z2705,Z2705⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4394,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1205,Z5516,Z1205,Z1205⟩,⟨Z2174,Z6090,Z2174,Z2174⟩,⟨Z2975,Z7501,Z2975,Z2975⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4710,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1410,(R Z5614 u100 100),Z1410,Z1410⟩,⟨(R u109 Z2319 109),Z6554,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3100 u128 128),Z7844,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5210 u79 79),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1553,(R Z5708 u100 100),Z1553,Z1553⟩,⟨(R u49 Z2528 49),Z6875,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3505⟩,⟨⟨(R u84 Z1030 84),(R Z5298 u79 79),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u40 Z1835 40),Z5807,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2769,Z7113,Z2769,Z2769⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4474 u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1254,Z5540,Z1254,Z1254⟩,⟨Z2209,Z6170,Z2209,Z2209⟩,⟨Z2995,Z7534,Z2995,Z2995⟩⟩,⟨⟨(R u65 Z440 65),(R Z5105 u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1443,Z5638,Z1443,Z1443⟩,⟨(R u109 Z2356 109),Z6736,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R Z748 u16 16),(R Z5232 u79 79),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u80 Z1638 80),(R Z5730 u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2578 49),Z6908,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3574⟩,⟨⟨(R u93 Z1077 93),(R Z5435 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1967,(R Z5830 u103 103),Z1967,Z1967⟩,⟨Z2787,Z7206,Z2787,Z2787⟩,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4235 u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1142,(R Z5468 u100 100),Z1142,Z1142⟩,⟨(R u40 Z2038 40),Z5869,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u64 (R u40 Z2860 40) 64),Z7311,(R u64 (R u40 Z2860 40) 64),(R u64 (R u40 Z2860 40) 64)⟩⟩,⟨⟨(R u8 Z249 8),(R (R Z4560 u100 100) u103 103),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1343,Z5569,Z1343,Z1343⟩,⟨(R u12 Z2255 12),Z6354,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3052,Z7718,Z3052,Z3052⟩⟩,⟨⟨(R u12 Z518 12),Z5144,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1489 93),(R Z5666 u100 100),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u64 (R u40 Z2452 40) 64),Z6801,(R u64 (R u40 Z2452 40) 64),(R u64 (R u40 Z2452 40) 64)⟩,Z3339⟩,⟨⟨(R u84 Z922 84),(R Z5263 u79 79),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1760 u100 100),(R (R Z5762 u100 100) u103 103),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2650 u20 20),Z7029,(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4350,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1181,Z5495,Z1181,Z1181⟩,⟨(R u109 Z2128 109),Z6022,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2939 113),Z7364,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z295 u72 72),Z4650,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1369,Z5596,Z1369,Z1369⟩,⟨(R u45 Z2297 45),Z6474,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u64 Z3071 64),Z7779,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u12 Z579 12),(R Z5165 u103 103),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1509 29),Z5690,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2515 113),Z6849,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3462⟩,⟨⟨(R u84 Z1017 84),(R Z5282 u79 79),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1822,(R Z5781 u100 100),Z1822,Z1822⟩,⟨(R u113 Z2719 113),Z7084,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3773⟩⟩,⟨⟨⟨Z87,Z4406,Z87,Z87⟩,⟨(R u8 Z1221 8),(R Z5524 u103 103),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2179,Z6114,Z2179,Z2179⟩,⟨Z2983,Z7506,Z2983,Z2983⟩⟩,⟨⟨(R u8 Z354 8),(R Z5061 u79 79),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1414,Z5620,Z1414,Z1414⟩,⟨(R u109 Z2326 109),Z6586,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z692 u16 16),(R Z5218 u79 79),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1564 29),(R Z5713 u100 100),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2549 113),Z6888,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3531⟩,⟨⟨(R u84 Z1034 84),(R Z5303 u79 79),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u45 Z1873 45),Z5812,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2773,Z7130,Z2773,Z2773⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4498,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1287 93),(R Z5546 u100 100),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2217,Z6187,Z2217,Z2217⟩,⟨Z2999,Z7588,Z2999,Z2999⟩⟩,⟨⟨Z459,Z5111,Z459,Z459⟩,⟨(R u84 Z1450 84),Z5644,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2360 109),Z6741,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u64 Z3275 64)⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R Z5240 u79 79),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u80 Z1649 80),Z5736,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2589 49),Z6923,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3593⟩,⟨⟨Z1095,Z5439,Z1095,Z1095⟩,⟨(R Z1972 u104 104),Z5838,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z2818 127),Z7229,(R u127 Z2818 127),(R u127 Z2818 127)⟩,Z4172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4246 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1146,Z5474,Z1146,Z1146⟩,⟨(R u40 Z2044 40),Z5962,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2879,Z7332,Z2879,Z2879⟩⟩,⟨⟨(R u8 Z261 8),(R Z4574 u100 100),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1349,Z5575,Z1349,Z1349⟩,⟨(R u12 Z2261 12),Z6406,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u64 Z3057 64),Z7736,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z531,(R Z5151 u100 100),Z531,Z531⟩,⟨(R u93 Z1494 93),(R Z5670 u100 100),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2490 49),Z6820,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3395⟩,⟨⟨Z953,(R (R Z5268 u79 79) u100 100),Z953,Z953⟩,⟨Z1770,(R (R Z5766 u100 100) u103 103),Z1770,Z1770⟩,⟨(R Z2654 u20 20),Z7050,(R Z2654 u20 20),(R Z2654 u20 20)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4362,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1196,Z5500,Z1196,Z1196⟩,⟨Z2151,Z6050,Z2151,Z2151⟩,⟨Z2958,Z7379,Z2958,Z2958⟩⟩,⟨⟨(R Z299 u72 72),Z4682,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1383,Z5605,Z1383,Z1383⟩,⟨(R u45 Z2304 45),Z6506,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3081,Z7789,Z3081,Z3081⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z5170 u103 103),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1529 93),Z5695,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2519 113),Z6854,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3467⟩,⟨⟨(R u84 Z1021 84),(R (R Z5288 u79 79) u103 103),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1826,(R Z5790 u103 103),Z1826,Z1826⟩,⟨Z2748,Z7089,Z2748,Z2748⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4422,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1232 84),Z5529,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2184,Z6126,Z2184,Z2184⟩,⟨Z2987,Z7510,Z2987,Z2987⟩⟩,⟨⟨(R u40 (R u8 Z360 8) 40),(R Z5068 u79 79),(R u40 (R u8 Z360 8) 40),(R u40 (R u8 Z360 8) 40)⟩,⟨Z1420,(R Z5627 u103 103),Z1420,Z1420⟩,⟨(R u45 Z2332 45),Z6681,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u64 Z3171 64)⟩,⟨⟨Z696,(R Z5224 u79 79),Z696,Z696⟩,⟨(R u93 Z1581 93),Z5719,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2554 113),Z6895,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3542⟩,⟨⟨(R u84 Z1038 84),(R Z5308 u79 79),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1924,(R Z5820 u103 103),Z1924,Z1924⟩,⟨Z2777,Z7152,Z2777,Z2777⟩,Z3877⟩⟩,⟨⟨⟨Z139,(R Z4516 u100 100),Z139,Z139⟩,⟨Z1304,Z5552,Z1304,Z1304⟩,⟨Z2235,Z6238,Z2235,Z2235⟩,⟨Z3029,Z7640,Z3029,Z3029⟩⟩,⟨⟨(R u12 Z475 12),Z5118,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R Z1462 u76 76),Z5650,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2364 109),Z6750,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R u64 Z3279 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5245 u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5743,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2603 113),Z6950,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3614⟩,⟨⟨Z1111,Z5448,Z1111,Z1111⟩,⟨(R Z1976 u104 104),Z5845,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u127 Z2831 127),Z7248,(R u127 Z2831 127),(R u127 Z2831 127)⟩,(R Z4194 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4322,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1151,Z5479,Z1151,Z1151⟩,⟨(R u40 (R u8 Z2049 8) 40),Z5982,(R u40 (R u8 Z2049 8) 40),(R u40 (R u8 Z2049 8) 40)⟩,⟨(R (R Z2891 u104 104) u128 128),Z7343,(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩⟩,⟨⟨Z281,Z4602,Z281,Z281⟩,⟨Z1355,Z5581,Z1355,Z1355⟩,⟨Z2274,Z6434,Z2274,Z2274⟩,⟨Z3061,Z7749,Z3061,Z3061⟩⟩,⟨⟨(R Z562 u76 76),(R Z5155 u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1501 29),Z5676,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2507 113),Z6830,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3437⟩,⟨⟨(R Z960 u20 20),(R (R Z5272 u79 79) u100 100),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5771 u100 100),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u84 Z2667 84),Z7057,(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4382 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1200,(R Z5511 u100 100),Z1200,Z1200⟩,⟨Z2164,Z6066,Z2164,Z2164⟩,⟨Z2966,Z7489,Z2966,Z2966⟩⟩,⟨⟨(R u8 Z310 8),Z4698,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1402,(R Z5610 u100 100),Z1402,Z1402⟩,⟨(R u109 Z2314 109),Z6534,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3092,Z7825,Z3092,Z3092⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z5176,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1533 93),Z5700,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2524 49),Z6869,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3495⟩,⟨⟨(R u84 Z1025 84),(R Z5293 u79 79),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u40 Z1830 40),Z5796,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2762,Z7093,Z2762,Z2762⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4454,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1240 84),Z5536,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2188,Z6150,Z2188,Z2188⟩,⟨Z2991,Z7524,Z2991,Z2991⟩⟩,⟨⟨(R u40 (R u8 Z369 8) 40),(R Z5094 u103 103),(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,⟨(R u12 Z1429 12),Z5632,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u45 Z2336 45),Z6719,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨Z722,(R Z5228 u79 79),Z722,Z722⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5726 u103 103),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2558 113),Z6904,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3566⟩,⟨⟨Z1042,Z5425,Z1042,Z1042⟩,⟨Z1943,(R Z5825 u103 103),Z1943,Z1943⟩,⟨Z2781,Z7181,Z2781,Z2781⟩,(R Z3935 u100 100)⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z4530,(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1323,Z5556,Z1323,Z1323⟩,⟨Z2240,Z6250,Z2240,Z2240⟩,⟨Z3034,Z7653,Z3034,Z3034⟩⟩,⟨⟨Z504,Z5124,Z504,Z504⟩,⟨(R u29 Z1473 29),Z5657,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2393 45),Z6758,(R u45 Z2393 45),(R u45 Z2393 45)⟩,(R u64 Z3283 64)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5250 u79 79) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1712,Z5748,Z1712,Z1712⟩,⟨(R u113 Z2613 113),Z6975,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3618⟩,⟨⟨Z1119,Z5452,Z1119,Z1119⟩,⟨(R u40 Z1987 40),Z5854,(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨Z2847,Z7259,Z2847,Z2847⟩,(R Z4206 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4230 u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1137,(R (R Z5465 u100 100) u103 103),Z1137,Z1137⟩,⟨(R u40 (R u8 Z2034 8) 40),Z5863,(R u40 (R u8 Z2034 8) 40),(R u40 (R u8 Z2034 8) 40)⟩,⟨(R u64 (R u40 Z2857 40) 64),Z7307,(R u64 (R u40 Z2857 40) 64),(R u64 (R u40 Z2857 40) 64)⟩⟩,⟨⟨(R u65 Z239 65),Z4546,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1335,(R Z5563 u103 103),Z1335,Z1335⟩,⟨(R u12 Z2249 12),Z6278,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u127 Z3043 127),Z7698,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R Z511 u76 76),(R Z5138 u100 100),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1485 93),(R Z5663 u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6773,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3328⟩,⟨⟨Z908,(R Z5256 u79 79),Z908,Z908⟩,⟨Z1737,(R Z5758 u100 100),Z1737,Z1737⟩,⟨Z2626,Z7002,Z2626,Z2626⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4338 u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1169,(R Z5486 u103 103),Z1169,Z1169⟩,⟨(R u109 Z2115 109),Z6006,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2928 113),Z7356,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z292,(R Z4636 u103 103),Z292,Z292⟩,⟨Z1360,Z5592,Z1360,Z1360⟩,⟨(R (R Z2292 u76 76) u100 100),Z6458,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3067,Z7761,Z3067,Z3067⟩⟩,⟨⟨(R u12 Z573 12),Z5161,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1506 29),(R Z5683 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2512 113),Z6841,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3456⟩,⟨⟨(R u84 Z971 84),(R Z5279 u79 79),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u40 Z1819 40),(R Z5777 u100 100),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2708 113),Z7066,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4398,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u8 Z1209 8),Z5518,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2176,Z6102,Z2176,Z2176⟩,⟨Z2978,Z7502,Z2978,Z2978⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z4714,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1411,(R Z5615 u100 100),Z1411,Z1411⟩,⟨(R u109 Z2321 109),Z6574,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3101 u128 128),Z7846,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5212 u79 79) u100 100),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1554 29),(R (R Z5709 u100 100) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2529 49),Z6876,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3506⟩,⟨⟨(R u84 Z1031 84),(R Z5299 u79 79),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u40 Z1836 40),Z5808,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2770,Z7115,Z2770,Z2770⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4482 u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1255 29),(R (R Z5543 u100 100) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2212,Z6179,Z2212,Z2212⟩,⟨Z2996,Z7546,Z2996,Z2996⟩⟩,⟨⟨(R u65 Z441 65),Z5106,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u84 Z1444 84),Z5639,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2357 109),Z6737,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨Z750,(R Z5233 u79 79),Z750,Z750⟩,⟨(R u80 Z1640 80),Z5733,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2579 49),Z6911,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3575⟩,⟨⟨(R u93 Z1082 93),Z5436,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1968,(R Z5832 u103 103),Z1968,Z1968⟩,⟨Z2797,Z7209,Z2797,Z2797⟩,Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4236 u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1143,(R Z5469 u100 100),Z1143,Z1143⟩,⟨(R u40 (R u8 Z2039 8) 40),Z5954,(R u40 (R u8 Z2039 8) 40),(R u40 (R u8 Z2039 8) 40)⟩,⟨Z2867,Z7314,Z2867,Z2867⟩⟩,⟨⟨(R u8 Z250 8),(R Z4562 u100 100),(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1345,Z5572,Z1345,Z1345⟩,⟨(R u12 Z2257 12),Z6358,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u64 Z3053 64),Z7725,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u12 Z519 12),(R Z5148 u100 100),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1490 93),(R Z5667 u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u80 Z2468 80),Z6813,(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3341⟩,⟨⟨(R u84 Z924 84),(R Z5264 u79 79),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1761 u100 100),(R (R Z5763 u100 100) u103 103),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2651 u20 20),Z7037,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4352,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1184,Z5496,Z1184,Z1184⟩,⟨Z2133,Z6030,Z2133,Z2133⟩,⟨(R Z2942 u125 125),Z7365,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R Z296 u72 72),Z4656,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1374,(R Z5600 u103 103),Z1374,Z1374⟩,⟨(R u45 Z2298 45),Z6478,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3072,Z7782,Z3072,Z3072⟩⟩,⟨⟨(R u12 Z580 12),(R Z5166 u103 103),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1510 29),Z5691,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2516 113),Z6850,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3463⟩,⟨⟨(R u84 Z1018 84),(R Z5283 u79 79),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u40 Z1823 40),(R Z5783 u100 100),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2720 113),Z7085,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3793⟩⟩,⟨⟨⟨Z88,Z4410,Z88,Z88⟩,⟨(R u84 Z1228 84),Z5526,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2180,Z6118,Z2180,Z2180⟩,⟨Z2984,Z7507,Z2984,Z2984⟩⟩,⟨⟨(R u8 Z356 8),(R (R Z5063 u79 79) u100 100),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u12 Z1416 12),Z5621,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6630,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R Z693 u16 16),(R Z5219 u79 79),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1565 29),(R Z5714 u100 100),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2550 113),Z6889,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3536⟩,⟨⟨(R u84 Z1035 84),(R Z5304 u79 79),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u109 Z1905 109),Z5814,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2774,Z7132,Z2774,Z2774⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4502,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1292 93),(R Z5547 u100 100),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2223,Z6190,Z2223,Z2223⟩,⟨Z3009,Z7618,Z3009,Z3009⟩⟩,⟨⟨(R u12 Z460 12),Z5112,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1452,Z5645,Z1452,Z1452⟩,⟨(R u109 Z2361 109),Z6743,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u64 Z3276 64)⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),(R Z5241 u79 79),(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R Z1654 u128 128),Z5738,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2590 49),Z6946,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3594⟩,⟨⟨Z1096,Z5441,Z1096,Z1096⟩,⟨(R Z1973 u104 104),Z5840,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2820,Z7235,Z2820,Z2820⟩,Z4174⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4314,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1147,Z5475,Z1147,Z1147⟩,⟨(R u40 (R u8 Z2045 8) 40),Z5966,(R u40 (R u8 Z2045 8) 40),(R u40 (R u8 Z2045 8) 40)⟩,⟨(R (R Z2887 u104 104) u128 128),Z7336,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R u8 Z262 8),(R Z4578 u100 100),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1350,Z5577,Z1350,Z1350⟩,⟨(R u12 Z2262 12),Z6410,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u64 Z3058 64),Z7738,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z5152 u100 100),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1496 93),(R Z5672 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2492 49),Z6822,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3432⟩,⟨⟨Z954,(R (R (R Z5269 u79 79) u100 100) u103 103),Z954,Z954⟩,⟨Z1788,(R Z5768 u100 100),Z1788,Z1788⟩,⟨Z2659,Z7054,Z2659,Z2659⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4370,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1197,Z5501,Z1197,Z1197⟩,⟨Z2154,Z6054,Z2154,Z2154⟩,⟨Z2959,Z7383,Z2959,Z2959⟩⟩,⟨⟨Z300,Z4686,Z300,Z300⟩,⟨Z1392,Z5606,Z1392,Z1392⟩,⟨(R u45 Z2310 45),Z6514,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3082,Z7818,Z3082,Z3082⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z5173,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1530 93),Z5696,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2521 113),Z6863,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3488⟩,⟨⟨(R u84 Z1022 84),(R (R Z5289 u79 79) u103 103),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1827,(R Z5792 u103 103),Z1827,Z1827⟩,⟨Z2749,Z7090,Z2749,Z2749⟩,Z3809⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4426,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1234 84),Z5530,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2185,Z6130,Z2185,Z2185⟩,⟨Z2988,Z7513,Z2988,Z2988⟩⟩,⟨⟨(R u40 (R u8 Z363 8) 40),(R Z5069 u79 79),(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨(R u12 Z1423 12),(R Z5628 u103 103),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u45 Z2333 45),Z6682,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3183⟩,⟨⟨(R u80 Z708 80),(R (R Z5225 u79 79) u100 100),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5721,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2555 113),Z6897,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3543⟩,⟨⟨(R u84 Z1039 84),(R Z5310 u79 79),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u40 Z1936 40),(R Z5821 u103 103),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2778,Z7155,Z2778,Z2778⟩,Z3879⟩⟩,⟨⟨⟨Z141,Z4518,Z141,Z141⟩,⟨Z1307,Z5553,Z1307,Z1307⟩,⟨Z2236,Z6241,Z2236,Z2236⟩,⟨(R u127 Z3030 127),Z7643,(R u127 Z3030 127),(R u127 Z3030 127)⟩⟩,⟨⟨Z478,(R Z5119 u103 103),Z478,Z478⟩,⟨(R u29 Z1468 29),(R Z5653 u100 100),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2365 109),Z6751,(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R u64 Z3280 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5247 u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5744,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2604 113),Z6953,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3615⟩,⟨⟨Z1114,Z5449,Z1114,Z1114⟩,⟨(R u40 Z1978 40),Z5847,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R Z2836 u103 103),Z7251,(R Z2836 u103 103),(R Z2836 u103 103)⟩,(R Z4196 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4326,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1154,(R Z5482 u103 103),Z1154,Z1154⟩,⟨(R u40 (R u8 Z2050 8) 40),Z5986,(R u40 (R u8 Z2050 8) 40),(R u40 (R u8 Z2050 8) 40)⟩,⟨(R (R Z2892 u104 104) u128 128),Z7344,(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨Z282,Z4604,Z282,Z282⟩,⟨Z1356,Z5582,Z1356,Z1356⟩,⟨Z2280,Z6449,Z2280,Z2280⟩,⟨(R u64 Z3063 64),Z7751,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z5157 u103 103),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1502 29),Z5677,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2508 113),Z6833,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3451⟩,⟨⟨(R u84 Z967 84),(R (R Z5273 u79 79) u100 100),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5772 u100 100),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u84 Z2669 84),Z7059,(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4388,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1201,Z5512,Z1201,Z1201⟩,⟨Z2165,Z6074,Z2165,Z2165⟩,⟨Z2970,Z7490,Z2970,Z2970⟩⟩,⟨⟨Z320,Z4700,Z320,Z320⟩,⟨Z1406,(R Z5611 u100 100),Z1406,Z1406⟩,⟨(R u109 Z2315 109),Z6542,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3094,Z7830,Z3094,Z3094⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5187,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1534 93),Z5702,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2525 49),Z6871,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3496⟩,⟨⟨(R u84 Z1026 84),(R Z5294 u79 79),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u40 Z1831 40),Z5797,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2763,Z7107,Z2763,Z2763⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4458,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1242,Z5537,Z1242,Z1242⟩,⟨Z2189,Z6154,Z2189,Z2189⟩,⟨Z2992,Z7525,Z2992,Z2992⟩⟩,⟨⟨(R u40 (R u8 Z372 8) 40),Z5096,(R u40 (R u8 Z372 8) 40),(R u40 (R u8 Z372 8) 40)⟩,⟨(R u12 Z1432 12),Z5633,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u45 Z2337 45),Z6720,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R Z745 u16 16),(R Z5229 u79 79),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1606,(R Z5727 u103 103),Z1606,Z1606⟩,⟨Z2575,Z6905,Z2575,Z2575⟩,Z3568⟩,⟨⟨(R u29 Z1044 29),Z5427,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1956,(R Z5826 u103 103),Z1956,Z1956⟩,⟨Z2782,Z7185,Z2782,Z2782⟩,Z4130⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4534,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1327,Z5557,Z1327,Z1327⟩,⟨Z2241,Z6258,Z2241,Z2241⟩,⟨Z3035,Z7680,Z3035,Z3035⟩⟩,⟨⟨(R Z506 u76 76),Z5125,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1474 29),Z5658,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2395 45),Z6768,(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R u64 Z3284 64)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5252 u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1723,Z5750,Z1723,Z1723⟩,⟨(R u113 Z2614 113),Z6979,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3620⟩,⟨⟨Z1124,(R Z5454 u100 100),Z1124,Z1124⟩,⟨Z1996,Z5855,Z1996,Z1996⟩,⟨(R u64 Z2851 64),Z7275,(R u64 Z2851 64),(R u64 Z2851 64)⟩,(R Z4210 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4233 u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1139,(R Z5466 u100 100),Z1139,Z1139⟩,⟨(R u40 Z2036 40),Z5864,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u64 Z2858 64),Z7308,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z244,(R Z4556 u100 100),Z244,Z244⟩,⟨Z1336,(R Z5564 u103 103),Z1336,Z1336⟩,⟨(R u12 Z2251 12),Z6286,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u127 Z3044 127),Z7699,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z512,(R Z5140 u103 103),Z512,Z512⟩,⟨(R u93 Z1486 93),(R (R Z5664 u100 100) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2435,Z6774,Z2435,Z2435⟩,Z3333⟩,⟨⟨(R u84 Z920 84),(R (R Z5258 u79 79) u100 100),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1755,(R Z5759 u100 100),Z1755,Z1755⟩,⟨Z2628,Z7003,Z2628,Z2628⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4340 u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1171,Z5488,Z1171,Z1171⟩,⟨(R u109 Z2121 109),Z6010,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2933 113),Z7357,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z293,(R Z4638 u103 103),Z293,Z293⟩,⟨Z1362,Z5593,Z1362,Z1362⟩,⟨(R (R Z2293 u76 76) u100 100),Z6466,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u64 Z3069 64),Z7776,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u12 Z574 12),Z5162,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1507 29),(R Z5684 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2513 113),Z6842,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3458⟩,⟨⟨Z988,(R Z5280 u79 79),Z988,Z988⟩,⟨Z1820,(R Z5779 u100 100),Z1820,Z1820⟩,⟨(R u113 Z2713 113),Z7082,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4402,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u8 Z1215 8),(R Z5522 u100 100),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2177,Z6105,Z2177,Z2177⟩,⟨Z2979,Z7503,Z2979,Z2979⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4722,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1412,(R Z5617 u103 103),Z1412,Z1412⟩,⟨(R u109 Z2322 109),Z6578,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5216 u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1555 29),(R Z5711 u100 100),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2531 49),Z6885,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3527⟩,⟨⟨(R u84 Z1032 84),(R Z5300 u79 79),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u40 Z1837 40),Z5809,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2771,Z7121,Z2771,Z2771⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4490,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1281 93),(R Z5544 u100 100),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2213,Z6182,Z2213,Z2213⟩,⟨Z2997,Z7552,Z2997,Z2997⟩⟩,⟨⟨(R u65 Z446 65),(R Z5107 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1446,Z5640,Z1446,Z1446⟩,⟨(R u109 Z2358 109),Z6738,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R u80 Z819 80),(R (R Z5237 u79 79) u100 100),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u80 Z1644 80),Z5734,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2587 49),Z6920,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3589⟩,⟨⟨(R u93 Z1083 93),Z5437,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1969,(R Z5833 u103 103),Z1969,Z1969⟩,⟨(R u127 Z2815 127),Z7224,(R u127 Z2815 127),(R u127 Z2815 127)⟩,(R Z4150 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4238 u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1144,(R Z5470 u100 100),Z1144,Z1144⟩,⟨(R u40 (R u8 Z2040 8) 40),Z5957,(R u40 (R u8 Z2040 8) 40),(R u40 (R u8 Z2040 8) 40)⟩,⟨Z2870,Z7317,Z2870,Z2870⟩⟩,⟨⟨Z255,(R Z4566 u100 100),Z255,Z255⟩,⟨Z1346,Z5573,Z1346,Z1346⟩,⟨(R u12 Z2258 12),Z6382,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3054,Z7734,Z3054,Z3054⟩⟩,⟨⟨(R u12 Z520 12),(R (R Z5149 u100 100) u103 103),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u93 Z1491 93),(R Z5668 u100 100),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u80 Z2474 80),Z6818,(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3392⟩,⟨⟨Z934,(R Z5265 u79 79),Z934,Z934⟩,⟨(R Z1762 u100 100),(R (R Z5764 u100 100) u103 103),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2652 u20 20),Z7039,(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4354,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1193,Z5497,Z1193,Z1193⟩,⟨Z2136,Z6034,Z2136,Z2136⟩,⟨Z2946,Z7367,Z2946,Z2946⟩⟩,⟨⟨(R Z297 u72 72),Z4676,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1380,Z5601,Z1380,Z1380⟩,⟨(R u45 Z2300 45),Z6482,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3076,Z7784,Z3076,Z3076⟩⟩,⟨⟨(R u12 Z581 12),(R Z5168 u103 103),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1527 93),Z5693,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2517 113),Z6851,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3464⟩,⟨⟨(R u84 Z1019 84),(R (R Z5286 u79 79) u103 103),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u40 Z1824 40),(R Z5784 u100 100),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R Z2731 u125 125),Z7086,(R Z2731 u125 125),(R Z2731 u125 125)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4414,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1229,Z5527,Z1229,Z1229⟩,⟨Z2182,Z6121,Z2182,Z2182⟩,⟨Z2985,Z7508,Z2985,Z2985⟩⟩,⟨⟨(R u40 (R u8 Z357 8) 40),(R (R Z5065 u79 79) u103 103),(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨Z1417,Z5623,Z1417,Z1417⟩,⟨Z2329,Z6654,Z2329,Z2329⟩,Z3158⟩,⟨⟨(R Z694 u16 16),(R Z5220 u79 79),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1567 29),(R Z5715 u100 100),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2551 113),Z6891,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3538⟩,⟨⟨(R u84 Z1036 84),(R Z5305 u79 79),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u109 Z1906 109),(R Z5818 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2775,Z7138,Z2775,Z2775⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4506,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1293 93),(R Z5548 u100 100),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2224,Z6198,Z2224,Z2224⟩,⟨Z3023,Z7625,Z3023,Z3023⟩⟩,⟨⟨(R u12 Z471 12),Z5116,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u84 Z1454 84),Z5647,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u109 Z2362 109),Z6745,(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R u64 Z3277 64)⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R Z5242 u79 79),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5739,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2591 49),Z6947,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3595⟩,⟨⟨Z1107,(R Z5444 u100 100),Z1107,Z1107⟩,⟨(R Z1974 u104 104),Z5843,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u127 Z2822 127),Z7241,(R u127 Z2822 127),(R u127 Z2822 127)⟩,Z4178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4316,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1148,Z5477,Z1148,Z1148⟩,⟨(R u40 (R u8 Z2046 8) 40),Z5974,(R u40 (R u8 Z2046 8) 40),(R u40 (R u8 Z2046 8) 40)⟩,⟨(R Z2888 u128 128),Z7337,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u8 Z263 8),(R Z4582 u100 100),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1353,Z5578,Z1353,Z1353⟩,⟨Z2269,Z6426,Z2269,Z2269⟩,⟨(R u64 Z3059 64),Z7739,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z5153 u100 100),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5674,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u49 Z2505 49),Z6824,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3433⟩,⟨⟨(R Z958 u20 20),(R (R Z5270 u79 79) u100 100),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1789,(R Z5769 u100 100),Z1789,Z1789⟩,⟨(R u84 Z2661 84),Z7055,(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4374,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1198,Z5503,Z1198,Z1198⟩,⟨Z2156,Z6058,Z2156,Z2156⟩,⟨Z2962,Z7385,Z2962,Z2962⟩⟩,⟨⟨(R u8 Z308 8),Z4694,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1394,(R Z5608 u100 100),Z1394,Z1394⟩,⟨(R u45 Z2312 45),Z6522,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3086,Z7820,Z3086,Z3086⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z5174,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1531 93),Z5698,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2522,Z6864,Z2522,Z2522⟩,Z3489⟩,⟨⟨(R u84 Z1023 84),(R (R Z5290 u79 79) u103 103),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1828,(R Z5793 u103 103),Z1828,Z1828⟩,⟨Z2750,Z7091,Z2750,Z2750⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4430 u100 100),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1236,(R Z5532 u100 100),Z1236,Z1236⟩,⟨Z2186,Z6134,Z2186,Z2186⟩,⟨Z2989,Z7516,Z2989,Z2989⟩⟩,⟨⟨(R u8 Z365 8),(R Z5092 u100 100),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u12 Z1425 12),(R Z5629 u103 103),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2334 45),Z6683,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R u80 Z711 80),(R Z5226 u79 79),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1590 93),Z5722,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2556 113),Z6898,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3563⟩,⟨⟨(R u84 Z1040 84),(R Z5421 u100 100),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u40 Z1937 40),(R Z5823 u103 103),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2779,Z7165,Z2779,Z2779⟩,Z3881⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),(R Z4522 u103 103),(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1321,Z5554,Z1321,Z1321⟩,⟨Z2237,Z6242,Z2237,Z2237⟩,⟨(R u127 Z3031 127),Z7645,(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩,⟨⟨Z502,Z5121,Z502,Z502⟩,⟨(R u29 Z1469 29),(R Z5655 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2382,Z6754,Z2382,Z2382⟩,(R u64 Z3281 64)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5248 u79 79) u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5745,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2605 113),Z6956,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3616⟩,⟨⟨Z1116,Z5450,Z1116,Z1116⟩,⟨(R u40 Z1983 40),Z5850,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2840,Z7252,Z2840,Z2840⟩,(R Z4198 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4330 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1155,(R Z5483 u103 103),Z1155,Z1155⟩,⟨Z2083,Z5990,Z2083,Z2083⟩,⟨(R u49 Z2895 49),Z7346,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z283,Z4608,Z283,Z283⟩,⟨Z1357,Z5584,Z1357,Z1357⟩,⟨(R Z2289 u100 100),Z6450,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u64 Z3064 64),Z7754,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R u12 Z567 12),Z5158,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1503 29),Z5678,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2509 113),Z6834,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3452⟩,⟨⟨(R u84 Z968 84),(R (R Z5274 u79 79) u100 100),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5774 u100 100),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u84 Z2672 84),Z7061,(R u84 Z2672 84),(R u84 Z2672 84)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4390 u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1203,(R Z5513 u103 103),Z1203,Z1203⟩,⟨Z2170,Z6078,Z2170,Z2170⟩,⟨Z2972,Z7491,Z2972,Z2972⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4702,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1407,(R Z5612 u100 100),Z1407,Z1407⟩,⟨(R u109 Z2317 109),Z6546,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3098,Z7835,Z3098,Z3098⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5188,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1535 93),Z5703,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2526 49),Z6872,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3498⟩,⟨⟨(R u84 Z1027 84),(R Z5295 u79 79),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1832,Z5803,Z1832,Z1832⟩,⟨Z2764,Z7111,Z2764,Z2764⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4462,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1245 84),Z5538,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2197,Z6158,Z2197,Z2197⟩,⟨Z2993,Z7532,Z2993,Z2993⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z5099,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1440,Z5635,Z1440,Z1440⟩,⟨(R u45 Z2338 45),Z6724,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R Z3209 u125 125)⟩,⟨⟨(R Z746 u16 16),(R Z5230 u79 79),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u64 Z1624 64),(R Z5728 u103 103),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2576 49),Z6906,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3569⟩,⟨⟨(R u93 Z1070 93),(R Z5433 u100 100),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1957,(R Z5828 u103 103),Z1957,Z1957⟩,⟨Z2783,Z7202,Z2783,Z2783⟩,Z4132⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4536,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1328,(R Z5560 u103 103),Z1328,Z1328⟩,⟨Z2242,Z6266,Z2242,Z2242⟩,⟨(R u127 Z3037 127),Z7688,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R Z507 u76 76),(R Z5128 u100 100),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1477 29),Z5659,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2397 45),Z6769,(R u45 Z2397 45),(R u45 Z2397 45)⟩,(R u64 (R Z3285 u63 63) 64)⟩,⟨⟨Z883,(R Z5253 u79 79),Z883,Z883⟩,⟨Z1733,(R (R Z5753 u100 100) u103 103),Z1733,Z1733⟩,⟨(R u113 Z2615 113),Z6989,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3632⟩,⟨⟨Z1128,(R Z5456 u103 103),Z1128,Z1128⟩,⟨(R u40 Z2031 40),Z5857,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2853,Z7278,Z2853,Z2853⟩,(R (R Z4214 u79 79) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4234 u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1140,(R Z5467 u100 100),Z1140,Z1140⟩,⟨(R u40 (R u8 Z2037 8) 40),Z5866,(R u40 (R u8 Z2037 8) 40),(R u40 (R u8 Z2037 8) 40)⟩,⟨(R u40 Z2859 40),Z7309,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨Z247,(R (R Z4558 u100 100) u103 103),Z247,Z247⟩,⟨Z1341,Z5567,Z1341,Z1341⟩,⟨(R u12 Z2252 12),Z6350,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3049,Z7712,Z3049,Z3049⟩⟩,⟨⟨(R u12 Z513 12),Z5141,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1487 93),(R Z5665 u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u64 (R u40 Z2449 40) 64),Z6797,(R u64 (R u40 Z2449 40) 64),(R u64 (R u40 Z2449 40) 64)⟩,Z3337⟩,⟨⟨(R u84 Z921 84),(R (R Z5260 u79 79) u103 103),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1759 u100 100),(R (R Z5761 u100 100) u103 103),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2645,Z7022,Z2645,Z2645⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4346,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1172,Z5490,Z1172,Z1172⟩,⟨(R u109 Z2122 109),Z6014,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2934 113),Z7363,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4642 u103 103),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1368,Z5595,Z1368,Z1368⟩,⟨(R (R Z2294 u76 76) u100 100),Z6470,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u64 Z3070 64),Z7777,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u12 Z575 12),Z5163,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1508 29),(R Z5685 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2514 113),Z6843,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3460⟩,⟨⟨(R u84 Z1016 84),(R Z5281 u79 79),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1821,(R Z5780 u100 100),Z1821,Z1821⟩,⟨(R u113 Z2714 113),Z7083,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4404,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u8 Z1217 8),Z5523,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2178,Z6106,Z2178,Z2178⟩,⟨Z2982,Z7505,Z2982,Z2982⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z5059 u79 79),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1413,Z5619,Z1413,Z1413⟩,⟨(R u109 Z2324 109),Z6582,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3104 u128 128)⟩,⟨⟨Z671,(R Z5217 u79 79),Z671,Z671⟩,⟨(R u29 Z1556 29),(R Z5712 u100 100),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2532 49),Z6887,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3528⟩,⟨⟨(R u84 Z1033 84),(R Z5301 u79 79),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1838,Z5811,Z1838,Z1838⟩,⟨Z2772,Z7128,Z2772,Z2772⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4496,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1286 93),(R Z5545 u100 100),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2214,Z6186,Z2214,Z2214⟩,⟨Z2998,Z7559,Z2998,Z2998⟩⟩,⟨⟨(R u65 Z452 65),Z5110,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u84 Z1448 84),Z5641,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u109 Z2359 109),Z6739,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R (R Z5239 u79 79) u103 103),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u80 Z1646 80),Z5735,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2588 49),Z6922,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3591⟩,⟨⟨Z1091,Z5438,Z1091,Z1091⟩,⟨(R Z1971 u104 104),(R Z5835 u103 103),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2817,Z7227,Z2817,Z2817⟩,Z4156⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4242 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1145,(R Z5471 u100 100),Z1145,Z1145⟩,⟨(R u40 (R u8 Z2043 8) 40),Z5958,(R u40 (R u8 Z2043 8) 40),(R u40 (R u8 Z2043 8) 40)⟩,⟨Z2873,Z7325,Z2873,Z2873⟩⟩,⟨⟨(R u8 Z259 8),(R Z4572 u100 100),(R u8 Z259 8),(R u8 Z259 8)⟩,⟨Z1348,Z5574,Z1348,Z1348⟩,⟨(R u12 Z2260 12),Z6402,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3055,Z7735,Z3055,Z3055⟩⟩,⟨⟨(R u12 Z522 12),(R Z5150 u100 100),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1493 93),(R Z5669 u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2482 u104 104) u128 128),Z6819,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,Z3393⟩,⟨⟨Z936,(R Z5266 u79 79),Z936,Z936⟩,⟨Z1763,(R (R Z5765 u100 100) u103 103),Z1763,Z1763⟩,⟨(R Z2653 u20 20),Z7044,(R Z2653 u20 20),(R Z2653 u20 20)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4358,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1195,Z5499,Z1195,Z1195⟩,⟨Z2145,Z6046,Z2145,Z2145⟩,⟨Z2952,Z7377,Z2952,Z2952⟩⟩,⟨⟨Z298,Z4678,Z298,Z298⟩,⟨Z1381,Z5603,Z1381,Z1381⟩,⟨(R u45 Z2302 45),Z6486,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3080,Z7785,Z3080,Z3080⟩⟩,⟨⟨(R u12 Z585 12),(R Z5169 u103 103),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1528 93),Z5694,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2518 113),Z6853,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3465⟩,⟨⟨(R u84 Z1020 84),(R (R Z5287 u79 79) u103 103),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u40 Z1825 40),(R Z5786 u100 100),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2734,Z7088,Z2734,Z2734⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4416,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1231,Z5528,Z1231,Z1231⟩,⟨Z2183,Z6122,Z2183,Z2183⟩,⟨Z2986,Z7509,Z2986,Z2986⟩⟩,⟨⟨(R u8 Z359 8),(R Z5067 u79 79),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u12 Z1419 12),(R Z5625 u103 103),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2331 45),Z6674,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u64 Z3169 64)⟩,⟨⟨(R Z695 u16 16),(R Z5222 u79 79),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1580 93),(R Z5717 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2553 113),Z6894,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3540⟩,⟨⟨(R u84 Z1037 84),(R Z5307 u79 79),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1920 u103 103),(R Z5819 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2776,Z7139,Z2776,Z2776⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4514 u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1299 93),(R Z5549 u100 100),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2225,Z6206,Z2225,Z2225⟩,⟨(R u127 Z3026 127),Z7638,(R u127 Z3026 127),(R u127 Z3026 127)⟩⟩,⟨⟨(R u12 Z472 12),(R Z5117 u100 100),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u84 Z1457 84),Z5648,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u109 Z2363 109),Z6748,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u64 Z3278 64)⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z5244 u79 79),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5741,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2602 113),Z6948,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3613⟩,⟨⟨Z1108,Z5445,Z1108,Z1108⟩,⟨Z1975,Z5844,Z1975,Z1975⟩,⟨(R u127 Z2828 127),Z7245,(R u127 Z2828 127),(R u127 Z2828 127)⟩,Z4182⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4318,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1149,Z5478,Z1149,Z1149⟩,⟨(R u40 (R u8 Z2048 8) 40),Z5978,(R u40 (R u8 Z2048 8) 40),(R u40 (R u8 Z2048 8) 40)⟩,⟨(R (R Z2890 u104 104) u128 128),Z7340,(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨Z267,(R Z4592 u103 103),Z267,Z267⟩,⟨Z1354,Z5579,Z1354,Z1354⟩,⟨Z2271,Z6430,Z2271,Z2271⟩,⟨Z3060,Z7748,Z3060,Z3060⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z5154 u100 100),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨Z1500,Z5675,Z1500,Z1500⟩,⟨(R u113 Z2506 113),Z6829,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3434⟩,⟨⟨(R Z959 u20 20),(R (R Z5271 u79 79) u100 100),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1791,(R Z5770 u100 100),Z1791,Z1791⟩,⟨Z2665,Z7056,Z2665,Z2665⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4378,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1199,Z5504,Z1199,Z1199⟩,⟨Z2159,Z6062,Z2159,Z2159⟩,⟨Z2965,Z7390,Z2965,Z2965⟩⟩,⟨⟨(R u8 Z309 8),Z4696,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1396,(R (R Z5609 u100 100) u103 103),Z1396,Z1396⟩,⟨(R u109 Z2313 109),Z6526,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3088,Z7821,Z3088,Z3088⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z5175,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1532 93),Z5699,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2523 49),Z6866,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3493⟩,⟨⟨(R u84 Z1024 84),(R Z5292 u79 79),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u40 Z1829 40),(R Z5794 u103 103),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2754,Z7092,Z2754,Z2754⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4452,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z1238 84),(R Z5534 u103 103),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2187,Z6146,Z2187,Z2187⟩,⟨Z2990,Z7522,Z2990,Z2990⟩⟩,⟨⟨(R u40 (R u8 Z366 8) 40),Z5093,(R u40 (R u8 Z366 8) 40),(R u40 (R u8 Z366 8) 40)⟩,⟨Z1426,(R Z5630 u103 103),Z1426,Z1426⟩,⟨(R u45 Z2335 45),Z6713,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨(R u80 Z712 80),(R (R Z5227 u79 79) u103 103),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5725 u103 103),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2557 113),Z6903,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3564⟩,⟨⟨(R u84 Z1041 84),(R Z5423 u103 103),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u40 Z1940 40),(R Z5824 u103 103),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2780,Z7177,Z2780,Z2780⟩,Z3889⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z4526,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1322,Z5555,Z1322,Z1322⟩,⟨Z2239,Z6246,Z2239,Z2239⟩,⟨(R u127 Z3032 127),Z7646,(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩,⟨⟨Z503,Z5122,Z503,Z503⟩,⟨(R u29 Z1470 29),Z5656,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2386 45),Z6755,(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u64 Z3282 64)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5249 u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5747,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2612 113),Z6971,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3617⟩,⟨⟨Z1117,Z5451,Z1117,Z1117⟩,⟨(R u40 Z1984 40),Z5853,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u40 Z2846 40),Z7254,(R u40 Z2846 40),(R u40 Z2846 40)⟩,(R Z4202 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4334,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1160,(R Z5484 u103 103),Z1160,Z1160⟩,⟨(R u45 Z2084 45),Z5994,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2921 113),Z7353,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z290,(R Z4630 u103 103),Z290,Z290⟩,⟨Z1358,Z5587,Z1358,Z1358⟩,⟨(R (R Z2290 u76 76) u100 100),Z6451,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u64 Z3065 64),Z7756,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u12 Z568 12),Z5159,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1504 29),(R Z5681 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2510 113),Z6836,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3454⟩,⟨⟨(R u84 Z969 84),(R (R Z5275 u79 79) u100 100),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1815 u100 100),(R Z5775 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2675 u100 100),Z7063,(R Z2675 u100 100),(R Z2675 u100 100)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4392 u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u8 Z1204 8),Z5515,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2171,Z6082,Z2171,Z2171⟩,⟨Z2973,Z7492,Z2973,Z2973⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z4704,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1408,(R Z5613 u100 100),Z1408,Z1408⟩,⟨(R u109 Z2318 109),Z6550,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3099 u128 128),Z7840,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5190,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1536 93),Z5705,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2527 49),Z6874,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3500⟩,⟨⟨(R u84 Z1029 84),(R Z5296 u79 79),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1834,Z5804,Z1834,Z1834⟩,⟨Z2768,Z7112,Z2768,Z2768⟩,Z3857⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4470,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1251 u72 72),Z5539,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2198,Z6162,Z2198,Z2198⟩,⟨Z2994,Z7533,Z2994,Z2994⟩⟩,⟨⟨(R u65 Z434 65),Z5103,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1441 84),Z5636,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2339 45),Z6726,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R Z747 u16 16),(R Z5231 u79 79),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1627 u16 16),(R Z5729 u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2577 49),Z6907,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3572⟩,⟨⟨(R u93 Z1076 93),Z5434,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1960,(R Z5829 u103 103),Z1960,Z1960⟩,⟨Z2785,Z7203,Z2785,Z2785⟩,Z4138⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4538,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1330,(R Z5561 u103 103),Z1330,Z1330⟩,⟨Z2245,Z6270,Z2245,Z2245⟩,⟨(R u127 Z3038 127),Z7690,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R Z508 u76 76),(R Z5130 u103 103),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1483 29),Z5660,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2409 109),Z6770,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3318⟩,⟨⟨(R Z906 u20 20),(R Z5254 u79 79),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1735,(R Z5754 u100 100),Z1735,Z1735⟩,⟨(R u113 Z2616 113),Z6992,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3633⟩,⟨⟨Z1131,Z5458,Z1131,Z1131⟩,⟨(R u40 Z2032 40),Z5858,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u64 (R u40 Z2854 40) 64),Z7285,(R u64 (R u40 Z2854 40) 64),(R u64 (R u40 Z2854 40) 64)⟩,(R (R Z4222 u79 79) u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23508 ok23508)
