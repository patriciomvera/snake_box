import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s26065 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109962706092099) (lf 57349) (lf 57349)) (node (lf 64324987412501) (lf 109962841129032) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704470204565) (lf 140748495478820) (lf 134704470204565) (lf 134704470204565)) (lf 136905775308983)) (node (node (lf 1006739467) (lf 117653515780124) (lf 1006739467) (lf 1006739467)) (node (lf 16711622837) (lf 100067235856438) (lf 16711622837) (lf 16711622837)) (node (lf 8523604055) (lf 1130537662458789992) (lf 8523604055) (lf 8523604055)) (lf 14093884496544902529086)) (node (node (lf 14429642899) (lf 1135024762163740700) (lf 14429642899) (lf 14429642899)) (node (lf 117111747322053) (lf 9150503904843137646664) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040911015) (lf 1153035863346249742) (lf 16040911015) (lf 16040911015)) (lf 3424565)) (node (node (lf 100616656707719) (lf 1135023662652096542) (lf 100616656707719) (lf 100616656707719)) (node (lf 112713566560397) (lf 738675560435449868) (lf 112713566560397) (lf 112713566560397)) (node (lf 860241) (lf 1044949469739286608) (lf 860241) (lf 860241)) (lf 3309941))) (node (node (node (lf 1335435) (lf 138550008840259) (lf 1335435) (lf 1335435)) (node (lf 6936804533563976614036) (lf 1144013272942362676) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16577650839) (lf 1130517868027969592) (lf 16577650839) (lf 16577650839)) (lf 66528440393817)) (node (node (lf 112161729912964) (lf 11678351388) (lf 112161729912964) (lf 112161729912964)) (node (lf 1564843) (lf 1117009267498352724) (lf 1564843) (lf 1564843)) (node (lf 827427) (lf 1152998479547695112) (lf 827427) (lf 827427)) (lf 3260675)) (node (node (lf 101165137297544) (lf 139649252048926) (lf 101165137297544) (lf 101165137297544)) (node (lf 1761415) (lf 9298276018015710412876) (lf 1761415) (lf 1761415)) (node (lf 1117020816129196200) (lf 936831191771381782) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3260741)) (node (node (lf 128105521160329) (lf 116559776645204) (lf 128105521160329) (lf 128105521160329)) (node (lf 8707854107422429315212) (lf 1130504671069667342) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 68727329300533) (lf 3506557))) (node (node (node (lf 13221568645) (lf 954863182198366262) (lf 13221568645) (lf 13221568645)) (node (lf 101717107859607) (lf 112161729544268) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827037) (lf 1130533261996294212) (lf 1827037) (lf 1827037)) (lf 136905775456441)) (node (node (lf 663561) (lf 11677728796) (lf 663561) (lf 663561)) (node (lf 2072765) (lf 9371765743541136310324) (lf 2072765) (lf 2072765)) (node (lf 1876069) (lf 140746615881736) (lf 1876069) (lf 1876069)) (lf 3195157)) (node (node (lf 352291) (lf 116559910174750) (lf 352291) (lf 352291)) (node (lf 14027399365) (lf 1144050653250650208) (lf 14027399365) (lf 14027399365)) (node (lf 139104127639757) (lf 9002947946860493013028) (lf 139104127639757) (lf 139104127639757)) (lf 3178841)) (node (node (lf 130303739125901) (lf 900818892795478068) (lf 130303739125901) (lf 130303739125901)) (node (lf 1712209) (lf 882790749048438804) (lf 1712209) (lf 1712209)) (lf 136905641205973) (lf 116553870237724))) (node (node (node (lf 1122439) (lf 1135024762163740739) (lf 1122439) (lf 1122439)) (node (lf 171531867463734) (lf 1135043457082949752) (lf 171531867463734) (lf 171531867463734)) (node (lf 6510321749) (lf 1130537660848177232) (lf 6510321749) (lf 6510321749)) (lf 2056427)) (node (node (lf 10182981059645083369476) (lf 954873077803057180) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1548473) (lf 7896107283534492270646) (lf 1548473) (lf 1548473)) (node (lf 16443547845) (lf 936825694213242892) (lf 16443547845) (lf 16443547845)) (lf 3440927)) (node (node (lf 125906229469349) (lf 918834384642424862) (lf 125906229469349) (lf 125906229469349)) (node (lf 13758980235) (lf 1130517864806744072) (lf 13758980235) (lf 13758980235)) (node (lf 17114718443) (lf 8781587028970692018232) (lf 17114718443) (lf 17114718443)) (lf 3162467)) (node (node (lf 855780147877691534) (lf 954875282463555660) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14295916691) (lf 1130537656955863062) (lf 14295916691) (lf 14295916691)) (lf 66528440148023) (lf 138546787147806)))) (node (node (node (node (lf 548871) (lf 116559775957027) (lf 548871) (lf 548871)) (node (lf 64325255864341) (lf 11678351456) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098995421161226388) (lf 936839992360697894) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 140204310323415)) (node (node (lf 11476787339) (lf 139646432690204) (lf 11476787339) (lf 11476787339)) (node (lf 16711622825) (lf 954873083842953288) (lf 16711622825) (lf 16711622825)) (node (lf 17114587351) (lf 1130534364192292972) (lf 17114587351) (lf 17114587351)) (lf 141304358887647)) (node (node (lf 118209782145171) (lf 139646433230876) (lf 118209782145171) (lf 118209782145171)) (node (lf 125907840311429) (lf 9298276015816687157320) (lf 125907840311429) (lf 125907840311429)) (node (lf 1908841) (lf 7674728321559367811092) (lf 1908841) (lf 1908841)) (lf 3178809)) (node (node (lf 127005338427527) (lf 1135024762163740702) (lf 127005338427527) (lf 127005338427527)) (node (lf 114912724033677) (lf 85221547114508) (lf 114912724033677) (lf 114912724033677)) (node (lf 16443662547) (lf 9003056057440805912656) (lf 16443662547) (lf 16443662547)) (lf 3252619))) (node (node (node (lf 1409359877) (lf 117659421818915) (lf 1409359877) (lf 1409359877)) (node (lf 9002857884217955877012) (lf 100067101638710) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348809) (lf 1130534360702631992) (lf 53332287348809) (lf 53332287348809)) (lf 66528440164409)) (node (node (lf 11745222795) (lf 112161729380380) (lf 11745222795) (lf 11745222795)) (node (lf 1466523) (lf 1117010367009980502) (lf 1466523) (lf 1466523)) (node (lf 106994141370981130044981282) (lf 1153002877594271752) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326211)) (node (node (lf 1269899) (lf 109962706092062) (lf 1269899) (lf 1269899)) (node (lf 57729796874309) (lf 1117009263874277460) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742763) (lf 1153055655092715542) (lf 7315742763) (lf 7315742763)) (lf 3457353)) (node (node (lf 1044936279962468488) (lf 138550009200764) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1827025) (lf 1044920335231418382) (lf 1827025) (lf 1827025)) (lf 112434676557187077582258228) (lf 3408255))) (node (node (node (lf 11074183301) (lf 1117002666804314179) (lf 11074183301) (lf 11074183301)) (node (lf 105015642742935) (lf 963886880033259604) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810587) (lf 1107993268728021060) (lf 1810587) (lf 1810587)) (lf 141303956185273)) (node (node (lf 12013707411) (lf 954862082686615580) (lf 12013707411) (lf 12013707411)) (node (lf 1564735) (lf 9371864822732938641460) (lf 1564735) (lf 1564735)) (node (lf 7852630117) (lf 639588118806249484) (lf 7852630117) (lf 7852630117)) (lf 3162391)) (node (node (lf 1400995) (lf 138550143057950) (lf 1400995) (lf 1400995)) (node (lf 14027399305) (lf 698136016694919176) (lf 14027399305) (lf 14027399305)) (node (lf 139104127590573) (lf 1153051257985663012) (lf 139104127590573) (lf 139104127590573)) (lf 3342681)) (node (node (lf 846771849111306380) (lf 1144013272673927220) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6510223437) (lf 137998642118676) (lf 6510223437) (lf 6510223437)) (lf 139104664461493) (lf 136347495456796))) (node (node (node (lf 11208417415) (lf 139648916504672) (lf 11208417415) (lf 11208417415)) (node (lf 12416639157) (lf 900818893198131252) (lf 12416639157) (lf 12416639157)) (node (lf 8389369941) (lf 138004279394392) (lf 8389369941) (lf 8389369941)) (lf 14020088513050675216444)) (node (node (lf 14295408773) (lf 954875276826345500) (lf 14295408773) (lf 14295408773)) (node (lf 565315) (lf 918834385984782390) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 140746884317196) (lf 7449944167) (lf 7449944167)) (lf 3195173)) (node (node (lf 6641602578041397330052) (lf 1135007169977434142) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 59928820162629) (lf 1130531058946473992) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203773452463) (lf 1107986671322464312) (lf 140203773452463) (lf 140203773452463)) (lf 3342691)) (node (node (lf 1071961176664227982) (lf 1144026466813460556) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135158293) (lf 1130504672546062372) (lf 64327135158293) (lf 64327135158293)) (lf 69826975162423) (lf 100066833752118)))) (node (node (node (node (lf 1106053) (lf 117659288232022) (lf 1106053) (lf 1106053)) (node (lf 93091568025198314593337380) (lf 819754099771097140) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426915254295) (lf 1130533259983028262) (lf 65426915254295) (lf 65426915254295)) (lf 9372063017957968363734)) (node (node (lf 1946263557) (lf 109962437656604) (lf 1946263557) (lf 1946263557)) (node (lf 1007679) (lf 1144024268192858184) (lf 1007679) (lf 1007679)) (node (lf 1585320401457348696) (lf 1130538762373087342) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 9445881521099197104318)) (node (node (lf 12416376981) (lf 11544100894) (lf 12416376981) (lf 12416376981)) (node (lf 1026937276696404100) (lf 9371900864724097204300) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 136904835915945) (lf 140747421188116) (lf 136904835915945) (lf 136904835915945)) (lf 3359035)) (node (node (lf 92919941079177) (lf 139646433230878) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306960629957) (lf 1062934733606715404) (lf 130306960629957) (lf 130306960629957)) (node (lf 16309182643) (lf 1153055658985029712) (lf 16309182643) (lf 16309182643)) (lf 3424633))) (node (node (node (lf 2483134469) (lf 138550143377532) (lf 2483134469) (lf 2483134469)) (node (lf 31339772698647) (lf 918844286689706056) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526963769417) (lf 140754334187576) (lf 66526963769417) (lf 66526963769417)) (lf 66527500640313)) (node (node (lf 122893) (lf 136350985551900) (lf 122893) (lf 122893)) (node (lf 2056347) (lf 138550143058016) (lf 2056347) (lf 2056347)) (node (lf 1876131) (lf 1153012773199069192) (lf 1876131) (lf 1876131)) (lf 3482023)) (node (node (lf 10478164998020038606860) (lf 11543511070) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 57729259970569) (lf 9372062998708729348180) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 828752497295687716) (lf 16040943819) (lf 16040943819)) (lf 3375437)) (node (node (lf 11745468587) (lf 112161864351820) (lf 11745468587) (lf 11745468587)) (node (lf 1958091) (lf 1071941932995690510) (lf 1958091) (lf 1958091)) (lf 136905641320661) (lf 4496539676))) (node (node (node (lf 1006706695) (lf 1117004865827602499) (lf 1006706695) (lf 1006706695)) (node (lf 9076653869361651925158) (lf 1144030865128407124) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826971) (lf 114359611883600) (lf 1826971) (lf 1826971)) (lf 1121531563521933496)) (node (node (lf 1220629) (lf 1135006070465789980) (lf 1220629) (lf 1220629)) (node (lf 1564855) (lf 9150548929844295155764) (lf 1564855) (lf 1564855)) (node (lf 6778560549) (lf 7674584201973245181964) (lf 6778560549) (lf 6778560549)) (lf 3375389)) (node (node (lf 1315106070263537698) (lf 918833285130780702) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 128106595131529) (lf 738675560167014408) (lf 128106595131529) (lf 128106595131529)) (node (lf 1135037413930598572) (lf 936839987864404006) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3539291)) (node (node (lf 8707709974640019669132) (lf 1144014372185554998) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 663625) (lf 140754333892628) (lf 663625) (lf 663625)) (lf 9298276040563618513076) (lf 11544059934))) (node (node (node (lf 1188989884648439812) (lf 11274534940) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 16711622839) (lf 98967724228660) (lf 16711622839) (lf 16711622839)) (node (lf 8389369885) (lf 138005084799064) (lf 8389369885) (lf 8389369885)) (lf 141304224653501)) (node (node (lf 1237015) (lf 1135019264605519900) (lf 1237015) (lf 1237015)) (node (lf 46734412161093) (lf 963870382258569270) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927719) (lf 7674584203072756809742) (lf 7449927719) (lf 7449927719)) (lf 3162407)) (node (node (lf 1368103) (lf 963882476215304222) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114947140) (lf 1130534357481406472) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449976937) (lf 1153055657374416952) (lf 7449976937) (lf 7449976937)) (lf 3309929)) (node (node (lf 12282405043) (lf 117659019247702) (lf 12282405043) (lf 12282405043)) (node (lf 64327135043605) (lf 936838892849070116) (lf 64327135043605) (lf 64327135043605)) (lf 140204444672243) (lf 138549740724348)))) (node (node (node (node (lf 1138823) (lf 136350985551907) (lf 1138823) (lf 1138823)) (node (lf 101716973625493) (lf 963869287847215156) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151126) (lf 140748629696550) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 9372063017957162926262)) (node (node (lf 94567463469188) (lf 11275075612) (lf 94567463469188) (lf 94567463469188)) (node (lf 1548459) (lf 1117004869451841612) (lf 1548459) (lf 1548459)) (node (lf 843877) (lf 140754334695542) (lf 843877) (lf 843877)) (lf 17249067257)) (node (node (lf 1220745) (lf 116559507521566) (lf 1220745) (lf 1220745)) (node (lf 1646727) (lf 9371909871923351961676) (lf 1646727) (lf 1646727)) (node (lf 1117020816129425608) (lf 828744800714293270) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3350935)) (node (node (lf 128104447402121) (lf 98967590600756) (lf 128104447402121) (lf 128104447402121)) (node (lf 8707854109071898132676) (lf 140747891376140) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727329415221) (lf 1153055660864077932) (lf 68727329415221) (lf 68727329415221)) (lf 3375485))) (node (node (node (lf 4630814725) (lf 98966986031156) (lf 4630814725) (lf 4630814725)) (node (lf 65424633159703) (lf 1135017068803883080) (lf 65424633159703) (lf 65424633159703)) (node (lf 761939) (lf 138001863344196) (lf 761939) (lf 761939)) (lf 13872496542763149099064)) (node (node (lf 663567) (lf 100067235512348) (lf 663567) (lf 663567)) (node (lf 8389107765) (lf 1144052855495180412) (lf 8389107765) (lf 8389107765)) (node (lf 1990891) (lf 1153029265873731592) (lf 1990891) (lf 1990891)) (lf 3211529)) (node (node (lf 10551960982613777399830) (lf 98967723868190) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57730333745161) (lf 1144031961552781398) (lf 57730333745161) (lf 57730333745161)) (node (lf 8389501035) (lf 936838888352776228) (lf 8389501035) (lf 8389501035)) (lf 3539285)) (node (node (lf 15772016811) (lf 136351120162936) (lf 15772016811) (lf 15772016811)) (node (lf 1826959) (lf 738675560972320788) (lf 1826959) (lf 1826959)) (lf 134706483601589) (lf 11678277660))) (node (node (node (lf 2617368583) (lf 1117009263874179139) (lf 2617368583) (lf 2617368583)) (node (lf 9076653868811560468630) (lf 1144031964640034902) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056395) (lf 1062963871671484496) (lf 2056395) (lf 2056395)) (lf 1040507)) (node (node (lf 46731190509573) (lf 100062001020956) (lf 46731190509573) (lf 46731190509573)) (node (lf 17114325175) (lf 1135006070466150452) (lf 17114325175) (lf 17114325175)) (node (lf 15638241445) (lf 7674674273965792755724) (lf 15638241445) (lf 15638241445)) (lf 3490077)) (node (node (lf 99517413531813) (lf 1116991671687872542) (lf 99517413531813) (lf 99517413531813)) (node (lf 7181279307) (lf 1130504670667014152) (lf 7181279307) (lf 7181279307)) (node (lf 1957999) (lf 1153029269094957112) (lf 1957999) (lf 1957999)) (lf 3440993)) (node (node (lf 131403384971407) (lf 109962437853256) (lf 131403384971407) (lf 131403384971407)) (node (lf 1728595) (lf 1130517865746268182) (lf 1728595) (lf 1728595)) (lf 9298276040562678857908) (lf 117653516083230))) (node (node (node (lf 110512261111941) (lf 100059182252060) (lf 110512261111941) (lf 110512261111941)) (node (lf 1515701) (lf 900819992709759030) (lf 1515701) (lf 1515701)) (node (lf 138553297895628) (lf 17181925464) (lf 138553297895628) (lf 138553297895628)) (lf 9445872513900345000124)) (node (node (lf 47830836371463) (lf 1135023662652096540) (lf 47830836371463) (lf 47830836371463)) (node (lf 97926090784102505085681668) (lf 1135007169977778230) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1908967) (lf 7674728318260832927758) (lf 1908967) (lf 1908967)) (lf 3326247)) (node (node (lf 10847144912192639614982) (lf 1144026463994478622) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 100344827939109294114897932) (lf 140747891343368) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 909417) (lf 140750642413636) (lf 909417) (lf 909417)) (lf 3457393)) (node (node (lf 16308953267) (lf 139649252048992) (lf 16308953267) (lf 16308953267)) (node (lf 134704470319301) (lf 1130531060825522212) (lf 134704470319301) (lf 134704470319301)) (lf 140204444672215) (lf 98967589650467))))) (node (node (node (node (node (lf 155653) (lf 112161729380387) (lf 155653) (lf 155653)) (node (lf 33538930286613) (lf 112161864384588) (lf 33538930286613) (lf 33538930286613)) (node (lf 1098999269653364932) (lf 140754334023716) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 140204310421719)) (node (node (lf 5033287691) (lf 6442696732) (lf 5033287691) (lf 5033287691)) (node (lf 1515689) (lf 1116992774823936054) (lf 1515689) (lf 1515689)) (node (lf 6376054815) (lf 1130538761970434152) (lf 6376054815) (lf 6376054815)) (lf 14093884496544902398014)) (node (node (lf 12282159239) (lf 1144031961552699420) (lf 12282159239) (lf 12282159239)) (node (lf 125908377215173) (lf 9150539933640156676168) (lf 125908377215173) (lf 125908377215173)) (node (lf 2023655) (lf 140747018534926) (lf 2023655) (lf 2023655)) (lf 3506485)) (node (node (lf 127005875314855) (lf 1144030862041055262) (lf 127005875314855) (lf 127005875314855)) (node (lf 130305886871693) (lf 828747552983023628) (lf 130305886871693) (lf 130305886871693)) (node (lf 1657385143260479568) (lf 1098992666073038928) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 3342709))) (node (node (node (lf 729663413244969092) (lf 139649520484419) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 9002857885867424759972) (lf 918834391085056054) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553951382) (lf 138001058037816) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 66528440393785)) (node (node (lf 1171471) (lf 98967589650460) (lf 1171471) (lf 1171471)) (node (lf 1564827) (lf 1135023666007867476) (lf 1564827) (lf 1564827)) (node (lf 942183) (lf 7674485120582419595272) (lf 942183) (lf 942183)) (lf 3285391)) (node (node (lf 237595) (lf 11678351390) (lf 237595) (lf 237595)) (node (lf 126458200129670) (lf 9372062994310682837068) (lf 126458200129670) (lf 126458200129670)) (node (lf 1117020815994978472) (lf 9002947939163911618582) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3293509)) (node (node (lf 828755251310133384) (lf 117659288272982) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8707854109071898083468) (lf 882790748645785614) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 68727329169461) (lf 3539325))) (node (node (node (lf 10000375941) (lf 1135007169977540662) (lf 10000375941) (lf 10000375941)) (node (lf 135802102669479) (lf 1117004869317623884) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810643) (lf 1071964473856475204) (lf 1810643) (lf 1810643)) (lf 141303956283625)) (node (node (lf 1225023080049508360) (lf 136351119769628) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 12685058221) (lf 7822320306140008218676) (lf 12685058221) (lf 12685058221)) (node (lf 7852597349) (lf 1153052355618258952) (lf 7852597349) (lf 7852597349)) (lf 3277077)) (node (node (lf 417827) (lf 117659421818910) (lf 417827) (lf 417827)) (node (lf 15638012101) (lf 1144052852273938528) (lf 15638012101) (lf 15638012101)) (node (lf 139104127639725) (lf 9076734923155465437220) (lf 139104127639725) (lf 139104127639725)) (lf 3211609)) (node (node (lf 130304812884133) (lf 918833291304992820) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750395977) (lf 1130511268542185492) (lf 53331750395977) (lf 53331750395977)) (lf 136905641205941) (lf 117653516083228))) (node (node (node (lf 10134610055) (lf 1144031961552699459) (lf 10134610055) (lf 10134610055)) (node (lf 171531867463732) (lf 1144050656337707128) (lf 171531867463732) (lf 171531867463732)) (node (lf 6510321741) (lf 140751448268880) (lf 6510321741) (lf 6510321741)) (lf 2072701)) (node (node (lf 12147925139) (lf 1117002666804314140) (lf 12147925139) (lf 12147925139)) (node (lf 2105533) (lf 9150485880549023481910) (lf 2105533) (lf 2105533)) (node (lf 16443547813) (lf 1153035863212032012) (lf 16443547813) (lf 16443547813)) (lf 3490079)) (node (node (lf 125905424130181) (lf 963870381587218462) (lf 125905424130181) (lf 125905424130181)) (node (lf 1925323) (lf 85221278679048) (lf 1925323) (lf 1925323)) (node (lf 140203773485231) (lf 9002947957855609290808) (lf 140203773485231) (lf 140203773485231)) (lf 3195235)) (node (node (lf 1071961176664260774) (lf 963882481718313036) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309215443) (lf 1130538756467507222) (lf 16309215443) (lf 16309215443)) (lf 69826975260759) (lf 139646432993310)))) (node (node (node (node (lf 286739) (lf 116559776604244) (lf 286739) (lf 286739)) (node (lf 64325524299797) (lf 136351120195704) (lf 64325524299797) (lf 64325524299797)) (node (lf 9003002017000365523092) (lf 91269867700262) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 140204310323383)) (node (node (lf 7453250302387237781643) (lf 11544100892) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 516157) (lf 109962840506440) (lf 516157) (lf 516157)) (node (lf 2089183) (lf 1130537662727225452) (lf 2089183) (lf 2089183)) (lf 9445881521099734106334)) (node (node (lf 963870385950048390) (lf 1135043453861691420) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1026937276964864197) (lf 9372062992111659581512) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 8121032777) (lf 936830092259754004) (lf 8121032777) (lf 8121032777)) (lf 3211577)) (node (node (lf 8486285992611741450374) (lf 1144031961552699422) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 130306960662733) (lf 137998105247756) (lf 130306960662733) (lf 130306960662733)) (node (lf 16443662515) (lf 9076843033735778336848) (lf 16443662515) (lf 16443662515)) (lf 3277175))) (node (node (node (lf 2483101701) (lf 11677728803) (lf 2483101701) (lf 2483101701)) (node (lf 9002857885867424645268) (lf 1116992774689718326) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526963769431) (lf 1130537659237564472) (lf 66526963769431) (lf 66526963769431)) (lf 66528306077785)) (node (node (lf 11745222791) (lf 116559775957020) (lf 11745222791) (lf 11745222791)) (node (lf 2056371) (lf 1135024765519495254) (lf 2056371) (lf 2056371)) (node (lf 1892581) (lf 1153003977105915912) (lf 1892581) (lf 1892581)) (lf 3350935)) (node (node (lf 10478020865789331144716) (lf 112161729380382) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 44535120437257) (lf 1135023662652194900) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960235) (lf 7674593222366639472676) (lf 16040960235) (lf 16040960235)) (lf 3244363)) (node (node (lf 1044936279962452104) (lf 139649520828542) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1958097) (lf 1130531059349127182) (lf 1958097) (lf 1958097)) (lf 112434528969722038816768052) (lf 3441023))) (node (node (node (lf 13221666949) (lf 1135017065582231619) (lf 13221666949) (lf 13221666949)) (node (lf 135802505322663) (lf 116559776055380) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827027) (lf 1130538759554515012) (lf 1827027) (lf 1827027)) (lf 1153058410315284712)) (node (node (lf 12013723795) (lf 963869282075574300) (lf 12013723795) (lf 12013723795)) (node (lf 4228309023) (lf 9150539922645040398388) (lf 4228309023) (lf 4228309023)) (node (lf 7315693637) (lf 1152999579327774732) (lf 7315693637) (lf 7315693637)) (lf 3277079)) (node (node (lf 1466531) (lf 139649654702110) (lf 1466531) (lf 1466531)) (node (lf 15638012041) (lf 698139315229851656) (lf 15638012041) (lf 15638012041)) (node (lf 130307497500845) (lf 828753596807315494) (lf 130307497500845) (lf 130307497500845)) (lf 3359067)) (node (node (lf 1062952877763674276) (lf 900819992307105846) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 663629) (lf 1130531059751780372) (lf 663629) (lf 663629)) (lf 139104664330421) (lf 138546787147804))) (node (node (node (lf 1237127) (lf 1135043453861691459) (lf 1237127) (lf 1237127)) (node (lf 136901614297269) (lf 918833291707646004) (lf 136901614297269) (lf 136901614297269)) (node (lf 6241820701) (lf 138004547862616) (lf 6241820701) (lf 6241820701)) (lf 14020088513050138345532)) (node (node (lf 14295670933) (lf 963882476215304220) (lf 14295670933) (lf 14295670933)) (node (lf 614467) (lf 9371864823832450269238) (lf 614467) (lf 614467)) (node (lf 7986815079) (lf 8781695091172493295628) (lf 7986815079) (lf 7986815079)) (lf 3260709)) (node (node (lf 8412490009117514285188) (lf 963880277192015902) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535388872717) (lf 1062934733338279944) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911023) (lf 140749837107256) (lf 16040911023) (lf 16040911023)) (lf 3178857)) (node (node (lf 8781505959233624260750) (lf 963886879764824148) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327403610181) (lf 882795697320525860) (lf 64327403610181) (lf 64327403610181)) (lf 69826975031351) (lf 109962438402120)))) (node (node (node (node (lf 1138821) (lf 11543511075) (lf 1138821) (lf 1138821)) (node (lf 93091568025198314593337364) (lf 900818893063913524) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426781003799) (lf 1130534359494672422) (lf 65426781003799) (lf 65426781003799)) (lf 9372063017957968363702)) (node (node (lf 5167620109) (lf 112161460944924) (lf 5167620109) (lf 5167620109)) (node (lf 94905178124558540946620442) (lf 954875282866208844) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1585320401457348688) (lf 140754334629998) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 9408965512754617893054)) (node (node (lf 1237129) (lf 11678318622) (lf 1237129) (lf 1237129)) (node (lf 1026937276964839556) (lf 963882476886474828) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 136904835899593) (lf 1153055654958497812) (lf 136904835899593) (lf 136904835899593)) (lf 3391803)) (node (node (lf 128104447402149) (lf 1135043453861691422) (lf 128104447402149) (lf 128104447402149)) (node (lf 121509793800333) (lf 1071941932861472780) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224480056519836713138) (lf 140753326932056) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3449251))) (node (node (node (lf 4630618117) (lf 138550143057987) (lf 4630618117) (lf 4630618117)) (node (lf 65424767508519) (lf 954873083708735560) (lf 65424767508519) (lf 65424767508519)) (node (lf 12691900403601495457864) (lf 936856485035114564) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 13872496543863466164312)) (node (node (lf 5435940877) (lf 138550008840220) (lf 5435940877) (lf 5435940877)) (node (lf 9224227824150015983770) (lf 139649654702176) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925351) (lf 7674674271766769500168) (lf 1925351) (lf 1925351)) (lf 3514795)) (node (node (lf 34636696838159) (lf 136350985551902) (lf 34636696838159) (lf 34636696838159)) (node (lf 57730333810761) (lf 9372081013107238862932) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040943787) (lf 1153022670682914852) (lf 16040943787) (lf 16040943787)) (lf 3391821)) (node (node (lf 11611234443) (lf 116559910862932) (lf 11611234443) (lf 11611234443)) (node (lf 1663119) (lf 1130534357884059662) (lf 1663119) (lf 1663119)) (lf 136905641320629) (lf 11275624476))) (node (node (node (lf 1543577607) (lf 1135019264605519939) (lf 1543577607) (lf 1543577607)) (node (lf 9076653869361651925142) (lf 117659287683158) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728715) (lf 138002668650576) (lf 1728715) (lf 1728715)) (lf 1153058410315186360)) (node (node (lf 29139004465171) (lf 1144013269854748700) (lf 29139004465171) (lf 29139004465171)) (node (lf 1564847) (lf 9298122882434240004148) (lf 1564847) (lf 1564847)) (node (lf 15906709733) (lf 8560027917512914272268) (lf 15906709733) (lf 15906709733)) (lf 3391773)) (node (node (lf 1315106069256880132) (lf 954862082686615582) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 128107132035209) (lf 1130493675550572552) (lf 128107132035209) (lf 128107132035209)) (node (lf 1067481769849749676) (lf 1153035864956862502) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3318163)) (node (node (lf 1062952877763625100) (lf 918844286421270600) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 794705) (lf 1130494776001740822) (lf 794705) (lf 794705)) (lf 9298276040563618382004) (lf 109955995164702))) (node (node (node (lf 11342520455) (lf 11542970396) (lf 11342520455) (lf 11342520455)) (node (lf 12416639145) (lf 1116991675312308276) (lf 12416639145) (lf 12416639145)) (node (lf 14832804045) (lf 138005219033176) (lf 14832804045) (lf 14832804045)) (lf 139104664527069)) (node (node (lf 30238650327059) (lf 1144026463994478620) (lf 30238650327059) (lf 30238650327059)) (node (lf 55531042086981) (lf 9150548930943806783542) (lf 55531042086981) (lf 55531042086981)) (node (lf 7986798631) (lf 7674674275065304383502) (lf 7986798631) (lf 7986798631)) (lf 3211559)) (node (node (lf 1324087979878400006) (lf 112156629106718) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 100344237589254090412032012) (lf 1098963530357309448) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449976913) (lf 936856480538820676) (lf 7449976913) (lf 7449976913)) (lf 3342697)) (node (node (lf 12148170899) (lf 1135024765116842070) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632900) (lf 1130517866685792292) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 136905775538391) (lf 139649252352126)))) (node (node (node (node (lf 1204359) (lf 136350985904248) (lf 1204359) (lf 1204359)) (node (lf 134702591025317) (lf 98967590010932) (lf 134702591025317) (lf 134702591025317)) (node (lf 16577650899) (lf 140754334040102) (lf 16577650899) (lf 16577650899)) (lf 9372058511608756486326)) (node (node (lf 112159649513604) (lf 136350717116444) (lf 112159649513604) (lf 112159649513604)) (node (lf 1548443) (lf 1135019267961356364) (lf 1548443) (lf 1548443)) (node (lf 876645) (lf 5239505895649074839560) (lf 876645) (lf 876645)) (lf 17249050873)) (node (node (lf 1515669) (lf 11275075614) (lf 1515669) (lf 1515669)) (node (lf 15503909065) (lf 1117004865827766348) (lf 15503909065) (lf 15503909065)) (node (lf 1117020816129425576) (lf 1153022669743390742) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3547567)) (node (node (lf 101716168319113) (lf 100067102228534) (lf 101716168319113) (lf 101716168319113)) (node (lf 8117504253868195217548) (lf 698139315632504846) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 68727597867093) (lf 3391869))) (node (node (node (lf 9463472261) (lf 1135006070465912884) (lf 9463472261) (lf 9463472261)) (node (lf 93694038668630720082395158) (lf 1144024268058640456) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 761931) (lf 1044942876092203076) (lf 761931) (lf 761931)) (lf 141303956300021)) (node (node (lf 106505) (lf 112161863598108) (lf 106505) (lf 106505)) (node (lf 8389107741) (lf 7527091336166825705524) (lf 8389107741) (lf 8389107741)) (node (lf 1925283) (lf 936823495189987336) (lf 1925283) (lf 1925283)) (lf 3293449)) (node (node (lf 10551960982613777399822) (lf 100067235512350) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12101532535098593321028) (lf 9372062999808240975958) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 68726792478797) (lf 8560226089090658467876) (lf 68726792478797) (lf 68726792478797)) (lf 3359063)) (node (node (lf 8633859947400709554314) (lf 138550143418492) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1958031) (lf 1130493676355878932) (lf 1958031) (lf 1958031)) (lf 139104933028069) (lf 11677491228))) (node (node (node (lf 2617434119) (lf 1135023662652096579) (lf 2617434119) (lf 2617434119)) (node (lf 1515577) (lf 136350985551968) (lf 1515577) (lf 1515577)) (node (lf 1663131) (lf 1130533262801600592) (lf 1663131) (lf 1663131)) (lf 2072827)) (node (node (lf 46732801187861) (lf 1116992771199516700) (lf 46732801187861) (lf 46732801187861)) (node (lf 17114325167) (lf 1144013269855109172) (lf 17114325167) (lf 17114325167)) (node (lf 16443613413) (lf 828739303156154380) (lf 16443613413) (lf 16443613413)) (lf 3522845)) (node (node (lf 95119098552453) (lf 1135006070465789982) (lf 95119098552453) (lf 95119098552453)) (node (lf 12175328511995280900106) (lf 882790748243132424) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 8523735147) (lf 936849883469054008) (lf 8523735147) (lf 8523735147)) (lf 3473761)) (node (node (lf 105015105872015) (lf 1117002670025932872) (lf 105015105872015) (lf 105015105872015)) (node (lf 5839167571) (lf 137998776336406) (lf 5839167571) (lf 5839167571)) (lf 2023543) (lf 10939531294))) (node (node (node (lf 13490266249) (lf 109955994861596) (lf 13490266249) (lf 13490266249)) (node (lf 16711622837) (lf 918834391219273782) (lf 16711622837) (lf 16711622837)) (node (lf 6510338135) (lf 1062977065811017832) (lf 6510338135) (lf 6510338135)) (lf 9445872513899808129212)) (node (node (lf 47832447049751) (lf 1144030862041055260) (lf 47832447049751) (lf 47832447049751)) (node (lf 97926681079912863791333380) (lf 1144014369366736950) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257831) (lf 1153029266276384782) (lf 15638257831) (lf 15638257831)) (lf 3309867)) (node (node (lf 100617059377319) (lf 963886874261880862) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912724082885) (lf 140754333794312) (lf 114912724082885) (lf 114912724082885)) (node (lf 909393) (lf 1153051260133146692) (lf 909393) (lf 909393)) (lf 3482023)) (node (node (lf 16308920467) (lf 1144052855092527228) (lf 16308920467) (lf 16308920467)) (node (lf 117112149942421) (lf 1130533259848810532) (lf 117112149942421) (lf 117112149942421)) (lf 140204444672183) (lf 98967590559796))))) (node (node (node (node (node (lf 548869) (lf 112161730093132) (lf 548869) (lf 548869)) (node (lf 31339638464533) (lf 116559910895700) (lf 31339638464533) (lf 31339638464533)) (node (lf 990909030104334484) (lf 1130504672680280102) (lf 990909030104334484) (lf 990909030104334484)) (lf 140204310421687)) (node (node (lf 9597722763) (lf 136347495153692) (lf 9597722763) (lf 9597722763)) (node (lf 16711622825) (lf 1135007173333450806) (lf 16711622825) (lf 16711622825)) (node (lf 8523603999) (lf 140754334580840) (lf 8523603999) (lf 8523603999)) (lf 14093884496544365527102)) (node (node (lf 14429642887) (lf 136347495694364) (lf 14429642887) (lf 14429642887)) (node (lf 125908377247941) (lf 9371909869724328706120) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577781927) (lf 7674584206371291693076) (lf 16577781927) (lf 16577781927)) (lf 3359031)) (node (node (lf 100617059360903) (lf 117654187327518) (lf 100617059360903) (lf 100617059360903)) (node (lf 121510062301381) (lf 882790748511567884) (lf 121510062301381) (lf 121510062301381)) (node (lf 7986913395) (lf 1107999865461997648) (lf 7986913395) (lf 7986913395)) (lf 3162487))) (node (node (node (lf 1089541) (lf 112161863598147) (lf 1089541) (lf 1089541)) (node (lf 9002857885867424759956) (lf 954863188104085558) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348821) (lf 1130531062167699512) (lf 53332287348821) (lf 53332287348821)) (lf 66528440295513)) (node (node (lf 2080497675) (lf 100067101294620) (lf 2080497675) (lf 2080497675)) (node (lf 2056383) (lf 1144030865262624852) (lf 2056383) (lf 2056383)) (node (lf 843843) (lf 639585919782993928) (lf 843843) (lf 843843)) (lf 3293443)) (node (node (lf 253979) (lf 98967589650462) (lf 253979) (lf 253979)) (node (lf 1646665) (lf 9372081008709192351820) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 1153035863883120662) (lf 7449976939) (lf 7449976939)) (lf 3342661)) (node (node (lf 1044936279962468516) (lf 11544100960) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1712331) (lf 936833944174329870) (lf 1712331) (lf 1712331)) (lf 112434676557187077582389332) (lf 3359103))) (node (node (node (lf 11074117765) (lf 1144014369366499382) (lf 11074117765) (lf 11074117765)) (node (lf 100617327796375) (lf 1135019267827138636) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810635) (lf 1130534361507938372) (lf 1810635) (lf 1810635)) (lf 141303956283577)) (node (node (lf 1543675923) (lf 138550143057948) (lf 1543675923) (lf 1543675923)) (node (lf 16980091061) (lf 9150485879449511854132) (lf 16980091061) (lf 16980091061)) (node (lf 7047258181) (lf 1153055654153191432) (lf 7047258181) (lf 7047258181)) (lf 3293461)) (node (node (lf 1351843) (lf 11677728798) (lf 1351843) (lf 1351843)) (node (lf 13490495625) (lf 9372081032898448162936) (lf 13490495625) (lf 13490495625)) (node (lf 130307900154029) (lf 1153035864822644772) (lf 130307900154029) (lf 130307900154029)) (lf 3277145)) (node (node (lf 130303739076749) (lf 954862088324022324) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436448841) (lf 936833944576983060) (lf 5436448841) (lf 5436448841)) (lf 136905641074869) (lf 10939531292))) (node (node (node (lf 11208351879) (lf 136350381572192) (lf 11208351879) (lf 11208351879)) (node (lf 12416639157) (lf 1144052855360962684) (lf 12416639157) (lf 12416639157)) (node (lf 8389402717) (lf 140751448006736) (lf 8389402717) (lf 8389402717)) (lf 14020088513050675347548)) (node (node (lf 14295408787) (lf 1135017065582231580) (lf 14295408787) (lf 14295408787)) (node (lf 2105529) (lf 9371846809433940754486) (lf 2105529) (lf 2105529)) (node (lf 15369543845) (lf 1071933684510818316) (lf 15369543845) (lf 15369543845)) (lf 3522847)) (node (node (lf 99517413499013) (lf 100062001020958) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663115) (lf 137997836812296) (lf 1663115) (lf 1663115)) (node (lf 16040943791) (lf 9076734934150581715000) (lf 16040943791) (lf 16040943791)) (lf 3228003)) (node (node (lf 1071952929991475342) (lf 112161461108812) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14430134419) (lf 140747891458070) (lf 14430134419) (lf 14430134419)) (lf 69826975260727) (lf 11544101027)))) (node (node (node (node (lf 548883) (lf 116559775957059) (lf 548883) (lf 548883)) (node (lf 64324987297813) (lf 138550143451260) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269653250196) (lf 137999850078246) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 140204310192311)) (node (node (lf 1155085) (lf 11678318620) (lf 1155085) (lf 1155085)) (node (lf 1007677) (lf 1117002670428586056) (lf 1007677) (lf 1007677)) (node (lf 12986944728738600517712) (lf 140754334613612) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 9445881521099734106302)) (node (node (lf 1237141) (lf 1144050653250650140) (lf 1237141) (lf 1237141)) (node (lf 954875284611965060) (lf 9372081006510169096264) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 13282196222757368004680) (lf 9002947938064399990804) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3277113)) (node (node (lf 8486322021408760414342) (lf 136347495694366) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 121510062301325) (lf 1044920335097200652) (lf 121510062301325) (lf 121510062301325)) (node (lf 16577880275) (lf 1153049061915164752) (lf 16577880275) (lf 16577880275)) (lf 3309943))) (node (node (node (lf 4630585349) (lf 11678277728) (lf 4630585349) (lf 4630585349)) (node (lf 1499191) (lf 1135007173199233078) (lf 1499191) (lf 1499191)) (node (lf 53332287332425) (lf 1130538758749208632) (lf 53332287332425) (lf 53332287332425)) (lf 66528306077753)) (node (node (lf 95667109314694) (lf 117659287601180) (lf 95667109314694) (lf 95667109314694)) (node (lf 1400987) (lf 1144031964774252630) (lf 1400987) (lf 1400987)) (node (lf 1925349) (lf 7674584199774221926408) (lf 1925349) (lf 1925349)) (lf 3416479)) (node (node (lf 10478164980977407000588) (lf 116559775957022) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 57730333745221) (lf 1144030862041153620) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726091) (lf 1153012775078117412) (lf 15906726091) (lf 15906726091)) (lf 3293515)) (node (node (lf 1400875) (lf 98967724818484) (lf 1400875) (lf 1400875)) (node (lf 1712271) (lf 1062934733740933134) (lf 1712271) (lf 1712271)) (lf 112434676557187076642734132) (lf 3506559))) (node (node (node (lf 13221798021) (lf 1144024267454660680) (lf 13221798021) (lf 13221798021)) (node (lf 135801968320663) (lf 1117009267364134996) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827019) (lf 140750642700356) (lf 1827019) (lf 1827019)) (lf 9445854497302812360888)) (node (node (lf 14161436819) (lf 98962489376796) (lf 14161436819) (lf 14161436819)) (node (lf 8523341879) (lf 9371900851529957670964) (lf 8523341879) (lf 8523341879)) (node (lf 7852564549) (lf 7674512144379207122956) (lf 7852564549) (lf 7852564549)) (lf 3293463)) (node (node (lf 1351717) (lf 819754091852234782) (lf 1351717) (lf 1351717)) (node (lf 128107132035269) (lf 1130484879457419272) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104127393965) (lf 1153022670817132582) (lf 139104127393965) (lf 139104127393965)) (lf 3391835)) (node (node (lf 1062944631225090188) (lf 100066833203254) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6510223433) (lf 1130537656821645332) (lf 6510223433) (lf 6510223433)) (lf 134705544077493) (lf 139646432993308))) (node (node (node (lf 1368199) (lf 1144050653250650179) (lf 1368199) (lf 1368199)) (node (lf 12416639145) (lf 954862088726675508) (lf 12416639145) (lf 12416639145)) (node (lf 8389369933) (lf 138004682096728) (lf 8389369933) (lf 8389369933)) (lf 141304224719085)) (node (node (lf 117110136283269) (lf 112156629106716) (lf 117110136283269) (lf 117110136283269)) (node (lf 680003) (lf 9298113876334496874550) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 7674512145478718750734) (lf 7047274535) (lf 7047274535)) (lf 3309861)) (node (node (lf 8412526037914533249156) (lf 1135017065582231582) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 59928820162573) (lf 1130533257969762312) (lf 59928820162573) (lf 59928820162573)) (node (lf 17114718383) (lf 1153051259327840312) (lf 17114718383) (lf 17114718383)) (lf 3211625)) (node (node (lf 1466419) (lf 1135023665605214292) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 1130511269615927332) (lf 48933972254741) (lf 48933972254741)) (lf 113039213253971786519593014) (lf 11275624544)))) (node (node (node (node (lf 1204357) (lf 11544060000) (lf 1204357) (lf 1204357)) (node (lf 99517816152213) (lf 918833291573428276) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104422856315822162) (lf 1130537658029604902) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 9372063017957968232630)) (node (node (lf 112711552835723) (lf 116559507521564) (lf 112711552835723) (lf 112711552835723)) (node (lf 1564861) (lf 963882482120966220) (lf 1564861) (lf 1564861)) (node (lf 1585320401457315920) (lf 140753864188020) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 141304359002361)) (node (node (lf 1515671) (lf 109962437656606) (lf 1515671) (lf 1515671)) (node (lf 1761481) (lf 9150548943038434689100) (lf 1761481) (lf 1761481)) (node (lf 136904835899561) (lf 7674584207470803320854) (lf 136904835899561) (lf 136904835899561)) (lf 3506491)) (node (node (lf 101716168335497) (lf 1144050653250650142) (lf 101716168335497) (lf 101716168335497)) (node (lf 130305886822541) (lf 1130534357749841932) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007157) (lf 140753461166168) (lf 2007157) (lf 2007157)) (lf 3187075))) (node (node (node (lf 2483200005) (lf 139649654702147) (lf 2483200005) (lf 2483200005)) (node (lf 65424767508503) (lf 963880282963492936) (lf 65424767508503) (lf 65424767508503)) (node (lf 12691900407449987481672) (lf 1130517868833275972) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 13872496543863466033208)) (node (node (lf 122889) (lf 139649520484380) (lf 122889) (lf 122889)) (node (lf 1548349) (lf 1135043457217167480) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 1153022668803866632) (lf 1990887) (lf 1990887)) (lf 3383707)) (node (node (lf 10551816850382935736334) (lf 138550008840222) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 48933703852041) (lf 1117010363385905238) (lf 48933703852041) (lf 48933703852041)) (node (lf 9224444023324234301610) (lf 7674728330355460833316) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3457357)) (node (node (lf 15772000427) (lf 117659422490710) (lf 15772000427) (lf 15772000427)) (node (lf 16040681615) (lf 140747891392526) (lf 16040681615) (lf 16040681615)) (lf 139104664576213) (lf 11544059932))) (node (node (node (lf 2617319431) (lf 1144026463994478659) (lf 2617319431) (lf 2617319431)) (node (lf 9076626847213796245654) (lf 1117010366875762774) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056403) (lf 1044949473161969744) (lf 2056403) (lf 2056403)) (lf 1153058410180968632)) (node (node (lf 46731190509587) (lf 954863182198259740) (lf 46731190509587) (lf 46731190509587)) (node (lf 2089151) (lf 9371909858729212428340) (lf 2089151) (lf 2089151)) (node (lf 16443580645) (lf 9076536751577721241612) (lf 16443580645) (lf 16443580645)) (lf 3440925)) (node (node (lf 10773348927598900822020) (lf 963869282075574302) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1044949476249731208) (lf 1130494775062216712) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1135037413930401964) (lf 140748629147686) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3375457)) (node (node (lf 96218744414351) (lf 954873083440300104) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027432137) (lf 1130504671606538262) (lf 14027432137) (lf 14027432137)) (lf 9150688575524852891828) (lf 112155286855710))) (node (node (node (lf 13490004103) (lf 11677188124) (lf 13490004103) (lf 13490004103)) (node (lf 16711622839) (lf 1135006073821823028) (lf 16711622839) (lf 16711622839)) (node (lf 16980353237) (lf 17181139032) (lf 16980353237) (lf 16980353237)) (lf 9445872513900345131228)) (node (node (lf 47830836371475) (lf 116554675683356) (lf 47830836371475) (lf 47830836371475)) (node (lf 46734412128261) (lf 9298122883533751631926) (lf 46734412128261) (lf 46734412128261)) (node (lf 16040927463) (lf 9002839848374808018958) (lf 16040927463) (lf 16040927463)) (lf 3260711)) (node (node (lf 1324114369164140578) (lf 1117004865827602462) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 100344827885064449117683724) (lf 1130537656016338952) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 909421) (lf 9002947964452679057476) (lf 909421) (lf 909421)) (lf 3285391)) (node (node (lf 16308936883) (lf 136350717116512) (lf 16308936883) (lf 16308936883)) (node (lf 102762089264516544363790356) (lf 90170356072484) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 136905775538359) (lf 11678351395)))) (node (node (node (node (lf 1335431) (lf 138550008840227) (lf 1335431) (lf 1335431)) (node (lf 134702591025301) (lf 1116991675178090548) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134423) (lf 1130511270958104632) (lf 14430134423) (lf 14430134423)) (lf 2039929)) (node (node (lf 918828891447050372) (lf 138549740404764) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 2056381) (lf 1144026467216113740) (lf 2056381) (lf 2056381)) (node (lf 942181) (lf 7674476113383164837896) (lf 942181) (lf 942181)) (lf 141304291885304)) (node (node (lf 12416360585) (lf 136350717116446) (lf 12416360585) (lf 12416360585)) (node (lf 14430052487) (lf 1135019264605683788) (lf 14430052487) (lf 14430052487)) (node (lf 1049465172316979368) (lf 7674728322658879438870) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3178821)) (node (node (lf 128105521160357) (lf 109962706878536) (lf 128105521160357) (lf 128105521160357)) (node (lf 8707800064226900869260) (lf 1130485979371716622) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 68727597867061) (lf 3416479))) (node (node (node (lf 10000343173) (lf 1144013269854871604) (lf 10000343173) (lf 10000343173)) (node (lf 93696104730989123407855654) (lf 954875282731991116) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778323) (lf 1130531062973005892) (lf 778323) (lf 778323)) (lf 136905775554793)) (node (node (lf 5435924489) (lf 116559910174748) (lf 5435924489) (lf 5435924489)) (node (lf 1548469) (lf 7896026217641687826484) (lf 1548469) (lf 1548469)) (node (lf 1990819) (lf 8560226073697495678984) (lf 1990819) (lf 1990819)) (lf 3326217)) (node (node (lf 303139) (lf 109962840309790) (lf 303139) (lf 303139)) (node (lf 12101532535098593320968) (lf 9372081014206750490710) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 8389501029) (lf 8707800041680603316260) (lf 8389501029) (lf 8389501029)) (lf 3424599)) (node (node (lf 95119232770189) (lf 139649655046270) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845455) (lf 1130494775867523092) (lf 16040845455) (lf 16040845455)) (lf 139104933028053) (lf 109955995164700))) (node (node (node (lf 9597689991) (lf 1144030862041055299) (lf 9597689991) (lf 9597689991)) (node (lf 66524279136309) (lf 138550008840288) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956932425629850) (lf 1071971070926241872) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2089211)) (node (node (lf 46732801122309) (lf 1135007169977434140) (lf 46732801122309) (lf 46732801122309)) (node (lf 1564857) (lf 9372062981116543303732) (lf 1564857) (lf 1564857)) (node (lf 15906676933) (lf 8781478918390379118604) (lf 15906676933) (lf 15906676933)) (lf 3359007)) (node (node (lf 125905692598437) (lf 1144013269854748702) (lf 125905692598437) (lf 125905692598437)) (node (lf 1679563) (lf 1130511267736879112) (lf 1679563) (lf 1679563)) (node (lf 8523735143) (lf 8560226100085774745656) (lf 8523735143) (lf 8523735143)) (lf 3490145)) (node (node (lf 131404458746023) (lf 1135017068535447624) (lf 131404458746023) (lf 131404458746023)) (node (lf 14430150867) (lf 1130531059885998102) (lf 14430150867) (lf 14430150867)) (lf 69827109511255) (lf 6442999838))) (node (node (node (lf 900812293645844612) (lf 112155286552604) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12416622761) (lf 954863188238303286) (lf 12416622761) (lf 12416622761)) (node (lf 8523620447) (lf 1130533264412213352) (lf 8523620447) (lf 8523620447)) (lf 9335178535360133824700)) (node (node (lf 10256777044238822162438) (lf 117654187327516) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 97926681115941660810297348) (lf 9372080996614564446262) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577847527) (lf 936826793724870670) (lf 16577847527) (lf 16577847527)) (lf 3326251)) (node (node (lf 96218610196615) (lf 116554675683358) (lf 96218610196615) (lf 96218610196615)) (node (lf 114912724082829) (lf 698136016963354636) (lf 114912724082829) (lf 114912724082829)) (node (lf 893033) (lf 1153052359644790852) (lf 893033) (lf 893033)) (lf 3195253)) (node (node (lf 8929043885775664726162) (lf 98967724851252) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134705007206597) (lf 1130534359360454692) (lf 134705007206597) (lf 134705007206597)) (lf 136905775440087) (lf 100067101294627))))) (node (node (node (node (node (lf 155655) (lf 112161729380419) (lf 155655) (lf 155655)) (node (lf 64325255864357) (lf 117659422523478) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269653364884) (lf 1130511269750145062) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 135805995245751)) (node (node (lf 13624254603) (lf 138546786844700) (lf 13624254603) (lf 13624254603)) (node (lf 2039993) (lf 1144014372588208182) (lf 2039993) (lf 2039993)) (node (lf 1827031) (lf 1071986464089030764) (lf 1827031) (lf 1827031)) (lf 141304358953199)) (node (node (lf 14429905047) (lf 138546787385372) (lf 14429905047) (lf 14429905047)) (node (lf 117111747289221) (lf 1135017065582428232) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892519) (lf 1153022669609173012) (lf 1892519) (lf 1892519)) (lf 3424567)) (node (node (lf 127005875364007) (lf 1117010363385823262) (lf 127005875364007) (lf 127005875364007)) (node (lf 130306155323589) (lf 936833944040112140) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577896691) (lf 140751447720016) (lf 16577896691) (lf 16577896691)) (lf 3211639))) (node (node (node (lf 872488965) (lf 116559910821972) (lf 872488965) (lf 872488965)) (node (lf 9002839869819446395028) (lf 963870387358842934) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526426882133) (lf 1130533261190987832) (lf 66526426882133) (lf 66526426882133)) (lf 66528440295481)) (node (node (lf 2080497671) (lf 109962706092060) (lf 2080497671) (lf 2080497671)) (node (lf 1466539) (lf 117659421900886) (lf 1466539) (lf 1466539)) (node (lf 942147) (lf 1152999579059339272) (lf 942147) (lf 942147)) (lf 3318163)) (node (node (lf 1269907) (lf 100067101294622) (lf 1269907) (lf 1269907)) (node (lf 48933703852101) (lf 9371909876321398472788) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315742795) (lf 140747555405846) (lf 7315742795) (lf 7315742795)) (lf 3424585)) (node (node (lf 8560118005452542083208) (lf 136350985945208) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 16040730827) (lf 85221681332238) (lf 16040730827) (lf 16040730827)) (lf 112434676557187077582389300) (lf 3383707))) (node (node (node (lf 13221601413) (lf 1117002669690388552) (lf 13221601413) (lf 13221601413)) (node (lf 135801968418983) (lf 1144026467081896012) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056413) (lf 1130537660042870852) (lf 2056413) (lf 2056413)) (lf 136905641238713)) (node (node (lf 10134659219) (lf 139649654702108) (lf 10134659219) (lf 10134659219)) (node (lf 16980091053) (lf 918833286473154612) (lf 16980091053) (lf 16980091053)) (node (lf 7047258149) (lf 7674485122781442850828) (lf 7047258149) (lf 7047258149)) (lf 3326229)) (node (node (lf 1368227) (lf 136351119769630) (lf 1368227) (lf 1368227)) (node (lf 15638077641) (lf 698134917183275016) (lf 15638077641) (lf 15638077641)) (node (lf 139104127590605) (lf 140748494929956) (lf 139104127590605) (lf 139104127590605)) (lf 3293529)) (node (node (lf 130304812884109) (lf 98967321575476) (lf 130304812884109) (lf 130304812884109)) (node (lf 6510223437) (lf 85222083985428) (lf 6510223437) (lf 6510223437)) (lf 139104664461525) (lf 6442999836))) (node (node (node (lf 1171591) (lf 138549404860512) (lf 1171591) (lf 1171591)) (node (lf 101717107974313) (lf 819754099905314868) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510321693) (lf 140754334384208) (lf 6510321693) (lf 6510321693)) (lf 14020088513050675347516)) (node (node (lf 12147925125) (lf 1144024264971190300) (lf 12147925125) (lf 12147925125)) (node (lf 140750240579768) (lf 7896125297933001785398) (lf 140750240579768) (lf 140750240579768)) (node (lf 1892455) (lf 1107962482066653196) (lf 1892455) (lf 1892455)) (lf 3178789)) (node (node (lf 125906229502117) (lf 1116992771199516702) (lf 125906229502117) (lf 125906229502117)) (node (lf 1679437) (lf 1044920334828765192) (lf 1679437) (lf 1679437)) (node (lf 17114718439) (lf 1153035866164822072) (lf 17114718439) (lf 17114718439)) (lf 3309923)) (node (node (lf 1071961176664260750) (lf 1135019267558703180) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1744981) (lf 140754333909014) (lf 1744981) (lf 1744981)) (lf 69826975162455) (lf 11678318755)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117659287601187) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 93089501971846011145191444) (lf 139649655079038) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1761367) (lf 1130531060959739942) (lf 1761367) (lf 1761367)) (lf 135805189939383)) (node (node (lf 1946263563) (lf 100066832859164) (lf 1946263563) (lf 1946263563)) (node (lf 516147) (lf 1135017068938100808) (lf 516147) (lf 516147)) (node (lf 12986944728738600517712) (lf 1130537662861443182) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 9445881521099733975230)) (node (node (lf 10134659209) (lf 1144052852273938460) (lf 10134659209) (lf 10134659209)) (node (lf 1026932878649892996) (lf 9298113888429124780108) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 136904835915977) (lf 1153035863748902932) (lf 136904835915977) (lf 136904835915977)) (lf 3309881)) (node (node (lf 8486322024707295297670) (lf 138546787385374) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130306155323533) (lf 1130531059214909452) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577880243) (lf 9076897076931306881104) (lf 16577880243) (lf 16577880243)) (lf 3342711))) (node (node (node (lf 1409392645) (lf 11677728835) (lf 1409392645) (lf 1409392645)) (node (lf 65425170178103) (lf 1144014372453990454) (lf 65425170178103) (lf 65425170178103)) (node (lf 66526963769429) (lf 140749837656120) (lf 66526963769429) (lf 66526963769429)) (lf 66528305946681)) (node (node (lf 1006739465) (lf 11543511068) (lf 1006739465) (lf 1006739465)) (node (lf 2056363) (lf 136351119769696) (lf 2056363) (lf 2056363)) (node (lf 1990885) (lf 1153011673687425032) (lf 1990885) (lf 1990885)) (lf 3449251)) (node (node (lf 10478164998020038606868) (lf 117659287601182) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 48933166948361) (lf 9298276022413756923988) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726059) (lf 7674674287159932289060) (lf 15906726059) (lf 15906726059)) (lf 3342667)) (node (node (lf 1342130965958639626) (lf 109962841096264) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 16040730767) (lf 1130533258372415502) (lf 16040730767) (lf 16040730767)) (lf 139104933028083) (lf 3539327))) (node (node (node (lf 7231862348606289805445) (lf 1144024264971190339) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7010591510958326464662) (lf 1135023665873649748) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056415) (lf 140754334285892) (lf 2056415) (lf 2056415)) (lf 1153058410315284664)) (node (node (lf 7748434236364146507923) (lf 1116991671687872540) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8523341855) (lf 963869282746941492) (lf 8523341855) (lf 8523341855)) (node (lf 7852564517) (lf 7674521151578461880332) (lf 7852564517) (lf 7852564517)) (lf 3326231)) (node (node (lf 1315079680977813508) (lf 900818886352863262) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 114912455598217) (lf 1130485978969063432) (lf 114912455598217) (lf 114912455598217)) (node (lf 1135037413930598604) (lf 1153029267886997542) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3490139)) (node (node (lf 1062952877763674252) (lf 1135007172930797622) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 6510223433) (lf 140747421474836) (lf 6510223433) (lf 6510223433)) (lf 9298276040563618513108) (lf 11543011358))) (node (node (node (lf 1122313) (lf 1144052852273938499) (lf 1122313) (lf 1122313)) (node (lf 1515703) (lf 963869287981432884) (lf 1515703) (lf 1515703)) (node (lf 6241755165) (lf 134148673929304) (lf 6241755165) (lf 6241755165)) (lf 141304224653533)) (node (node (lf 954862087049461892) (lf 1117004865827602460) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1613893) (lf 9371900852629469298742) (lf 1613893) (lf 1613893)) (node (lf 7986864231) (lf 1153003977508569102) (lf 7986864231) (lf 7986864231)) (lf 3326245)) (node (node (lf 8412526040113556504708) (lf 954875276826345502) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 59928551661581) (lf 1071941932593037320) (lf 59928551661581) (lf 59928551661581)) (node (lf 1144045712696983726) (lf 1153052358839484472) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3260777)) (node (node (lf 3691421747) (lf 1144030864859971668) (lf 3691421747) (lf 3691421747)) (node (lf 64327403610133) (lf 936838887815544859) (lf 64327403610133) (lf 64327403610133)) (lf 113038991888536552793096246) (lf 136350717468792)))) (node (node (node (node (lf 1335429) (lf 11543511107) (lf 1335429) (lf 1335429)) (node (lf 134702322573477) (lf 954862088592457780) (lf 134702322573477) (lf 134702322573477)) (node (lf 12617996333166656897046) (lf 1130538757541249062) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 9150697582724241866934)) (node (node (lf 112711552835717) (lf 117659019165724) (lf 112711552835717) (lf 112711552835717)) (node (lf 1548467) (lf 112161863761996) (lf 1548467) (lf 1548467)) (node (lf 1585320401323098192) (lf 140754334679156) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 17249067261)) (node (node (lf 12416376969) (lf 112161460944926) (lf 12416376969) (lf 12416376969)) (node (lf 1892553) (lf 9298122895628379537484) (lf 1892553) (lf 1892553)) (node (lf 136904835670185) (lf 1153011674626949142) (lf 136904835670185) (lf 136904835670185)) (lf 3522875)) (node (node (lf 128105521160359) (lf 1144052852273938462) (lf 128105521160359) (lf 128105521160359)) (node (lf 130306960629901) (lf 1098963530625744908) (lf 130306960629901) (lf 130306960629901)) (node (lf 68727329415253) (lf 140753863868504) (lf 68727329415253) (lf 68727329415253)) (lf 3219847))) (node (node (node (lf 4630683653) (lf 819754099167117364) (lf 4630683653) (lf 4630683653)) (node (lf 65424633258007) (lf 1117002670294368328) (lf 65424633258007) (lf 65424633258007)) (node (lf 778333) (lf 107762542116932) (lf 778333) (lf 778333)) (lf 13872496543862660726840)) (node (node (lf 5435940873) (lf 98967723868188) (lf 5435940873) (lf 5435940873)) (node (lf 4094074909) (lf 1144050656471924856) (lf 4094074909) (lf 4094074909)) (node (lf 1892515) (lf 7674728314962298044424) (lf 1892515) (lf 1892515)) (lf 3178761)) (node (node (lf 10551960965571011592206) (lf 139649520484382) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 57729796874249) (lf 1135024762163822678) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941613) (lf 1153029267752779812) (lf 1941613) (lf 1941613)) (lf 3391829)) (node (node (lf 11745452171) (lf 11678318688) (lf 11745452171) (lf 11745452171)) (node (lf 1958111) (lf 140754333843470) (lf 1958111) (lf 1958111)) (lf 139104664576181) (lf 11677229084))) (node (node (node (lf 1543626759) (lf 963886874261880899) (lf 1543626759) (lf 1543626759)) (node (lf 9076653869361651826838) (lf 1135024765385277526) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728667) (lf 1130531063778312272) (lf 1728667) (lf 1728667)) (lf 1024123)) (node (node (lf 29139004465157) (lf 963870381587218460) (lf 29139004465157) (lf 29139004465157)) (node (lf 12819292335) (lf 1116991671688233012) (lf 12819292335) (lf 12819292335)) (node (lf 15638241477) (lf 7674593209172499939340) (lf 15638241477) (lf 15638241477)) (lf 3473693)) (node (node (lf 10773348927598900822020) (lf 98962489376798) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1663051) (lf 828747552714588168) (lf 1663051) (lf 1663051)) (node (lf 1135037413527748780) (lf 1153055656166457382) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3408225)) (node (node (lf 131403384971431) (lf 963880282695057480) (lf 131403384971431) (lf 131403384971431)) (node (lf 14027423944) (lf 1130511268676403222) (lf 14027423944) (lf 14027423944)) (lf 9298262528114529304756) (lf 116553870237726))) (node (node (node (lf 11342520453) (lf 98959536406556) (lf 11342520453) (lf 11342520453)) (node (lf 12416622761) (lf 1144013273076580404) (lf 12416622761) (lf 12416622761)) (node (lf 16980353229) (lf 17180876888) (lf 16980353229) (lf 16980353229)) (lf 9445872513900345131196)) (node (node (lf 30238650327047) (lf 1117009263874179100) (lf 30238650327047) (lf 30238650327047)) (node (lf 97926681115943860034904130) (lf 1116992771199860790) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16577798375) (lf 1153022669206519822) (lf 16577798375) (lf 16577798375)) (lf 3309863)) (node (node (lf 1324114368157466630) (lf 1135019264605519902) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 100344827939109294114947084) (lf 1130538755527983112) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449944145) (lf 1153035866970128452) (lf 7449944145) (lf 7449944145)) (lf 3342703)) (node (node (lf 12282388627) (lf 138549740404832) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400632852) (lf 137999715860516) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 140204444672231) (lf 11678351523)))) (node (node (node (node (lf 1204363) (lf 138550009159804) (lf 1204363) (lf 1204363)) (node (lf 134702322458773) (lf 1135006073687605300) (lf 134702322458773) (lf 134702322458773)) (node (lf 16577716439) (lf 936849887965347896) (lf 16577716439) (lf 16577716439)) (lf 66528440393833)) (node (node (lf 112161729912970) (lf 139649252048924) (lf 112161729912970) (lf 112161729912970)) (node (lf 1564851) (lf 116559910273108) (lf 1564851) (lf 1564851)) (node (lf 827459) (lf 630578720528236552) (lf 827459) (lf 827459)) (lf 3187075)) (node (node (lf 1515657) (lf 138549740404766) (lf 1515657) (lf 1515657)) (node (lf 1892567) (lf 1144026463994642508) (lf 1892567) (lf 1892567)) (node (lf 9150634525732254580904) (lf 1153029266813255702) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3195205)) (node (node (lf 128104447385737) (lf 112161730134092) (lf 128104447385737) (lf 128104447385737)) (node (lf 8707854109071898132620) (lf 738675560569667598) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 66528305913909) (lf 3441021))) (node (node (node (lf 11074084997) (lf 900819991971561526) (lf 11074084997) (lf 11074084997)) (node (lf 93696104730989123407855638) (lf 963882481986748492) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608356753915930) (lf 1062957274601717828) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 141303956300009)) (node (node (lf 663565) (lf 117659421818908) (lf 663565) (lf 663565)) (node (lf 1548461) (lf 819754094670823476) (lf 1548461) (lf 1548461)) (node (lf 1089999768121016482) (lf 1153035862943596552) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3457297)) (node (node (lf 319523) (lf 112161863598110) (lf 319523) (lf 319523)) (node (lf 99135754527527676485861384) (lf 1135043453861691488) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8389501005) (lf 8781587017975575740452) (lf 8389501005) (lf 8389501005)) (lf 3539287)) (node (node (lf 130303739125925) (lf 819754099502661684) (lf 130303739125925) (lf 130303739125925)) (node (lf 1071978771065159822) (lf 1130504671472320532) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 139104933028021) (lf 112155286855708))) (node (node (node (lf 11208302727) (lf 1117010363385823299) (lf 11208302727) (lf 11208302727)) (node (lf 1405189058262908980) (lf 139649520484448) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1810525) (lf 1130534362313244752) (lf 1810525) (lf 1810525)) (lf 2056435)) (node (node (lf 10182981046450943836164) (lf 1144014369366392860) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 2105535) (lf 9372080995515052818484) (lf 2105535) (lf 2105535)) (node (lf 15906676901) (lf 1153022669072302092) (lf 15906676901) (lf 15906676901)) (lf 3408159)) (node (node (lf 99517145063557) (lf 900819985864507422) (lf 99517145063557) (lf 99517145063557)) (node (lf 15772262603) (lf 936833943771676680) (lf 15772262603) (lf 15772262603)) (node (lf 1648386740300103782) (lf 8707800052675719594040) (lf 1648386740300103782) (lf 1648386740300103782)) (lf 3514795)) (node (node (lf 131403384938639) (lf 1144024267790205000) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309199059) (lf 1130533258909286422) (lf 16309199059) (lf 16309199059)) (lf 69827109511223) (lf 136347495456798))) (node (node (node (lf 1138699) (lf 116553869934620) (lf 1138699) (lf 1138699)) (node (lf 136901614280873) (lf 963870387493060662) (lf 136901614280873) (lf 136901614280873)) (node (lf 6510338079) (lf 1130534363923857512) (lf 6510338079) (lf 6510338079)) (lf 14093884496544902529118)) (node (node (lf 12282159251) (lf 1117010363385823260) (lf 12282159251) (lf 12282159251)) (node (lf 97926681115943859833552900) (lf 7822338331533634011208) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1958119) (lf 8560226076996030562318) (lf 1958119) (lf 1958119)) (lf 3375413)) (node (node (lf 127005338443943) (lf 1117009263874179102) (lf 127005338443943) (lf 127005338443943)) (node (lf 130305886871749) (lf 698139315498287116) (lf 130305886871749) (lf 130305886871749)) (node (lf 893009) (lf 1153055658179723332) (lf 893009) (lf 893009)) (lf 3277173)) (node (node (lf 1482805) (lf 100067236479030) (lf 1482805) (lf 1482805)) (node (lf 121510330671253) (lf 1130537657895387172) (lf 121510330671253) (lf 121510330671253)) (lf 136905775440055) (lf 109962706837576))))))
set_option maxRecDepth 524288 in
private def p26065 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3b263218d448f370f9c3cd4ec39a7e0eec6784eb389a63b0a73cc4f31cf13a762958552895f12bc759866d038e070474e82d305653b1e1a185189d8b0ba401682fc895f3acc33681b11b7212ba761c1970a353abe757854e8c33161c33685ce843b0ba401682fd1d5a0fb430c8d41043a3412760c4211a293afe3248d448f370fac1f78d350f36341275ec1b90565186601682fd1d5a0f9c6a084d50c313aee2ba8d3e9d7318fc6a24e8989fa1a1c7448eb7897215ba75ac10d1a093ace3368eb18aa23abe25c85ce9d5b0ba426683eb05f9398e05a8cf09c8b0d147314745809604820cac11900da141c1a283231a8234140898487081e01046a18d15032a34bc3a28d3b09ae0c443bec3dd08450656020819500f91d16275861f0b0a082411a85ef0f0a1e54384825e8e8334e4030807b0a0e0c8c20781470a1218c475684330e861d143a087970eea1e543be876f0d9215e469f83bb0aca33c408c8d051c8a345402b80c501fa08d46a18eaf1a82130c10485ab09461432757c58709c212fa756c07b00ee0f9c18884e11a820fbc755c1191a093aa61dd8d3e9d4f0fb417e4ea5805a01c2751c0431d093a6e11c8e9a804f00ac0138cd09d431d4c35d42578a060184191425584aa0a7c12b409d8076027274fc4d50c8e147a72bc13d1cad3a762e781f5095d3a6e09f8df89d3304fc74bc1771cdb39b40384df989da016c0bc4def827e0314118817901fa1b2e37a822b8eea1b2a076c15f01da089e1158297044d17660368dee8ba70b6c6fc4557869a135c28c44af8bb212bc2e945558aae12b42aa416f89ca05ba74ac3fb08b93a4e04280989ac70b5c1274d61897a008a6afcd631ac2357c6c04d89895612b42b74d619ac635726afc62f1b11054e6ae8d610ae2357a018c13d0062054a6b1cd631b0618b46ad4d638c6218ac6b14e918b0e3a22747c08501590276042809c8c33161c2ea46158c2a12d430c4e8d828e37fe282818e8f5f0b4c6ff47178f5e0a4c38d87169d171eac383c7930e0d3a2627e86870c253a1e0e581d30366026a742c08501353a0e094809a9d030f7c2c94e7f8f2e1df273ec1490366008a73dc6870add39e611981789cef007425f4e758096101a739c6eb0eff1dd43bf4e7183e20aca737c1470a0212fa736cda90d6d39ae02e8e529cd336a43b54e6783620782732cc2b040a2f32731c0410621398625f865f0b1a11723cdc04b0621055e09e8de902ad1ab63cd86ad0f231d5c24846af8d5e1e4272fc4650cc9397617482fa9cb708cc4e54e59827a054a332c6570cc9199e32b82b90ccd162632f858908b9395e10284c7006a055272ac4c5065a1432378c13f00b608c40bb825f0de21e543844e538362022405640a18b9619e204fc09f00260282728c47306020e6a727c2d50cba17c434c868e9c9b171c2da84be887719642ee867e86f314ac723437586ea10ec1bc4e4b85aa1a42370c4190e7a1b82724c12309220fbc097467b88ee19ea723c65b0cf219ec2c384db097d391608a81130355390e32e85f10d1e112c2c94e4189261a146efc7a50ea9002600480011bbd38fe16d8e2c9c7b135c1854e3b89b2064c28e4241828e09040cb818c9c73131c0a946c585b21a32353c6a70d891c36129842303e20f7407746a389f606320eac08903aa02b234fc7090e1a1a7c35187850ede38de2f7849d0a1938d60fc82b29c6711cc1cf4e31868e362e27c83229b0b07c41284d659b0a356c6ae86251ac936166c28d810c52362a6c2c6310c4e3612717c6e90e1538b632e86929c571dd43864e29828a01340114e2787ba1172712c31307aa0c42711c3e70865388618783111c3f11cc22e4e1d8f2e1b025d8cbb31762117270dc4e5009a0c3a70cc7530e4538561f6800700023852374c7970dd1385e20784328ddf032415946ab8d561bba045c129011538562198de30e861e5c04986c101bd377e2198ddf05f9384e3ba8744959708245654e1182b6008a707c3ad1c11380e238846714b91b7670186dc9c1b15640f346b58dba1ad4705c755092538261d581e69c0f14140c64e05828e063a701c7a70ea9380607280e9004537fe0d881e69bfb11cc2024dfb9bd6124a6fcc65d091615b43484df7828e141c0c74df58eea1b0a6f9c65b0cf537c63cb871e9bdf141c0c6473b8f4e1cea6f6cdbb0ead37ae6d287568e7b1abc39e4de98e461d4c3764de788ee0e826f2c2bf1b81378e004800105f237862198ddf8e3e1e5c3a14ddd8e021e4c36a4ddb850a145c329468d8cba1a326ecc71f0f2e1db26ebc59d057219a26eac7010f261e7a6e9c1b103c537460d8854b0a4705740e545218a4212ac2914dcf83920acc0a681ed0421373635987a09b9702346e4c5371b811de627e86128d631ac43bc4dc78f4a1e626dec2b71b79371612c82a703d5370e0a4814b056537060d881ce9b7f196c163854d0cf936b632b8dac9b7b195c238859d0cd136ee3ce86d29b73056416181c89b6f0f6c20c4db581a216542034db383e236c60d882c3056536be0918471025d36b623886689b5713841884da98f2a1bc23b0c69f0ec212a2063c0c70045369e1ee84069b4b1e743cd4da38f4e1b726d0c7ad0dc71d7c37147a58f4e1e926cfc08d039d367614b82508db30b0c0e546b38d661b6224bc0931485125624b84370929366e29a82ad08b9) (q (ReplayFast.packedGroup 6 0xc9469d84f91a5e1c8c06581990a3e13546a08d390c5e1d1e08c86928e4734ec0008cad0d7b34e419786bc8e430efc222835d061e39d471e400b89de002a388cd3b00020c9427c85188da73ae469d46c986ba1172361c4cd07e216aa360cdef1d5510363d387110525002e29285ef0f0e1e3c3cb87190ec61b3c254800b01f9000620680008d7b1a8c69a440d80ce33c4030840c8d77145425f46a389f23b1a24dc0c507da00dc0704177827e05da24cc5870c2100a60148070881b02d465642fb89a63a720edcd051a5e3504113820907e22712000cd3b000232b408f811309f20d2c191840f1a2a34e424c8d2f00fa1034020803d007634d46828cd105d20bec70a861d0a3e13540ed44999a5e345469c84f906960c8c207819900ee34ac06f805b0232341424c849b1bde14542658d4309e220fc2f98d3f097e159453c4499833234ac02d8d2f01be121c207834b17e62fc468281db093637bc26a8d4309321294278841b00a234fc69a83b11c41126e0cc8d2b00b613cc6f742fb85f6187424d46939a7234d468283ed1a5e3504113840915951036116823108190bee24d805109820bea0edcd051a5e3504113862f03b519c60a385d88abf04542c285ef1da61be2265c60104a912be26a8518881b34ac0a386a288131024221840c89430fb401b84330e861d1c3cb87530e3e1e3417e849d0bdd126e06283ed01fa10cc36787190e9110d607e80c51d550bee3148d4309ee146a117c2a703c1076e1048ac4819713ec0cc83511c2d014601b83ed018a0bf407e871d004f1e5436440019a76000402880270c8e350426484cd1a7a34d477580c6804f01440008027094212640658d2b00aa3a5a065c4f9032e3b2c69a84cb1d6634f2028c0c71a5e014401384f90002128424c80cb1a56015403886bb0ea61bdc08a81791a86037c31e83231a820d0c2668d348197014400081471cc62fcc5f8808507720ecc75d8ed480a3031c0008d3909f213045f98bf1045e345417d8d430c5210d402a80511a5633c40a380851d1e0ee41dd83b31c7e3aec69a84cb1a7a146c5f88bf30772051c04283b31d7634d474781db03aa13e40bd810d1a0a0fb424d80cb1bc60d9c7428519002a0c5408540cb881e17ac08580cb0566071c531449b95c60c5408580cb05660afc5154435800234e41178d1505f6350c314802709f2130424c849b17e62fc403886bd0d761c643a987490eee1bdc38781151a56051c05a8cf1010a3a3c1dc83bb076634fc75d855f1a6a15d4266851b04c2351469e8d410bd6388c25742fb804e13e4250849908420c8c1a18d35099a35042c38617045a093469580551dd908be0008d39004e127424c805300e21ae435e86bb0f2e1c643a9871f0d821e3c37b82f91a5608bc6a18629082208d42f742f989421264120c23102f108be05a8cf1004e13e400084c1093e2fcc5f881471db234d426584cd1a7a35042c384bf045e34141f680c505f203841b381ff013e150c2e8422f816a33c40218edd0a8a3a4a10ec0470ce1080e1ae83be822b04fc73c40279dd2009a06fc23304623b046a1400180023afc06f80bb19a202d46788085000218745f98bf11a5e3ae46a184f91dd204546958147031a08b4130870b0f2e1c7c69c82fb07720ecc75d8d34822b015474c40df80023afc6a2806f0346051c00085110a2e145405d8cd1016a33c4042861d17e62fc43218d391a821e6c1d983b90e863aec3cb8edf1a69031e05d8cd080133414003c0c501f900065f98bf117de08746a184f9022a01540298051017634ac68a8cf119a2051c12080851a5e34e474781db03be0ecc1dc86931d7634d417d87230e3e1c843a987970eea1c3c3a186c30002341402180c6800318a4003800107da002406f80e1086a080c23381310da609843ce822f0bd61b7c09a8994822b08746a18ee11a563bc40138eef1a2a39b4279813f02f208cc08a8d2e9de33ba410e8d431dc234ac74cc4f31d313bbe279813f04723bb673681789dc302ec6688ee11dd313e45f98bf1004a00b40148d351a0a135c1a1830f06220e4c1c0832307f63b8a770ce63017633440a38bf317e202141d983b91d7634d403886b90f2e3b7c69c4ebb89ae011c1a1830f06220e4c01183e108b93aa625b8022872f0154038421d9d7602d405d8cf119a23ba469c83971a563b8409f80551dd634d410e87230ea61bdc0bb84f11d513bae2698047068619c61ca830e872f34e475d8ee90176334405a8cf109ee2fcc5f88ed91a6a0bec38f87970d720e5c68a861580a601c21cbc147049a10840c783b30772185c30a81d503b6161c2c7858d0ba60434159845d081219c41cb84789db33b647654ee98176334401680291a6a34141ca8edc9dcf0e4c1c0845c9d8f135c7634ee588361172770cd2b00aa01bc0d18ecb00e23b8469a4ee3890e117275dcebb1a793b8635c87971dbf1c7c17d4ebb816a33c41dd8eba85f700b417480bb19a20bec17e836707da3b746824ed989ae0d0c76c4edd808602d47428cf09db7010c04d4ed9810a051c023830f0622008c1c9838107c211742438e8f091605ec30a4ed789f6146a76acd451a6a190c2668d40849717c425f4247848e092c1594ed38e321e3a768c7970ec612a2767c14703193b363ca87849d9713e41a18e1789ae147a001c00301f91e6e191879b1c2d) (ReplayFast.packedGroup 6 0x366a17cc05b05f11c7e09e8e388143196c050443b890210ea097c123025d04d609281348277049409d4151827a05420a7c13d029d055609e81548263048c098412b824604aa096c12302590bde17482f685ff0ba417f4139824a04e209bc125026d05ce09f817282eb04fc0ba46818cb21a02341c6590d0519fe32c867e8e37195c6eb46698cae19a2335c6570cd51a1632c86848c3318ec30c46e58e361b9236dc71b0db51b363af86cc8e331d7c3ae46a18e321a8234fc7190d3d1b063a986c08d4b1d4c35247158ef61cd2389c77b0e511afe3bd86be8e231e4c39347018f261c02365c79d0d951aa63ce86a88e1f1e7439946cf8f4e1b3a382c7a70e091bf63ba878a8d8f1e2436344a98ed212a237dc76709511be63b284a8887f1d4421f46cf8e9610fa366c74f087d1b2e3a6843e86b71cbc1ad46c78e560d6a360c72d06b50a4e38a82928d531c4c14941af8df606ba350c6fd035d003e350800e8d4b1a94007469f8d52003a349c66d09b63ac20b7c14502dd1a4632f8e808cf7196c33d468f8cba392a345c4fb1c75075603281d4819f049c06745938cbe164a0ddc149037519f632e868a8cf3197434746778cba1a420c5c147031505b60a2816c82d705140b545358cc214d233ac65b0cf1176632d86768943196c33a41fd829607f20b4c14502d10ff632d867c87f30aec6d6424d80d20932004c48b0011032e28180ca877301b46fb41db88ee36fa0e9c389061d063e15382a104a1001e196878c8003063c0898d150002001c02b86c6839b073414c81d2838f11141df40079a72063c7558bf3031e2fc43ca81c7064a076c283805f0646121c000832d1a6a0fe46a083b91a5e18c42078d15000e082436687530e1e097a1fcc04109c2391418783fd07f21b2221ac05f00f90ee63ca81c7064a076c283818f00be0c8c2438001065a34d46978d15046a350c20d818f00822fc40008bf30afa15e469e8d3f09ba0ec47228e1f061d076e3ca81da83bb016c09f80070d9637e20edc18f1a2a34ac02d800109da34bc0e383251a721b040ed818e838f34e468a818f000234bc31881c71a5604fc27682311bf21be438c87490ee639542868d3509820d1472283e70866076e207841104ae350a0e3c5071a72345469780010c62063c03081db0646103c0e381dd1a8608d438887190d9e10d20eec507031e0184191840f000234bc30086711bee1d0469a8d391a5e0004318818f1a8a18ec6a083eb08661d0c3cb871f0eee3aaa0e3c507031e0184191840f000234e468a8631038e350c27582350d3d071e0008d390c62063c2838061094237dc1dc800117e62fc40ee81df03ae15b46788613016215f42c78cd11a7a28dc0e382b28943276c0bd8a8c83b7000469781471a723454318818f00f60d142ec8d35045a0ba46a28ae31a7e1a4c2508d35031e18ec08c840903b51a4e0a3818f1a6a0ba42ec822d000234bc69c8d150c621a4c250cd4309d610442508eaa95c70004318818f09d21e347554693800234bc69c86311a2a051c2ec822d1a6a13146a282e9031e0464682869300a2161c20787228eef00dc3bb421d89ba0872565c2d71b651e6e1ae839e8e4713f43914795823e063a3c7c4891c7d1e3601b8e551bb21dda126c147049a381a3c2c3f30f071d5c39bc79d0e6d1dde17484c51d4d1d8e75b861087ff0ffc74a471189d61c4217ec2e905f905e609f8178848304fc27682408e8f0b1415947238d0e1842390c069028e09346ff461989b61862388c7730f1e38da34fc69f04c11b4e05480228d8f15e4761418f995a00042bc818f1a7d1af62768176877315e469f40098ada38fa000cd3b00123afc000832500120ee46568d3b034214821dccd3b0d7a00020cac41f1dc9063637c84a90e321da206fc3b908b9032e0358421064500260048d2b032a350c279818d0c3a34bc69d84f900020c9406580610646037c207813f1a8a190c6a085850bde1e2c3ba86f502e91b0e02d8dee895f11cc20341958da606366978d39031a35043178d3b01961c4426b8746831b34ec27c8001064a12ba065c0091a5634bc00083251a7632b402a8195002201ac68a8231031a350c2798d3908220cbc0658def1a6a350468284d708020c420c6cd3b1d7206320caccad001234ac6978d3b09f200041928bf317e20c8c20780df090e06546a080cb1a86108420d8d39065e34d426b81210abf012c188830f07fe1b220cacd3b1d9206360048cad1a76000469c832f1a6a068c76540cb80aa13cc311855e801334bc69d84f900020c940a3806d0646032c30e8009033206343008d430e4235042c281191a0a08240ca8d051a8234e469a86c30f06041c38c8d150d8e126a390cec91a7500266568009031f0eec73140c788fa3902004c7631a8632b43918d3b1a7200041978d3509ae032c30e832509f201b419184871a5e002411a8d15083a1c8469d8d2f0196187465687230ec6002411684f900020c940368323090e051c0c78d39065e34d45f98bf1076602a475d80c7195900266a18d3f09de35042c28d3b1a7200041978d3509ae01b427c83250646103c2f7878f0e321b3c3bb83dd083a0c4468a804b00a600223bbcd431a7e13bc69d84f900020c940368323081e35042c285ef0f0a1e5438484870846097c1048eb48ec734ec75c80ca8e4734ec76480cb8002))) (q (q (ReplayFast.packedGroup 6 0x2fc5be4f31824e04a4020802296fb3cac05c8b7c9e5f1a5433a4f2d8b022e32795cb871e522e960588ba49e530ab41518129015a3c961dd81e28aa707242a94f21840e266278cc29b0892146428e8f1903453c4e7898c3706563142789c32f066a30ca71fc4851c7d35860838120968f35845a38f13017e2d7a6b0cf131ac13c561d68ba89e273c541d68f129e2b3c545a34f1d841229b278dc09311413c6632486470ce93c5605883ad16913c4e05a80bb16f93aa62bc8b6e9ac302ec0608b869a7714ac7374c8789ba2e5a61fc4eb0c4a143261dc127025235825cbc387061d2e4e09381291d5128c611989be86df0eb45d6407980f23c4c5188b6b05360ab40e7836f187e2e445c98c59075a3c6a5c9c0771a7528c603c80bb17210fc62bc8c8686df2e440208f1480f33c4c14d82ad039e116c2248b931e320fc45cb804107420dbc03c8f211e4a0d4c61d436f88ae1124020803d080a116c1d0803f07e23c741b78a31147a3ca45e3832707562f12794c8a905360aa406d8a151e4f047c1104f1d80823c74792c0bf18653c761d780b117452e5e7898b931e320a6c15681cf07e22e5c1d780b116912e5e2bf8b5e87e3116c2248b47008200fc01e83a10afa2e341f88b971e3a2dfc5c2844908ae2e2420283ed14792e5e27a83531b662e621f8cb7f17022e1414d84490552115c5cb822908160fc278cc0bb17263c6405a8b7c9e3303041d78b86988702d45d243f187e2083450b4b939e263c645c9857516de01046214b9385360ab40e7845b08920bbc1d0857517262dbc1b78077133d2fae5f5804d00822d425f5cb5b007e2faa78cc5751e313c8e1d68c5c9df711fc77d4f2186de267a78cc0bb17253c4e78c829b055a073c09382a30252008c0a381e31e253c7e09480ac9e330a8c14d82ad039e3c641dd81e11e253c7678e836d06d22e1278ecb8706de30ca78dc0b117593c6609381291e2f051c0114f1581762daa61dc57d18753c4e09381290fee008a050c475058a0282788c17b04e606a2787c4dd09b6100a786c6610a6314c422e4f0b88fa196409184670d953c261ee84049e0f06dc0f34f058b6e172425f4f0388fa38546ef84909e0312d425585d49c2b0b3470a4eff9bda124277ecded09251136229844d08453bee09d8ef98dba124277bc35d07413bd628486509de709cc0c081a29de315b40f241e98bf2122433c41e583d20a840f24eef890e3bb608084229dd705ec12a4ed38c1a3b4a774c17b1dcb063c0f14ee18a1218ca20cc5dd08313b7e232871a9dbb0f940674ed9858237ca76ac0cb0e5a0942769c10704a53b2616784850d093b1e244868e9d870d940454e5781a2395a75bc4b51d6d3b06236866a8e2f19642ef81ef0e2e1a0a706c0a31c193afe32c86571619385623e8e149bab168c6ea4ebb82fa008a20cc3db084e106275cc5bf0ce93ad60c28d629d2b120474a4eb38f46388a394c24f04a2041c3944eb18572168c3344e17890a385a755c40708a60e7a753c0eb080d3a760b8823c9bab0ae46ea86689d331e943424e9787c2033a39cc6db0e713a562ee86829d17073c0e484df02d93a0615d84710a6e19aa73cc1591cda39d633681ca9cdb05641114e699d1608f2731c31f097d395e2ca82249c9701940114e498f421c642464e418856125271fc2cf0d06368409d4e3d89fa1842350c08d029a0722254c6a1095137566ea82129c770a9c0e54e3987ba100a71bc2a1039538be234859b0cd1388e2cd83f89b8f371c3344e2185a6079a11fc0fb047d387e2f586829c2f0b3470ac5df0d05381e0e481b50a9d37fe07885db04a537860bd81e0806f0fb401b8de105f91d3e1a5874e9a8736ac1038d429bf300e46d58de91d59157e26b855e8e8f17542e781f10e8d032606481fc8e6701943994393808e0e4c1874df7808a05aa6f7c205029d37162728dc49bc7162c0fe421f8092138c10f816c861b011c1864dd7898e00c2299c4e5009a0c4a0ddc53303753716026831097e313445f8475189ae0d340e9404b80961d420e9c04703a51e760c9879c8767135c69f40df8766037a6dfc4f102ed36ae1038daa9b67135432185189b5b134472e4dab899e05526cec0eb0449366e1af85349a8b07c41294d439c5e097a6a0c3ed0f4d34fe1a1830e9a7b141c0c54d3b87820dac1ce899e9a73016c11881789a6b138c0b64d2f83e20b5c1294d2b8882108a68ac2c31b81341627c851c99e303ac6d34cd18202033a656c1771cd239525f9c3dd1dc5055e01c84d117e208140ab4bf187da0bf25f7c2051cae098e717826295c713d428c47a789a239646f482fc8f3b13ec26c8ecf031605b4565816a8f2f13940b5449b806e0ba4062872f09350e8e2438202873b0e7422283a28e67077c39947958b5e12fa3c9c75509211e3624886cb0ead1e2e0f882208f1306e425f477b8896114c1df477786ba1dd61b2809a8ee70d741cc424180b609023b4c6cf0da11c8e2c3863b0e451d9e261862d0a191d9602084d7061d10d60cc84348ec713dc31e84988ebf1014229839a8ebb0d741cd4753861e0c3427084068ea310046d5474f80c2362a1b0c36101151d3616b8dc48e97134c28e474980b21af23a1c4ff06451d066ce82e68e6b19542c386528e6714040c5472f9bea003a396c50706451cae2338e488e5313f43b147278cc2) (ReplayFast.packedGroup 6 0x108a5f8c2db0ad205fc6e94beb88c62f1e1e38492978b386c10e81c897830b3c3414bb9857611c46dd8da5025e395c1fc4bb1858a03ac2e58224975b05ec6b14ba98902387a5d1c4851b461e9409c82350d051b2623786c8973f07cc5af472f88f6119c24846e18dc204e2040c081005e1cba5cdc47f0cb2124c06387550ab2368c3d780a302750e7e1ae847703b615346f3839f039a13840268e250b9605b25cbc4911727377c3414b81884a36da5b9c2d71bc12dbe2e28ea696cf16fc2ec4b63854e0a5c0ac81ca96bf078c0f380851c952d6e1618e3b044509fe161827f02b238ec7364b5788e204c22fbc5670bee19f25a8c1310db61e8c3354b4b8a9a19ea5a4c561097d1d2e35a813a8d93024c09843918b6612fa125c5f704950dfe1bf839108b91af602a86bc8c930d245c044498e9e121c1a584d71c8a1d9423983dd0d910d0e26b83431a7e01b41888d8b06df11cc1ae8bf2832f136c757418b89d6187c28640b3841a271203cc5bd0ce901d61c3854e805300a403a807916be192405c8b4880f3192415682a31c120dbc01480750ffe01e4059874b172e13ec0c581970ffe2de45ab875116b613ec5b1829b08920aa422b80b7068e010c6d98b4b080a08845b983ed1e391d2e014807516ce0eac75440b386de00a403a80790ffe0e3c1d58b6f0af22d9c1a381270252134c27c874b0166008c2a781451e310dbe3ff807900220dba324c0671e520eb403a802916c61ffc5af80b7004a011c021804516b62d2c5a883271a810fc614181a280eb0fc4093812900ea3c5c03a8f2900ea154c1f8807917362e4c1928e83072a0d9c1b78ba30c922e7a03ac07517271ffc1f88ba900c22e4a5d4c07907e22e6c5d4806100fa02dc08f81a48c9313443244ba987e23a0c03c8129013215142a5836f0a320fc421a845b055a1144151845700c20c8c79481e1077e15bc2fc8ba78226108a324c0390c912e8e61980b917452e7e00080b9173d1ae601c84d11cb100a601486b90ffe0dbc03c46b9805202dc5d38f290d712e9e03386b8973704a40e28098972f064c25d46b98182310a324ce5d1bd239621a6c34d190d00a60088553172e01bc03c864902e21d2c0218047173600a40608bc48053011c7898055008a009401486b91be203040008bf118a12e962a780970aa12e6e0608c328c932e5c27c801100f2134c15684510546115c5d28649068e38c470785190772180408384228c932e945cd8b9709f200442a980450086011c03c80c1174e065c3248c62974f30cc5e28001183e055c6284ba5972e01bc03c874b018230223a5c4f90022154c02284d3068e1d2c28c828903452e6e5cd832f18162e5c00883251b1613e42a9804700f2134c15682a305523c4c707874b0a320ee40cb8f32973700442a980471e260eb405a8ba2972f2e5c06080b51e2a31525cbc581173602d45cb4b9b87760eac6214b978af2116c228844908ae3c8c5d84b918a5639ea5c6c341190d2e261a08b6a970f37ec3354b6b870e386a25dc0450975192626986490a3512ee26f81c502d50fc6008803b0aa50dbe1c78e828167049c09484bb004501e603c80b318b20dbc1a48b6a80f30fc45b5807900ce02d45d643f180c201e603c8c7b016631641d583f0970b011c1c48e8296fb0ab414d81290136027c02281ca80f301e41b78b6b16fa2e021b7c0b318b202d41b74b83824e04a40a2804500452e0601d807c96fb0ab414d8129033e154c0e5803b013102de0938129028e01b401140b3816e02cc5c883c1055a0a6c0e5845b089204a404f8099008e0e6205bc0b317220f0422d8127089204a40228b7d00c2019c5b580b717592df671483991d0502ce05980bd16d502ce0598bad011a2df25bfc48502752df602e8078968f11c415d866a904f01b469e472f8e5e03823ffcb470e6701842a9c733168e154c03c834f00f62df22a9c079168e1ccc1a78b7d05360ab43ff81c902b62e4c0ae81451876154c2a284be8fff2d1c09381290ffe051401f80228fff01e45a38733069e2df40938129104e1ffc79a482796fe02c45a3873300f20d3c5be83ad174e2e8c03b811900f22d1c399834f08ae154c6fe832d17020fb478a8079168e1ccc1a78b7d03320ab409382a302520eac01181e3104d2e061d68b9a96ff01e45a38733069e2df414d84510546115c5c28b8117122dfc1968b8d09a6068427c874f0a32044c173863f08452dfe5c48b85023e04645c1815716fd154e3998079168e154c1a7807716f9154e09381290aa612c40114553824e04a40118079055a0a6c0a284bb0aa50d3e26e8041069e2e5a5bec2ad05362df40a281c90fc92df614d82ad168e2e1c01f81c916fa2e9401e802517522dfc5e08bc71bae0cb444586ed012638646d64ba988ae112401e8405007e0a6c15489a11116036c7938998974b00f401f806f0892115c5f58bb917ea10141f689a0970f049c094802296fb2e945be8b8d0e660ebc5c34ba596fa2e343998ba5075a0ab415181e71a792e9615682a303c63c7c5c3c0b117512df63998b4700f2134c1a98d048e672df47968b8718ba3cdc3998ba49e6f2d1c5be8147024e04a479ac0770045317679a8f2d18ba15e462a4f2d9e6a02fc7964f35968e2df403c84d3033213ec76782a305521d3c1a5851f04ea3cce0838f2b8c02094a5becf291e56)) (q (ReplayFast.packedGroup 6 0xf4299827702b239d41738b6303e22f041108e790b6e17240a481b5021a3e840c184be96c700f429982c304ee39d4173815916c615343368eaf044e395c6dc4b6382b20b0c5b181cb16b608840da85b70b9204640d181ab09f639dc7024e7582b209dc161829f05420b441108e791b722d2c72bcf4b0232068a71bce3705cd14ce13c8e5686270c4c29980470391395e01e82c3136e0b4c17386970cb63c9c0d88e750fda27e448d88991b421b4c0f385590a0215947648f050f52076c6dd89e508de3e940688225044e0aa40b38e569ceb0b0c0b28e751e3d3eae16181651f193ea6280856e9f4f1a5c1734f4d8bb603c47a64fa5812604b216ec2bb0d9100f601e82d305b93e8e2ac8ec89f1f14dc0e54f13857636ba16ec03d05ba00f416883b91e253d2e76d80191c0a046427d81aa9e6f0f8c2f985b31d4d3c4e01e829f136e0b0c0ac8f7d03451866321869c87230b3c2428f4b1d9100f613c803d0c320e44161817f05ce05ec0a38f371e253e2e11384d3023206aa789c2c305ce06c40ac81cb0a6e00a46dc869d0cba15b40048f2716be3c4c03b8f1f0356136c754c3150a310e4601e86191d5206141c882c305ce051c34e865d1f153aa601e861907220b0c17381b10d3a39be2b680090a0a38a272bce571cdd0e4630c803d028e3aa40c28187072219847c5439183e23cec1618f8f04a604341c882249d5319c401ec27905860b9c01e82c30c320b9c6e98ea90ada1a726d0c2cf1b413aa616182e71d521a647d189f89d5307c41288ea91f413e8e48d89cd059636827d0c1f1049d186613c86189f2302347c84e539ca60aca5a8c2bb08e22d4278ccf190f2d2ede5bd80b5176d3e7e3d28b669f07044c0d1461985860b9c7c189b702b20ee40f8818117820b0c0f88221021a039c07580e304a639f430c81ca9f3b173c1114f8385860b9c4db803d82b2068c0d2803d02b20b0c039807b02320884113814b1f053aa60f882c30c763aa27cdce531d1e073a7bac221054e072201ec159058600f401d8f7497332e645da4f8f83e23e3a5cccb79015e2e627b1cf6319bd3e6627b86129d670aec6d786db1d653e5e02e807d002602b22fbc48b0bee2d2433b4f9595022a9c55989451f27120c1678b6701f63d2a7a1c2bb1c3e37347a14f918d661e5a7c7cf3b18a93e3601d81c89f172b2c793812900521ffc0118537012e2df27c4c0631ca536860d881e11ba6028c2ac8da116fd3e1e0b38b5a9f0b079c0f085011f03017c7674f7d8232088279bc2d3036236e40ac8f7d1e6e3e027bec159058606c40e58537005206946e985150a2214ac7be8e578cbe395a79bc1b11b7200ec0ac82c3039605fc08c82211e6e14ac5cf4f8389aa36cc15381f316c612cc6dc8023012a153a7c0c1ab0c862f0411381f503e6010c7be8b5e9eff06ac0d2805f1d193df60ac85150a22190c25f852b16b53dee2b68b5e9b4336847644f7987de19a27bbc3eb1ab13dd66dc82a704413dce236836d0cd53dc6441898512fa1b241b789729d5711cc7554f6f8c1a38b27b6c6c9148110de21b81309ed7121c3964f6982fe078a7b3c5c51ecb03ac1134f379e6e0e441134f63815e32d27b0c35d074235046e24f5f87962c4a725ca530906392a7aec3fd1e0a39b60dc8e6c9eb7057c1104f5982be089a7abc0e704413d5648286c9163510de21b86829ea7302c0114f51854e07cc0af8f4f8da6079a70bce1714512e7e14f82a7173d3d365c88f4b9b4204e27a4cb911bfe04e27a3c44308a60e827a2c14b1cb13d0e64389e49e83061c6e94f3f821e068a706cec91c1a2dfa79ec661036a0aca79dc2c302ce170c1114e1794b6385c4984ef58bb63bd279cc5fb1d813cde0b385c3044d3cd60ac81a49e5b11c43354f2983da1032369c0ab0da53c9e09381f31b613c8e23882bb1e3204ba78fc16501ce089a78ecd531a4a08c46b34f199b9a0fe2574c8d90d922ba278bc8c10d922a5a784c3011e113c562e782249e27374c6d8850503ea185a779c2a703c537be2398dee9ddf0b0c153821503913b4e04687969d83122c33c4e4b9452294c72589309d630a9c14c82ad0f113abe153829904453aa608682249d4f07d42c94e7b902a12fa3c7c5f90f1d39b61b185349cbb321c4b94e5983e6008a72bc2c31b62370c0fa84be995b11cc1808cad0805375e3058dd69c53078c71481e69c9703ec09c4e3b85b6197430586050f13370c3c482b29c5301947674e2583ea0aca70fc9e50d922262704c047062516362c684be9bdf0c041cc4de18ad212fa6ebc605097d36de0da8d9a9b5b17ec0044d6387aa39426a0c3d50f3534fe2b18d9a9a7b03ec24181389a0b0c0463d4cad88a60e62643c53f1d8131ee075840898bb0c042044c59897e31540c3825098ab17d42ff84be98a305640d54c43890e0efa61dc1b103952e062768cac818f1964063434388f62e0205bc0b70685062e261818a98670b647694c0b87ca3bba604c0731de52f061618e6c975300d46f7477780861dda3d3c0390f4d05de02c8176835f05040d746c785d61b1a1adc2eb06b51b0617586c0972312145e04b67859a2ea25abc2c516cd1e5e15d8b568bef122c2fb464980c219223b2c4fd172111a62348eb0809b01343cb435186a21d92396c06d0e5905be026816e97eb0b3c6d187a5090a2f0409c85db01e2) (ReplayFast.packedGroup 6 0x38040fb80ff1d2d3f1e6de859d0f3e1e8438086b30f2e02343ff8dce9f8b04641aa4fc38232033a7ddcda30f4a3d241538e0c96ff06c45cf87a90dbe38322ccc6db0f461c6c55744a9859e1b442548da3014a2dfa254c2cf08e2048c15c86570da21b6c3d28f490f463b240f6866b0cd215742ad840d0a7a16642544293857611c409186570dbe1b8c6d2866b07f214dc10081cf035a0a4a2b9c5730cd53ec675984531ca13e3e0838f8b890e1df27b8c4d50bad3d761ee84731b5e36d41fc4f5b9b5e34cc7abc20d07f134d62e08654939b00f44e382b9139a33540a88d3513f13a4e15b846b01b604ba6a0cda51a81375623880db1ba92e7e15d84711b7636945cf4e9185a634d2706c2cf1c19395e36a86db0e021e8c107866b029a3e3a70bc2b902a23e4c3cc88fd190e11a4476836f11e934d60d88d349bc32c7c6eec2dd1b9a321a69ec2cb1a79372e3d2815116ce25f47b889850db60dbc3d18e5c9a8336f452d4d359cde15b46e94cd5857611c43688799173f1e5c6e5866a948336ec09748179b7636946d7820907f1204e26a85d08ec30b4c17345c99bba084a2d6c5c1097d16a60e781cb008a34d22b1c021002e026a24ec49d1682178459c449d8bbe17ac59a43198b5a12742d442378ac637820afc31507ad043e2f48b9e807b09e47d8810f007a036634b85d2807b3ec4169810f058a3eec01e81f1175a05ec089810d020e09447888763044900f601e8fb1021e0b147dd82d305ce1a6c06c866d1eb2057c11b865b0a6e00a46e18319054e07cc66943199f62043c1628fbb05a60b9c34d80d90cda3d640af865b0a6e00a46e182250566046407181b700461b4c0be81e5035213fc18c8518846f14dc01482d3046e3d6c7498e251cad057e0b08f8a81b300f452f810f1f460b1432d8fb1007a036404681bb0ffe11dc6e183fd0b921d84409814e81b3043c7d880d908ee057c0a58813854e0b141fe85c90b6e17a40f1817f1eb9057e08782c508ee0ff42e48fa30cb63ec401e814f02be1d8623b835d1a820c446f3415f9eb6026409482b2829f057c7ab40d9821e3e8c162865b1f6200f40ff809f0ffe370c40b8813126228a452d8a41115e385c52585df08de1ea471f8dbb0146029c0528fa501aa036435286ed029e1d8415381f319a6079c0af8f591d2233523b0c10f058a196c01e809f0ffe370c7d8862f021e0b147d8803d126228a452d8a41115e385c2ef846f0f5238fc6dd80a31f4a03441128fb50b6e3c142f487609f83121416781389f470b142e58f5188ea0ff27a7c2cf17453d2e1678b7e9e7f11cc1d0845308153b0e0b5803f0441043e13c810e9d7b156405181e49d7719c40f24617897212cc30b4eb3860237f273dc77903c5380e282861683af1a1c0eb4ceb836e3b0a672c149028e078a66ec4891c5905ae1108fb502d5334e36981e11d863aea62cce6d097d1d860bf81e48b6707c42e185b318b118be3308ebc83af075c12845e98aca15ac25f42379f8217a20a8c7a51f46196416581251b461e945bf82370146054420645e985a60af47498f5b03cd05460d681e6821f3ec401e8151134a0b4c0f8817b04a22eb415e82e7021e1a7432e86870c0a182c0f18eb102c23cfc7da410f85a607c40bd8251175a0af4173863b0c7e089408781a882a33ec416982bd05ce054434e856d007a05447a587ff134a17a40dd803d14ba22bc52d8fb105a60af4173869d0cba370c75989310c5e08947a882268c5f28a41658a5d14b60af41698eb30cba370c2ca83f90f32368c72584891c5a0dbc2c385cf02c213547da81ab054e07cc03b8f4e8bd3297445782bb1c06296c78c87970db61e8c335857519ba18bc672415199d60af47d882d305ce1a6401e8f4b14ba297c51488af1c060b3415d815101623f0a0a8c03d14ba22bc15d82cd1c06204c40b8559134a3ec40ff8f190f2e1b4436d87a50f462d9c340866b14a617942f4857d099214e42b2856b1e6e1d8473d86e702c214540a88cd299d70af47d882d305ce1a647a5803d19d602c452f8a5d14520b3401e88af1c060aec7e1c9311f7f2dfc36f86e31b4a1eb433585751d9133ae15e8fb105a60b9c34c803d19d6269211bc2cd090a2e4411b813899d7297452f8a29115e380c15d87970da21b6c3d287a316ce19ac52985370aea15f47368f3719d614542888e7a9e970af47d882d3007a02347a589a51eb63c642ca8fc11d2615b40f34f4b807a02347d882d31f7e3f0474980991e0e15644988a5d14be22bc3cb8f4b1d91389632f8e249f83010c02282269f7f023401e85951e313d6e15381b70132010c7ad4fbd920a23642ef89089e33297478c88ae9f7700f44d24fb983ce07842808ece9e5f0b142df8f2e9c4f11cc71341bb915e024c5204089811206ea7dbc3e508b9398e0a2814b04450d8e1df83631cc537de7da8df704413d2624282cf1b461e947a44fb58442138c1124fb3834a06ac02f8e049f6300f45044f5981ce3d62759c0d101d63acc5254faf8a06184a7d6c5050c253d2e35987ac9e3f115422384049d6b17841ed86e189061b8273cce8f00223a120c4cec30ad6008c0c481ea96c7017402f81e08a67040c75a4217854e085c0e5403d807a0b0c299827702b22d8c16981b105ce39e46dc81cb03ea15242a6866d044e3a8c73ac1e71caf34ec0f04b638586)))) (q (q (ReplayFast.packedGroup 6 0x1eb424387af0dc604e407884a9158e11bc04983cb1f4a0344340865b0a6e15243378d3b00520ddc1f1835708b91a0614182bf1876064409044a99ba215340ed847706ba17a46e084a9187510de0d882b7086e1a0438186d11eaa1c5c57447039b461e947064681856e25944c68973059a07bc12e85df0d921b443d287050d0208f42ac81711ba510de32d81b11ba215340ed8dc1187616540468097012a053421b8da102fa05fc0a28b8300460acc0fd85e918b110de15b8965131a0b340f7825d0bbe084437f87030f4a1acc21b46bf82a20afc16981b1007a05ec1f0826d16e6374c4ab80a30ab20adc39389730187024c1e586c90dae1afc35880c300de3c440d1850902b6160c7428dc88e4f0afc11d83e105a605ec6e981b116e61a743ed8dd10a9a076c23b8dc118760ef605583bd076a17a4254cb830b11054615f823b05a600f472b84a90f8a2334441890707c20ae446c81511f261e6447e8469190e23d4476882b1ba21ebc2f4865f0be616c44168e1689530afc1698e57007a12a456c8b7f12ad12a616982bf1cae1c9c3b182b7105e12a44c78b1d02a2297a254cb7f095120be16982bf0476395c39387631ba20adc169835d105e219c4c781511f261b4459b8e93165611cc41587af0bd2197c2f985b1105a2fca417c2b7057e0b4c5bf8cd51b9a1f6c3d2897d16ce261441587af0bd2197c2f985b11b9620b6154869090570f7423980ab015238046d38dfd0c760c1c7a9476392ca2dfc57c472785a60afc72b81b1007a05ec1f08b731ba6255c3ed898f056e37344be849d095325cc7b78e5c893b374423980ab015217a470085b107be101a149c537029a30ea11fc9b705262aca0c0c86913222ce40c08afb168207bc24e823e83030b44136818101fe040c7e481cf039a056c73e4293918212a40278293128a1214167803d14e20adc5578727152e3c5c237809307961b4436b8da30f4a1c547a581391d922e4474a80a301e215642ed8aa7090e0c5454583d7077e0d5c3be837305e22a7a393c945155e1214167803d14e20adc417882b105a0b1c32d854d03b611dc1ae8ba30da23a4c54f85b512621c9c3d686e31e9604e405280a7016204ac06880d701a6003c11582830ec62a047ca825d07ba0dbc3ff8c1f170a10123b1c28301e208b416880fd081e06063b1825504a606041538dda8ec71d8c3088183049e06a415380731bb73f240e7472786ba11dc167882d0cb63b245c88e950ab2176c2ef8aa71502121c1ee836f05a209b439382a904a2060c7264ba3859e2abc3d28b911d2a177c5538a8105a209b47a482a7055207e40e5836f02ba1752254c8c1007a29c41498945056e013c163869b14962d2c78b86d115020b3c24287a50d362a5c14283cb0d062e8c6b385db1bb60f5a149c293156600f44608a71155e2ac44a28dbd1b9a0b3c2428799153e368c3d281391d2a2e440788aa70bb63e2a149cab3007a29c4558829311820adc4a28f951b9a121c54f83dd17ea1b443cc8f5d1e2d0a4e4a282cf050a013c15f88c1056e20bc41582d109521e5c6d7808d052602c47a54fd38b7a076a7e7cdbb1d2537367498dcd08d13efe0ad807703553dbe6e682dc9edb05140a381a49ed31a6c78cc27105cd01e623a80788fdb09bc3f64e578d36375252fc6d10d91296e0ad8097039928a601d809a941312ac2b749a583ee094a498c47307820f441cc8301151505e62768178915f0adc2388e571b5d013e0278a0901b2297c01e8a1b115e0adc4d28a09009e0b041698f19145208ec498869b14b61c5e2ef87169e33297c1f089309de7161c30987791ed1297623b8a5c8e9b03c42ed85590e991c5e166825d03de04942428b911c7e1c5c3d580a3035a1c1c74e81e096832bec12e8b409dcb0a0c17345c98b9204aa725c2d31bab0a141734d41858219d252ec5470b7612823cac2d91edd19ee23b867b0cea15042a3879494970b4413682e68e8313e425f460b89ee0952027c04f14b9075e0bd8b7303ca0a9c0eb404f809e22ba1f0c2d702f609b41f086e30f5a2e4476485db0ab23b921f0c26d059e12147a58139014603c40ddcfd316e5013e498804f14520f8432e803d143607bc165860b14b635042ce825d0dbe3c646ea8e4b011a06ec52587ff06dd182e5048931009e28a47a083e1807a286c0f782cb14be12147c98a53090e0f846d187a5174604e45c88dd501e2176c3be8a4a87c300f450d82bb0da21e646d78e931eda0fe40688a4b08e616546d3404f934a28240bd826d05a2205401e8a1b05763efc3a08a5b0b3a36f478c87a1011a06ec35987ff1b5e3a4c068804f1495058e09b80f11dd62eb43438ef2809f11cc32e817b091600242b6835d08ba182c30281e303ca0f8475886d3060a058c03b804e8e830b4434c85fb0e813efe49882bb08e23f3c52f86d1059e1e5c0588fbe9e730b6479c423b85061d8209ac2cb0e0a368c11d813502e2028c0f04fd3854e2eb27e8c2d90bf61a647604fcf9262282413682d71f76297a40bc2bb102d3d0e0fb8bac83b30f841ef81fc811307640444f418d32174a4fac0d301ae1a7a3f6c9a51132246c15f87ed007a271c16882e7136e06c45bf89f90cba1a647a189f51b7a1e843598797011a1ffc6e082b30a9615140fc82371e8212fa7e6c24503c13f2e0fc85b10d213f2604b80950046) (q (ReplayFast.packedGroup 6 0x1194233846111f125960a381a292af1374185494589ba382248dc2d90c0a20b2484c47f1bf5241e030803f00f91b7636e8138920b11fc77c813891db08c46a148d99bae38b2466c0e301ce1b4a460cdc31cb20aca457c27d1e69226623f8492910702d405c8cba90cf05140a5886690d3018c02e812090cf12f42588f9c90cb08942c38fb51e2920e638c8494905711ec20a45ad8b6216b2383c1870ad607922ccc2bb1b7636943cb8f2d011a166211ec7070479040e081818504a91fb616a8ec08f8b138c2e8474d83aa091a382c4e30bad1bfe7b18cf68daf00ec742401b803e006c056458d8b1a117236ac48b07561a3a2ddc5490b761762350c26f05cd1a462c781fc8d1303fc7a146818b8a3672333c2d3126118d616b8fba8b930b4478c4485830e0952205c2c105a23da203cc2c100f1012602481c887a3121c5fa418d827e06340ba43cb87ca033c155845c8707140c730438187b60bc41f943578956137c7d9429382be310a109c0a30e99083e16b817b059e12145d68f4d04a1077e1638b4a82a3056c0a841d9858e16bc33a41ad858e0aca0a9cf571b5d04ae26f854e81870b6424583770ac238b2027c5e1084e18d201ec0c3035a036402781ad01860b5415f803d113227dc48d89cd009e030c0d6803d0fda27da01ec2d5057e00f409a85c902562334482890711b2220c2ce81ef04ba0b2c0ec82b90dfe1e6410882930ccd04ae2e482d5057e00f40958ad91072255c55f8cd50302368c5638d3d1ba22b3c004856d0c061ebc0ef8dd28257172416a828f057e04d40d8865d056e0a0c0958153167e2be458e898f03de097436482cb0da2076638280090ada176c74e8dd282a70adc0a9859d1b7a1e843598ae90f2e02343ff825d0701054e0c08b1a82572fc46e8812b02a62cfc12e8af882a737445f881b10cba33546d181530f421acc3cb808d0ffe37040e48dc30a8a056c34084be82a70adc7968dbd0a6e26344328af71a7e34f425f8b350c060022095c1b10cba00f43488b3f0256034406d8b2b08e6054c3ff8dc105660f2c0ec8c5d08162c1c28c83870a160f446ae415390ce06c404b8153024e3dea0a9c4730cba0acc1e581d918ba102c1ab8b070a320e241ca868907a2054a095c8670362197409587ff1b820acc2a284bf0b1e0022095caf903de219c15b81b10cba00f4046809702561b4436a8da30e021f14109820f0912167c0a6856d16560e0c0938b5e8d2306c432e86910b3a36f43d086b30f2e02343ff83808d2333546d18dcd036200f44c68af7165234f40f78b35115e00241ee80d10c06174425745c98ada1d8a0d6c0c305aa013c0d68697136e0a3e15f8ee4835b26dc061804f051e06b446043818572373c0e787010a6e1e7c333435788e611741c0840a835b2ac41ab82bb0cae048c15f8135155e2514540859d1b7a07bc165825d0f321e7c3d0840d0e021acc0d686a08b3314dc0e643cb8b1617421c1c4730566072c1c181d908b90a3e460803d051e29c21abc03d14e10a3e061804f051e2ac416a82bf04da04d432e881703021b7c1ab8797011a1ffc6e183cb054e06d46198a97016225145538483026e03c41298dd702ba152c0e6449d8206094a1e5c2bf05aa197404687ff1b86073c0e482b302ba07e454b854506ef122c25f8dd70ace38b21abc4710b310a3e061804f06ae2ac413682d5057e0a9c61981b502920adc09a84710b3204c404680b1155e2514553859d1b7a120c3cc879f1b461c0409d8137051e03c4108824f04a605340ea8dd7039a136c67a43578186013c55882b7057e04d416a865d1f8e2aba11fc60d0ef9060615d8ddc82a3025c0e4413585aa1a646ea40c3847e013c0a889f9007a2b6c48482b703620b4c15f849d0cb6395c4c8823b01862bec5a081ef026a2c7c23780930d920f2c36886d70daa368c38a87011a7a2ce424381810a6e19bc014837705660d5c22e83bd8b220f940fe4181856e30ec0a6820f0422036c2ca8f51165904d648482d3057e12744c880c315f6395c01e8adb16820b2c0f782b7036215340ed85c91876165477980db029a084459686ff0b6a1c1409a818101e23e2a061c49d057e00f456d8909056e21a40d8817b04da2dcc3b180a30ab20ef40618b1e877b1d8c0d88b730a9a076c23b8dd118760ef40e745c9856e15340ed81cf0b2a02342e4449d857e24245a18991047633546d1849d15f634f459c86910d391a863cb86a104211a4601e8adb1b9a2cb415b88691bc20afc6e8882b0f5e17a432f85f30b621a44154836e893b0afc11d8b4312121a7415f803d15b6373459682b71bc206c45b9876310d212720a8c23f02a223b448d804f007a271c44c82b703620b4c47a8e1f0e061b42498c28705cd23d6163854d0b52076a476c151047e013c4fb891b113220be16982bf16fd20b60fc82508fb705ec16b8da08f8b263c69e8b36838f11040e3476382f60b5c6e947318dc602fc0608ca08e4f340405a8cbe8dc7338c05d8cbe8d7f07f42c786508d0312a466941df836205fc0ef84bf0a8a366a254c65f03f60aca21bc01f002a026a0a8c23f009e00f41698151086e2334441890507c20b3c6d088d91f7a05c40f7825d1cd22e4221bc151057e08ec16981b1007a1afc34e84371072255c56b8abf059e12146d087030bbe3e4c0be86d10e6238fc5c88acf0146) (ReplayFast.packedGroup 6 0x354c0cc80b7008e1cc2012c34d017a0d4c31e863f078a009417c8c6318ea300419a819f16f10be631f863d017a0d341e28025064a032c1bd80310c3a0be46c38d471b8a0f9c12f82091a220fec2af83b70af6365217cc63f0c7a02f41a683c5004a0c94065837b0062098c27b861d05f20cd400081451b8a386c1f3825f0412343c1af832300ce02d468042f9869a112431f863d017a0f14012832501960dec018861d197e32bc6e283e704be082465483fb05f10d7e2f9841f06be12fa17cc4490abe0edc2bd8cc284bf08c412f8709070a36a417c43c59b2e364464a833508923312012c0310c7e02f41a6832501960dec11882630c3a081c267802506220f9c12f83858e161c2473f8da911390dee6928d2717ca0cd42248caa86bf0d7c1ff4025804a350a1a6c0bd064a00c413186410c7a13dc31f829d0cbe198463c8c9718ce12fc19a8145028e398c5bd8c0318361d3c06582070c022f9c0f5c231106d02f6192826309ee1d441d680bd054a0a7432f82af0cc20eac25f8991028a051c1c381d103d61fda05ec3ad0ea218fc05e8bb5016a1ccc5bc40bd864a0d3405b80bc869b112419280cb0c821d1205ec3a90196098c320863d09ee18fc188830f069a0e141bd83ff1b4e38c400e83ab01790dae37a8e2b04c10d4e192826309ee14721a5cd03065e33ea0aac155197233041938cbe82ab055419a832f1aed05566bc832b1b0d02f623984af1b4e112c22a83df0b1a366c15382a1049e19dc30d406f99c602c468040318c7e19046188031185e01bc2248cb480df18fc320806f0c7e190401887510182359a037c06f19be1bfc05e81548063190431f8031196a02d40608cf702ab0eb46b340318d72190431e863f1ae235642668d6b0a26098c27b83531ace055466f836b05ee1c94355803106961472018c19f006234ca0aac63f0c821ae431e8d591ad61e9c6b68d71134634cc01c8ead0e4a1aac26681551ae2268c1e28d329347067c25d47a78c7e19041a9857f1acd0d4e13184f706a6147435c863f0c7a19046b585131ab2067c3d38d328d73190431f8d591ad6098c27b8325065e0c9c65a8d67075a032c67b8d1b0756015c6b7851d033e06646998d4d1b7e1bcc37486b8933f35646bf8d371a3e353c118820704bd22762d584a31a7117e62fc86010bf62c122fccae10bf22b92289cf771ae1114e23f84931bbe2e42222c453088a100a1e2c20d0232341a18cc47d15d1098e31f863d0c82144c26c84d309ae145418c83c509821874131803d08ca22741f3842d13d626742fc891513de0f4c5c289ae913b00f444e8917857e38da44ec99d134210a42398e391345098e1b38d791b2e22746bc85a31ad6351c01c826302a922766a38d971ad600e46d58de905fd0f161e2853f0c3a36646b68d491af6081c01c82631b550f161e28cbb13a627944f08ac7079a227421489e30bf20f744908917139e27a244ecd471b2e35ac103899f16b6270a1e2c3c50b4622744e1891f857a2b64173489d8a7e364c1f58d7a878b0f1429f8d98878b274c4f2842d1b2d0c6631e84d30c7e145426b84d90a26190444e8cbb13ba279c1e289f7158e0c64214842d13e627b42fc83dd123e27ec49089cf8806110458d43199976279c4ee861d07ae0f140008d831ae6356c10382f10d7239cc18c489d8a2a144c31e84d30c7e32ec4ee84d713ee0f3466489cf13da11cc204840301a2114c1ee83a113e6023423d889d131e04b4668cded091d273e65d89f708c2277466483cd19a227ec16a85fb03d2273c4f9847b091e1d546d18d3d123d33462ed89c7059e247a664c429085a27cc4f684731c7132ee16085d8994b11c42468deb07f1327e0f882691b39043e0fa810e80f31a6c03c468d85b61a3264ec5411b35326e2a385c707f9321e1678e9498b311ec215849098870adc0974c1f88de3e922ddc2c70b751a261398688974709f47ac4b9b837234fa5cbc0a919d52e4e2b28e6c970f0ab401485370536073a5c2c2cf17352d7e6728b5e80a30ba40284b7f88ca2e1a5a5c06b1da912a609384a896870b2c1678a8695b711f456d8490924311f423f89209683107406f4b3f85023d9a4c6c0e313192cee3d28e1492c738544b14b2d88fa11fc23d898a96572ee43cb82a71b3d147e4b2851e965302d405880b919392c9e2278459077d2c7e3ab8492963b030405f8c9a96372fd47054b078dba124a580c507097d2bfe4c4842513012bee23f86d11b76368c3ab813b0172124a57ccaf9194a02ec664494598860c8a1cac395128927ae4f589d5084a275a4f5c42d085227aa4f7c9df085a27ba441c88319f92be605880b5193d2bde2298445080d2ba65c9849295b73a643aa4ad9853e0a541114ab1828a2ac256bce1b08112b1e232846313cd2afe15381f11c512ace16789bc8d6b1ad47a54ab18292072a557c537005126361f2898c91232244218889a953f041c7d04a97879e0f2457f842f16012a2e26a84d9044529c668c8d690472352a474c46708c611844744a5f8bbe235a4bdca5f085610bc4bd4a5f92fe10944c342178586085a4fcc9f9085610bc59349f99676109459849cd858a3c141fe49c788fa2e5a4b2c14512c926de23f86b5026d26461878017097d263e2328467113926360f98cd092fb1734111497388ca119c23188f08027004c00880ac91f3))) (q (q (ReplayFast.packedGroup 6 0x1d45b6421b96c20ccc5b2419b813a13340c6819d09da13140cd8b7504361434194857907fe2d8210dc61d0c3e2ddc32f865d0af22dc41368778833706340ce84ed099a027432f865b04360f143e2418d8aea36a43b586f71d421bcc6f8819d099a06340cd858d06f506360c6819b8c360bfc02a86230336311c3158c388c47066420dc339066215e420d461b8cbe196c10d84e30bae1f141f38645189e17be26283311d89063617783c10cbe196c2f7821b0f8a19140c645ef97120d04289c4e5055e0a7422384551b8a074c20381cf0a2516362c0835f89fe0d7a1d4c3ab188906361d4818c8aeb1af40ce42fd898a197c32d821b09c6175c3e283e70c3a0bf46ec81988abf086c3e24513843205ba0cec4cd033a02745b484e70182315a279c32b09e3315c273c3ad016a2eaa267c37b09fe31fc2678b8f038a15d463e44cf86f613fc63f82af053a02340e78b890af6315a266c09d0352112e0a2844a8947197434e43979d420e5a225c4d90893198432f8740886713e40d4441f98b60eb45d743a989fe0dec1d4441b987231b427f837a87ff0eac5b843c58c3a39545b2419b86623a920b9c5eb185a305c1188be2813b198422c82b1089e111c0a2809d02e6066c281838306f6137c1fd83ab0789016602c8b8087f70fec61c832918a50f161db832d0afa31020cdc1910556066c0898173013a0c9401f844f08aa051403084230e860f145938119019e008c042835f066602fc5c543fb865a0ccc61a43c5864a0184227845508461d0c19184ab09ce0abc22c82ab075a046406780230116074c1db832d18962f5c6038c1d1786104436143b78af231b21d4c3ab18690da6312863118590d7e2bc8c5e84af0d3c645418d8af2324a0b9c19f032202740cd8113181e30945ee832502e60eec63f84f1023231a45e586c3081e104412b8c8282e7303c6128bdd04620aac152824f064a0abc0f0817318fe04645e5818d09e21b0c2078256831b31a422784551502108c2148a7e82e7198432f8447028a13fc1d5837b097e315c61e84df0ee631f41b48a7a813b067c0c8819b031a02746d48c25181e05cc0898bdc82e7016c1188172831b02746d4819b03220d7c3b68df102260ea42768749031a016c69c8dbf17420eec614418d97aa2e745ed83b717c6198422c82b1089e111c0a2850307060dec26f84e317ae2f7c5f0818d075a2f621dbc23302e90ea6089819117a6066c60282ab054a093c04e835f0ede384c766844f08aa0ea42818c17181a108c208823500f62b821d4c3b70cc2197c0a2837b097e301c2718c150c5a0ea460b82350b0a17bc2088c0c8753197c32e861b081e0ea21dbc6610cbe19740a284e709d60dec25f8c17180e138c30d8613182a103c30e83a9981a0fac21943858c4e1894611409d8322066c3b5835f0e3a02721bdc6610cbe051427284be831b13241f5836905ed02760cf81910336198415784590562113c152844708aa05141bd8c3d031a320c1c184c109be138c0ae8c69080631f464083eb1d5a0bdc019836706d22e3c62b809d06920784544418d833e06440cd837b187a0ba46078c250cc2197c15282ab028a176c279823304a20e1425f84c109be138c63e8c810c4616140c68c7f181e08cc279806102ea1bd437e85ef081e01ec3a1418d8a4a06321c2cc0f04660abc15284ff03c601ec53c437b981e309433082af08b2197c158844f054a111c155814509ca0d141c184bf1906094427f823303c629e21afc03f0cc2197c0a2834b09ca12fc27f857d0af216046448b8d18bd0d2e33082af054a19741a585791852160427f856f1c1e30821a5c66108b2197c158844f088e05141a58383097e139c27f835f06d715e4622435f898a15e4286862719210d4e2bc8c888697137c271834b09da0d362be8c10869715f43b38c8a85ff13142618c4685f3017c01f819100f9097e1e3853f16fd0666276850c82ef0a9c7e6415588fe11943a540bd88fe2dfa05bc2bf173d00e616b88d8804f36ec6d28719004b1cac1fc40038062190431e863f0c3a0c941a980250006009c05b819f0332354c6a78d571aaa34b426683eb007236ac3768e1905fe0d9c1eb40b786a619044b2863f064a0094013815504c613dc1d683a9016e32c45bd8b790e5a01b41d285f30c02106c74684bf08ba2e4c1c583d6804f187431f863d0c8200c41a98025004e000c6bb8325075a33ec05e80b5197102f66bf819f1a6e081c0658d1f07561bc42788d7c804f0c94065861d0c7e18f40188353004a19040018027065e097c05e819f02ee32aa12fc61d0c7e18f40188d2902ef08c402d836b02e502f630e863f0c7a00c41a980250c82000c01383eb099a0cbc05e8039040e36ac12f86e70dd634946d4877f075a16ac67784a302ed02f630e863f0c7a00c41a980250c82000c0b88c031a2e30040008caf04620eb43a783ab0c020e940f28a7d06de0a4a013c3251af2365c6c3802719820eb405bc0b50695009e0cf8d470072032c4768d2680070c941e08155033e06643a780cb081e02dc0018d791b2e351c69380390462016c6d586e71b5205ca001c3271afe34dc4cf8d1f0e1208c402d80270006350a05bcd4f064e3552012c3530c8218fc05e834d004a0be405b8d550332030466040b785f20c9406580b70332306422440b7866a32c43a280b685f3) (ReplayFast.packedGroup 6 0x1d3c5bd400780b6313c37b8007065e09b2003c06b00a2326402d8007190a362c27c86610cbe01c402984be80e3313c223845509aa325c201862107d62c0c28a89d4800f313c37b84eb0c4a001c0888bd080b7014402d850709f23214038811b067202ca08dc05100b6141c27c80711836046c059c0b316f501c664c8c850c4a306c22782a5055611545f3842304b2104411c8af303ba1c14325405b80a232640168c03089e115402d8c85098e01c461f876b1b5204745f384231d361cb460d411d80a2326402d8c85005a300c2638071187e1db437480b316f600ac38f411b805a300c64c8c85098e30fc0158117872e1dc2059c1170ded01c602d8c8506720ccc5bd8c6707560d3c64985711919016e02886f70cc2197c227845509ae39dc25f8323002e108c18886a3088e191c0888da680a71bdc32e884d0fd6014c144884680a7177c083883e80a31bdc12d865f0cba140c0658be700a6321401882430dfe184460d840f00b601c402882731d9501461168c790dee00b46018c4f09a2014408d8bd080e31bdc12d8053190a00c463c850300e22dec1978335189e155c63340718dee096c0298c85006231e4281802d18060a7422382ab08aa06847658e9f023a313c2018c9717a208a41bd80b280a71bdc029811f16f5014e0658be70dee31e40168c030056014c19c80710d6e36a437e861d04860f1460d822d02f11bf663c80cb17ce00b4601802b0672014c0388ea10ee2131c28684e919260eac37e470580962f4237fc65f0cba3e6237ec58118cd1bde14e82a505cd0bde15282ab0bb60bda379c1cf03960214708406383622dcc16b82b3175a00a403185370de31ae40e546ed85aa337235ec4df1a751ae65c185528b0f161c41646ab84d234ba354c1f11e910d0e2ed83428d1f0f4c24a46458eaa1252320c28b026118f634d81de8bd70b442f5462b84ca3612278c2d509e1188e2178f028c3f11f45e3461b8d2e1a3a2f7c69b16ad17ae1328d448b471774229458d84de3d222c2c71b085639222bfc7031c1515ee0168bf717da0fac5ff45758d5a19aa297c2af0a5d157e23e867e8a770b34063452f805a072a289c2cf15b514161628eb886f70fac1bd44f3805a0abc14e81ca89e30b047d344e7884a334474944cf8d2a3ce2266c7150eb512ee7c1824e891b3a4c39c83f688970af420fc1f104ca089220dc0a3026d0ffe15e827b05aa0b9a1dbc7571b4a11a21cdc3d309250e662e28c7a870b1a6c160827b05cd0e0e6ef848c86f70fb4689416d833e05b21b5c5d70ca90da61698e6686bf0b4c6e941d785b2075a1a9c8390f410d2e0868408869311fc1658b06828709a454f41418282050c35443278b36329217ec08d16a10636295852f03cd05a62e58c9e80eb0e1c26d866d0a9e155429782bf178900ce2958a090a9d00b603a802d00660dec225835f18ad00b60168033009a05a401983411c3505a6157829d07120e1c0e7412b8c5a062c638408b870a0da4639407580ea00cc1a2818c80eb00cc1bd84e5018201d42bd8b6909ea2dc2019c08b0afe00ca045c08b089631f42c08032811700cc1e08169064d00ce095803305fa112c0458b6885fb112c01984e7025500ce019812a831718ac3188c2a806715f4019408b805a022a019c02d089600cc63e84bb171e02ec0458b6880670eac019408b8692241a019c36b011600b433084590562113c223814507320d4c2bc84bb09be2e540cd83830066304c1a58c9105fa062c64743998ed636a40a285791912137c0cd8c130e920eb45d94329855e0a9470788268257198432d81690256112c194434d8afe31f2095c12b18b50ca62be8c56864f198432d812a863704645e542438cbe197428282430c250bfe4ee89d50b46270217bc2511cb509b608b8b7a843315c46354169805a1164223839b09760e62045c325011605a40c6c02d120d022e045844b083630f4225802d099e01320b4c08b16ba0dec27f8b71064a112c5b4857716c200b402684e5055e0a745c481d3039d022e045818d065a051432f8661097e13fc1db408b831a0cb419882ef064a0fec045806116c9022e045803f16c9022e2558323075a137c5b2802d055e116414e81450c92022c0e78023131a05a20c6c02d089613cc5b48325120d027662b832718d100b60c6809d005a064c0a2819b09be13c405a857d083d06761d58c8e8337198432f8b00831b15fc2c0802d0326197c63e857b09be34ec63f409d805a064c04e86610cbe05145b48507097e137c2be8b6c82eb197c32e813f8a0a1842016c09d099a067409f8b5502ea301c606866108b20ac42278447028a00b460b838309be0d32016c331098a00b432f865b09d6189461f80070eda2ef46f882190bde3ab41f38705182905d609f819d06f613fc2bc8c12827f1334144809d033a13b40c684cd03361dac6d4817505fe1db41368b7509862d9409f8325065a0ccc5ae8b6116d6144a09fcb75045a0f145bb858516ca37c409f86610cbe111c32d8455028a0c6c1bd84bf16ba100c26f82e907d62db47688b2f0a760bda18dc22d078a2ddc15782a509fe078c194831b15190f1632f865d1f5d0ca615782a50cba078c55b85eb15510bfe04e84cd031a067430e826d16ea18ac5b2419b813a06340ce819b16ba139403a426d8cbe196c2af40758cc2196c2c0857d16c2)) (q (ReplayFast.packedGroup 6 0x16046294007806a00b400385790b022ff41d58000800f012c01a80530cc21974003805b0af23ea4614405b855e0a9470785811841001e025872d0a0e01440a380350a12014c0168661089e0a9432d865d08aa18c400381ab0ce2209c4ee89df13b6180448a865117ea16cc2d68799138211a44ea4055991e16041d58c60800f00d402880530096051c0cd863100b601540ab872d000e017c08c8bcc80bf196c32e869d0c7611542278ba680ab00b4157829d188e136c0e58a370b86284c102805480b700b414e8447055611542ca82071bf2088c2018ac307de015608c8bc280a300d402883fb0756015419c832d02222d7202ac3fb075630e4198811116c9014602980350096051c0cd84dd00a215f464483ab00fd01460a3819b09ba1cb4283805500a2165408d802d05560a741118509055e0a942b88bfb00fe081c1948e0f1f663ccc539405580a2165408d8509005a0abc15282ab18460ccc19685070e5a308460e805b0652383c7d98f331415014602f8055028e0144199832d00d615c4038819b09c2136c620407198c2095c623406b865a0ccc0a3819b00d613840ce8c6080d70ea41fd4051828e31c402883fb03360eac26d821918d901460a3805080bf051c19c833118e2014461c4055828e2d945ba832d00a22d72025c0350a12014c003802d055e0a74155809d034e02cc038805f00d601540958b5316ca2dd41968b5d09c2012c03a81d30442045c5a6412b805a0abc14e82ab06720cc45fb8c7118721384025807503a608845e4811783a208144cc406b98460ce45ac405f96aa0ce46064055805a0aac14e8595044614240d382a500be2d4c10380550196093c5a78231137d017e01682ab053a1654111833917ee00ac0358dab00be1b9c0658da904822f6a059c0350a12014c016809d034e0a74223865b05561154095813d044602cc17f840300b62672059c0b3005a2dd45ff8c150056045c0cc413d806a1424029802d013a069c32e89df05560a94003812b13b618ec12889cb059a165432e89df0cb6277401a829d13b2119409e8e5f133a14dc297413d88fa1e643d087a50e321a142bb84928257197432d80070c3a1a7208dc12b0316308a08ac4ed0d85027601a8053013a00b428481a50082018403e409d80a60a941558007006a044c127802d0a12069408a813d013a046a09ec63b0789046e32e89df054a0aac12789cb089e1154211817313ad045602982a5055600d4089824f005a14240d2829d088e196c22a8223080604544e582ff185630541188be0822b00d404ec3fb0756044203fcc6b0666316a035cc23040e31c202fc2ab054a09446118c0d146231ca02acb7716b20a94155811b16a900d601a80550cb6197c003805300d601fc0168661055e0a7408a805f027a135c26981cb08aa111c201802d0cb605e404e820d17ee2ffc5f6832f05fd027622a84470806196c615809d05fd08364ce8999040e311c1978c7082f300b45ac8b531e422dd209ec65f0cc2017c22484b70a39017e4b2805e822b196c2518006813b308c60e832f16b101ae01686610cbe0a7415582231516190c03584bf09f6068c290406b896e147a02ac03500a6001c22782a505561154089811900d600ec21a824f00aa108c3a7407f8c86204a035c02d0556014c14e8221000e19841578459088e196c32e845503920274035807f06a2101408a84d5023a284c50b82f11872311c1f78bc2823b00b408e41158cb6198404e8114823b04745f48bff04122eea08ac65b0cbe00b4155829d0442115422384050bae04542bd811d1426287c178853f188104767328207041a2efa08ac80b08910276269855080ff111c22a8459055e0a7401681c90556014c11080070cb619740358351148a285445484051b9a28f2035c3a109ae01041888619080d017e28886ba80ab18fc37f403580a6001c016829d0556309402a809d1eda069402f8115023a08840168bf9179600d4157829d05561154089807717ba033c63480c5004601ac0e48ba914261bac6fa80e1085a286a035c07f18d22f2c0168bf9027a02145d58057093630f403583890172315a08ec11900a9045602a802d17f20474612409d80aa00b45fc8c25013a045408e89c0822b045402a409d80aa00b45fc8c25022a027408ec20506350456016829d05563df204ec65f054a19741558115187a027408e80cb0a06093c309863b18d230f422384551902100c1f589c4823b303c61282a50556320c08dc25114610276194809c80ab00b45fc8c25053a0aac5b481ab005604741118c81040e36ac4e086e71b52015408a8c3d06560ca462b411580b6266202acb69184a303c02a81150236320a08ec02d03562da4612817918ae047410d8c0f02360bdc641421b8fd6066c26d834c82f300b40d58b69054a0aac0bc8329023609420bcc02d03562da461286710236303c641823316d2015461281150dea38ac634862904c1047619a8c688237303c0168bf90056309432f82a50cba0aac065850317ba093c11886130c3a18ec6a18c80822315e42be8c6d19120cb41a78c44816700b426384c317fd01c610d83370672314a035c44708aa1d4a02dc02d055e0a740e4821d0a5d014e172800680a313840cd400798f2014464c844f054a0aac22a805b189e001c5f3842308221cb460d825904722b84196832f190a) (ReplayFast.packedGroup 6 0x7960be80ab03c90bde59286c9121d092623b83fc848b092412282b2832f19b40cb42e383ee3b72129c5f503f2094a170c46b01b60fda15ac2631a690abe443846910fd08fe244823e855718047c7407f85ae0a9c0fc8e74805b00b403f4099859602620bbc29f02ed08fe083823e855300b43ce429d857e1d82144c2d10c5505a6162816884db11dc64d4239854208e201ac4d9006909862a28db6831312dc0c44153856e054a12dc48706c5096616d8e6e84af0b641bb424f89a60d5a121c2810d01053e13e814e84730abc7584233891204ac33c4231891207ae16082d500d507860fc85928293119c23188930292119c44b81e1131e196c1e9836f05460a6c24381e108ce0f744c781eb08be01e4035889f062a2fd4448864480d71a5c035861a8293118c0a4822388ce224a0a4c46708c2052444a42198bba07a405c8e3e83d339046ef8c8683c311842338894829305244c781eb08ce117c1608c9b11360f4c72087551b461e9469e888d111e321c44f86970cea37cc2da8541046e07820a4c079131d051e16a869903d1007618a801c828b2cfc0268398802f005c0a381eb106205240a282bf03920234558853716a21ee20d6c65b0359051e00b814706be0eec1b4421585b60aca0f5c65b002e08c416f821903d508363ab8bea840b0adc36441eb8292051416081c9002d068613a8214833710a4397419987b602720b3c26702cd062e0758220829737ac62c409981f6062a045cf4b1d7a3b22010c42f00a50076003836e802f005c16987f6802f007425884bd002e196c01085d1041a197434e8c968043008414287e48043005c04c80070a2e1f9200ec017053a052c0a2801d004209ec17386430445008600b829d0cb6052c0a28279044203ac433401d802e0a7432d802101160664132801c83331fc40a58145044608842ca80d11e461eca045c017004209ec0cd87e6804309dc7b6401d8fde19743f984b7097a184c3f485df003a022c641401d8fd212f432e84b70c261fcc2ef82e51931005e0a4814b002e0b040f54017802e052400e814b05c2008200bc1a10a6e081440f853f100a207c3da8471057a1fec14d814505c6005c40a8dcd0436202c3ab84730f360dbc1e0881108f6124a04cc147028a0662010c2b30aa6005e00b8021013108160a4814b03d708cc15941a18052370c0d087e5028e05141f841a18fca06841708f6c834308e415e82b5034202fc10241a1802e008404c81a1028e052c0a284bb022604640f5824187a600f20f5c147028a000466b8cd9199e07ac6664239856a0f04102c81f102a02f43e841eb840a07aa119c017003a008404c8552846305240a582bf15622abc1594229861e101210ec529035d086e6d28dbb0572205c7ad4219802e008404c81df0ac5085608384ca841b206c3fd859d103d081e306800883c3375c36241d98c12032a0dfc07702b6068a0cec5cb19e1059e0bd8d8482cb2ca458e8ca30176331a042c0931169019e0428b8705a606c415e82a9033a019c110410f885e0c9a042c19b05a606c415e8dc31b62059408782d3057a0b9c0ce8165038a089c33681b11c4a136c0cd8db11cea02147938b5f012e3eac0b38acb0a9e1a742598abf18a236cc00483150c2d059e26d82d3057a0b9c33686430a9e31442598abe810b02140e2822709b619b40d8852b174a21a4460410f8db2059c022810e82cb066c56582d31b6206c415e8db9039205940df8f4501523ee205bc0b70ead074e2a6869c838719c41af41bf857a06c40e482d30336345426f8e251b8617a43d7806506bd06760d8819b057a0b4c0ce8eef170e0aca0cec19b05a606c415e819d0db2085415980679706019c03681e0833b066c29b802915960b4c0d8819d0956152c75181e1037e006476741bf833a134c08c8c50833b0b4c0cd8537005236c415e8dc30086043a0cdc2d3057a0b9c155865b0cbe0abc330802d000e088c110819b0a5e072426d819d0b9e0e54321854f071e3f120cec2bd055600b4169822305ce196c32e85c50d39066e15582bd005a088c2ca82210cb6197416982e70d3a18642e1819b005a198432f81a51eda05fc25f419b81a2196c4d48f23111506660d287e480330064008809a8317109c75a417983223e020b9c1b9193905b621483cf0929055e2b687ae80d701ac33c413d88f6014a095c6090c0612fa08ec47d08c21ab4234411b884a0f6c247878307ed045e0d881e11b821af40e44111899a0dc2065c4890cf902ce6dd8da51e2636d4334409d88d6036c24640818ace2d2203fc1bf03860aca03ac48b1c9d01c616381d90b7637cc2a184be80d713f41bc8df280bf14ac27f84be80b71b040d7405582aa0a2c5bf405388c21242028cf1301021e5a025c47f0dba123a020c04100c20d141918e4506de0c3a01ac03f02d900ae232847d0ae9001e00380530096051c0cd84e100a200d408d802d05560a74111850900561944562811d08aa1cb4227810d084500ae01a8053000e012c0a3819b09c2046c01682ab053a088c26e872d00a200ac02d8ac48057032c0a3819b09c2137402f80550ee23a840158be1040e2f52015c11d005601ac103811916e901ae08e811916b100ae015861480ab051c0cd84c10a1a13a402a82070afa309a02fc02d0afa2fea02dc601077230ec5094007806a001c2bc8c6d0756))))) (q (q (q (ReplayFast.packedGroup 6 0x1cac29b83c110aa3aac42e40cb83d600f423380cb08d60a3423f84910eae36ec09882910681032e1f9830b07ba11d4120811109120e1c78782330cea16d402f80cb03b20c8a119c489052a0a6c33b8f0d04650e1e24483dd08ea196c2508df30b8e0a5414d82330a6219da088c30b048211d41f9803d08fe14241c3886d0862213c20080d11e12215476c803d0a6e0442200c1eb0a12028441e82b708ea00f4233812305d20bb4175812f0da21b3c6268bcf080235021c3c07906150906284869b04821a5c436424187e60c2c1c38475007a11fc218823108ea14240f5803d08ce213c12084930eae36ec09780d11e121b2442a438788ea14240f582b70d2e067441e430b83d600f4233830b09460e1c146841489470c2c0f5803d08ce0a4420ac41508d50e1e1858387082b1a6c34b84a2870f07ac01e846708fe12443ab8dbb02620d060588efa861700f40f58467061631dc235430b807a11fc0f5846702460c2c1d48757082a124a185c2e9189a10546328341070e12ec16381df0bb2138418544bb807a203421688008947142401e84ff10d910561f9803d082a08c40a38477062a2a5a20ac509007a21742168315109d0fce01e83f3082a1304251869509761b541e98c64898716fc27d44bb807a11fc0f58467024612961d4850689471424261803c882f36ec283441580f21054284886d0916128a1f9c415007a14240f5846708d612ec1f983e703d600f4233846b08fe12443aa873b082a198c28484a705da129424f8417105617b43c38e7f0b4a133c286886c899f16f463743f383d600f4233846b051a11fc24887571b7604bc39b87550e7610543318509094e0bb4252850f082e20ac2f687871c3a39fc1f98e9310ba2164267884087e707ac01e8467094e0ba4006800505da127c07085a707e5143e28484bb90c612ec42f44fb858a107a20ac03d08fe187420a81eb08ce1304235850f0522241407884910eaa1cec28482ed0d2e218c20b882b0bb613ea287c03d098231da27dc50910ba211427d85eb1079105623a803d08fe14240f584670a1e10ac20b846b0a1a211420a81691079143e284850e882b07ac15b84750a1200f413784150856143e24d8862882b0b44160803d08fe14240f5846708d61244148850d0eaa1d5c4118efb10c636ec0518415026220d40fc808d022e1eba286c69718ed142601e847d03d6119c17682eb1e16141e3ab839a89ff10bc42e44fd8b8a112a03ac2d5091601d41a682b50cf1120e2fe85f3064d0f461ee83d088e307ac09182ed05d611c220ac48305da368c39d81391bfe105227dc1eb05da027227cc35d1ac513b616c86051c590cd61f18ea68647197433b8323052a0cd422e852d1be511b6239846c83d707ac3e344eb80ee1a24039802289d30f546f741eb89d211843e084650f9601e40f587c889d31ec40f587c907a60bb4175812508fe124c3aa86cf0cb2195c3dd87cd0f9615b427441eb83d610c421587bd062a1f0a274c1eb0f1e1f0c21280790f81131e26387d689bb32dc05a8cf882230ba41758463078e04445f544d790d610c418a884a89a32184215886a89971d541cd44c7885e1f7a261c863084a2172260c4c110be10bc42b44c18856109442c44bf8fb210943eb44bd8a9a3702240c14710c111ae17682eb024a11fc3c641eb89021f0c3e381eb08c6118423287bf0f821f2c32d846a89631254388875883d71f1c0f5847d0cb20bb4175878d024a1ec20f5c4810f861f1c17682eb0f9a12243d8812508fe07ac25887cb096f1a5c63b878c89631f3424087c3091207ac3e387b108fe12c20f5c7c708be11940f587ca89031ec425b87c708f6049425e87cd09021e4a25ec125096e1f1c23d82ed05d612443c687550cae1cec3e5882b0d2e176c3f644bb8d2a31da25bc7c707a60bb425b882b0e7a1d6424a44b78f8e11843e084650f9601e43e4845f0bba126c3e644b18cae0bb417581250f19052e232814b0e35128e23a81ea8937122c0f5448d878e1f72240c2ed05d6196424086ce88df142c319437385d20bac049846f06e511c678984710ed111ae235836e88db0d745f983dd0252049c190832f00460c1c202446b824e04a41748c3706420c1c011444588222e4204ec59f01390e3e6dd8ed285fb0c041c78595195a111429b82fd1ca111662ca866b0a6e32b2228c12505da0bac21f86e50271105e17680fb082e1cfc3728d3c889f178416580fb0dc1112615e8e70888f140c02042af855e21da21ac37b07f737b410243f182b23dfa1e2c46d0c3d0ea617582ed0d950e5e16b8ee8872b0aec5bf438f88e63c8c1fc80d10f423e443af4387870e255a1c4c495092611f423f8995085e260a1bdc4630c3d005e16a82c108ee005a1bcc5110a1e13ec27a89af06be2672035c4f70c7e146200bc01700d507ae00b81ea8463005c1184233802e08ca040c017010104ae00b812a80bf005c02f4071802e01c21bbc0170de500e600b803886e3005c4e64363802e23321abc0170b59095e00b82568187005c0614351802e19ea1a7c0170bd108de00b823684b7005c12d434d802e17da1a2c0170da50cde00b8dd6866b005c723424b802e092a199c01718a90cc600b8f30865f005c700432b802e3c12194c0171c990c9e00b84be8047005c01143238546114433b431b9b8e321a17fc15d1875) (q (ReplayFast.packedGroup 6 0xb2c70a825d03de36843d58171047903f617282df00aa1a6c34b8aa7165a085c45f846705e2250c116839b001f119c3aa87571b4636ec22880a7014a20a45568a6f1f82310c06280fd01ae003a178caa7165a12c210bc4a503b615345538b2d1f46085c4a188bf08ce12c41e9849305e21d547a489f88963132c253c7a515522ab470a8a7e894b2a9c596834d029a250c24988bf152a1d543ab87a51b7608145548aad14de38543548a7e84571d543ab87a51b7608141158ad4894722fc0498a94894305646dc81cd0cda3aba106c2d50419127e4c58963130d123667080b119f911467a58aac85e312543aa8f4915590bae0bd827310590a46199864e8497118c21682f1091e13341ba4241885e2922115cad11c2a2af2108c24b0d19083e1a281e6801f08ac007414d88ce118c47540f78a92150c193405580aa295c02a8b371556030c56982d3057e0f4c4f9828304762624480829108fe119c15b84930eaa1d5c6d18dbb02c604c457a80b1059604ea02ac0f700aa294a09ac3f314b103de02a8a07026a0f4c07b4135915a3d0449780bf14b1015602a88fd154e030c56781b105a60aec15f89f1130a20bc0c08b391626197409a8bf11ba22cd46de859d0f3e1e8438086b30f2e02346f287ff03921514159814d064e07b4028821104ba2bc202ac20f01860afc02a845107a60902107c2bf117e250c4da80bf155a04d410782ea817f11fc23282cf15f61e5c05f80b10d691206123858f1c050f1616e8ded078911c615b813087531a6449842ed8a6e3d1a174c307081103de07b847f125d03de232892f092622b43ab82bb14aa36ec6d2866903d61c6c4078f130b2a2864068844b144e0b2c1a480f301ee00140aa424188ca09045cf87570926125423f897b0752261a120c465110224241204055857e11941e982ed00aa2e7c1748757113101561e9888111d611fc29f80550146055a235c6c106151166181830a88a3119414382bf053a1a645968415087f2e7c28344159102099c48142ed88ca1054176882f05d11056475888112060f245c244019b762caa1f9ca550bbe289a1c3c8ff14be240a107c3d308ca0e1c23f84930eae36942cc8159041d0e1e4c383870eae12544bd83a9886204444b543879b4a16646de815912a9069e0ac81a70c86089a1b9cb19162a177c573436d947e024c456434d87a63d7a028c65f1c6900160028050868300144fa400f800a003a198c0050d3d002e002800a8647001437c430b800a1bea181c0050d490bb60c08b1885d7060454a42e9830225c216cc0bf1995090612088fe85370ae412f429588b219a2148c901167a0a36233826787a62e12120c71b119508ce5cf875683af07c45dc416382f6075c0518162841f083c55442318c6a1d52107c71b14dd083624586790be20d320f5ce2f1bd600820ecc27b00cd04e620681ed0b1903860f88267041d032e34d8930818709e403340318dbe1ea45c88fc1002f176c006c0f10bd50016061803d03d604e400287e1001a00c424480170faa123424a80cb0ead00c60068139000a030c3f081eb007a119c09182ed05d61f6423d84b6801b001406187e1027200f4006814700f212fa006c00501861f8409c803d0fbe131c215847504621f62002c03d03d6119c17682eb0cae048c002878d08f604e406187d9028e1f7c006803d05d2142c1e684b10675001600280c3007a04e40a387df0862003618a87d2800b001406187d8800b07ac15d8657027200f42338123094e003400282ed093e0bac23d842b084a10a4238843f0d9a0ea406886db0f421d5c3cb83f90cd6124c046859507820db40ec82870d3219543278031041203842d586a70f01076642c88511f62212209cc0c30a121f8a088c3d505f9032e38783728187032c0f5803d08ce030c235865705223bec05181111042055c41940c3807a11fc0f584670246030c32b84a48187030c08880cb007a216c2178425090221aa061c0cb007a076432b80c310c2135c06584810221030e0ec828d0cae032c01e847f03d6119c214884b01861b7c6d18dbb0eaa04c40978493011a03441e08fb10465030e0ec8657019600f4214884b081e1344148811108fe0ba409c8d3d01e2104442182d904ea17ec1298c490606030a0ecc111019600f423f81eb08ce048c17682eb087e1b3437287a1041a07642ca83f90482103c69e84d1108617ec2e085b10185090606581eb02460bac176803d08ce11fc36687a1041a07642ca83f910c20f741d4875702221204435843110963acc119420d83d6048c01e847f08ce0bac176843f0db6032c0688471188603ac41d41d983d600f4233847f05d60bb4091843f0dca044432e80cb0812076414582b70576114441d80f10896210c69e886104f212243be81211eca018419884e5088d076620481eb02460bac176803d08ce11fc36687a10196076429b8b47041a214c18084af10960f742148860841b07ac091803d08ce11fc1d4820c83b307ac01e846708fe0bac1768123087e1b6c098808d15ee0ea43ab849307821b343d080cb1c6607645a3823397d6214a0ecc1eb007a119c23f82eb05da048c21f86db026202341d4875709260db44128de5100d0446065803d08fe14240f5846702460bb4175886f0cae0aec238843f0d9a0ea406886db0f421d5c09883f90cd6124c0468f730b2a) (ReplayFast.packedGroup 6 0x76414280070d360afc05681330a2a1a2c0438c3a82673efc741809b0566007c6f186be815b0b4c0d882bf1bca137c043c18d0a9d01b61428007057e021c036813300ba006c7358f9b015a3a3c26f8db903921514094819f0322120c0d086511bc60b7c159413380da021c03b8073061604cc31f8c0a8267069c0368077010e01cc185869b028e046408083e5019e07dc4c68127000e1874207848706ba302c23683cb1dce18ec1c681c70ab20f4c01bc8f9038a07540998ced19f233fc67e832d098a00da0eac8f9129614ec49d413388fe04cc24980c70eae231c5528fcf14ed07166908d231a3a0fac1c841a780da04640368077010e01cc185810107ca0afc06782a703f6073c084c31f082901b60438285000e1a6c03680a30026121c23681090c8618fc28a851109f60c440d384b7035703c41e988f9136e25244a088751b9a24e2084c01300360a1415f8c51035606a4077806503aa048435c82df06e60aca036c087050a051c15f806d0c7e042404b8c0b037b0c8418541098a22145431f8643094e0984605832706420f8c2c981f906160ee40df406d850a001c15f81ab03523efc0848095037a041409082df021a01b4185410d824e1bba084c285035605740d48c51000e1a6c15f87ff05be0dbc08483b8810f1a6c15f81c50a2a021c0cf810d0dae381c0e6410d838a021c0cf851507ae1a6c0a382bf00ee13547434087838a145431f8643050a001c34d82bf010e39e400984870ffe0c3c16f81a7021a0d2c3be410d8026006c23c80ef021a04820d3c1591d5e36e2086c4870026041c0868f89020a0ee40d38365077a1172043c1c50c7e190c1eb828502ca08a41ee80870242127c02183b30805021e11483d702ca071428a8643000e04340438393081108a61eb8165038a18fc3218285000e1a6c0a38479010e048422680431db6007c24383bf01de00cc13f408785be059400c8285057e041c08683b9034e068c0df86b9037a026c1de80871dc5071634d8007057e071473c801b0ffe08a47358db90392073c26f81910a9e068425c81fd05be3cf2114c7ff00360a147df82bf18a206a40ea82df05560aca0e2c2851f7e0f5c0e282f10232044c11486010c762b5c7bf422987ba194424f85c104510bc616f83d7038a0a1415f811905e20564457822103e20ee2178c3d7038a0afc14281131f7e01cc003869b028e14247418a29003e06cc15982f10ca212d426d85228a131424255815d09be3ecc1538f2a8a1312d424181b509c912d6328844d0bae12d475b8944838b0a147df8007057e31440d581a902ca07145be81bd01360b7c159801f05570dcc09080ef05560ee21b9c1070e420dca283c9b3137611a44d6436b8e6a0daa27fc4ff194e02ec66544ff816a02c465044e589be073c26ac0330a9e12e412d44b18c9e194c26a84e4872312c41c8894089f70c8474744e58ca60c5418f851c89bf073c26f81c889c3193c329844d0b123dc226bc0510829129e75b856f082a129a22ac34f06bd0ef622a83bd0565094e23284631535042630086510bae0c842c3810904a509161f183bd1e7a0c9a084c1091cfa0912013c2bb004d134618f84ca804f1ea401387ac899f18cc11a8638833b11d40ce44cd89760d12265c0f716ad130634384c0887b10f4010437188ee0dc2263c4c7085a10c447b44c791c210bc47144c184c204aa1a9ce23085e0d4a1cec097073912fe56f8b331d26243a223cadd16623a4c4864231858e110c1f18675046237ca19cc4d90a310c260228e848007000c6c6832d067235dc65f8447023e0ad20e8c09706ba0b1c2a681db08ee379c7b0830903a2175415685888977049c7db44b7893e108c77b83e3082912c6577834913050c2e18580950045129e0da81ce842b19740d88214894b0f5c1e98d86894711fc3a5449f888634aa228c535064d10562a58545064d0c2e185802287ef02e40588ce2870f166c1fb43739bc619421a6c36f09f2001a185ce7d06c10bc63008690847b368c3d286710115053608386aa820b04140a642318a921752116c5e50615085e23483d31bf508360fb81ac83df06c40e4417187ba11cc5b7414d8202008a09ac2d10d41003e033805503be0534160800f026a07bc10682d3053a030c1378170841b05341a68b2d09261d5c6dd8755152a129c10282d114de0994252413580ce174c03382d5051e26d2007c06700aa0b04333806700aa077c0a6813503de2cb41a68943050e0834556822d05a2124c3aa86a9001d08360ef834d029a2a542518aad14fe114c1a48435046a29bc66f85ef0b7e071448f41ef882a22fa09ac06700aa03f62dd820c80cf019c529806700aa1a6c34b88ad01fa09bc1e98b2d08ce124c52c8a07046224ba07ec46707a604d452c8453125d019e02a869b0d2e0b7c17280fd0362019c0f78acf130a2ce459a88fd056e1c0c38b86d115e208143ed88f5162507be03381b10d361a5c160817103de085c2a681db11ea1d8c5b9868904571c8c0818376842f119c596834d09261d543ab8dbb042e18d44aa843512e1085e58c820515a907be0d886971102240c20a87db11ea05320b8cb2d036205c423381ef0a9a3704046839b08ce1d543ab87a51b76127c0988703056e2b520f7c467165a0d34249875504561e944b8837317222c620b8c88111fe235c48183871196))) (q (q (ReplayFast.packedGroup 6 0x1df41eb8e89008600fc149404385be0afc030831f062a021c02f40418002000c0208043047e1a7432d846c8087010400182e50002010c3ff834c8087025c04a810502420cbc18e801e808300040018041062a0f5c0b2823f0d3a11d40218e8308ea001c3ba8bf280870f7402380430809010618a82e500060f5c0208164800302040388001020e01dc0364001862a01c4040800105ca000c003835d090e041c09080bf0d3a11dc2a684bb14b60c2c0778159181102fe24383ab0f2901c605f807b017e020400082df057e001c03b807302260464185812707ca121c1ae845d063e0e2c1c68070817f0c541728003003d020618a83d70001007e1dc801e8083006418f804080db01cc0364071839a073c0ac815d054e39f412280ce8083381402c401f88660162000c2df05ca000c15f8487062a0c7c190800106ba080c00f8041020e01dc036c11905c60c2a020ce89008200ec18583e51dd9010674480070ffe01c41278041022612da00fc00702ca016404b83b9061607dc25d8c3308ee1a72000c01f090e0b7c1728003057e0c7c00081c70ef60efc1b28a2900be1e5434e84a100da065c07b860703c101b60e683fd02ba0be42c385d480bf1dec190831f0772017c24383bf06ca116c127851904b60694036802d03f6008a02fc321063e121c03881cd039e10840ad82a71f8639f2000c321063e0f4c003801f090e0b7c1728003057e021c05f808d00760c34741811911d2026c0d9844900a2020400081cb0a6e065c02f80f709a6357c0648d811ab62fbc68540c9834e131c5a88b2e810300d40ae87470102357c1c487571b76230c09882b714e502fe1728003057e02fc295856f0d2e153c26f82a7186502fe0e681cf02ba0be415381b5064e246c394408785be0afc744808700e200ec5be811301363a1c21181b302b20ef2038c7ff00e1021e127852b0a9e1a5c2b74071839a073c0ac815b02ba39f41228eec803f0c540b2848705ca000c00f83bf063e1ddc02c8d61077101660d483390345007e243800305ca0164003816505be0afc1dc8107003e04840e0876500860434386401f857e041c09080431db63a1c00f815901dd01660d481a309b22b8a01fc3651451000e15f803f0cce000a019cde50612072a001c03f050e00cc00183150341000e019803f057e0a1c17382a1000616ec0ef81470a2e14441eb83d300e2016473c81cf0a8619cc241864e80b301c42dd81c71d6e017c2658917006a1c9a019c00300f200fc0ef85bb057e0a1c17382a10626172430e840f0ca6195439a85fd0b7e03dc2d481cf062a006473c83d707a638140198421023201646c08d5b1aa2348408a8d0a80b336346bb8d5300b23402019c165035200647464003862a00fc143800307ae00cc0a380be80670afc17382a505460dbc15085c902a200cc28a83ad06420eac18582610906302a019c65307e20752001c03f057e0a1c17382a505420a7c043831f08da090c00181a10962071432a8735056a0d5c2d4852b04b5000e01f82bf050e0b9c152808708da0f4c14f824305920a8c15085c90066028c73c81c9000600d43714003877225cc329842107a6129478e80030946257a019c03f057e0a1c17382a5090e021c236829f04860c7c16482a3054217240a384e5003238140df809b06ca0efc2ac8033122e03244b9840f0ca610841e984a51e3a000c06385f8810f00fc15f828705ce0a8404381090342194c32a87350bfa105448b81cf0b52011410f8095131a0414011806102410426043803f057e0a1c17382a1032a3cdc0ac81090db1065601f82bf050e065400d80a305ce0a840438151090e17240ea80ef0a2a144443483111d1e3e6c3ae8415088617cc0d58422832b0afc01f8287010e17240a383a31b123adc02f891702b20754064c03507a61c9a043c03f057e0a1c17382a505460a8414f85c9028e11e406480871cf2004c00d84df039236e4077836b006a2d04090408789ca065479b81590db23cec04341958032121c0ea85111c0a06fc04d836508ba10740ca84e083ab194c32a836b09c63dfa0e2ce7900263a2a0e1c65f082a13ca0d0c1a10961069e0d383eb07da046468641a79aea04641f78d08834317f4131851c831b0f5420a8dee822f019402e81a880db056c0d2404989520c9a01fc315057e01b408b82d3050e00fc0c681a1036218040838c0b02420d140218048834301b408b82bf05a600fc0c6819f8776070a01fc1b116c601f401f8f8c831b1ebc1d58369050e0b4c0b2818d0c02041c6058f6b0242010c386418d8ce20da2012c6df1b4636ec6d28755004904ce4898ab30945045e0a3869b00da02fe489888d137602fc4de410188da0e8c6c48eb700c2391402f839d00f9032644689bb137a0f144d840878066096a036c007057e01b40d882d3010e03246e88101012e0254082834507ca121c2548423069e09842414101857e37446f281ef0a8a056c2418c0b0689032616981d903620a1434d82bf015a006474280151f7e06fc1bb851502f614dc2a78029097207f431740ad85a606c415f8de50ffe07bc26f854f056612e4295876306be07f4064819102020482043c2d303620a1400382bf0f5e0da4280817d010e02b404b80950616041408684a90242105417c8c3a815b06c40f7811706c2056c2548022810f06c45b9836905a6) (ReplayFast.packedGroup 6 0x12060c47d0da236ec36d87a50eae1e8c7648573092502fe13581d681730b540b1876080e706dc03940b5854e0a6411240ad96ce24ea054cb6710f1026e5b38966810f1a6c282408184ee1d8203ecb93064d01de0bd8eeb04a203c420d817680e70b5c738407188fa0e0c33f40339bda00ca036c5bf04f6193a030c35d031900de23d803680bf0b5c175405d81d20ba202cc4250279003e000800e808f06c45b9404385ae059a01bc461023500d61a281888067119c247401f85ea0bcc22c401b805201b45c340039b4a000a00cc2bb03d5000e740840080030064001801b00020afc09a819e8037000400182bf06d2006409a86708033000c00082bf0475000e00f801b00060c547cb4003862a000400c801f0036001c01a83c108da000c15f81df023e0b9c16a8032806b0afc08f82e705aa040200dc315006a0064003846d0006007c00081df07a6121c29089af0066006c16a8677075e363201ac001003213fc0308bb706fa0e34243805c806723e41c487571b4a017c4dc401f803200041ae82bf05060b9c1518487054a389c16a82c9003e028c52581df00060f4c47c8032803f006418a82bf0002292c001832107720a0c173801f037e0a7c08981191dba0c2a019c38909461d544a3894b167624ea00cc00100323b1c0198035014600da01ac00100320a4c1b280351452057c030403582be010a019c001051e0a8414182bf081e011c73c81c91b7200cc089811900f600d40c883d707a6354c6928d8d1e3a077468740338002011c73c831507ae00ca023c001051e0a7c00c80470226046403980771dba008c1b28292808f00640008061074a0a4a01fc713067d00ee5a1804a806f0f4c02c813280330eec00c403387a61b8a00cc001057e00cc17382d5003213d40018d891d5100ce00c800305060c542904019857e000409a8033006e0eac00080430076006418a807c806f00041d58060806700041418fbf007e121c2ac8003081e362475b8779008e22bc019807b0232044c1eb83d3061e1df42118d650462173c01b40478a0234ec7028019010100fe00082bf05aa0b9c141811f04f20eac000848705aa19e4301865d00e20afc18a816507a60c8421b803f110607f41598e7d008e26bc19684dc81030afc0e782a1051d01be168805080c31c9c06080b9194d010e1fb82d900dd010605380a5060500ce14181a88003000c00080330082030c16982bf00860d7c13081b1090e012447a869d0f2a0962024c1b11ba205440bf80490689010e00180010066010406181b1057e010c34e865b08ee23d40a88487076a1332021c56d000101063d783690a02070c06181b1090e055c1ae846d0d3a074423b88f5097605f4185403380020b4c0d88003057e01c4020826f020e01440218061006603dc103869c80c3000402081b116e60da41378107008601c415f82d300a2030c00181570d3a196c07b82470b52127c1fe404180020104019808100e2000c34e865b0cde0afc06181b105a60ef406f404180020b4c0d880710006020434e87af057e030c1de80611c1e0102030c4870cb619bc1d8845c8083000416981b100e20afc06183bd0006020434e8487010e00647dc87af0aca06b41b485010ab20b940e582ff008a05e415483270136162c2c7836507fa018422f83d3008200fc1c487550eae36ec05684470e0602a2056c6270c5a363a054c3890eae36ec223853b12cd021e32d87af06d214040d882bf1bca0724337817908ba0e9c0b240818002020403882bf042a1a5c32e82e501863a4400480a90d22005404d80ac8103055c0004043830e010a019c1b1057e00ca038c0290ffe01b629b8b7c80c3196c23a8bf280bf22344dd8e2313650166231822280030c5400080590146017c1e0806d0d2e0182036c0030d3a0b9402c805f075e0f04000800700061bb41eb85db0c0618242608415135e26e400d8431092a1d5c3ac8da50d5e18cc2ca846d1f0e141a030c0650265017e1e98001000614844d789b90862006c6c040598002016402f83d70006018434e8649073d01860008059000e017c1eb846d078204641728003057e1a5c4d989b9085e12543ab8da50a0e19244838f7480bf000402c800300c201f401d83d3091a26e421889ae80b3121c00380010006017c34e805907ae0d741cf847700bb12ec02e406588ce0524438405f8002000c34b805907ae001c23683c1137226cc21784950eae3694283898d15f2017604b81bc80b30f4c17280410002000c290803f137218c4441404199e602d4659403f997a02d467f401b8a1626e2009c46508ce2312000c2e500060afc16f80010026017403d8113003639ac7cd8e8f000e1ffc6dc81c9032201040288255007e183c07b869c80830ef402040438c1e0952009c00105ca000c00982bf008608fc7c783210d3a181c30780f71f35010e18a801e802700041728003057e004c18a801f020e01647cd8e8f0a9a017c34e4013862a000417280031cf2006c0098043003d016603281170c16016202fc4870f2a30cc2b082a703f2137c12b4043820e048401f80ef09421a72020c48708460c843488e52807f121c1dd87948003010403d8007007e0104000807700e60c2c093836e807f010403d803f0082000400183dd047e01dc08c869d08ea101420385c7061d00fe00182e500020104243807b0226)) (q (ReplayFast.packedGroup 6 0x29ac5f587551b46005c53a8181116d005e0018939006e34f4533840b002d009e00183d3006e009c00b893908fe049445b846709261d5c31e8a750cae00ec36583d907b629b423980b28077000c49c847f07a6009c45b846709261d5c00b863d14ea36ec3cb808f072a14e415d8657006e1d546d18d3d14ce0b441b38287024a3f4453b82cf00b6046a01bc00f004d00be6dd8004804f000c4fe4017800629cc49c847f13fa003c21588b708ce31643aa87570eb6368c3d28dbb1b4a1c4c69e8a6704de321c53b84f114ea0f4c65281810f2e3c4c7118b470b2a29ac04680d114da14dc79f8c5d05de29a428580bb067d000e001809900ae00ec01b8465004e0af40078017005e00fc018c0bf006100fe15d86631f260b3c23e846502ce29f41e980c1073217146828493072a031c0aa879705de29e43ad8571015e10a401f402f85760b3c092847d08ca195c21283db00b23bec56d89c700561e343ab84ef0bc6149c0418dbb02820b7429e846a802f003c15e802f002e22f40f88242805f3e4c1678425005d015e01d8037004e11f423282bd001e0f4c24987550eae1e945b3893b017e21d201dc037004e252c23f8465001e0f4c24987550312368c69e8a86806f009c01b84670076015c007806d07a60b3c23e8f930632124c2ed87551b463f0407885eb150a01e453e406d801e10941678f93120a271c07885db0bd62a1434d806c80af11f44a4869b0bde05942dd81010a8624fc5f5894301fa1d547cf893a807700dc233802712962ae434d85ef00f205942dd81010a862a9454e8aad01fa0f242128a8701f600ea01bc027118e21d402b800f084a11841678f93005f24144e380f10bb617ac45c4027806e248c01388a108fe198c2328a0f140a0f141e980eb1406124c27e817102e60152013c8a108fe009c5078ec9172213bc16782bb08ca1fd41e980c10ab6124c25180bd0f2e3c4c0c4853d005e03544ff8041045900de0508923015a0a04506846708fe1a6c2f785bf02ca14dc04f83d3141e280c2298f1b0bb600dc671864d068e2802056c8c5118e015c34d816508c222ec1e384530bb601b204cc0990005028650680791409026634c83fe80af231403c88bc806f0f0c1254017918e3e4c45c400d86f21942001c0170006251c13c82bd006e2a844618a0b001e11fc232800d0336124c54683c107920bf454c403784f20af4505800f1186109423f8053001b1d543ab8da3177234f40f88a828007005c01b8057001a003c2328c590eae09e415e800301d6003c2328c590eaa368c69e88b90f160564446400d801e119462c87551b4634f43ab800104f20af40068da51c462ee40f88a7c801b119462c87570e6e10ac23f82bd0cc622f40b18099019e0a2c0f880d1120a21940064057802e00dc23f8279057a119402b83e711421fd415d83d309261d543ab8da31b762ee40f889ff05960d24002813a80af28141e98353114100de13c82bd08ca248c0078c590eae000c43a400580ae00140974017815a005c55a80370856003c5064037815a005c13c82bd07a612543aa8da3141a003c69e8a8503e226ec01b8159020a2a8a00bc017030602844618ab708ce11fc1e9845309261d545058da3001e10447e040a1885604fc0ce80670141060e34b80a1027e2a84212800f141504fe215842f001e281204cc099117d005e09f819103062aa44618ab71f26119c16789c71506005c4824183832204fc23f8279032a119c24887551b461e940c1800f1a7a321c0c68a8707a607c401b89bc830711fc23384910eaa368c5078183031d065645f8219118d063e5038d3d13fd04fe0ce818b08fe09e424887551b46064409f8ab7059e271c7e085db01e217ac1dc8a831e9e29c209fc19d031611fc24887551b46000450782cf1e06271c7e085db01e217ac4ff40ad9292063c0ca894308f621d4233894704f231643aa87570f4a1cec6dd8191129604f405682c9051605a4097894101a2106422580f10b6e17ac09f8fa0832b06744a0846110ea251c0c8894b08fa3c0c010893b0eaa1d5c3ac81070f4a36ec35785eb0bb61a0c2af828b025e034422585950af218ca0c8c27909e1063e4a38949085610bc4a1819d1281063654381691549062e23384611179026645e8099117106263ab875504f60af416881f1017e3d24463418385a21aa20bcc0fb069105de2328461154505ce3aa87a516ce27fa0b3c25308f60f4c24987550eae1e946dd816716ce29ec16e8a8482cf2ae40c08a9c82cb11dc0434163918607ac45e415f8b2207f20aec3f91145056e3ab805882a311941e98395092614dc3ab838f1e8d053e0b0897c82931e5c5a3808d05d904f6215813c80e310ac2ee8070827b17744e3413588ce118c4774133949a10b451b411f8bea3f2a01bc159058608845e080d10b2a00da08dcf291e91005607f89a480230054008810a819311d4064411784e6060c0c740e583ee039474b411584ca07c4545851b1dae13dc14441138bfe1212086c2db0d2a29740868351052e044c11b8173064d044e34a85af1c8504362598569042104262a38370820b07c40c540fd8b7e09d414840e78d2a03f2071c0e301ce008a080cf3709a103be0a7802281d30f6c213809c81bf167415c831a819f0f6c1c340b3857602ca064c2c707fa3e8c2d440c583620b5c1064005818a) (ReplayFast.packedGroup 6 0x2061408da31a7a29647a7869b02ca027c1b68cde80e70014025803f08fe119c2488755010e1a6c0b2809f088611046748bf5010a291a025c47f08ce12443aa873b000a01cc025808103e209a416b8f4914a22964021c04300210206049827905a60044040806700ca0134517404b800a01cc23f846709221d54056808b01261d6435787571b760b1413c82d30022027c0328a2f148e0b2c1e38085183e012c06880b119ce06442858315147502c611a8cda815b07c413482d7006a3d244d5408b88fe119c24887550116024e53182790125022e13c847f08ce12443aa808b145e024e16980650021022e23f846709221d6435787551b460b141658f030276241405182d3062a28ec28584cf0b2a022c0c880d1016204b2045c109058a0cd4124831f047239d2039c057000901b6169838480d30a04162865b00e6130a032c7a51b461c0c04581b7037205fc0be832b01c602d2006cf370b7e0b1408482490a820c9c241800c80af1a5c005403f85b61a5414085bf1e5e043409f84410cee0bec32a4019857636ec6d28f79025d002e0408010800b00fc23f88f9000a12443aa8da300320a040058057116a0b3c4e38adb1e963f042ed8559014603c435588a501f63d3c02a898d14e20c8415e82d301de19c202bc47f09221d546d1814700aa34f46d688a4801700fc23f88f9000a12443ab875500320a0402b800b00aa01940f882bd05a602fc7a48a6480cb11fc24887551b4634f43ab8da5019e28bc51680930cb20f4c1ca83f905761324041400b80ae00fc23f88f9000a12443aa8da300320a0430e840f1e6e019415e82d3001629942898f4b0ab2028c18f832103ce3c1c153823901c63ed2005c47f09221d5c6d28dbb0eaa368c32b83f9168e0aec3cb8bb90992024404781ed00d228bc51282cf138e2b6c7a58fc10b2e029c005406988fe12443ab8755024a0b2c4828efb0282103407980410439015e0028f4100310016085803f11f200144558425085a22b4018c315114d00167a0800500aa10945288a4f1f2600c4512400583fe0014527842d062a28e2002c47f05760f4c24987550eae368c6dd8da51e260fe41f7880914a23f040028f4a807f015c01f892d084a0c5449740658c02053202bc87300da23e449a82bb057a24b43e7818107a612543ab8dbb1b4a02fc3cb8f1300ca19ac493808f07d213242cb85391222041449b82cd15b615742358f0a806b05ec0a1401991f201b423f84910eae36943aa8da300220b4c15e827d003222cc45588b10b36199471785370516241477d80f101462e4c0dd88a5015a34f4004856d00aa04ac0f28e211e0e058415380e30441006647c806d08fe12443ab8da51b761d543d28da305a60af4008827d025201544c6801914c20aec5dc87971e260fe433582a703ea023406885950a6e2e8c1138b93006a0584193401991f201b423f84910eae3694008812100320384781806900ad048603688f908fe12443aa8da30f4a1d5c6d2812900aa263400882d3057a09f409082cb1df6028c2b681e501df388478382a701dd009e23f84910eae049432b82bb03d60504013412988fe004415e827d1a7a048400c80e1190e28aa090c47f017201a4516406d925a21cc49a806d1265010e0f8804302e22eb2083c121020e2952090c42b04810466455842f1161045623284671165042e083805501330c54099842f0131041e212842b149903062368054811301040d74069944a22947118a2a8023004415e827905a6046476182a703e23e143388f2480cb0fe4439401184f20042026c2cb01f6113c21c8904802301a432d82bd01120044075807307a601940ca838880230194034808902420134008819d032e030407883d307120d243aa823d13a1030648c842f12390136090865b057a0b5c0f88169083e1e2c0838fb51bee16dc026811516960d54060832b0f120eb45c98693173103060c38503051101a615e808905a604a2008c2bd002205ac14f81f300d101ce0f8853300e6038a044c19f011215b41b18eba8113067c15e82db024215b4004824d0182078c15382ad1f6a05ac044801080d30044085816b10d201a4117419f83e214cc15e865d00e6038c7da878b00121ae471d41979242268402981958eaa1e944d389ab1c2a266a0c8c5db0c66165405a822503ea3eb473d41298d3a0b9a039c12900e5063e5768b6716650636232846712150626230805907b61e120c1c093144505ce56d89c71df6084c4824083824a12443aa8da30eae0b3c56d89c71e963f040a0852509de178c20983230f1a020c363417181e20d0a0b3c1a9113d00c615e803082c705fc193412d88ce3bfc09641598ad218243764109895612b4084415586ba13a2044c2bd05b61974057862f056604ac04486ec829f29043ab413f8d2a2d5a082c699010104063cb8a4e81fb0a9c0a78238819f1d5c6dd87550f4a1e5c5168b6714c90306004824d1de102be15381f5046e078a056c8a511623c0c45a4081857a020202bca6100ae3c0c51640a1914a22c431188aa8033299445a8a630032294204cc431146501b61e98352804f0aec01340258576009202dc08d09f1015e527842f14c100fe496842d125100ee2328467110d00de499842f125900be233846110fd009e23f89051df612440178756803b0074158846c802f000c49c847f004e)))) (q (q (ReplayFast.packedGroup 6 0x11cc24d835d0062066c3ac86af0eb61ac438987571b761d543d28da30852009c1928467000a0f340208d3d0112321c2858a21141e28bc238808d172e01ac29b8de705de0cea035c26f05a6160c2ac89ab05ce13ac788806b072d02266d18d3d0062119c0918005143a20645318a2b056e310c23880d30cb20b3c2898f4b04de0b4406b808f0236156c0444041924a24dc4998c430bba142c020846e812724940498934804f0014006803108ce01e41438325000e11b402a842903361d5c0138da51b761d5402c8473079a036c15d8669016616541ec814905de02b206dcda31a7a119c0028a1f103a28b453282b7188611c41688f490cb2144c06b80d3011e07b42ad804c804f36946dd8473124a24d406d80b302a6009c69840db924a205c49a401988ce001450e8019144103565308c8714c9013e002804f1441010610486368063001443988a308fe035408a88b3008222c40a58edf115a1e8438c8491086200c2020c00d01aa010400ec01d00a90106006828701aa04544598059116a001445182b910e60d9c06d88a707aa0554020829481b700341438059116a001445182b90cae21cc23f842901b300ac29e808281ab003443984730cb601e445883d3093611b445a81e91159028662e8eb307be1742042c8c30b4622fa03ac1490165016634c8074808314dc042402782de052200cc431059e009a006c019125a11fc0028a1707a601040068a4f09260ae405e87550eae14e44558a17149e369438d8a4d057219a46dd8a050cae2024080812f0122023c0698201009a3d04528404d9b4604941678f4b01121032020c2c100320f4c496847f000a285c4558467056e124c50287550eae36ec097813101a6035c04780db149a0104528869704762682020c7a51b46006450282d3125a04944048659059e3d2c7648e150082156c51281af027100de1e48efc806b22b421a8a3e804b013445a4019803200dc23f8461004a00d424887571b7636947498469111622cc02c88a107c2028201ac47f08c200d408c4059858211fc23084910eae36ec74988b50d2e228411d888a804b00dc00c847f08c200144518a1d085e0f4c0878017143e03645108f0314220f844cc4019806e016400c847f08c2038c10b88b2803311fc0928461000a228c3fc8a1f0576195c12f802507a6005c24980bd0eae14e46dd8da500321e5c097815d0122023c06a83e90f1a03947a08a2081cb3d2c1ad80a7066102fe15b80be80b300dc02c869b0582038c4508e4b1115038e230847f0069016634d82c10cce005a01bc005124a118443983d31d2600dc6dd89330eae0164249892f08fa051c49b40b59e2202d403b40db8d360b0433340bf88c2036c05f40e19112047444340cf911202a444040bf88fe053c24840b98e061e4a04dc9950136261a05ac5db1dc102c62cf8380815f061c0b940ad88521d6c38987550e7620ac77a833a813f0edc02c409d92fe052c4a9409986660052049c14b1265022e07f80e4810f237423488d4810b1e64039802a8103253c214895480fb119c231887c80e7368c3d2806d888a3f0200ac27502060b5c00a802280d3082431940659e8e37f202bc3fb0925014e53282fd1475013e23d8a650b0a298a026c0051442119c1e9849307f6291a021c07911b900de7498dbb0eae10bc21e809c8053167c0144035882e3a4a014c25d009d004616a83a880171d54347400583fe005c0028043006e21cc005803500aa119c008827d006e001449a8933057610ac62c82bd05a61d5c6dd8da517720b74334866b03e207d449585950a6e249c7b28f0302c224dc0578b9b02c5002e002819d0022002c014869c80972c842158b16806f001401b8043828a2cfc0b0828101d6171405a80ed057a0b4c12181f503e600ba01fc42b009900de01f803708fe04541cd4029808600a42aa403f8eaa368c008827d006e11fc025803f057a02e2025c04b006e0044002803f05b61d5c6d287551b4609f415e802900aa34f451688a507f22ee45a3859503ea14dc7b28b9b02c20c9c0bf80ae8053197407583dd0912010c6fe853700520dfa025c7551b46004413e803708fe0af4005804b01721a72025c0370eae36ec00585550eaa368c0088005007e010c0338d3d145a229416e8a22808709f407582bd02b2010c0258f65044a2bdc0b081f5046e1142025c5cd0b7201f2021c0fd0b7202d201fc69d001500de0028079006b00142e580eb002209f40768bb11eca02d414f81f503e60584017c34f041d00864b4899716ce2622006c46508c2293a002c04b001a24dc002803f00ad0036025892d005e001401082810b7e01a449382cd006e1094216892f001a24ac1e38035063100de0348927059a16fc14089c7006b176c34d864e804311f4025892d005e24cc01b80211e061d54493873b04d200d4021892e806b0b5c01a891080970014036804b020e0264025c47f000a012c455846100a61d546d187a500e60a042df803f00d222d445282cf138e3f045b38f4f0bb603c4456831f064229c43288ecf03262b640324073809600140398057116901ce45888ab08c20b3c4e3813d0142176c0a688ac809700140258069007e11fc23384910eae1c3c3aa8da300e6020451787fd144a289c2f78165059e271c56d8fc11e9603d40c185371446178c2f3855b01f20f4c052801f06e9) (q (ReplayFast.packedGroup 6 0x317417783d9015a24f2032c0070a9a076c7e9859510ea251c2338c590bba10ac3ac86af02aa11bc49e404d8006004c4a54041804e004c02080171292027c4a040418026007c00381db0b2a005c4a0807510e900ce1028888803f004c00b801f127e10d443a401f8006252a009c0270066007c020836700260f4c0f48f93059e196400b847f024a124c18c84a3018e1d543ab80a7014a156c6d18fc108261b3c360835b035e019446288c311720ae414382d1023501060208033003e0f4c0f482cf0cb2005c1b3847f024a001c7e9854d118605542338a8d09260c6425180c708521d543ab80a7014a156c482806508260d6c367404180660f4c1678659002e007c1b3847f024a01040bb84930632128c06387550eae029c052855b1b463f0420986cf06b60134032cdbb056e310c0a08340809b005c462809f117901060c5800707a611fc24987570e6e1d5403981db0b2a07a4207863d00da0212019c0030066003c50740338006007c0198aa500822ae4001801707a6002455b846508fe124c3aa8da31a7a2a1c13882b90eae369433485951b7611cc4638f13016603441ec815118ba0bbc0568a908083000c0208467118d010600f800300662a9400183d308fe124c3aa8da31a7a2a1c3ac86af0eae36ec0018079156e10ac1608017000e15340ed88c702aa16542388a91011a142c4de86330bb6073c0da8117065100ce001801707a611fc23084930eae36ec74988c6803f11fc008801707a6007c32b866308ca0ae402a84930eaa1d5c6d286690cd6168401980730536020a019c01700060a6c54e401f87a6005c008847f00ca007c54a8a9b03d22a6403c8a9311761094019401f802e004421a88bf06f61d546d18fc107a60b3c23184a3018e0c6427785e3082602940538017086a231423182cf027a005c21a801f00f2230a00fc12508c611fc1bd875500e619643c683591b463f0407a87570e6e005c21a88bd0f6e007c1fa804101ba0804105804c80cb005c23f8003153a2fac3ab8dbb040a231a02bc425017d00766dd815a80230004003400988ca0192001c003000e000415f8f41001215b4008835f0036007410a404988f60e6a01cc993173e221201ac1b1057e37945c384d6802306c415f82d50cba122c0ab80090ada02ac1af82610092096401c874d0a961bc2001c017000e0044001869705aa0a3c446401180060044073800680230044013c00f000d00460088003093611d423d846707a6015c044401180061a5c0ef80268007001c0018017000201540a5809f0022230c01a88bc80230afc008800100aa11ec232800d002e027c0a582b9057e0b544a38a99154211cc1e98493017a1d543ab85371b4636ec69e87971506023477b826f01160c1c18281cf054e06d473e83370939000e003800100aa11ec00b8003118a25241e98467011e124c55187550eae1d6c6d18dbb0e2634f41028471150a2a6c7e88ab500b610ac547850b01760cf2019c0331d25023e23d84e681132a640748a9280eb10940cc406d9542005c1ed82e080d70554473406997d62542033cac115760f1c02c406588f6161202cc47d08ce15fa029c47d08ce02e2020c425031100760ba801c8063049c0624025819a057a001c1ff000500761538480801b0f2477e82dc800f00c4003800500a611fc0068beb0eae36ec02c82dd0081003600680070062014c23f801d000a22a45228a1510060aec1e980bd0cae124c29c87550eae36ec6d2847118860fe46de8091011e034406985950402125c204804d050e05bc0128699043501664598205143d014e4398935030224aa020c29b114500d6143805880630f4c00684750936001c020847f004a01e400e800509261d541e88031006a2862018c01d08fe124c3ab8dbb004a001401881e91162081450e4041800a2494439892b086a24da018ca4703d2290a00ec46708c622a2003c00d004e0074020847f004e001c0188467001a0014029806509f20f5404682fd143e105c2384065942628e40a58a371e822802029c04108fe009c003803108ce0034002806509f20f5404682fd00a6287c23886d11b7601cc3c8406588fe119c51d8a391d7e0e6c0028a13056e11fc23383670eaa01cc06c405b8602310c23880d1011a028462e84db00c9013e17e83010782124c3ab8dbb1b4a01d2020c027000e00c40068935022224a2013c007001a11cc32d82c104da11b40138067146a19d46f985b50a820c5c1934027801a11cc24d865b08da2cb4003803108ce00141cd87550eae1e946dd80270082321c510801914750106006803108e6126c03c84670cb611b4596839b0eaa1e943ab8005000e36ec0138da314c601b40444027924a24a400cc05b08e1001e0068325000e00640608019004e0c94003803108ce003423982c104da11b424d8a5500ce24bc52c84310cea37cc1e782cf08a616d42a08a0707e602bc19340198062066c3aa8da3000a009c02080931a7a0d743ac86af0eae36946dd842908ce003423983cd0032122c035850b00d20aec05e87970e3614dc0468017009e2842034ca1f1886283400485db00d218da035c48b1a7a0d742398a6114560aec05e8797141614dc046804f8ada0e845cd84ed060a095a00cc3cd000a009c02080930062066c3ab8dbb0eaa1e94214846701aa013c04480df0031010600682c104da) (ReplayFast.packedGroup 6 0x2400381b107aa055427c82950a96151404b80950f32026401f402b800e009c00488e505a6221c6d08f930086061c08f8060805300840138425000e002447c826710fd00860138429084a11ec00188fb121e0ae41e98b7f0a6e01aa00bc00b004e11ec00f8973002e00841e984930eaa01cc14d887c8043009c00b88f106f61d540398886802f000c026890e801b007c0058009000e009c15f847b085610a40c68021001a00a400b843f1612016c36880731325005e0048007057e00840068027085611ec000802b105e005a015c435009500a60058027084a10ac0038009003e2cbc417809c801b009c215818d085211ec00380010012000c4fc8b0b001a2d1417e8b9f07822c7a010c0270856063423d80070012000c486839b057e1d543ab807300710036001800d1689007e160800905a6032c010800b004e10ac23d8009000e00041608003003e00ac23380290a9a379404684710da21e94039809a8053002c013842b0042001c160800908f6007c01581b105a600a2015c02711b63e4c44240218016009c215847b0012001c0d8800105820b4c13780310816007c010802903b600cc47a85b50b8e05ec0df802e80530f4c02c843512e90086004840b036222141e987db170a23d409a401f8012000c4868467056e0f4c24987571b7611c4364808d097a2c8a008c42b004d002e00f80110012000c0038027000206c4005872f0eaa1e9401482d3002a1c0c01040298016009c39787550f4a368c00380010006005457e8d3d0041002e013847b0012001c0d8802905a6002c23284910eaa1e9438180a88017001c00482d3001500a6013847b0006237c487846509221d546d1803a802b002400782bf04661cba008c00905ae007c0088007004e09bc0d882bf08f6005423382b70e5e1d543ab8da31b762e7c238808d170e137c037802300a610d44bb80410069008e0048de5057e06c426f82d703922e1c016807f01460a74001899705ee04dc01a81d301e2044a00ac009000e009c23d82bf036209bc04582d70046002c23282b90056052c24885370eaa37940e587a50c6a01144428b5f0ab219fc12f85db10fa025400a400b801206c444387030015008e004800704de0a74013847b0362022c16b8003121e119415c814b092224343ab8da5009a19ac33485370b2a379402e8095002a008c31f818516c6059a00fc01f005200241698007004e06c402a84670e5e014c3aa87570f4a36ec5b38471011a37942a6808280ab001c000800903620b4c005803f8012000c3d28054805300240038027058e06c401f8467005101060c38454807f002400381b1058e0004008808b003e01e4137829d007e076c2a688f50ec608ac023403f800e009c00483d3092a1d5431a888500fa01d4038401f8022007c02084670012000c00380270e5e1d5c6dd8471011a01e46f2854d040a2c8c575803f12f10106004801f08ce001c01382c7036200a639787571b7611c40468de5170e137c2a1806f064e061c2b5835e803f00440018027003e1d540148da311be00ee69e8888803f009c23d8007000612440b6801f0a9a01aa014c00905ae009c23d8007058e0004001865b00f209bc1e98889092a1d546d1803b00ee018c2c7801d85ae01dc71e876280230024001801111f200a400e847d09221d543ab87a51b76010415b802708e23a4c046818f000e00ac29b8de48083004447c801d08fa12443ab8da50eaa1e94014808716ce009a014c01111f2007423e84910eae36ec0148e930012001c0d888f908fa12443ab82d7057e014c5cf89808053007400888f908fa12443aa8009005209bc31a887e80530024001826f0c6a038200ec011005200240018007004e0afc00e872f04662cca014c00311f6243c04f8026802300440148041004e002402b84670e5e1d5c6dd8471011a01b400340578d1e1d5400480070362103c00187a505a6015638180ce805300440208027002611ec02b84910eaa1d5c3ac8da31b761abc69e8003000e18f422380291305010600880270012103c019c2c10006001c0d8863d03b6153478085a905fe126402f85d48023002401988e90022015423d84910eae36ec020800703621d543d28b671b4a000c169807b057e021c3818b9f004101ee00880551b7601046d28009000e09bc15f8635055e2e7c21a801d161d010600184bf013e0102019c027006601ec0048007036223a423e84910eaa0b4c38187a516ce004400180cf010710d44b0407b91d200cc23e84910eaa1e94004800704de102c31a807b10fe10d44b7407b80120074442843b00eb15643b1887080af000c46f801d15dd00ce474802708f612443ab8dbb0006015c019897880af002416988e9004e11ec24887590d5e1d5c39b8dbb0eaa368c0018d3d00ae23ec47988df04de102c22380b100ea239a02bc0270006015c1028b1080eb009c23d8009000623ec2cf803b00f602d2036c54d1bc9019600183d302f22b02026c0030cc6004402a847b053623ca006c0030cc6004402a847b08ca2c8c006890c8083000c331801100aa11ec2328b11001a23ea01dc003113d007600e8e92803f000c233846311e5005e2328975001a2212009c00308ce118447d4009804e013423d8041003e0f4c00980650076124c00b894910ea1d5c0048dbb1b4a251c62183f9050e03442ca8409095e))) (q (q (ReplayFast.packedGroup 4 0x4c233801f002e0f4c50b8b8512a5007e0098467001e11f424887550f4a002c0048007004e00040d88b6705a6014c00f895b0066253200fc027001600663aa87a516ce1d5c6dd895b12a22534364840b05163a544ac4017884a009a009c00f00162324004800b08c20f4c0038b8510ed003e0058003159a234c0098adf1442003c21280148027004c0058003159a00240038027000210941ed80170c7a00cc56e8ac1089e257200bc0030016234c01384250e5e1d546d1847b0012001c0d882c700020b4c00d895d00ca102c028826f003a2722006c0b70925002e00f800b0012001c013847b002e119c0068023057e10fc233842908f60004012802912da0f4c24987571b760062014c28d00110096004826715fd008e006801708ce009c23d8007003e00240148467000e002421a826712ed003600b8467004e11ec003800900520032010c47308ce009c23d804e801b008400b82b708ce002c0138429084a11ec00480070362003400f800316662c3418083d309261d543ab8da31b7611c4621808d01a23acc78f845705a60a1c15f82b300460092010c017056e119c013847b000e007c004802100530afc21f402180062c9401b82f6802f002c0138429000e0004006801f0012005c01080290056119415c82d3005a099c43d402d88ca) (ReplayFast.packedGroup 3 0x1cbc029875712b236ec320813c8027002c013800700120044007846703620b4c1e9804900b20062008c02708f6002400381b10002003c233800d0016000c56f83d300f2124c3aa8da312ba34f4560826f0022076c47a85b5003900460058003000e003456f895d001e006c013847b08ce002c00183d309261d5c6dd8ac90d920a2c3aa8da30012001c15f81b105a634f42518067014601bc023870701ee0322007c00d0016234403c88cf0022002c0068079119e0f4c24a87550f4a002c00188d3004e321c43b400d80160024007847d003e11940098023002e0f4c0068a168047004c00f8015000d007e007800b0012)) (q (ReplayFast.packedGroup 2 0x545cf882f01021d5c01080688023002c00380090006003c232826710ed000e013847b0012001c15f800f08ca002c001843f11a5003e007846700160024003801100260f4c5c2895a8027003400784670022002400382bf0362009c169800b00f2004c2a68dc1011a005c215826712b1005e233800b0012) (ReplayFast.packedGroup 1 0x7a000400280c300110006007800d00160024003802700020afc23d80030022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26065 : (runProg 6 (evenMask 217) (s26065,get4 s26065 0) p26065).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h24 h56 h64 h76 h80 h96 h99 h103 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u76 Z809 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z815 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z822 76) 80) 96)
  have u88 := (R u24 Z1201 24)
  have u23 := (R u56 (R u24 (R u8 Z1211 8) 24) 56)
  have u22 := (R u56 (R u24 (R u8 Z1217 8) 24) 56)
  have u20 := (R u56 (R u24 (R u8 Z1220 8) 24) 56)
  have u32 := (R u56 (R u24 (R u8 Z1221 8) 24) 56)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s26065 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4331 u22 22),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1317,(R (R Z5421 u22 22) u23 23),Z1317,Z1317⟩,⟨Z2182,(R Z6398 u64 64),Z2182,Z2182⟩,Z3035⟩,⟨⟨(R u1 Z195 1),(R (R Z5067 u78 78) u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u76 Z1455 76),(R (R Z5527 u23 23) u112 112),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u45 Z2394 45),Z6664,(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u76 Z542 76),(R Z5181 u78 78),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1749,Z5758,Z1749,Z1749⟩,⟨(R u113 Z2614 113),(R Z7151 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3566⟩,⟨⟨Z970,(R Z5296 u79 79),Z970,Z970⟩,⟨Z1957,Z6046,Z1957,Z1957⟩,⟨(R u56 (R u24 Z2859 24) 56),(R Z7797 u108 108),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4363 u22 22),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1354,(R Z5442 u22 22),Z1354,Z1354⟩,⟨(R u99 Z2235 99),Z6504,(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3055⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R (R (R Z5088 u22 22) u23 23) u78 78),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u93 Z1490 93),(R Z5569 u23 23),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2494 49),(R Z6730 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3323⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z5207 u20 20) u79 79),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u103 (R u99 Z1809 99) 103),Z5814,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R Z2679 u120 120),(R Z7370 u108 108),(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3637⟩,⟨⟨Z1035,(R (R Z5320 u20 20) u22 22),Z1035,Z1035⟩,⟨Z1975,Z6128,Z1975,Z1975⟩,Z2964,Z3878⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4487,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1394,(R (R Z5476 u22 22) u112 112),Z1394,Z1394⟩,⟨(R u109 Z2313 109),Z6552,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3087⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R (R (R Z5110 u23 23) u78 78) u112 112),(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u96 (R u93 Z1530 93) 96),Z5597,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨Z2522,(R (R Z6868 u64 64) u108 108),Z2522,Z2522⟩,Z3413⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5228 u23 23) u79 79),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u99 Z1845 99),(R Z5867 u112 112),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2768,Z7543,Z2768,Z2768⟩,Z3725⟩,⟨⟨Z1131,(R Z5342 u20 20),Z1131,Z1131⟩,⟨Z2030,Z6194,Z2030,Z2030⟩,Z2986,(R Z4163 u78 78)⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z4687,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u32 32),(R Z5506 u22 22),(R (R (R Z1438 u12 12) u20 20) u32 32),(R (R (R Z1438 u12 12) u20 20) u32 32)⟩,⟨(R u45 Z2330 45),Z6620,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z483 u12 12),(R Z5150 u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u96 (R u80 Z1644 80) 96),Z5666,(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R u113 Z2556 113),(R Z7009 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3463⟩,⟨⟨Z924,(R Z5249 u79 79),Z924,Z924⟩,⟨(R u109 Z1906 109),Z6000,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u103 Z2827 103),Z7708,(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3765⟩,⟨⟨(R Z1195 u88 88),(R Z5383 u20 20),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2116 109),Z6284,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3009,(R Z4247 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4341 u22 22),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1323,(R (R (R Z5426 u22 22) u23 23) u112 112),Z1323,Z1323⟩,⟨(R Z2186 u108 108),Z6418,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3042⟩,⟨⟨(R u65 Z232 65),(R (R Z5072 u78 78) u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u76 Z1459 76),(R Z5544 u23 23),(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R u109 Z2420 109),Z6676,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3245⟩,⟨⟨Z554,(R (R Z5186 u78 78) u112 112),Z554,Z554⟩,⟨Z1757,Z5786,Z1757,Z1757⟩,⟨Z2628,Z7249,Z2628,Z2628⟩,Z3581⟩,⟨⟨Z981,(R Z5301 u79 79),Z981,Z981⟩,⟨Z1963,(R Z6074 u108 108),Z1963,Z1963⟩,⟨(R u113 Z2927 113),Z7805,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4397 u23 23),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1358,(R (R Z5449 u22 22) u112 112),Z1358,Z1358⟩,⟨Z2247,Z6520,Z2247,Z2247⟩,Z3062⟩,⟨⟨(R u103 Z342 103),(R (R Z5093 u22 22) u78 78),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1494 93),(R Z5574 u23 23),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2505 49),(R Z6763 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3327⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5212 u22 22) u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1830,(R Z5844 u112 112),Z1830,Z1830⟩,⟨(R u49 Z2688 49),(R Z7396 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3656⟩,⟨⟨(R Z1040 u88 88),(R (R Z5325 u20 20) u22 22),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u103 (R u99 Z2008 99) 103),Z6146,(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,Z2969,Z3882⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4579,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1403,(R Z5488 u22 22),Z1403,Z1403⟩,⟨(R u109 Z2317 109),Z6563,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3096⟩,⟨⟨(R u65 Z440 65),(R Z5120 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1553,Z5624,Z1553,Z1553⟩,⟨(R u49 Z2527 49),(R Z6894 u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3422⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5233 u23 23) u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u99 Z1851 99),Z5958,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2778,(R Z7560 u64 64),Z2778,Z2778⟩,Z3732⟩,⟨⟨(R Z1142 u88 88),(R Z5351 u20 20),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u8 Z2045 8),(R Z6208 u108 108),(R u8 Z2045 8),(R u8 Z2045 8)⟩,Z2990,(R Z4179 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4706 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u76 Z1442 76),(R Z5511 u23 23),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2335 45),(R Z6632 u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u76 Z500 76),(R Z5158 u78 78),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5675 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2576 49),(R (R Z7021 u64 64) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3489⟩,⟨⟨Z930,(R Z5256 u79 79),Z930,Z930⟩,⟨Z1936,Z6008,Z1936,Z1936⟩,⟨Z2831,(R Z7716 u108 108),Z2831,Z2831⟩,Z3774⟩,⟨⟨(R Z1199 u88 88),(R Z5389 u20 20),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2146,Z6360,Z2146,Z2146⟩,Z3017,(R Z4266 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4346 u22 22),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1329,(R Z5431 u22 22),Z1329,Z1329⟩,⟨Z2199,Z6432,Z2199,Z2199⟩,Z3046⟩,⟨⟨(R u8 Z258 8),(R (R Z5078 u20 20) u78 78),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R u29 Z1476 29),(R Z5550 u23 23),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6696,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3261⟩,⟨⟨(R u76 Z594 76),(R (R (R Z5193 u20 20) u22 22) u79 79),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1762 u97 97),Z5801,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2663,(R (R Z7277 u64 64) u108 108),Z2663,Z2663⟩,Z3589⟩,⟨⟨Z1018,(R (R Z5306 u79 79) u112 112),Z1018,Z1018⟩,⟨Z1967,Z6082,Z1967,Z1967⟩,⟨(R u113 Z2939 113),(R Z7816 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4414 u23 23),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1368,(R Z5464 u22 22),Z1368,Z1368⟩,⟨Z2259,(R Z6532 u64 64),Z2259,Z2259⟩,Z3072⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R (R Z5099 u22 22) u78 78),(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u93 Z1498 93),(R (R Z5579 u23 23) u112 112),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2510 113),(R Z6817 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3335⟩,⟨⟨(R Z695 u16 16),(R (R (R Z5217 u22 22) u79 79) u112 112),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1834,Z5851,Z1834,Z1834⟩,⟨(R u113 Z2719 113),(R Z7515 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3671⟩,⟨⟨(R u93 Z1070 93),(R (R Z5331 u20 20) u23 23),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 (R u99 Z2015 99) 103),Z6154,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,Z2975,(R (R Z4123 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4611,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1408,(R Z5493 u22 22),Z1408,Z1408⟩,⟨(R u109 Z2321 109),(R Z6602 u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3102 u108 108)⟩,⟨⟨Z459,(R Z5125 u78 78),Z459,Z459⟩,⟨(R u96 (R u93 Z1580 93) 96),Z5640,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u49 Z2532 49),Z6951,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3451⟩,⟨⟨(R (R Z905 u20 20) u22 22),(R Z5238 u79 79),(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨Z1860,Z5974,Z1860,Z1860⟩,⟨(R Z2782 u120 120),(R Z7605 u108 108),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3741⟩,⟨⟨Z1146,(R Z5362 u20 20),Z1146,Z1146⟩,⟨(R u56 (R u8 Z2049 8) 56),(R Z6232 u64 64),(R u56 (R u8 Z2049 8) 56),(R u56 (R u8 Z2049 8) 56)⟩,Z2994,(R (R Z4194 u22 22) u79 79)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R (R Z5057 u20 20) u78 78) u79 79),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u96 Z1446 96),(R (R Z5516 u23 23) u112 112),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u45 Z2339 45),(R Z6644 u108 108),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3199⟩,⟨⟨Z512,(R Z5163 u78 78),Z512,Z512⟩,⟨Z1723,(R Z5693 u112 112),Z1723,Z1723⟩,⟨(R u49 Z2588 49),Z7087,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3498⟩,⟨⟨Z936,(R Z5279 u79 79),Z936,Z936⟩,⟨Z1945,Z6016,Z1945,Z1945⟩,⟨(R u56 Z2841 56),(R Z7731 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩,Z3799⟩,⟨⟨(R u93 Z1281 93),(R (R Z5403 u20 20) u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2156,Z6370,Z2156,Z2156⟩,Z3026,(R Z4306 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4357 u22 22),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1347,(R Z5437 u22 22),Z1347,Z1347⟩,⟨Z2212,(R Z6446 u64 64),Z2212,Z2212⟩,Z3050⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R (R Z5083 u20 20) u78 78) u112 112),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u93 Z1486 93),(R Z5556 u23 23),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2490 49),(R Z6712 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u96 Z3297 96)⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z5201 u20 20) u79 79),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u103 (R u99 Z1798 99) 103),Z5806,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R Z2675 u120 120),(R Z7346 u108 108),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3613⟩,⟨⟨Z1025,(R (R Z5314 u20 20) u22 22),Z1025,Z1025⟩,⟨Z1971,(R Z6098 u64 64),Z1971,Z1971⟩,⟨Z2953,(R Z7847 u64 64),Z2953,Z2953⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4450 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1380,(R Z5471 u22 22),Z1380,Z1380⟩,⟨(R u45 Z2298 45),(R Z6544 u108 108),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u24 (R u8 Z363 8) 24),(R (R Z5103 u23 23) u78 78),(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨(R u29 Z1507 29),(R Z5586 u23 23),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2515 113),(R Z6847 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3352⟩,⟨⟨(R Z747 u16 16),(R (R Z5222 u23 23) u79 79),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1838,(R Z5856 u112 112),Z1838,Z1838⟩,⟨(R u56 Z2736 56),(R Z7539 u108 108),(R u56 Z2736 56),(R u56 Z2736 56)⟩,Z3715⟩,⟨⟨(R u93 Z1083 93),(R (R Z5337 u20 20) u23 23),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 (R u99 Z2021 99) 103),Z6178,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,Z2982,(R (R Z4134 u23 23) u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4663,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1412,(R Z5498 u22 22),Z1412,Z1412⟩,⟨(R u109 Z2325 109),Z6610,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z477,(R (R Z5133 u78 78) u112 112),Z477,Z477⟩,⟨(R u93 Z1592 93),(R Z5645 u112 112),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2552 113),Z6984,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3456⟩,⟨⟨Z920,(R Z5244 u79 79),Z920,Z920⟩,⟨(R u45 Z1879 45),Z5988,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2787,(R Z7696 u64 64),Z2787,Z2787⟩,Z3760⟩,⟨⟨Z1190,(R (R Z5377 u20 20) u112 112),Z1190,Z1190⟩,⟨Z2083,Z6264,Z2083,Z2083⟩,Z2998,(R Z4231 u79 79)⟩⟩,⟨⟨⟨Z183,(R (R Z5061 u78 78) u79 79),Z183,Z183⟩,⟨(R u96 (R u76 Z1451 76) 96),(R Z5522 u23 23),(R u96 (R u76 Z1451 76) 96),(R u96 (R u76 Z1451 76) 96)⟩,⟨(R (R Z2381 u78 78) u112 112),(R (R Z6652 u64 64) u108 108),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,Z3207⟩,⟨⟨Z530,(R Z5176 u78 78),Z530,Z530⟩,⟨Z1734,(R Z5700 u112 112),Z1734,Z1734⟩,⟨(R u113 (R u99 Z2604 99) 113),Z7129,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,Z3506⟩,⟨⟨(R Z960 u20 20),(R Z5284 u79 79),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1950,(R Z6026 u64 64),Z1950,Z1950⟩,⟨(R u56 (R u24 Z2847 24) 56),(R (R Z7753 u64 64) u108 108),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩,Z3829⟩,⟨⟨(R u93 Z1293 93),(R (R Z5411 u20 20) u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2170,Z6380,Z2170,Z2170⟩,Z3031,(R Z4317 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4333 u22 22),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1319,(R (R Z5422 u22 22) u23 23),Z1319,Z1319⟩,⟨(R Z2183 u108 108),(R Z6400 u64 64),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3037⟩,⟨⟨(R u1 Z207 1),(R (R (R Z5068 u78 78) u79 79) u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 (R u76 Z1456 76) 96),(R Z5529 u23 23),(R u96 (R u76 Z1456 76) 96),(R u96 (R u76 Z1456 76) 96)⟩,⟨(R u45 Z2395 45),Z6668,(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u76 Z546 76),(R Z5182 u78 78),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1752,Z5771,Z1752,Z1752⟩,⟨(R u113 (R u99 Z2615 99) 113),(R (R Z7157 u64 64) u108 108),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,Z3569⟩,⟨⟨Z971,(R Z5297 u79 79),Z971,Z971⟩,⟨Z1960,Z6058,Z1960,Z1960⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7800 u108 108),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩,Z3849⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z4367 u22 22),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1355,(R Z5445 u22 22),Z1355,Z1355⟩,⟨(R Z2238 u108 108),(R Z6508 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3056⟩,⟨⟨Z300,(R (R Z5089 u22 22) u78 78),Z300,Z300⟩,⟨(R u93 Z1491 93),(R Z5570 u23 23),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2496 49),Z6740,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3324⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z5208 u22 22) u23 23) u79 79),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5815,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R Z2680 u120 120),Z7374,(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3639⟩,⟨⟨(R Z1036 u88 88),(R (R Z5321 u20 20) u22 22),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1976,Z6130,Z1976,Z1976⟩,Z2965,Z3879⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4507,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1395,(R Z5478 u22 22),Z1395,Z1395⟩,⟨(R u109 Z2314 109),Z6554,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3089⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z5112 u23 23) u78 78),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u93 Z1531 93),Z5610,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2524 49),(R Z6880 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3417⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5229 u23 23) u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u99 Z1847 99),(R Z5868 u112 112),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2769,Z7544,Z2769,Z2769⟩,Z3726⟩,⟨⟨Z1139,(R Z5343 u20 20),Z1139,Z1139⟩,⟨Z2041,Z6196,Z2041,Z2041⟩,Z2987,(R Z4167 u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4691,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u32 32),(R Z5507 u22 22),(R (R (R Z1439 u12 12) u20 20) u32 32),(R (R (R Z1439 u12 12) u20 20) u32 32)⟩,⟨(R u45 Z2331 45),(R Z6626 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3158⟩,⟨⟨(R u76 Z488 76),(R Z5154 u78 78),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u96 (R u80 Z1648 80) 96),Z5669,(R u96 (R u80 Z1648 80) 96),(R u96 (R u80 Z1648 80) 96)⟩,⟨(R u113 Z2557 113),(R Z7015 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3465⟩,⟨⟨Z925,(R Z5252 u79 79),Z925,Z925⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6002 u108 108),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2828,Z7709,Z2828,Z2828⟩,Z3767⟩,⟨⟨(R Z1196 u88 88),(R Z5384 u20 20),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2121 109),Z6288,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3011,(R Z4251 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4342 u22 22),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1326,(R (R Z5428 u22 22) u23 23),Z1326,Z1326⟩,⟨Z2187,(R Z6422 u108 108),Z2187,Z2187⟩,Z3043⟩,⟨⟨Z244,(R (R (R Z5073 u20 20) u22 22) u78 78),Z244,Z244⟩,⟨(R u29 Z1468 29),(R (R Z5546 u23 23) u112 112),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6680,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3258⟩,⟨⟨(R Z564 u79 79),(R Z5190 u78 78),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R Z1759 u97 97),Z5787,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u56 Z2645 56),(R Z7265 u108 108),(R u56 Z2645 56),(R u56 Z2645 56)⟩,Z3582⟩,⟨⟨Z985,(R Z5302 u79 79),Z985,Z985⟩,⟨Z1964,(R Z6076 u108 108),Z1964,Z1964⟩,⟨(R u113 Z2928 113),Z7806,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3855⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4401 u23 23) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1359,(R Z5451 u22 22),Z1359,Z1359⟩,⟨Z2248,Z6524,Z2248,Z2248⟩,Z3066⟩,⟨⟨(R u103 Z345 103),(R (R Z5095 u22 22) u78 78),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1495 93),(R Z5575 u23 23),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2506 113),(R Z6778 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3328⟩,⟨⟨(R Z692 u16 16),(R (R Z5213 u22 22) u79 79),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1831,(R Z5845 u112 112),Z1831,Z1831⟩,⟨(R u113 Z2708 113),Z7493,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3665⟩,⟨⟨(R Z1041 u88 88),(R (R Z5326 u20 20) u22 22),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u103 (R u99 Z2009 99) 103),Z6148,(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,Z2970,Z3883⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4583,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1404,(R (R Z5489 u22 22) u112 112),Z1404,Z1404⟩,⟨(R u109 Z2318 109),Z6564,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3099 u108 108)⟩,⟨⟨(R u65 Z446 65),(R Z5121 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1565 29),Z5635,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2528 49),(R Z6900 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3427⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5234 u23 23) u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u99 Z1854 99),Z5962,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2779,(R Z7581 u108 108),Z2779,Z2779⟩,Z3733⟩,⟨⟨(R Z1143 u88 88),(R Z5353 u20 20),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u56 (R u8 Z2046 8) 56),Z6212,(R u56 (R u8 Z2046 8) 56),(R u56 (R u8 Z2046 8) 56)⟩,Z2991,(R Z4183 u78 78)⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z4723,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1443,(R Z5512 u23 23),Z1443,Z1443⟩,⟨(R u45 Z2336 45),(R Z6636 u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u76 Z501 76),(R Z5159 u78 78),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5679,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2577 49),Z7023,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3493⟩,⟨⟨Z932,(R Z5271 u79 79),Z932,Z932⟩,⟨Z1937,Z6010,Z1937,Z1937⟩,⟨(R u103 Z2832 103),(R (R Z7717 u64 64) u108 108),(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3793⟩,⟨⟨Z1200,(R Z5397 u20 20),Z1200,Z1200⟩,⟨Z2150,Z6362,Z2150,Z2150⟩,Z3018,(R Z4274 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4349 u22 22) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1330,(R Z5433 u22 22),Z1330,Z1330⟩,⟨Z2205,Z6436,Z2205,Z2205⟩,Z3047⟩,⟨⟨(R u8 Z262 8),(R (R Z5079 u20 20) u78 78),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u29 Z1483 29),(R Z5552 u23 23),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6700 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3263⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R (R Z5194 u20 20) u23 23) u79 79),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R Z1763 u97 97),(R Z5802 u112 112),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2668,(R Z7291 u64 64),Z2668,Z2668⟩,Z3591⟩,⟨⟨Z1019,(R Z5310 u79 79),Z1019,Z1019⟩,⟨Z1968,Z6086,Z1968,Z1968⟩,⟨Z2942,(R (R Z7826 u64 64) u108 108),Z2942,Z2942⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4415 u23 23),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1369,(R Z5466 u22 22),Z1369,Z1369⟩,⟨(R Z2266 u12 12),Z6538,(R Z2266 u12 12),(R Z2266 u12 12)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u8 Z357 8),(R (R Z5100 u22 22) u78 78),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u93 Z1499 93),(R (R Z5580 u23 23) u112 112),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2511 113),Z6831,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3337⟩,⟨⟨Z741,(R (R Z5219 u22 22) u79 79),Z741,Z741⟩,⟨Z1835,Z5852,Z1835,Z1835⟩,⟨(R u113 Z2720 113),(R Z7521 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3672⟩,⟨⟨(R u93 Z1076 93),(R (R Z5333 u20 20) u23 23),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 (R u99 Z2016 99) 103),Z6156,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,Z2976,(R (R Z4126 u20 20) u78 78)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4615,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1409,(R (R Z5494 u22 22) u112 112),Z1409,Z1409⟩,⟨(R u109 Z2322 109),(R Z6604 u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3103 u108 108)⟩,⟨⟨Z465,(R Z5126 u78 78),Z465,Z465⟩,⟨(R u96 (R u93 Z1581 93) 96),Z5641,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u113 Z2549 113),Z6953,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3452⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R Z5240 u79 79),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1863,Z5976,Z1863,Z1863⟩,⟨(R Z2783 u120 120),(R Z7611 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3756⟩,⟨⟨(R Z1147 u88 88),(R Z5373 u20 20),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u56 (R u8 Z2050 8) 56),Z6244,(R u56 (R u8 Z2050 8) 56),(R u56 (R u8 Z2050 8) 56)⟩,Z2995,(R Z4215 u79 79)⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R (R Z5058 u22 22) u78 78) u79 79),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u76 Z1447 76),(R Z5518 u23 23),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u109 Z2360 109),(R Z6648 u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3201⟩,⟨⟨Z524,(R Z5164 u78 78),Z524,Z524⟩,⟨Z1729,Z5695,Z1729,Z1729⟩,⟨(R u49 Z2590 49),Z7120,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3500⟩,⟨⟨(R (R Z957 u20 20) u23 23),(R (R Z5280 u79 79) u112 112),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1946,Z6018,Z1946,Z1946⟩,⟨(R u56 Z2843 56),(R Z7741 u108 108),(R u56 Z2843 56),(R u56 Z2843 56)⟩,Z3800⟩,⟨⟨(R u93 Z1286 93),(R Z5406 u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2157,Z6372,Z2157,Z2157⟩,Z3028,(R Z4310 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4358 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1348,(R (R Z5438 u22 22) u112 112),Z1348,Z1348⟩,⟨(R u99 Z2229 99),(R Z6448 u64 64),(R u99 Z2229 99),(R u99 Z2229 99)⟩,Z3051⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z5085 u20 20) u78 78),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u93 Z1487 93),(R Z5557 u23 23),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2491 49),Z6713,(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R u96 Z3303 96)⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R (R Z5203 u20 20) u79 79) u112 112),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u99 Z1799 99),(R Z5808 u112 112),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R Z2676 u120 120),(R Z7352 u64 64),(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3620⟩,⟨⟨Z1029,(R (R Z5315 u20 20) u22 22),Z1029,Z1029⟩,⟨Z1972,Z6102,Z1972,Z1972⟩,Z2958,Z3874⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4463,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1381,(R Z5472 u22 22),Z1381,Z1381⟩,⟨(R u45 Z2299 45),Z6546,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3079⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R (R Z5106 u23 23) u78 78),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u29 Z1510 29),Z5589,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2517 113),(R Z6856 u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3357⟩,⟨⟨(R Z748 u16 16),(R (R Z5223 u23 23) u79 79),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1839 u35 35),Z5861,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨Z2742,Z7540,Z2742,Z2742⟩,Z3716⟩,⟨⟨Z1091,(R (R Z5338 u20 20) u23 23),Z1091,Z1091⟩,⟨(R u103 (R u99 Z2022 99) 103),Z6180,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,Z2983,(R (R Z4135 u23 23) u78 78)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4667,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1413,(R (R Z5500 u22 22) u112 112),Z1413,Z1413⟩,⟨(R u109 Z2326 109),Z6612,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z478,(R Z5135 u78 78),Z478,Z478⟩,⟨(R u93 Z1594 93),(R Z5646 u112 112),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2553 113),(R Z6985 u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3458⟩,⟨⟨Z921,(R Z5245 u79 79),Z921,Z921⟩,⟨(R Z1894 u39 39),Z5990,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u56 Z2789 56),(R Z7705 u108 108),(R u56 Z2789 56),(R u56 Z2789 56)⟩,Z3761⟩,⟨⟨Z1191,(R Z5379 u20 20),Z1191,Z1191⟩,⟨(R u45 Z2084 45),(R Z6268 u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2999,(R (R Z4234 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u76 Z187 76),(R (R Z5063 u78 78) u79 79),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u96 Z1452 96),(R Z5523 u23 23),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u45 Z2383 45),Z6654,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3208⟩,⟨⟨Z531,(R Z5177 u78 78),Z531,Z531⟩,⟨Z1735,(R Z5701 u112 112),Z1735,Z1735⟩,⟨(R u113 Z2605 113),(R Z7136 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3524⟩,⟨⟨Z967,(R Z5292 u79 79),Z967,Z967⟩,⟨Z1951,(R Z6028 u64 64),Z1951,Z1951⟩,⟨(R u56 (R u24 Z2850 24) 56),(R Z7762 u64 64),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩,Z3830⟩,⟨⟨(R u93 Z1299 93),(R Z5417 u20 20),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2171,Z6384,Z2171,Z2171⟩,Z3032,(R Z4318 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4334 u22 22),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1321,(R (R Z5424 u22 22) u23 23),Z1321,Z1321⟩,⟨(R Z2184 u108 108),Z6408,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3038⟩,⟨⟨(R u65 Z221 65),(R (R Z5070 u78 78) u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1457 96),(R Z5530 u23 23),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u45 Z2398 45),(R Z6672 u64 64),(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u76 Z547 76),(R (R Z5184 u78 78) u112 112),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1755,Z5778,Z1755,Z1755⟩,⟨(R u113 Z2616 113),Z7207,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3572⟩,⟨⟨Z979,(R (R Z5298 u79 79) u112 112),Z979,Z979⟩,⟨Z1961,Z6062,Z1961,Z1961⟩,⟨(R u49 Z2895 49),(R Z7801 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3850⟩⟩,⟨⟨⟨Z35,(R Z4387 u23 23),Z35,Z35⟩,⟨Z1356,(R Z5447 u22 22),Z1356,Z1356⟩,⟨Z2243,Z6512,Z2243,Z2243⟩,Z3060⟩,⟨⟨(R u8 Z302 8),(R (R Z5090 u22 22) u78 78),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u93 Z1492 93),(R Z5571 u23 23),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2497 49),(R Z6741 u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3325⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5209 u22 22) u79 79),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1818,Z5816,Z1818,Z1818⟩,⟨(R u49 Z2682 49),(R Z7376 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3641⟩,⟨⟨(R Z1037 u88 88),(R (R (R Z5322 u20 20) u22 22) u112 112),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u103 (R u99 Z2004 99) 103),Z6138,(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,Z2967,Z3880⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4511,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1400,(R Z5479 u22 22),Z1400,Z1400⟩,⟨(R u109 Z2315 109),Z6556,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3091⟩,⟨⟨(R u1 Z408 1),(R (R Z5113 u23 23) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1533 93),Z5614,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2525 49),(R Z6882 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3418⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5230 u23 23) u79 79) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u99 Z1848 99),Z5872,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2770,(R Z7545 u64 64),Z2770,Z2770⟩,Z3729⟩,⟨⟨Z1140,(R Z5345 u20 20),Z1140,Z1140⟩,⟨(R u56 Z2042 56),Z6202,(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z2988,(R (R Z4170 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4698 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u96 Z1440 96),(R Z5508 u22 22),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u45 Z2332 45),(R Z6627 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u76 Z489 76),(R Z5155 u78 78),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u96 (R u80 Z1651 80) 96),Z5671,(R u96 (R u80 Z1651 80) 96),(R u96 (R u80 Z1651 80) 96)⟩,⟨(R u113 Z2558 113),(R Z7018 u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3467⟩,⟨⟨Z926,(R (R Z5253 u79 79) u112 112),Z926,Z926⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6004 u108 108),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u103 Z2829 103),Z7710,(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3769⟩,⟨⟨(R Z1197 u88 88),(R (R Z5385 u20 20) u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2122 109),(R Z6290 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3012,(R (R Z4254 u20 20) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4343 u22 22),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1327,(R (R Z5429 u22 22) u23 23),Z1327,Z1327⟩,⟨(R Z2188 u108 108),(R Z6424 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3044⟩,⟨⟨Z247,(R (R (R Z5074 u20 20) u23 23) u78 78),Z247,Z247⟩,⟨(R u29 Z1472 29),(R Z5548 u23 23),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2456 u64 64),(R Z6688 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3259⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z5191 u78 78),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R Z1760 u97 97),Z5788,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R Z2652 u20 20),Z7269,(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3585⟩,⟨⟨Z986,(R (R Z5304 u79 79) u112 112),Z986,Z986⟩,⟨Z1965,Z6078,Z1965,Z1965⟩,⟨(R u113 Z2933 113),(R Z7807 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3856⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4402 u23 23) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1360,(R Z5452 u22 22),Z1360,Z1360⟩,⟨Z2253,Z6528,Z2253,Z2253⟩,Z3067⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z5096 u22 22) u78 78),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u93 Z1496 93),(R Z5576 u23 23),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2507 113),Z6798,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3331⟩,⟨⟨(R Z693 u16 16),(R (R Z5215 u22 22) u79 79),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1832,(R Z5846 u112 112),Z1832,Z1832⟩,⟨(R u113 Z2713 113),(R Z7500 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3668⟩,⟨⟨Z1042,(R (R Z5327 u20 20) u23 23),Z1042,Z1042⟩,⟨(R u103 (R u99 Z2010 99) 103),Z6150,(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,Z2972,Z3885⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4586,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1406,(R Z5491 u22 22),Z1406,Z1406⟩,⟨(R u109 Z2319 109),(R Z6567 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3100⟩,⟨⟨(R u65 Z452 65),(R (R Z5122 u78 78) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1566 29),Z5637,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2530 49),Z6909,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3428⟩,⟨⟨Z883,(R Z5235 u79 79),Z883,Z883⟩,⟨Z1856,Z5964,Z1856,Z1856⟩,⟨Z2780,(R Z7587 u64 64),Z2780,Z2780⟩,Z3735⟩,⟨⟨(R Z1144 u88 88),(R (R Z5358 u20 20) u112 112),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u56 Z2047 56),Z6224,(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z2992,(R Z4187 u78 78)⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z4727,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u96 Z1444 96),(R Z5514 u23 23),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u45 Z2337 45),(R Z6640 u108 108),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3195⟩,⟨⟨Z505,(R (R Z5160 u78 78) u112 112),Z505,Z505⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5691,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2579 49),Z7045,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3495⟩,⟨⟨Z933,(R Z5275 u79 79),Z933,Z933⟩,⟨Z1940,Z6012,Z1940,Z1940⟩,⟨(R u103 Z2833 103),(R Z7726 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3794⟩,⟨⟨Z1254,(R Z5401 u20 20),Z1254,Z1254⟩,⟨Z2151,Z6364,Z2151,Z2151⟩,Z3021,(R (R Z4294 u20 20) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4350 u22 22) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1341,(R Z5434 u22 22),Z1341,Z1341⟩,⟨(R Z2210 u35 35),Z6440,(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z3048⟩,⟨⟨Z283,(R (R Z5081 u20 20) u78 78),Z283,Z283⟩,⟨(R u93 Z1484 93),(R Z5553 u23 23),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6706 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3291⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z5198 u20 20) u79 79),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u103 (R u99 Z1796 99) 103),Z5804,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨Z2669,Z7312,Z2669,Z2669⟩,Z3595⟩,⟨⟨Z1023,(R Z5311 u79 79),Z1023,Z1023⟩,⟨Z1969,Z6088,Z1969,Z1969⟩,⟨Z2946,(R (R Z7829 u64 64) u108 108),Z2946,Z2946⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4419 u23 23),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1370,(R Z5467 u22 22),Z1370,Z1370⟩,⟨(R Z2268 u12 12),Z6540,(R Z2268 u12 12),(R Z2268 u12 12)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R (R Z5101 u22 22) u78 78),(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1500,(R Z5584 u23 23),Z1500,Z1500⟩,⟨(R u113 Z2512 113),(R Z6838 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3341⟩,⟨⟨(R Z745 u16 16),(R (R Z5220 u22 22) u79 79),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1836,(R Z5854 u112 112),Z1836,Z1836⟩,⟨Z2731,Z7523,Z2731,Z2731⟩,Z3675⟩,⟨⟨(R u93 Z1077 93),(R (R Z5334 u20 20) u23 23),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2019 103),(R Z6166 u64 64),(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z2978,(R (R Z4130 u22 22) u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4619,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1410,(R Z5496 u22 22),Z1410,Z1410⟩,⟨(R u109 Z2323 109),Z6606,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3104 u108 108)⟩,⟨⟨Z466,(R Z5131 u78 78),Z466,Z466⟩,⟨(R u96 (R u93 Z1583 93) 96),Z5642,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u113 Z2550 113),Z6957,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3454⟩,⟨⟨(R Z907 u20 20),(R Z5241 u79 79),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1870 u108 108),Z5980,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2784 u120 120),(R (R Z7617 u64 64) u108 108),(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3758⟩,⟨⟨Z1186,(R Z5375 u20 20),Z1186,Z1186⟩,⟨(R u103 Z2057 103),Z6252,(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z2996,(R Z4219 u79 79)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R (R Z5059 u23 23) u78 78) u79 79),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u76 Z1449 76),(R Z5519 u23 23),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2361 109),(R (R Z6650 u64 64) u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3205⟩,⟨⟨Z525,(R (R Z5173 u78 78) u112 112),Z525,Z525⟩,⟨Z1730,Z5696,Z1730,Z1730⟩,⟨(R u113 Z2602 113),Z7125,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3503⟩,⟨⟨(R (R Z958 u20 20) u23 23),(R Z5282 u79 79),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1947,Z6020,Z1947,Z1947⟩,⟨(R u56 (R u24 Z2844 24) 56),Z7745,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩,Z3823⟩,⟨⟨(R u93 Z1287 93),(R (R Z5409 u20 20) u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2158,(R Z6374 u108 108),Z2158,Z2158⟩,Z3029,(R (R Z4313 u22 22) u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4361 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1349,(R Z5440 u22 22),Z1349,Z1349⟩,⟨(R u99 Z2230 99),Z6496,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3052⟩,⟨⟨(R Z296 u72 72),(R (R Z5086 u20 20) u78 78),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1488 93),(R Z5558 u23 23),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2492 49),Z6723,(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R (R Z3311 u112 112) u120 120)⟩,⟨⟨(R u76 Z605 76),(R (R Z5205 u20 20) u79 79),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u99 Z1800 99),(R Z5809 u112 112),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R Z2677 u120 120),Z7354,(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3632⟩,⟨⟨Z1030,(R (R Z5317 u20 20) u22 22),Z1030,Z1030⟩,⟨Z1973,Z6108,Z1973,Z1973⟩,Z2959,Z3875⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4467,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1382,(R Z5474 u22 22),Z1382,Z1382⟩,⟨(R u45 Z2302 45),Z6548,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3080⟩,⟨⟨(R u8 Z366 8),(R (R Z5108 u23 23) u78 78),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u96 (R u93 Z1527 93) 96),Z5592,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u113 Z2519 113),Z6857,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3359⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5225 u23 23) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1843 u35 35),Z5862,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u56 Z2745 56),Z7541,(R u56 Z2745 56),(R u56 Z2745 56)⟩,Z3719⟩,⟨⟨Z1127,(R (R Z5339 u20 20) u23 23),Z1127,Z1127⟩,⟨(R u103 Z2023 103),Z6184,(R u103 Z2023 103),(R u103 Z2023 103)⟩,Z2984,(R Z4151 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4671,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1417,(R (R Z5501 u22 22) u112 112),Z1417,Z1417⟩,⟨(R u109 Z2328 109),Z6614,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z479,(R Z5136 u78 78),Z479,Z479⟩,⟨(R u96 (R u80 Z1638 80) 96),Z5651,(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R u113 Z2554 113),Z6988,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3460⟩,⟨⟨Z922,(R Z5246 u79 79),Z922,Z922⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5992,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u56 Z2792 56),Z7706,(R u56 Z2792 56),(R u56 Z2792 56)⟩,Z3762⟩,⟨⟨Z1192,(R Z5380 u20 20),Z1192,Z1192⟩,⟨(R u109 Z2110 109),Z6272,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3005,(R (R Z4235 u79 79) u112 112)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z5064 u78 78) u79 79),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u76 Z1453 76),(R Z5525 u23 23),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u45 Z2385 45),Z6656,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3209⟩,⟨⟨(R Z536 u12 12),(R (R Z5178 u78 78) u112 112),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1736,Z5707,Z1736,Z1736⟩,⟨(R u113 Z2612 113),(R Z7145 u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3525⟩,⟨⟨Z968,(R (R Z5293 u79 79) u112 112),Z968,Z968⟩,⟨Z1954,Z6030,Z1954,Z1954⟩,⟨(R u56 (R u24 Z2853 24) 56),(R Z7765 u64 64),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩,Z3843⟩,⟨⟨Z1304,(R (R Z5418 u22 22) u23 23),Z1304,Z1304⟩,⟨Z2179,Z6388,Z2179,Z2179⟩,Z3033,(R Z4321 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4335 u22 22),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1322,(R (R Z5425 u22 22) u23 23),Z1322,Z1322⟩,⟨(R Z2185 u108 108),Z6412,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3041⟩,⟨⟨(R u65 Z227 65),(R (R Z5071 u78 78) u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 (R u76 Z1458 76) 96),(R Z5531 u23 23),(R u96 (R u76 Z1458 76) 96),(R u96 (R u76 Z1458 76) 96)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6674,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3242⟩,⟨⟨(R u76 Z548 76),(R (R Z5185 u78 78) u112 112),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1756,(R Z5781 u112 112),Z1756,Z1756⟩,⟨(R u113 (R u99 Z2617 99) 113),(R Z7247 u64 64),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,Z3575⟩,⟨⟨Z980,(R Z5300 u79 79),Z980,Z980⟩,⟨Z1962,Z6070,Z1962,Z1962⟩,⟨(R u113 Z2921 113),(R (R Z7802 u64 64) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3852⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4394 u23 23),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1357,(R Z5448 u22 22),Z1357,Z1357⟩,⟨Z2245,Z6516,Z2245,Z2245⟩,Z3061⟩,⟨⟨(R u8 Z305 8),(R (R Z5092 u22 22) u78 78),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u93 Z1493 93),(R (R Z5572 u23 23) u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2502 49),(R Z6747 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3326⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5210 u22 22) u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1829,Z5842,Z1829,Z1829⟩,⟨(R u49 Z2687 49),(R (R Z7382 u64 64) u108 108),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3654⟩,⟨⟨Z1039,(R (R Z5324 u20 20) u22 22),Z1039,Z1039⟩,⟨(R u103 Z2006 103),(R Z6142 u108 108),(R u103 Z2006 103),(R u103 Z2006 103)⟩,Z2968,Z3881⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4578,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1401,(R Z5480 u22 22),Z1401,Z1401⟩,⟨(R u109 Z2316 109),Z6560,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3093⟩,⟨⟨(R u65 Z434 65),(R (R Z5114 u23 23) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1535 93),(R Z5620 u112 112),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2526 49),Z6893,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3420⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5232 u23 23) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u99 Z1850 99),Z5954,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2777,(R (R Z7551 u64 64) u108 108),Z2777,Z2777⟩,Z3730⟩,⟨⟨Z1141,(R (R Z5347 u20 20) u112 112),Z1141,Z1141⟩,⟨(R u56 Z2044 56),(R Z6206 u108 108),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z2989,(R (R Z4171 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R Z4702 u112 112),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1441,(R Z5509 u23 23),Z1441,Z1441⟩,⟨(R u45 Z2333 45),(R Z6628 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u76 Z499 76),(R Z5156 u78 78),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u96 (R Z1654 u88 88) 96),Z5674,(R u96 (R Z1654 u88 88) 96),(R u96 (R Z1654 u88 88) 96)⟩,⟨Z2575,(R Z7020 u108 108),Z2575,Z2575⟩,Z3488⟩,⟨⟨Z927,(R Z5255 u79 79),Z927,Z927⟩,⟨Z1924,Z6006,Z1924,Z1924⟩,⟨(R u103 Z2830 103),(R Z7711 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3773⟩,⟨⟨(R Z1198 u88 88),(R Z5388 u20 20),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2136,(R Z6292 u64 64),Z2136,Z2136⟩,Z3016,(R (R Z4258 u20 20) u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4345 u22 22),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1328,(R (R Z5430 u22 22) u23 23),Z1328,Z1328⟩,⟨Z2189,Z6428,Z2189,Z2189⟩,Z3045⟩,⟨⟨(R u8 Z249 8),(R (R Z5076 u20 20) u78 78),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u29 Z1473 29),(R Z5549 u23 23),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2457 u16 16),Z6692,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3260⟩,⟨⟨(R u76 Z593 76),(R Z5192 u78 78),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1761 u97 97),Z5800,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2662,(R Z7271 u64 64),Z2662,Z2662⟩,Z3586⟩,⟨⟨Z988,(R (R Z5305 u79 79) u112 112),Z988,Z988⟩,⟨Z1966,Z6080,Z1966,Z1966⟩,⟨(R u113 Z2934 113),Z7815,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3857⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4403 u23 23) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1367,(R Z5453 u22 22),Z1367,Z1367⟩,⟨Z2254,(R Z6530 u64 64),Z2254,Z2254⟩,Z3068⟩,⟨⟨(R u8 Z354 8),(R (R (R Z5097 u22 22) u78 78) u112 112),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u93 Z1497 93),(R (R Z5578 u23 23) u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2508 113),(R Z6805 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3333⟩,⟨⟨(R Z694 u16 16),(R (R Z5216 u22 22) u79 79),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1833,Z5850,Z1833,Z1833⟩,⟨(R u113 Z2714 113),Z7514,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3670⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R (R Z5330 u20 20) u23 23),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u103 Z2013 103),Z6152,(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z2973,Z3886⟩⟩,⟨⟨⟨Z87,Z4587,Z87,Z87⟩,⟨Z1407,(R Z5492 u22 22),Z1407,Z1407⟩,⟨(R u109 Z2320 109),(R Z6568 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3101 u108 108)⟩,⟨⟨Z455,(R Z5124 u78 78),Z455,Z455⟩,⟨(R u29 Z1569 29),(R Z5638 u112 112),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2531 49),Z6924,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3430⟩,⟨⟨(R (R Z904 u20 20) u22 22),(R Z5237 u79 79),(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨Z1857,Z5968,Z1857,Z1857⟩,⟨(R Z2781 u120 120),(R Z7596 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3739⟩,⟨⟨(R Z1145 u88 88),(R Z5361 u20 20),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u8 Z2048 8),(R Z6231 u64 64),(R u8 Z2048 8),(R u8 Z2048 8)⟩,Z2993,(R (R Z4193 u22 22) u79 79)⟩⟩,⟨⟨⟨Z141,Z4731,Z141,Z141⟩,⟨(R u96 (R u76 Z1445 76) 96),(R Z5515 u23 23),(R u96 (R u76 Z1445 76) 96),(R u96 (R u76 Z1445 76) 96)⟩,⟨(R u45 Z2338 45),(R Z6643 u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3198⟩,⟨⟨(R Z510 u78 78),(R Z5162 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1712,Z5692,Z1712,Z1712⟩,⟨(R u49 Z2586 49),(R Z7067 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3496⟩,⟨⟨Z934,(R Z5278 u79 79),Z934,Z934⟩,⟨Z1943,Z6014,Z1943,Z1943⟩,⟨(R Z2835 u120 120),(R Z7729 u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z3797⟩,⟨⟨(R u29 Z1255 29),(R Z5402 u20 20),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2152,Z6369,Z2152,Z2152⟩,Z3023,(R Z4302 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4351 u22 22) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1342,(R Z5436 u22 22),Z1342,Z1342⟩,⟨(R Z2211 u35 35),Z6444,(R Z2211 u35 35),(R Z2211 u35 35)⟩,Z3049⟩,⟨⟨Z292,(R (R Z5082 u20 20) u78 78),Z292,Z292⟩,⟨(R u93 Z1485 93),(R (R Z5554 u23 23) u112 112),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6708 u64 64),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,(R u96 Z3294 96)⟩,⟨⟨(R u76 Z599 76),(R (R Z5199 u20 20) u79 79),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u103 (R u99 Z1797 99) 103),Z5805,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨Z2674,(R Z7319 u64 64),Z2674,Z2674⟩,Z3596⟩,⟨⟨Z1024,(R Z5312 u79 79),Z1024,Z1024⟩,⟨Z1970,Z6090,Z1970,Z1970⟩,⟨Z2952,(R (R Z7831 u64 64) u108 108),Z2952,Z2952⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4422,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1376,(R Z5470 u22 22),Z1376,Z1376⟩,⟨(R u45 Z2297 45),(R Z6542 u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u8 Z360 8),(R (R Z5102 u23 23) u78 78),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u29 Z1506 29),(R Z5585 u23 23),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2514 113),Z6840,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3351⟩,⟨⟨(R Z746 u16 16),(R (R Z5221 u22 22) u79 79),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1837,(R Z5855 u112 112),Z1837,Z1837⟩,⟨Z2734,(R Z7530 u64 64),Z2734,Z2734⟩,Z3708⟩,⟨⟨(R u93 Z1082 93),(R (R (R Z5335 u20 20) u23 23) u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 (R u99 Z2020 99) 103),(R Z6168 u64 64),(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,Z2979,(R (R Z4133 u23 23) u78 78)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4651,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1411,(R Z5497 u22 22),Z1411,Z1411⟩,⟨(R u109 Z2324 109),Z6608,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z476,(R Z5132 u78 78),Z476,Z476⟩,⟨(R u93 Z1590 93),(R Z5644 u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2551 113),Z6963,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3455⟩,⟨⟨(R Z908 u22 22),(R (R Z5242 u79 79) u112 112),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1871,Z5986,Z1871,Z1871⟩,⟨(R Z2786 u120 120),(R Z7631 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3759⟩,⟨⟨Z1187,(R Z5376 u20 20),Z1187,Z1187⟩,⟨(R (R (R Z2082 u72 72) u112 112) u120 120),Z6256,(R (R (R Z2082 u72 72) u112 112) u120 120),(R (R (R Z2082 u72 72) u112 112) u120 120)⟩,Z2997,(R Z4227 u79 79)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z5060 u78 78) u79 79),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u96 Z1450 96),(R Z5520 u23 23),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u109 Z2363 109),(R (R Z6651 u64 64) u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3206⟩,⟨⟨Z529,(R Z5175 u78 78),Z529,Z529⟩,⟨Z1733,(R Z5699 u112 112),Z1733,Z1733⟩,⟨(R u113 Z2603 113),(R Z7127 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3505⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R Z5283 u79 79),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1948,Z6024,Z1948,Z1948⟩,⟨(R u56 Z2846 56),(R Z7747 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩,Z3825⟩,⟨⟨(R u93 Z1292 93),(R (R Z5410 u20 20) u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2159,(R Z6376 u108 108),Z2159,Z2159⟩,Z3030,(R (R Z4314 u22 22) u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4362 u22 22),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1353,(R Z5441 u22 22),Z1353,Z1353⟩,⟨(R u99 Z2232 99),Z6502,(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3054⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R Z5087 u20 20) u78 78),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u93 Z1489 93),(R (R Z5567 u23 23) u112 112),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2493 49),(R Z6724 u108 108),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3318⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z5206 u20 20) u79 79),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u103 (R u99 Z1808 99) 103),(R Z5810 u112 112),(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨Z2678,(R Z7361 u64 64),Z2678,Z2678⟩,Z3633⟩,⟨⟨Z1031,(R (R Z5318 u20 20) u22 22),Z1031,Z1031⟩,⟨Z1974,Z6114,Z1974,Z1974⟩,Z2962,Z3876⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4474,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1383,(R Z5475 u22 22),Z1383,Z1383⟩,⟨(R u45 Z2312 45),Z6550,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3083⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R (R Z5109 u23 23) u78 78),(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨(R u96 (R u93 Z1528 93) 96),(R Z5593 u112 112),(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z6862 u64 64),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3395⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5226 u23 23) u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1844,(R Z5866 u112 112),Z1844,Z1844⟩,⟨(R u56 Z2748 56),Z7542,(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3724⟩,⟨⟨Z1128,(R Z5340 u20 20),Z1128,Z1128⟩,⟨(R u103 Z2027 103),Z6192,(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z2985,(R Z4155 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4683,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1437 u12 12) u20 20),(R (R Z5502 u22 22) u112 112),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨Z2329,Z6616,Z2329,Z2329⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z481 u12 12),(R Z5137 u78 78),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u96 (R u80 Z1642 80) 96),Z5652,(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,⟨(R u113 Z2555 113),(R Z6991 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3462⟩,⟨⟨Z923,(R Z5248 u79 79),Z923,Z923⟩,⟨(R u109 Z1905 109),Z5998,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2813 u23 23) u39 39),Z7707,(R (R Z2813 u23 23) u39 39),(R (R Z2813 u23 23) u39 39)⟩,Z3763⟩,⟨⟨Z1193,(R Z5381 u20 20),Z1193,Z1193⟩,⟨(R u109 Z2115 109),Z6276,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3006,(R Z4243 u79 79)⟩⟩,⟨⟨⟨Z194,(R (R Z5066 u78 78) u79 79),Z194,Z194⟩,⟨Z1454,(R Z5526 u23 23),Z1454,Z1454⟩,⟨(R u45 Z2386 45),Z6660,(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u76 Z541 76),(R Z5180 u78 78),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1737,Z5754,Z1737,Z1737⟩,⟨(R u113 (R u99 Z2613 99) 113),Z7146,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,Z3563⟩,⟨⟨Z969,(R Z5295 u79 79),Z969,Z969⟩,⟨Z1956,Z6034,Z1956,Z1956⟩,⟨(R u56 (R u24 Z2856 24) 56),(R Z7767 u64 64),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩,Z3847⟩,⟨⟨Z1307,(R (R Z5419 u22 22) u23 23),Z1307,Z1307⟩,⟨Z2180,Z6392,Z2180,Z2180⟩,Z3034,(R Z4330 u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26065 ok26065)
