import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s25874 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539325) (lf 57349) (lf 57349)) (node (lf 59926403915789) (lf 8264916049926136627228) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854107422429315212) (lf 1107970729612066824) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203907735783) (lf 1062927584633487374) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1138699) (lf 900806791725080606) (lf 1138699) (lf 1138699)) (node (lf 16308936883) (lf 7527091324072197799966) (lf 16308936883) (lf 16308936883)) (node (lf 118211661586583) (lf 1098975073886666779) (lf 118211661586583) (lf 118211661586583)) (node (lf 13798732086116386390070) (lf 891795195497594902) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 10537312389) (lf 1080963973643788342) (lf 10537312389) (lf 10537312389)) (node (lf 1466523) (lf 9297969756748374245422) (lf 1466523) (lf 1466523)) (node (lf 17114587351) (lf 666607515399782408) (lf 17114587351) (lf 17114587351)) (node (lf 3211529) (lf 1044949469739221048) (lf 3211529) (lf 3211529))) (node (node (lf 1302685) (lf 1080950779503951888) (lf 1302685) (lf 1302685)) (node (lf 1630279) (lf 8265105215404137693238) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 7674521151578461880332) (lf 16040911047) (lf 16040911047)) (lf 3506491))) (node (node (node (lf 1597587) (lf 100060054863888) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 9371756723147742019612) (lf 1433647) (lf 1433647)) (node (lf 53331750395977) (lf 738675560569667598) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584211049) (lf 1071938082557067284) (lf 7584211049) (lf 7584211049))) (node (node (lf 95118293049477) (lf 783720904101576748) (lf 95118293049477) (lf 95118293049477)) (node (lf 93089501971846011145191444) (lf 8265105202209998159902) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 761883) (lf 138001863344196) (lf 761883) (lf 761883)) (node (lf 16577896681) (lf 7674737337554715590692) (lf 16577896681) (lf 16577896681))) (node (node (lf 118209782145159) (lf 963882476215304259) (lf 118209782145159) (lf 118209782145159)) (node (lf 2072765) (lf 9298077843139431333934) (lf 2072765) (lf 2072765)) (node (lf 843843) (lf 7305703361494888349704) (lf 843843) (lf 843843)) (node (lf 3424537) (lf 9076734940747651481668) (lf 3424537) (lf 3424537))) (node (node (lf 12148121765) (lf 1135002771930857488) (lf 12148121765) (lf 12148121765)) (node (lf 57730333745223) (lf 9298122893429356281928) (lf 57730333745223) (lf 57730333745223)) (node (lf 1908965) (lf 7674728317161321299980) (lf 1908965) (lf 1908965)) (lf 3490125))) (node (node (node (lf 10000375941) (lf 138551552344080) (lf 10000375941) (lf 10000375941)) (node (lf 131403519221903) (lf 9371864809538799108124) (lf 131403519221903) (lf 131403519221903)) (node (lf 16175079633) (lf 1130494776001740822) (lf 16175079633) (lf 16175079633)) (node (lf 132507192074449) (lf 9076861015148939018260) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 96217938911371) (lf 963865983540813870) (lf 96217938911371) (lf 96217938911371)) (node (lf 93694038668630720082395158) (lf 9371729710346070769708) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728667) (lf 127553751547992) (lf 1728667) (lf 1728667)) (node (lf 8389566557) (lf 1107976775717814310) (lf 8389566557) (lf 8389566557))) (node (node (lf 5973155849) (lf 1080987063388209187) (lf 5973155849) (lf 5973155849)) (node (lf 1564831) (lf 7527172400960118521908) (lf 1564831) (lf 1564831)) (node (lf 1876069) (lf 7674737322161552801800) (lf 1876069) (lf 1876069)) (node (lf 3260709) (lf 8707908146763358076998) (lf 3260709) (lf 3260709))) (node (node (lf 12282290311) (lf 1008916274136809488) (lf 12282290311) (lf 12282290311)) (node (lf 110514274869385) (lf 9372026965513663807564) (lf 110514274869385) (lf 110514274869385)) (node (lf 68727060930637) (lf 6051207674188580175886) (lf 68727060930637) (lf 68727060930637)) (lf 3375457))) (node (node (node (lf 9597689991) (lf 1008892084880695324) (lf 9597689991) (lf 9597689991)) (node (lf 11879702701) (lf 8264916051025648255006) (lf 11879702701) (lf 11879702701)) (node (lf 134155184259268) (lf 792723697592205339) (lf 134155184259268) (lf 134155184259268)) (node (lf 68727329415221) (lf 8707655918795945803798) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10035244958226898321416) (lf 1008905279020490804) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 516147) (lf 8855355984270085161004) (lf 516147) (lf 516147)) (node (lf 2072797) (lf 1130538762373087342) (lf 2072797) (lf 2072797)) (node (lf 9408965512754617893054) (lf 8781541988576371720240) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10478020865789331144716) (lf 1144052854756982908) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1630403) (lf 9298167918430513791028) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 9003074032256896827400) (lf 16443547813) (lf 16443547813)) (node (lf 3457327) (lf 9076861061328427384936) (lf 3457327) (lf 3457327))) (node (node (lf 127555161325704) (lf 1135039055815114768) (lf 127555161325704) (lf 127555161325704)) (node (lf 1679437) (lf 1130485978969063432) (lf 1679437) (lf 1679437)) (node (lf 139104127590605) (lf 8560036925811680657422) (lf 139104127590605) (lf 139104127590605)) (lf 3539307)))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 1138821) (lf 1138821)) (node (lf 90673421238059478307651596) (lf 7379481341585722294300) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14966988999) (lf 882790748511567884) (lf 14966988999) (lf 14966988999)) (node (lf 16175194287) (lf 9076861011850404134926) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476770955) (lf 963857187447791646) (lf 11476770955) (lf 11476770955)) (node (lf 1482805) (lf 9371765731446508404766) (lf 1482805) (lf 1482805)) (node (lf 1108007568553951430) (lf 10402594872) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880247) (lf 9076734915458884042774) (lf 16577880247) (lf 16577880247))) (node (node (lf 2080563219) (lf 1144021519950659638) (lf 2080563219) (lf 2080563219)) (node (lf 2056347) (lf 8264961095818015064110) (lf 2056347) (lf 2056347)) (node (lf 17114587295) (lf 8781316786604770230280) (lf 17114587295) (lf 17114587295)) (node (lf 3244301) (lf 130849266401336) (lf 3244301) (lf 3244301))) (node (node (lf 15033680028) (lf 900814488306286608) (lf 15033680028) (lf 15033680028)) (node (lf 14430052551) (lf 8855446061760190873654) (lf 14430052551) (lf 14430052551)) (node (lf 15503777959) (lf 7674584201973245181964) (lf 15503777959) (lf 15503777959)) (lf 3195205))) (node (node (node (lf 1409359877) (lf 112155286855696) (lf 1409359877) (lf 1409359877)) (node (lf 61026184060967) (lf 8855256896282189807644) (lf 61026184060967) (lf 61026184060967)) (node (lf 53331750395921) (lf 698140415546802196) (lf 53331750395921) (lf 53331750395921)) (node (lf 7584194665) (lf 891794095985967124) (lf 7584194665) (lf 7584194665))) (node (node (lf 918820095354028164) (lf 963864884029186092) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 93091568025198314593222676) (lf 8855446048566051340318) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 104576584825608356753915930) (lf 1130533261996294212) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16510779624) (lf 8560226089090658467876) (lf 16510779624) (lf 16510779624))) (node (node (lf 963870385950048390) (lf 1080976073842098252) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12684992669) (lf 9298122879135705120814) (lf 12684992669) (lf 12684992669)) (node (lf 1876163) (lf 891787497708126216) (lf 1876163) (lf 1876163)) (node (lf 3473693) (lf 8707908145663846449220) (lf 3473693) (lf 3473693))) (node (node (lf 99517413499013) (lf 1008905279020367888) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874309) (lf 9371954905720602493000) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908937) (lf 7674737324360576057356) (lf 1908937) (lf 1908937)) (lf 3408215))) (node (node (node (lf 13221666949) (lf 734173611149213724) (lf 13221666949) (lf 13221666949)) (node (lf 7010555477762724118670) (lf 9371909845535072895004) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132506252353737) (lf 1130511268676403222) (lf 132506252353737) (lf 132506252353737)) (node (lf 132506789224625) (lf 738672808166719510) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11745353871) (lf 1080959579020197934) (lf 11745353871) (lf 11745353871)) (node (lf 93696104730989123407757334) (lf 9371756731943835041836) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810525) (lf 138004682096728) (lf 1810525) (lf 1810525)) (node (lf 1139548161054703804) (lf 96762929283120) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1261056277933637640) (lf 1135030259721961507) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 17114325175) (lf 9298059832039456702516) (lf 17114325175) (lf 17114325175)) (node (lf 7047258149) (lf 9002902895471056437256) (lf 7047258149) (lf 7047258149)) (node (lf 3211559) (lf 1044949469739286608) (lf 3211559) (lf 3211559))) (node (node (lf 11208532105) (lf 963882476215304208) (lf 11208532105) (lf 11208532105)) (node (lf 114912455598217) (lf 9371954913417183887446) (lf 114912455598217) (lf 114912455598217)) (node (lf 68726792233005) (lf 7231799294908138962958) (lf 68726792233005) (lf 68726792233005)) (lf 3490145))) (node (node (node (lf 10134610055) (lf 1080953531236483100) (lf 10134610055) (lf 10134610055)) (node (lf 16174686383) (lf 7379481342685233922078) (lf 16174686383) (lf 16174686383)) (node (lf 1098999269451923604) (lf 1130511269750145062) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16443662517) (lf 891795194289520662) (lf 16443662517) (lf 16443662517))) (node (node (lf 10035389090457605734408) (lf 1135006070465912884) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 417835) (lf 8855401020266358947884) (lf 417835) (lf 417835)) (node (lf 16980353181) (lf 630578718380752904) (lf 16980353181) (lf 16980353181)) (node (lf 8389533793) (lf 8707800048277673082928) (lf 8389533793) (lf 8389533793))) (node (node (lf 85837127663780156267462668) (lf 783712100156669968) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 97926681079912863791333380) (lf 9372080995515052818484) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449944167) (lf 639588118806249484) (lf 7449944167) (lf 7449944167)) (lf 3424565)) (node (node (lf 7181033515) (lf 6715326497336932417564) (lf 7181033515) (lf 7181033515)) (node (lf 59928551661581) (lf 882790748243132424) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298240007368016167116) (lf 882783596854050830) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3277173)))) (node (node (node (node (lf 1138823) (lf 86865915133968) (lf 1138823) (lf 1138823)) (node (lf 130304007577765) (lf 8855220867485170778140) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040648847) (lf 76971719745548) (lf 16040648847) (lf 16040648847)) (node (lf 17114718439) (lf 7674521155976508391444) (lf 17114718439) (lf 17114718439))) (node (node (lf 1155085) (lf 1080953531370700830) (lf 1155085) (lf 1155085)) (node (lf 29140480991253) (lf 8855337962174994251806) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108007568553853078) (lf 138004547862584) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577781975) (lf 8707908120375079010326) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838921751) (lf 963880284506996808) (lf 5838921751) (lf 5838921751)) (node (lf 4094074909) (lf 7527172397661583638574) (lf 4094074909) (lf 4094074909)) (node (lf 6510321753) (lf 7305586267904576503816) (lf 6510321753) (lf 6510321753)) (node (lf 3244303) (lf 7674737355146901635140) (lf 3244303) (lf 3244303))) (node (node (lf 1368227) (lf 1080958476085461008) (lf 1368227) (lf 1368227)) (node (lf 1646665) (lf 9372026953419035902006) (lf 1646665) (lf 1646665)) (node (lf 1621353597059760200) (lf 7674638245168773726220) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3162439))) (node (node (node (lf 4630618117) (lf 123156241842192) (lf 4630618117) (lf 4630618117)) (node (lf 61026049777679) (lf 8265042150715703230492) (lf 61026049777679) (lf 61026049777679)) (node (lf 62127843385361) (lf 85222083723284) (lf 62127843385361) (lf 62127843385361)) (node (lf 7584161873) (lf 8560226080294565445652) (lf 7584161873) (lf 7584161873))) (node (node (lf 1171471) (lf 1080958479508570156) (lf 1171471) (lf 1171471)) (node (lf 1098981675319574676) (lf 9372026940224896368670) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 2056413) (lf 1130517868967493702) (lf 2056413) (lf 2056413)) (node (lf 1040507) (lf 1107975676206186532) (lf 1040507) (lf 1040507))) (node (node (lf 3825393685) (lf 1144026468625399884) (lf 3825393685) (lf 3825393685)) (node (lf 4228309039) (lf 9371954891426951331886) (lf 4228309039) (lf 4228309039)) (node (lf 1892547) (lf 1071931485487300616) (lf 1892547) (lf 1892547)) (node (lf 3408159) (lf 9076870048736472842308) (lf 3408159) (lf 3408159))) (node (node (lf 30239724199943) (lf 900819985864507408) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729259970569) (lf 8265105227498765598796) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726091) (lf 8560226075896518934540) (lf 15906726091) (lf 15906726091)) (lf 3539287))) (node (node (node (lf 1543577607) (lf 783712101566103580) (lf 1543577607) (lf 1543577607)) (node (lf 8781505959783715618958) (lf 9298239962830412316700) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1990867) (lf 137998776336406) (lf 1990867) (lf 1990867)) (node (lf 1085497268139327664) (lf 7305658333195195957270) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 44531361898509) (lf 1135014320159031342) (lf 44531361898509) (lf 44531361898509)) (node (lf 855784546461073558) (lf 9297978762848117375020) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8389369933) (lf 1062977065811017832) (lf 8389369933) (lf 8389369933)) (node (lf 2089087) (lf 7305793455477668479024) (lf 2089087) (lf 2089087))) (node (node (lf 253979) (lf 1144037459110920259) (lf 253979) (lf 253979)) (node (lf 1564849) (lf 8855355988668131672116) (lf 1564849) (lf 1564849)) (node (lf 15906709733) (lf 8781587002582412951560) (lf 15906709733) (lf 15906709733)) (node (lf 3326247) (lf 8781713142954398154832) (lf 3326247) (lf 3326247))) (node (node (lf 11879620745) (lf 1144026463994478608) (lf 11879620745) (lf 11879620745)) (node (lf 8560226109437932765320) (lf 9298240000213807661152) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104127639757) (lf 8559964868217642598414) (lf 139104127639757) (lf 139104127639757)) (lf 3195235))) (node (node (node (lf 13355901063) (lf 1134992876326379548) (lf 13355901063) (lf 13355901063)) (node (lf 16174686381) (lf 9297942726354516951070) (lf 16174686381) (lf 16174686381)) (node (lf 48934106488855) (lf 1062940781927301158) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549813) (lf 1062931982679736342) (lf 16980549813) (lf 16980549813))) (node (node (lf 12013723795) (lf 900819991971561526) (lf 12013723795) (lf 12013723795)) (node (lf 1548459) (lf 9298167914032467279916) (lf 1548459) (lf 1548459)) (node (lf 6510338079) (lf 630578720528236552) (lf 6510338079) (lf 6510338079)) (node (lf 3219847) (lf 1107982273275953200) (lf 3219847) (lf 3219847))) (node (node (lf 1302559) (lf 1008892084880637968) (lf 1302559) (lf 1302559)) (node (lf 125907840344261) (lf 8855337975369133785142) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449927719) (lf 666609714423037964) (lf 7449927719) (lf 7449927719)) (lf 3424567)) (node (node (lf 15772016811) (lf 9297870667660967264284) (lf 15772016811) (lf 15772016811)) (node (lf 114912724082885) (lf 1130517864806744072) (lf 114912724082885) (lf 114912724082885)) (node (lf 9298226494919463764140) (lf 1062927584633225230) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3187075)))) (node (node (node (node (lf 1204363) (lf 95668450738192) (lf 1204363) (lf 1204363)) (node (lf 8707655931444491223180) (lf 7896017197248293535772) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1071978771065159822) (lf 1062934733606715404) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 9372026984762366017710) (lf 7674638249566820237332) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 42333143965709) (lf 1135014319085289502) (lf 42333143965709) (lf 42333143965709)) (node (lf 64325255864357) (lf 8265060166213724373022) (lf 64325255864357) (lf 64325255864357)) (node (lf 5973401673) (lf 891820488761327684) (lf 5973401673) (lf 5973401673)) (node (lf 140204310323383) (lf 7674638258362913259556) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 118208171532435) (lf 1135017065582231619) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389107741) (lf 9371846805035894243374) (lf 8389107741) (lf 8389107741)) (node (lf 15101305041) (lf 8707601867903835865096) (lf 15101305041) (lf 15101305041)) (node (lf 3490065) (lf 9076689904751377694788) (lf 3490065) (lf 3490065))) (node (node (lf 29140078338053) (lf 918829986595848208) (lf 29140078338053) (lf 29140078338053)) (node (lf 40136939708425) (lf 9298077857433082495048) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257865) (lf 936825693676175372) (lf 15638257865) (lf 15638257865)) (lf 3457353))) (node (node (node (lf 9463472261) (lf 131948912074768) (lf 9463472261) (lf 9463472261)) (node (lf 91277957943850287122137102) (lf 7896125283639350624284) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15101206733) (lf 137998642118676) (lf 15101206733) (lf 15101206733)) (node (lf 111225344864161882050265136) (lf 1062930883168370708) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 81604190059559036492267526) (lf 1135014320024813612) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 31339772796967) (lf 7527055302971760164908) (lf 31339772796967) (lf 31339772796967)) (node (lf 2056415) (lf 1130533262130511942) (lf 2056415) (lf 2056415)) (node (lf 2056435) (lf 891803991590617126) (lf 2056435) (lf 2056435))) (node (node (lf 5973155863) (lf 1080981571400237142) (lf 5973155863) (lf 5973155863)) (node (lf 8523341871) (lf 8264961099116549947444) (lf 8523341871) (lf 8523341871)) (node (lf 1925283) (lf 882780299661443080) (lf 1925283) (lf 1925283)) (node (lf 3522847) (lf 9076734941847163109446) (lf 3522847) (lf 3522847))) (node (node (lf 10847144912192639614982) (lf 1135007169977434128) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57730333745161) (lf 8855446073854818779212) (lf 57730333745161) (lf 57730333745161)) (node (lf 9224444023324234301610) (lf 1107962482066653196) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3473755))) (node (node (node (lf 4764852231) (lf 900805692213452828) (lf 4764852231) (lf 4764852231)) (node (lf 62125695688749) (lf 6715389548831227346974) (lf 62125695688749) (lf 62125695688749)) (node (lf 14161584277) (lf 1130534358420930582) (lf 14161584277) (lf 14161584277)) (node (lf 16577880275) (lf 7305703369191469744150) (lf 16577880275) (lf 16577880275))) (node (node (lf 26939175837705) (lf 819754099167117364) (lf 26939175837705) (lf 26939175837705)) (node (lf 1107989974220062870) (lf 9298059827641410191404) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101305037) (lf 1099008061853302892) (lf 15101305037) (lf 15101305037)) (node (lf 1148555360443678942) (lf 8781532981377116962864) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1302683) (lf 1135039060579942512) (lf 1302683) (lf 1302683)) (node (lf 581699) (lf 8855401024664405458996) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 1071931485487562760) (lf 16443613413) (lf 16443613413)) (node (lf 3506477) (lf 1108015258624950360) (lf 3506477) (lf 3506477))) (node (node (lf 96768164659336) (lf 1144031961552699408) (lf 96768164659336) (lf 96768164659336)) (node (lf 1679563) (lf 129752774959212) (lf 1679563) (lf 1679563)) (node (lf 132507057823917) (lf 9076473702282449567758) (lf 132507057823917) (lf 132507057823917)) (lf 3211625))) (node (node (node (lf 1140924423) (lf 1144021518205829148) (lf 1140924423) (lf 1140924423)) (node (lf 3557187603) (lf 8855247890182446678046) (lf 3557187603) (lf 3557187603)) (node (lf 103366625961301253300994070) (lf 96760781733915) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16980549861) (lf 882787996242837526) (lf 16980549861) (lf 16980549861))) (node (node (lf 29139004465171) (lf 963870381587324982) (lf 29139004465171) (lf 29139004465171)) (node (lf 1564843) (lf 9372080991117006307372) (lf 1564843) (lf 1564843)) (node (lf 15101321431) (lf 7674485120582419595272) (lf 15101321431) (lf 15101321431)) (node (lf 3449251) (lf 1044942872669356088) (lf 3449251) (lf 3449251))) (node (node (lf 10551960982613777399822) (lf 819741997224149008) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15369609413) (lf 8265060179407863906358) (lf 15369609413) (lf 15369609413)) (node (lf 16040927463) (lf 9002677717688710758412) (lf 16040927463) (lf 16040927463)) (lf 3359035)) (node (node (lf 24741897609229) (lf 6715389547731715719196) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886822541) (lf 1130531058946473992) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438324271) (lf 891790797451083790) (lf 69826438324271) (lf 69826438324271)) (lf 3416479))))) (node (node (node (node (node (lf 548871) (lf 3359103) (lf 548871) (lf 548871)) (node (lf 90671650296583557193433100) (lf 8855211860285916020764) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14027415751) (lf 1130538755527983112) (lf 14027415751) (lf 14027415751)) (node (lf 16175194343) (lf 1071934784022446094) (lf 16175194343) (lf 16175194343))) (node (node (lf 1006739467) (lf 900827138461597726) (lf 1006739467) (lf 1006739467)) (node (lf 12282388627) (lf 8264961087021922041886) (lf 12282388627) (lf 12282388627)) (node (lf 135804653068487) (lf 138001863180344) (lf 135804653068487) (lf 135804653068487)) (node (lf 13798700558169410289718) (lf 936831191771381782) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 12147990677) (lf 1135007172595253302) (lf 12147990677) (lf 12147990677)) (node (lf 2056371) (lf 9371756733043346669614) (lf 2056371) (lf 2056371)) (node (lf 14967038111) (lf 7674512142180183867400) (lf 14967038111) (lf 14967038111)) (node (lf 3293449) (lf 1062963868517138488) (lf 3293449) (lf 3293449))) (node (node (lf 15100797085) (lf 1134993975837704208) (lf 15100797085) (lf 15100797085)) (node (lf 12027736550504451858498) (lf 8855401025763917086774) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040911015) (lf 675616915825278988) (lf 16040911015) (lf 16040911015)) (lf 3350935))) (node (node (node (lf 7158066364012550996100) (lf 109955994902544) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941189349415) (lf 7379517370382741323804) (lf 26941189349415) (lf 26941189349415)) (node (lf 62127843418185) (lf 137998239203342) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856913489) (lf 7305793440084505690132) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 112710479093893) (lf 900827139401121836) (lf 112710479093893) (lf 112710479093893)) (node (lf 93091568025198314593337380) (lf 8855401012569777553438) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 778315) (lf 1044942876092203076) (lf 778315) (lf 778315)) (node (lf 16510779624) (lf 891802892078989348) (lf 16510779624) (lf 16510779624))) (node (node (lf 819742003734659206) (lf 963882483530252364) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12685058221) (lf 9371864819434403758126) (lf 12685058221) (lf 12685058221)) (node (lf 106994141370981130044981282) (lf 7674638242969750470664) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375389) (lf 1044942872669519940) (lf 3375389) (lf 3375389))) (node (node (lf 11611185285) (lf 1144009971319816208) (lf 11611185285) (lf 11611185285)) (node (lf 48933166964745) (lf 9371909869724328706120) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175145161) (lf 882782498684698636) (lf 16175145161) (lf 16175145161)) (lf 3539277))) (node (node (node (lf 11074117765) (lf 139648916504592) (lf 11074117765) (lf 11074117765)) (node (lf 131403384971407) (lf 8265105201110486532124) (lf 131403384971407) (lf 131403384971407)) (node (lf 123709085556937) (lf 82467130400790) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507191877809) (lf 738672806019235862) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10671480971) (lf 1008901984982138926) (lf 10671480971) (lf 10671480971)) (node (lf 93696104730989123407855654) (lf 8264952087519248678956) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2056395) (lf 138004279394392) (lf 2056395) (lf 2056395)) (node (lf 8389501021) (lf 8707908129171172032550) (lf 8389501021) (lf 8389501021))) (node (node (lf 1261038683465875464) (lf 1080987066810892384) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 2089151) (lf 7896107282434980642868) (lf 2089151) (lf 2089151)) (node (lf 7315726437) (lf 891787498916200456) (lf 7315726437) (lf 7315726437)) (node (lf 3309861) (lf 8781713137456840015942) (lf 3309861) (lf 3309861))) (node (node (lf 15503646887) (lf 1080973869248479248) (lf 15503646887) (lf 15503646887)) (node (lf 114912455614601) (lf 9372081008709192351820) (lf 114912455614601) (lf 114912455614601)) (node (lf 68727060930605) (lf 6124994650483552600078) (lf 68727060930605) (lf 68727060930605)) (lf 3408225))) (node (node (node (lf 10134560903) (lf 1008895937198424092) (lf 10134560903) (lf 10134560903)) (node (lf 11879702701) (lf 8855211861385427648542) (lf 11879702701) (lf 11879702701)) (node (lf 120960373522580) (lf 1062939682415673380) (lf 120960373522580) (lf 120960373522580)) (node (lf 1675403390463279156) (lf 8781442895090918227990) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 10035389073414974177288) (lf 1008913530995081268) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 516139) (lf 9298077842039919706156) (lf 516139) (lf 516139)) (node (lf 1810589) (lf 5239505895649074839560) (lf 1810589) (lf 1810589)) (node (lf 8523849841) (lf 9076689893756261417008) (lf 8523849841) (lf 8523849841))) (node (node (lf 10478164980977407000588) (lf 1144052852273938499) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1663171) (lf 9371954894725486215220) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 9076861008551869251592) (lf 15369543845) (lf 15369543845)) (node (lf 3506479) (lf 9076870070726705397868) (lf 3506479) (lf 3506479))) (node (node (lf 1400875) (lf 1144046255204073488) (lf 1400875) (lf 1400875)) (node (lf 59928820162635) (lf 1130494775062216712) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104127590573) (lf 792711603501269006) (lf 139104127590573) (lf 139104127590573)) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 1204357) (lf 1204357)) (node (lf 90673421238057828838834188) (lf 7527055294175667142684) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040730823) (lf 1130511268005314572) (lf 16040730823) (lf 16040730823)) (node (lf 17114718443) (lf 6124994653782087483412) (lf 17114718443) (lf 17114718443))) (node (node (lf 11476787339) (lf 1008895937332641822) (lf 11476787339) (lf 11476787339)) (node (lf 31339638579237) (lf 7527172388865490616350) (lf 31339638579237) (lf 31339638579237)) (node (lf 999917328870719638) (lf 16845045816) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17114783975) (lf 1044917583902081046) (lf 17114783975) (lf 17114783975))) (node (node (lf 2080563207) (lf 918844286085726280) (lf 2080563207) (lf 2080563207)) (node (lf 9224227824150015983770) (lf 8855256906177794457646) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843297) (lf 6124994647185017716744) (lf 1843297) (lf 1843297)) (node (lf 3293453) (lf 135247849783352) (lf 3293453) (lf 3293453))) (node (node (lf 303139) (lf 918828887084204048) (lf 303139) (lf 303139)) (node (lf 15503909063) (lf 9298167919530025418806) (lf 15503909063) (lf 15503909063)) (node (lf 1908841) (lf 738667310608580620) (lf 1908841) (lf 1908841)) (lf 3227973))) (node (node (node (lf 2483101701) (lf 112163272884240) (lf 2483101701) (lf 2483101701)) (node (lf 61026184060943) (lf 9297978754052024352796) (lf 61026184060943) (lf 61026184060943)) (node (lf 62127843418129) (lf 1130485979774369812) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129722695761) (lf 8560181044298291658772) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 918828891447050372) (lf 1008900885470511148) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702322458773) (lf 9298167906335885885470) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827037) (lf 1130534361507938372) (lf 1827037) (lf 1827037)) (node (lf 2015464) (lf 9002947946860493013028) (lf 2015464) (lf 2015464))) (node (node (lf 963870386419851398) (lf 1135019264605519939) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 16980091053) (lf 9371909855430677545006) (lf 16980091053) (lf 16980091053)) (node (lf 1876131) (lf 936823494652919816) (lf 1876131) (lf 1876131)) (node (lf 3490077) (lf 8781713136357328388164) (lf 3490077) (lf 3490077))) (node (node (lf 125906229502117) (lf 1080962874132037648) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120437257) (lf 9298239987019668127816) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449976939) (lf 891789697939456012) (lf 7449976939) (lf 7449976939)) (lf 3424599))) (node (node (node (lf 13221798021) (lf 711654507528044572) (lf 13221798021) (lf 13221798021)) (node (lf 8781505959783715651750) (lf 8855446047466539712540) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1080987069898653896) (lf 1130512368188047382) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1085498367919587504) (lf 9076536757075279380502) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 783713206178758790) (lf 1080959575597277230) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93696104730988573316399126) (lf 7379517379178834346028) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510321741) (lf 138005084799064) (lf 6510321741) (lf 6510321741)) (node (lf 1139548161054572732) (lf 1044931877552980016) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1261056277933621256) (lf 1135030262339436640) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 12819226783) (lf 9371846808334429126708) (lf 12819226783) (lf 12819226783)) (node (lf 7852564549) (lf 936823495189987336) (lf 7852564549) (lf 7852564549)) (node (lf 3227943) (lf 1062963868517204048) (lf 3227943) (lf 3227943))) (node (node (lf 11879637129) (lf 1008918473160097808) (lf 11879637129) (lf 11879637129)) (node (lf 128106595131529) (lf 9298239994716249522262) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104396091627) (lf 7305586271203111387150) (lf 139104396091627) (lf 139104396091627)) (lf 3514795))) (node (node (node (lf 11208351879) (lf 1080949679992627228) (lf 11208351879) (lf 11208351879)) (node (lf 16174686383) (lf 7895990176750040891422) (lf 16174686383) (lf 16174686383)) (node (lf 134155184144532) (lf 1130512369261789222) (lf 134155184144532) (lf 134155184144532)) (node (lf 16980549875) (lf 936831191234314262) (lf 16980549875) (lf 16980549875))) (node (node (lf 1543675923) (lf 1144013272338382900) (lf 1543675923) (lf 1543675923)) (node (lf 94905178124558540946620442) (lf 9298122878036193493036) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1826911) (lf 7231754255613330292744) (lf 1826911) (lf 1826911)) (node (lf 3162371) (lf 1044931877553242160) (lf 3162371) (lf 3162371))) (node (node (lf 10537312397) (lf 900805692213133328) (lf 10537312397) (lf 10537312397)) (node (lf 11953940559313576148996) (lf 7527172402059630149686) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7986815079) (lf 5534689831825006821388) (lf 7986815079) (lf 7986815079)) (lf 3473717)) (node (node (lf 11745468587) (lf 7379409283991684235292) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114947140) (lf 1130511267736879112) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298240007368016167084) (lf 891790796243009550) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 94568939094032) (lf 1204359) (lf 1204359)) (node (lf 130303739076749) (lf 9297942725255005323292) (lf 130303739076749) (lf 130303739076749)) (node (lf 1071978771065159878) (lf 85221547114508) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 140203773452463) (lf 675621313871790100) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 24740152582155) (lf 1080950779504255006) (lf 24740152582155) (lf 24740152582155)) (node (lf 64324987412517) (lf 9298059819944828796958) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798001593970114710) (lf 138004682096696) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 9076861016248450646038) (lf 16577781943) (lf 16577781943))) (node (node (lf 30238650327059) (lf 1008916274136809507) (lf 30238650327059) (lf 30238650327059)) (node (lf 8389107765) (lf 8265042160611307880494) (lf 8389107765) (lf 8389107765)) (node (lf 6510288977) (lf 7674521149379438624776) (lf 6510288977) (lf 6510288977)) (node (lf 3375377) (lf 891820484265033796) (lf 3375377) (lf 3375377))) (node (node (lf 1400995) (lf 1135001672419213328) (lf 1400995) (lf 1400995)) (node (lf 44535120453701) (lf 9372080996614564446262) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621357445551800392) (lf 792710506137124876) (lf 1621357445551800392) (lf 1621357445551800392)) (lf 3211591))) (node (node (node (lf 2483200005) (lf 123151745310736) (lf 2483200005) (lf 2483200005)) (node (lf 91276186993368266130636814) (lf 8855337961075482624028) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 62128917192721) (lf 81372115304468) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584161841) (lf 8707800032884510294036) (lf 7584161841) (lf 7584161841))) (node (node (lf 25839664226315) (lf 1080971124496269356) (lf 25839664226315) (lf 25839664226315)) (node (lf 1098977826827436180) (lf 9372080983420424912926) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1810587) (lf 108862053744710) (lf 1810587) (lf 1810587)) (node (lf 1007723) (lf 8707908128071660404772) (lf 1007723) (lf 1007723))) (node (node (lf 5972877333) (lf 1008923970718318659) (lf 5972877333) (lf 5972877333)) (node (lf 4228309023) (lf 9298239972726016966702) (lf 4228309023) (lf 4228309023)) (node (lf 1892515) (lf 1098953083654176776) (lf 1892515) (lf 1892515)) (node (lf 3440927) (lf 936857580050448454) (lf 3440927) (lf 3440927))) (node (node (lf 56628540203047) (lf 918834384642424848) (lf 56628540203047) (lf 56628540203047)) (node (lf 57730333810761) (lf 8855401037858544992332) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906726059) (lf 8707800028486463782924) (lf 15906726059) (lf 15906726059)) (lf 3359067))) (node (node (node (lf 2617319431) (lf 810733699330375708) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959233624260750) (lf 9372026939125384740892) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309215443) (lf 1130531059885998102) (lf 16309215443) (lf 16309215443)) (node (lf 7986913395) (lf 747680007421476886) (lf 7986913395) (lf 7986913395))) (node (node (lf 26939175854089) (lf 1144009973803499566) (lf 26939175854089) (lf 26939175854089)) (node (lf 1107989974220161190) (lf 9371765739143089799212) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6241755165) (lf 1130533264412213352) (lf 6241755165) (lf 6241755165)) (node (lf 8523800687) (lf 882802289893998640) (lf 8523800687) (lf 8523800687))) (node (node (lf 221203) (lf 1144037463741677664) (lf 221203) (lf 221203)) (node (lf 1548465) (lf 9298077846437966217268) (lf 1548465) (lf 1548465)) (node (lf 16443580645) (lf 9076734907762302648328) (lf 16443580645) (lf 16443580645)) (node (lf 3375405) (lf 9076861048134287851600) (lf 3375405) (lf 3375405))) (node (node (lf 15637815461) (lf 1008923970718318608) (lf 15637815461) (lf 15637815461)) (node (lf 1044945627757707400) (lf 9372026976508780085344) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104127639725) (lf 8707538820807587446798) (lf 139104127639725) (lf 139104127639725)) (lf 3309923))) (node (node (node (lf 13356032135) (lf 1135014318951071772) (lf 13356032135) (lf 13356032135)) (node (lf 1974449) (lf 9371729702649489375262) (lf 1974449) (lf 1974449)) (node (lf 65426915254295) (lf 1130533259983028262) (lf 65426915254295) (lf 65426915254295)) (node (lf 2007269) (lf 1098960780235571222) (lf 2007269) (lf 2007269))) (node (node (lf 14161207443) (lf 900827140072210486) (lf 14161207443) (lf 14161207443)) (node (lf 1548443) (lf 9371954890327439704108) (lf 1548443) (lf 1548443)) (node (lf 8523604055) (lf 8559919828922833928200) (lf 8523604055) (lf 8523604055)) (node (lf 3293443) (lf 9076861030542101807152) (lf 3293443) (lf 3293443))) (node (node (lf 10551816850382935736334) (lf 1080949679992307728) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 112713432342661) (lf 9298059833138968330294) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986798663) (lf 7231790286609372577804) (lf 7986798663) (lf 7986798663)) (lf 3506487)) (node (node (lf 8633859947400709554314) (lf 9371657643955939688476) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 112713566560397) (lf 85221278679048) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298240007367613317292) (lf 1098956382189060110) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3219847)))) (node (node (node (node (lf 1335435) (lf 98966985670672) (lf 1335435) (lf 1335435)) (node (lf 8707709976289488486540) (lf 8264952078723155656732) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1071978771065127054) (lf 1130533258238197772) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1974385) (lf 792714904183635988) (lf 1974385) (lf 1974385))) (node (node (lf 42334217707533) (lf 1144003926154002462) (lf 42334217707533) (lf 42334217707533)) (node (lf 64325255864341) (lf 8855355976573503766558) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510288969) (lf 1130512371275055172) (lf 6510288969) (lf 6510288969)) (node (lf 140204310192311) (lf 792723700276658212) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 100615985488007) (lf 1135017070347386952) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548469) (lf 7896125293534955274286) (lf 1548469) (lf 1548469)) (node (lf 123709958095056) (lf 7305658325498614562824) (lf 123709958095056) (lf 123709958095056)) (node (lf 3522833) (lf 936856480538820676) (lf 3522833) (lf 3522833))) (node (node (lf 55528894341157) (lf 963865983540641808) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852103) (lf 9371864833728054919240) (lf 48933703852103) (lf 48933703852103)) (node (lf 1908967) (lf 76971719983116) (lf 1908967) (lf 1908967)) (lf 3375437))) (node (node (node (lf 10000343173) (lf 131954482479120) (lf 10000343173) (lf 10000343173)) (node (lf 91277957943849737030778894) (lf 8265060165114212745244) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16174948557) (lf 1062934734143586324) (lf 16174948557) (lf 16174948557)) (node (lf 132507192107241) (lf 1071938082557329428) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9961376916589078724614) (lf 1144008871808360492) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 31339772698647) (lf 8264925065921484406828) (lf 31339772698647) (lf 31339772698647)) (node (lf 1826971) (lf 1130534361642156102) (lf 1826971) (lf 1826971)) (node (lf 2056427) (lf 8707800042780114944038) (lf 2056427) (lf 2056427))) (node (node (lf 3825377289) (lf 1135024762163740739) (lf 3825377289) (lf 3825377289)) (node (lf 8523341855) (lf 8855256909476329340980) (lf 8523341855) (lf 8523341855)) (node (lf 1990851) (lf 8560172030501967134728) (lf 1990851) (lf 1990851)) (node (lf 3178789) (lf 1044943972181147718) (lf 3178789) (lf 3178789))) (node (node (lf 88859811120685952352403462) (lf 1144014369366392848) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99135164195684672269221896) (lf 9298167931624653324364) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1941613) (lf 9076861010750892507148) (lf 1941613) (lf 1941613)) (lf 3490139))) (node (node (node (lf 2617434119) (lf 900827138327379996) (lf 2617434119) (lf 2617434119)) (node (lf 62125695688721) (lf 7379472335485979164702) (lf 62125695688721) (lf 62125695688721)) (node (lf 16443482309) (lf 1130537656955863062) (lf 16443482309) (lf 16443482309)) (node (lf 16577880243) (lf 7674638250666331865110) (lf 16577880243) (lf 16577880243))) (node (node (lf 44531361882121) (lf 900818892459933748) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825655861) (lf 9371846803936382615596) (lf 3825655861) (lf 3825655861)) (node (lf 16980386013) (lf 1130537662727225452) (lf 16980386013) (lf 16980386013)) (node (lf 1148555360443678910) (lf 891809489148756016) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1269907) (lf 1144046257687216240) (lf 1269907) (lf 1269907)) (node (lf 614467) (lf 9298122882434240004148) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 1098953083654438920) (lf 15906676933) (lf 15906676933)) (node (lf 3359023) (lf 1108016358136594520) (lf 3359023) (lf 3359023))) (node (node (lf 127555161342116) (lf 1080987063388209168) (lf 127555161342116) (lf 127555161342116)) (node (lf 15772262603) (lf 698134917183275016) (lf 15772262603) (lf 15772262603)) (node (lf 139104396091597) (lf 7674584203072756809742) (lf 139104396091597) (lf 139104396091597)) (lf 3260777))) (node (node (node (lf 4899086345) (lf 774708756708950046) (lf 4899086345) (lf 4899086345)) (node (lf 7717953587) (lf 9297969747952281223198) (lf 7717953587) (lf 7717953587)) (node (lf 103367511432038939215151126) (lf 96765278093360) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549813) (lf 8707745990788493377558) (lf 16980549813) (lf 16980549813))) (node (node (lf 3557007381) (lf 1008906378532118582) (lf 3557007381) (lf 3557007381)) (node (lf 1564827) (lf 7527082325669036064814) (lf 1564827) (lf 1564827)) (node (lf 1843423) (lf 639585919782993928) (lf 1843423) (lf 1843423)) (node (lf 3482023) (lf 108857557303352) (lf 3482023) (lf 3482023))) (node (node (lf 10671546511) (lf 900806791724777488) (lf 10671546511) (lf 10671546511)) (node (lf 13758931077) (lf 8855355989767643299894) (lf 13758931077) (lf 13758931077)) (node (lf 16577798375) (lf 6493929530858903093260) (lf 16577798375) (lf 16577798375)) (lf 3391803)) (node (node (lf 26941055082509) (lf 7379472334386467536924) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132676) (lf 1062934733338279944) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826438291503) (lf 8560181040999756775438) (lf 69826438291503) (lf 69826438291503)) (lf 3441021))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421238059478307651620) (lf 9297933718055750565916) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16040730827) (lf 698136016963354636) (lf 16040730827) (lf 16040730827)) (node (lf 17114734831) (lf 1107963581578280974) (lf 17114734831) (lf 17114734831))) (node (node (lf 80396297311661228071944203) (lf 918821190502998046) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 16308953267) (lf 8855256897381701435422) (lf 16308953267) (lf 16308953267)) (node (lf 122609976533143) (lf 138001997414456) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114783987) (lf 8560226081394077073430) (lf 17114783987) (lf 17114783987))) (node (node (lf 810733704834072708) (lf 1135007169977540662) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1400987) (lf 7379517380278345973806) (lf 1400987) (lf 1400987)) (node (lf 2089183) (lf 666607517547266056) (lf 2089183) (lf 2089183)) (node (lf 3326217) (lf 127550328864824) (lf 3326217) (lf 3326217))) (node (node (lf 1843359) (lf 1144001175226662928) (lf 1843359) (lf 1843359)) (node (lf 12027736542807803314182) (lf 9298122883533751631926) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577781959) (lf 8707538819708075819020) (lf 16577781959) (lf 16577781959)) (lf 3547567))) (node (node (node (lf 1089541) (lf 109962102112272) (lf 1089541) (lf 1089541)) (node (lf 26941189349391) (lf 7896026204447548293148) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535388905489) (lf 137998239465486) (lf 44535388905489) (lf 44535388905489)) (node (lf 7584211025) (lf 882786896731209748) (lf 7584211025) (lf 7584211025))) (node (node (lf 112711552966797) (lf 918828892922937388) (lf 112711552966797) (lf 112711552966797)) (node (lf 93091568025198314593337364) (lf 9298122870339612098590) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 679963) (lf 1130531062973005892) (lf 679963) (lf 679963)) (node (lf 16510779624) (lf 9076689887159191650340) (lf 16510779624) (lf 16510779624))) (node (node (lf 963857191810515078) (lf 1008918473160097859) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12685058205) (lf 8265105211006091182126) (lf 12685058205) (lf 12685058205)) (node (lf 1892581) (lf 792708307113869320) (lf 1892581) (lf 1892581)) (node (lf 3391773) (lf 1062957271447437380) (lf 3391773) (lf 3391773))) (node (node (lf 15369347237) (lf 900818886352863248) (lf 15369347237) (lf 15369347237)) (node (lf 57729259986953) (lf 8855446071655795523656) (lf 57729259986953) (lf 57729259986953)) (node (lf 1974505) (lf 8560172032700990390284) (lf 1974505) (lf 1974505)) (lf 3244369))) (node (node (node (lf 13221601413) (lf 139646432993296) (lf 13221601413) (lf 13221601413)) (node (lf 105015105872015) (lf 8855401011470265925660) (lf 105015105872015) (lf 105015105872015)) (node (lf 132505178579145) (lf 85222217941014) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057856721) (lf 7305649325995941199894) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 96217938911367) (lf 1008901980485607470) (lf 96217938911367) (lf 96217938911367)) (node (lf 93696104730989123407855638) (lf 8855247897879028072492) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1663131) (lf 129752774836312) (lf 1663131) (lf 1663131)) (node (lf 114852565098911132447113276) (lf 9076861025044543668262) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1261056275651919880) (lf 1080987063388209219) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12819292335) (lf 8265042163909842763828) (lf 12819292335) (lf 12819292335)) (node (lf 7852597349) (lf 8560181037701221892104) (lf 7852597349) (lf 7852597349)) (node (lf 3326245) (lf 9076861042636729712710) (lf 3326245) (lf 3326245))) (node (node (lf 8486322024707295297670) (lf 1135017065582231568) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595147913) (lf 8855446079352376918102) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129722466349) (lf 6493929531958414721038) (lf 62129722466349) (lf 62129722466349)) (lf 3440993))) (node (node (node (lf 11208302727) (lf 1008892084880957468) (lf 11208302727) (lf 11208302727)) (node (lf 132503030849709) (lf 9297933719155262193694) (lf 132503030849709) (lf 132503030849709)) (node (lf 134155184259220) (lf 91263223513115) (lf 134155184259220) (lf 134155184259220)) (node (lf 16980549875) (lf 9002803823975835500566) (lf 16980549875) (lf 16980549875))) (node (node (lf 10035389090457605750796) (lf 1080962877555081268) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 516123) (lf 9371864818334892130348) (lf 516123) (lf 516123)) (node (lf 16980353229) (lf 5460866824533992112136) (lf 16980353229) (lf 16980353229)) (node (lf 8523849825) (lf 936845485422542896) (lf 8523849825) (lf 8523849825))) (node (node (lf 10478164998020038606868) (lf 1144052856904466556) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1728707) (lf 9298239976024551850036) (lf 1728707) (lf 1728707)) (node (lf 9003074085041038983332) (lf 6493893502061884063756) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3244337) (lf 9076897092324469669996) (lf 3244337) (lf 3244337))) (node (node (lf 3154485291) (lf 1144052852273938448) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162629) (lf 792708304429342728) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307497500845) (lf 7674638246268285353998) (lf 130307497500845) (lf 130307497500845)) (lf 3457393)))) (node (node (node (node (lf 1335429) (lf 89620666875920) (lf 1335429) (lf 1335429)) (node (lf 90673421238059478307602444) (lf 7895990175650529263644) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027382927) (lf 891797947766325260) (lf 14027382927) (lf 14027382927)) (node (lf 140203773485231) (lf 6493929535256949604372) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 13624270987) (lf 1008893184392585246) (lf 13624270987) (lf 13624270987)) (node (lf 31339638579221) (lf 7896107270340352737310) (lf 31339638579221) (lf 31339638579221)) (node (lf 1108007568553951382) (lf 138004279394360) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17114783959) (lf 1062931982679998486) (lf 17114783959) (lf 17114783959))) (node (node (lf 3691241495) (lf 918844288233209928) (lf 3691241495) (lf 3691241495)) (node (lf 1548349) (lf 9297978763947629002798) (lf 1548349) (lf 1548349)) (node (lf 6510338137) (lf 6493929528659879837704) (lf 6510338137) (lf 6510338137)) (node (lf 3162383) (lf 1062977062656868408) (lf 3162383) (lf 3162383))) (node (node (lf 319523) (lf 963864884028997648) (lf 319523) (lf 319523)) (node (lf 14430036103) (lf 9371954895824997842998) (lf 14430036103) (lf 14430036103)) (node (lf 1621357445551800420) (lf 792710503989641228) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3293509))) (node (node (node (lf 4630585349) (lf 117658683621392) (lf 4630585349) (lf 4630585349)) (node (lf 25841409253391) (lf 9371765730346996776988) (lf 25841409253391) (lf 25841409253391)) (node (lf 62128917192777) (lf 747682760227078164) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584194641) (lf 8707754996888236507156) (lf 7584194641) (lf 7584194641))) (node (node (lf 918828892453707914) (lf 1008900880973979692) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 846776247694688404) (lf 9371954882630858309662) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1810643) (lf 1107993270875504708) (lf 1810643) (lf 1810643)) (node (lf 1999080) (lf 9076734923155465437220) (lf 1999080) (lf 1999080))) (node (node (lf 7896026205551422750854) (lf 1135019269370642508) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16980091037) (lf 8855446057362144362542) (lf 16980091037) (lf 16980091037)) (node (lf 1925351) (lf 74772696727560) (lf 1925351) (lf 1925351)) (node (lf 3522845) (lf 9003074065242245660740) (lf 3522845) (lf 3522845))) (node (node (lf 8412526040113556504708) (lf 1135006070465789968) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333745221) (lf 9372026963314640552008) (lf 57730333745221) (lf 57730333745221)) (node (lf 109412288176133265261412394) (lf 8560181039900245147660) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3473751))) (node (node (node (lf 1105927) (lf 774708756574732316) (lf 1105927) (lf 1105927)) (node (lf 8781442908838841073806) (lf 9298167905236374257692) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728595) (lf 1130517865746268182) (lf 1728595) (lf 1728595)) (node (lf 1085498367919390896) (lf 6494001593950499291158) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 9346855575561) (lf 1135002774548742190) (lf 9346855575561) (lf 9346855575561)) (node (lf 135801968418967) (lf 8264961094718503436332) (lf 135801968418967) (lf 135801968418967)) (node (lf 8389402717) (lf 135250333057112) (lf 8389402717) (lf 8389402717)) (node (lf 1139548160517701820) (lf 1062946276330897456) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1269787) (lf 1135030259721961539) (lf 1269787) (lf 1269787)) (node (lf 17114325167) (lf 7896125296833490157620) (lf 17114325167) (lf 17114325167)) (node (lf 7852564517) (lf 8560226073697495678984) (lf 7852564517) (lf 7852564517)) (node (lf 3260711) (lf 1107999865461997648) (lf 3260711) (lf 3260711))) (node (node (lf 15637815463) (lf 1080976068271767568) (lf 15637815463) (lf 15637815463)) (node (lf 128107132035209) (lf 9372026971011221946454) (lf 128107132035209) (lf 128107132035209)) (node (lf 132507057873101) (lf 7674521152677973508110) (lf 132507057873101) (lf 132507057873101)) (lf 3539297))) (node (node (node (lf 13355835527) (lf 1080971123422527516) (lf 13355835527) (lf 13355835527)) (node (lf 1450157) (lf 8264925058224903012382) (lf 1450157) (lf 1450157)) (node (lf 1761367) (lf 1130517866820010022) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 82469278122006) (lf 16980549861) (lf 16980549861))) (node (node (lf 10134659219) (lf 1144013269854871604) (lf 10134659219) (lf 10134659219)) (node (lf 1564861) (lf 9371909854331165917228) (lf 1564861) (lf 1564861)) (node (lf 6510338135) (lf 7305541231908302716936) (lf 6510338135) (lf 6510338135)) (node (lf 3187075) (lf 1062946276331159600) (lf 3187075) (lf 3187075))) (node (node (lf 14832345229) (lf 918820090991050768) (lf 14832345229) (lf 14832345229)) (node (lf 11953940561512599404548) (lf 7896107283534492270646) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047274567) (lf 6051198665889813790732) (lf 7047274567) (lf 7047274567)) (lf 3359031)) (node (node (lf 15772000427) (lf 7895918118056491204636) (lf 15772000427) (lf 15772000427)) (node (lf 100344237589254090412032012) (lf 891797947497889800) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8855504637150434525356) (lf 936826793187803150) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3277175)))) (node (node (node (node (lf 1335431) (lf 94562496643088) (lf 1335431) (lf 1335431)) (node (lf 6936768500368374268044) (lf 9371729701549977747484) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 999913480043151502) (lf 1044920335097200652) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16040911023) (lf 7674584206371291693076) (lf 16040911023) (lf 16040911023))) (node (node (lf 24740152582149) (lf 1134996726899245086) (lf 24740152582149) (lf 24740152582149)) (node (lf 64324987412501) (lf 9371846796239801221150) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332287348809) (lf 138005084799032) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577650871) (lf 7674593222366639472676) (lf 16577650871) (lf 16577650871))) (node (node (lf 47832447049751) (lf 1008916274136809539) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094009373) (lf 8855337970971087274030) (lf 4094009373) (lf 4094009373)) (node (lf 12986944728738600517712) (lf 675614716802023432) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408145) (lf 8560181070686570725444) (lf 3408145) (lf 3408145))) (node (node (lf 1466531) (lf 1144008871808172048) (lf 1466531) (lf 1466531)) (node (lf 48933166964805) (lf 8265060189303468556360) (lf 48933166964805) (lf 48933166964805)) (node (lf 1621357445551784008) (lf 8560081960708442816524) (lf 1621357445551784008) (lf 1621357445551784008)) (lf 3293511))) (node (node (node (lf 4630683653) (lf 123158389325840) (lf 4630683653) (lf 4630683653)) (node (lf 91277957943850287122169894) (lf 9298059818845317169180) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12396716465226405969936) (lf 137998641856532) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 62129454063665) (lf 9076734914359372414996) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 25839664226311) (lf 1135001675037114412) (lf 25839664226311) (lf 25839664226311)) (node (lf 1098981675319459988) (lf 6641611587432091074604) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1827027) (lf 138001997561926) (lf 1827027) (lf 1827027)) (node (lf 2072827) (lf 9076861023945032040484) (lf 2072827) (lf 2072827))) (node (node (lf 3825393673) (lf 1008923977362178134) (lf 3825393673) (lf 3825393673)) (node (lf 8523341879) (lf 9372026949020989390894) (lf 8523341879) (lf 8523341879)) (node (lf 1990891) (lf 7305793433487435923464) (lf 1990891) (lf 1990891)) (node (lf 3473695) (lf 8560226107782356140102) (lf 3473695) (lf 3473695))) (node (node (lf 10846928735012479320070) (lf 1008906378532012048) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933703852041) (lf 9298122895628379537484) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040943819) (lf 1044912086343942156) (lf 16040943819) (lf 16040943819)) (lf 3391835))) (node (node (node (lf 4764803079) (lf 819744752848519196) (lf 4764803079) (lf 4764803079)) (node (lf 1450033) (lf 9372080982320913285148) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 1062934734277804054) (lf 14430134419) (lf 14430134419)) (node (lf 16577896691) (lf 8781397859094644441110) (lf 16577896691) (lf 16577896691))) (node (node (lf 44531361898505) (lf 1144009971319988270) (lf 44531361898505) (lf 44531361898505)) (node (lf 1107989974220161174) (lf 8265042159511796252716) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8389369885) (lf 1071986464089030764) (lf 8389369885) (lf 8389369885)) (node (lf 115457101795695841518534718) (lf 8560172052492199690288) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 221195) (lf 1135039058432458864) (lf 221195) (lf 221195)) (node (lf 12752224432) (lf 9371864822732938641460) (lf 12752224432) (lf 12752224432)) (node (lf 15638241477) (lf 1044909887320686600) (lf 15638241477) (lf 15638241477)) (node (lf 3391789) (lf 1062977062656868440) (lf 3391789) (lf 3391789))) (node (node (lf 15637717129) (lf 1080981565829988368) (lf 15637717129) (lf 15637717129)) (node (lf 1044949476249747592) (lf 9372081019704308629600) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104396091621) (lf 8781325797102559870990) (lf 139104396091621) (lf 139104396091621)) (lf 3342691))) (node (node (node (lf 7305658333200028598407) (lf 1144003926019784732) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1466419) (lf 7379508364282998194206) (lf 1466419) (lf 1466419)) (node (lf 65426780905495) (lf 1130534359494672422) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443547829) (lf 7305793441184017317910) (lf 16443547829) (lf 16443547829))) (node (node (lf 14161436819) (lf 918834384642531382) (lf 14161436819) (lf 14161436819)) (node (lf 2056381) (lf 9298239971626505338924) (lf 2056381) (lf 2056381)) (node (lf 6376054815) (lf 8707493781512778776584) (lf 6376054815) (lf 6376054815)) (node (lf 3326211) (lf 891820483057057848) (lf 3326211) (lf 3326211))) (node (node (lf 10551960965571011592206) (lf 1134992876326060048) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15369576645) (lf 9371846809433940754486) (lf 15369576645) (lf 15369576645)) (node (lf 7986798631) (lf 8559955859918876213260) (lf 7986798631) (lf 7986798631)) (lf 3522871)) (node (node (lf 1417261) (lf 6420241642551826022428) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 137997836812296) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 7305793436785970806798) (lf 1957999) (lf 1957999)) (lf 3375485)))) (node (node (node (node (lf 1597579) (lf 98960543219728) (lf 1597579) (lf 1597579)) (node (lf 8707709974640019669132) (lf 8855247889082935050268) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071978770662473870) (lf 1130534357749841932) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129856946281) (lf 81369766494228) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 42334217805837) (lf 1144001175226966046) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538661720085) (lf 9298077834343338311710) (lf 33538661720085) (lf 33538661720085)) (node (lf 778333) (lf 1130517868833275972) (lf 778333) (lf 778333)) (node (lf 135805189939383) (lf 936838887815708708) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 118208171532423) (lf 1144024264971190339) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548461) (lf 8265060175009817395246) (lf 1548461) (lf 1548461)) (node (lf 843877) (lf 792708304966385672) (lf 843877) (lf 843877)) (node (lf 3375385) (lf 8560226106682844512324) (lf 3375385) (lf 3375385))) (node (node (lf 10773348923200854310916) (lf 1008901980485435408) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729796874311) (lf 8265105225299742343240) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175145189) (lf 1062926485121597452) (lf 16175145189) (lf 16175145189)) (lf 3391821))) (node (node (node (lf 11074084997) (lf 138549404860432) (lf 11074084997) (lf 11074084997)) (node (lf 97318524477583) (lf 8855355975473992138780) (lf 97318524477583) (lf 97318524477583)) (node (lf 15101206729) (lf 1107970730417373204) (lf 15101206729) (lf 15101206729)) (node (lf 132507192107217) (lf 1107966880113164308) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 9961448974183116652550) (lf 1144021519279570988) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 65424767508519) (lf 8855220876281263800364) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728715) (lf 1130538759688732742) (lf 1728715) (lf 1728715)) (node (lf 2072701) (lf 1062940778773020710) (lf 2072701) (lf 2072701))) (node (node (lf 5972860937) (lf 1135024766928781398) (lf 5972860937) (lf 5972860937)) (node (lf 1564855) (lf 9297978767246163886132) (lf 1564855) (lf 1564855)) (node (lf 1990819) (lf 8707745983091911983112) (lf 1990819) (lf 1990819)) (node (lf 3195173) (lf 1062958370959065158) (lf 3195173) (lf 3195173))) (node (node (lf 12282355879) (lf 918844280247222288) (lf 12282355879) (lf 12282355879)) (node (lf 114912455614661) (lf 9371954907919625748556) (lf 114912455614661) (lf 114912455614661)) (node (lf 68726792478765) (lf 6493920524759159963662) (lf 68726792478765) (lf 68726792478765)) (lf 3539291))) (node (node (node (lf 4764917767) (lf 918820090991370268) (lf 4764917767) (lf 4764917767)) (node (lf 62125695672337) (lf 7527046288075924013086) (lf 62125695672337) (lf 62125695672337)) (node (lf 14832672917) (lf 1130538756467507222) (lf 14832672917) (lf 14832672917)) (node (lf 9224480056519836713138) (lf 792716003695263766) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44533509398541) (lf 963869287243235380) (lf 44533509398541) (lf 44533509398541)) (node (lf 171527639580724) (lf 7896125292435443646508) (lf 171527639580724) (lf 171527639580724)) (node (lf 15101304989) (lf 1108015261108060268) (lf 15101304989) (lf 15101304989)) (node (lf 1148555360443547838) (lf 8560181059691454447664) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1269899) (lf 1144046255204073539) (lf 1269899) (lf 1269899)) (node (lf 680003) (lf 9371909858729212428340) (lf 680003) (lf 680003)) (node (lf 15906676901) (lf 1107960283043397640) (lf 15906676901) (lf 15906676901)) (node (lf 3408175) (lf 8781713156148537688168) (lf 3408175) (lf 3408175))) (node (node (lf 127554490237064) (lf 1135030259721961488) (lf 127554490237064) (lf 127554490237064)) (node (lf 1925323) (lf 1130480481410842632) (lf 1925323) (lf 1925323)) (node (lf 139104396091565) (lf 747675607227482126) (lf 139104396091565) (lf 139104396091565)) (lf 3309929))) (node (node (node (lf 9740205138888510980100) (lf 810737553727979550) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12282405043) (lf 9371756724247253647390) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038389123694614) (lf 138000520904752) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023543) (lf 9076680872263355498518) (lf 2023543) (lf 2023543))) (node (node (lf 3556941829) (lf 1008913531129298998) (lf 3556941829) (lf 3556941829)) (node (lf 2056383) (lf 8264952088618760306734) (lf 2056383) (lf 2056383)) (node (lf 17114603743) (lf 5534689829625983565832) (lf 17114603743) (lf 17114603743)) (node (lf 3514795) (lf 1044943972181000248) (lf 3514795) (lf 3514795))) (node (node (lf 12819095703) (lf 918821190502694928) (lf 12819095703) (lf 12819095703)) (node (lf 15369543813) (lf 9298077847537477845046) (lf 15369543813) (lf 15369543813)) (node (lf 15638257863) (lf 675616913677795340) (lf 15638257863) (lf 15638257863)) (lf 3440955)) (node (node (lf 59926672416805) (lf 7527046286976412385308) (lf 59926672416805) (lf 59926672416805)) (node (lf 8117504253868195217548) (lf 1130533257969762312) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203907735787) (lf 9076689875064563744782) (lf 140203907735787) (lf 140203907735787)) (lf 3473789))))) (node (node (node (node (node (lf 1106053) (lf 3408255) (lf 1106053) (lf 1106053)) (node (lf 90673421184014633310388236) (lf 9371720694350722990108) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14027415695) (lf 76974068793356) (lf 14027415695) (lf 14027415695)) (node (lf 140203907735727) (lf 8707908115977032499214) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 9597722763) (lf 963859941058854942) (lf 9597722763) (lf 9597722763)) (node (lf 8929043885775664726162) (lf 9297978755151535980574) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804116066455) (lf 138002668585016) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880279) (lf 8707800033984021921814) (lf 16577880279) (lf 16577880279))) (node (node (lf 1237015) (lf 1144014369366499382) (lf 1237015) (lf 1237015)) (node (lf 2056363) (lf 7896026214343152943150) (lf 2056363) (lf 2056363)) (node (lf 1826975) (lf 8707529810309797806088) (lf 1826975) (lf 1826975)) (node (lf 3457291) (lf 129749620555832) (lf 3457291) (lf 3457291))) (node (node (lf 1843357) (lf 783720896249823248) (lf 1843357) (lf 1843357)) (node (lf 98531217821732469624815622) (lf 9371909859828724056118) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 9076473701182937939980) (lf 16577781927) (lf 16577781927)) (lf 3178821))) (node (node (node (lf 872488965) (lf 109964249595920) (lf 872488965) (lf 872488965)) (node (lf 26941189316623) (lf 8264961085922410414108) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192781) (lf 1062934733740933134) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584210993) (lf 8560172037099036901396) (lf 7584210993) (lf 7584210993))) (node (node (lf 774704907278172292) (lf 918841537910636588) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93091568025196665124454420) (lf 9371909846634584522782) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 614427) (lf 1062957274601717828) (lf 614427) (lf 614427)) (node (lf 2015476) (lf 936838888352776228) (lf 2015476) (lf 2015476))) (node (node (lf 963870386419851410) (lf 1008918479804039244) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16980091061) (lf 8855401021365870575662) (lf 16980091061) (lf 16980091061)) (node (lf 1925349) (lf 8560081958509419560968) (lf 1925349) (lf 1925349)) (node (lf 3440925) (lf 1107993268392230980) (lf 3440925) (lf 3440925))) (node (node (lf 15369412773) (lf 918833285130780688) (lf 15369412773) (lf 15369412773)) (node (lf 48933703852101) (lf 9298167929425630068808) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175145161) (lf 9076680866765797359628) (lf 16175145161) (lf 16175145161)) (lf 3359063))) (node (node (node (lf 11074183301) (lf 139651063988240) (lf 11074183301) (lf 11074183301)) (node (lf 131403384938639) (lf 9298122869240100470812) (lf 131403384938639) (lf 131403384938639)) (node (lf 132506252353741) (lf 137998776074262) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057660081) (lf 7674584207470803320854) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10671480967) (lf 1008913530592428078) (lf 10671480967) (lf 10671480967)) (node (lf 93696104703966975552176150) (lf 9297969755648862617644) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9224371956932425629850) (lf 138004547862616) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1139548161054703836) (lf 882802288551723056) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1261056277933637652) (lf 1080987068958376032) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 12819292319) (lf 8855337974269622157364) (lf 12819292319) (lf 12819292319)) (node (lf 7047258181) (lf 8707754990291166740488) (lf 7047258181) (lf 7047258181)) (node (lf 3162407) (lf 9076870049835984470086) (lf 3162407) (lf 3162407))) (node (node (lf 11879637157) (lf 1144024264971190288) (lf 11879637157) (lf 11879637157)) (node (lf 128107132035269) (lf 9298167937122211463254) (lf 128107132035269) (lf 128107132035269)) (node (lf 68726792429613) (lf 675618013189423118) (lf 68726792429613) (lf 68726792429613)) (lf 3473761))) (node (node (node (lf 13355786375) (lf 1008913529384468508) (lf 13355786375) (lf 13355786375)) (node (lf 1450159) (lf 9371720695450234617886) (lf 1450159) (lf 1450159)) (node (lf 134154513055892) (lf 137999849816102) (lf 134154513055892) (lf 134154513055892)) (node (lf 2007283) (lf 9076590800270807924758) (lf 2007283) (lf 2007283))) (node (node (lf 10035389090457605750792) (lf 1135006073083625524) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1007679) (lf 8265105209906579554348) (lf 1007679) (lf 1007679)) (node (lf 14832738461) (lf 6493884492663606050824) (lf 14832738461) (lf 14832738461)) (node (lf 8523751521) (lf 8560226095687728234544) (lf 8523751521) (lf 8523751521))) (node (node (lf 10478164998020038606860) (lf 774704900767711248) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1613893) (lf 9372026952319524274228) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 7674485122781442850828) (lf 1892455) (lf 1892455)) (lf 3391797)) (node (node (lf 3020251147) (lf 6346391615862070296604) (lf 3020251147) (lf 3020251147)) (node (lf 44535388872717) (lf 137997836550152) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127393965) (lf 792711605648752654) (lf 139104127393965) (lf 139104127393965)) (lf 3482023)))) (node (node (node (node (lf 1597573) (lf 85766403489808) (lf 1597573) (lf 1597573)) (node (lf 97318390243469) (lf 8264925057125391384604) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730767) (lf 1130512367516958732) (lf 16040730767) (lf 16040730767)) (node (lf 16040943791) (lf 675621311724306452) (lf 16040943791) (lf 16040943791))) (node (node (lf 7453250302387237781643) (lf 1008913529518686238) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325255864371) (lf 8265042151815214858270) (lf 64325255864371) (lf 64325255864371)) (node (lf 1108003719927611542) (lf 129752774836280) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17114783927) (lf 1107967979624792086) (lf 17114783927) (lf 17114783927))) (node (node (lf 5838725143) (lf 963880277192015939) (lf 5838725143) (lf 5838725143)) (node (lf 4094074925) (lf 9371765740242601426990) (lf 4094074925) (lf 4094074925)) (node (lf 6510338129) (lf 675614714654539784) (lf 6510338129) (lf 6510338129)) (node (lf 3211535) (lf 1108015258624950328) (lf 3211535) (lf 3211535))) (node (node (lf 1351843) (lf 1008900880973791248) (lf 1351843) (lf 1351843)) (node (lf 8486466154191170060422) (lf 9298239977124063477814) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282160193960349040712) (lf 7231916387398939181068) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3342661))) (node (node (node (lf 2483134469) (lf 117653516083216) (lf 2483134469) (lf 2483134469)) (node (lf 34637770711055) (lf 7896107269240841109532) (lf 34637770711055) (lf 34637770711055)) (node (lf 53331750363153) (lf 1130494775867523092) (lf 53331750363153) (lf 53331750363153)) (node (lf 7584194609) (lf 936830092259754004) (lf 7584194609) (lf 7584194609))) (node (node (lf 918828892453707908) (lf 1008913530458210348) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1098981675319574692) (lf 9298239963929923944478) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1810635) (lf 1130538759554515012) (lf 1810635) (lf 1810635)) (node (lf 1024123) (lf 1062939679261392932) (lf 1024123) (lf 1024123))) (node (node (lf 1543675913) (lf 1144026463994478659) (lf 1543675913) (lf 1543675913)) (node (lf 1564735) (lf 9298167915131978907694) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 1062924286098341896) (lf 1990887) (lf 1990887)) (node (lf 3359007) (lf 9076861041537218084932) (lf 3359007) (lf 3359007))) (node (node (lf 1368103) (lf 1144013269854748688) (lf 1368103) (lf 1368103)) (node (lf 48933166948361) (lf 9372081006510169096264) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040960235) (lf 9076689873965052117004) (lf 16040960235) (lf 16040960235)) (lf 3490135))) (node (node (node (lf 1006706695) (lf 783715955829489692) (lf 1006706695) (lf 1006706695)) (node (lf 8781505959783715651726) (lf 9371954881531346681884) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1761491) (lf 85222218203158) (lf 1761491) (lf 1761491)) (node (lf 1085498367650955440) (lf 747680005273993238) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 26939175854093) (lf 1135002771931029550) (lf 26939175854093) (lf 26939175854093)) (node (lf 135801968320663) (lf 8855256905078282829868) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321693) (lf 138005219033176) (lf 6510321693) (lf 6510321693)) (node (lf 9335178535360133824700) (lf 1098975073886732336) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 237595) (lf 1135030264486920288) (lf 237595) (lf 237595)) (node (lf 17114325151) (lf 8265060178308352278580) (lf 17114325151) (lf 17114325151)) (node (lf 6778560549) (lf 8707800026287440527368) (lf 6778560549) (lf 6778560549)) (node (lf 3309863) (lf 8707908152260916215888) (lf 3309863) (lf 3309863))) (node (node (lf 15637733513) (lf 1135019264605519888) (lf 15637733513) (lf 15637733513)) (node (lf 1044949476249747652) (lf 9372081014206750490710) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 132507057873069) (lf 675618015336906766) (lf 132507057873069) (lf 132507057873069)) (lf 3162467))) (node (node (node (lf 11208417415) (lf 1134996726765027356) (lf 11208417415) (lf 11208417415)) (node (lf 16174686381) (lf 8855220868584682405918) (lf 16174686381) (lf 16174686381)) (node (lf 65426915254343) (lf 137999850078246) (lf 65426915254343) (lf 65426915254343)) (node (lf 2072821) (lf 1044917583901818902) (lf 2072821) (lf 2072821))) (node (node (lf 12013707411) (lf 1144021519816441908) (lf 12013707411) (lf 12013707411)) (node (lf 1548467) (lf 8855446056262632734764) (lf 1548467) (lf 1548467)) (node (lf 8523620447) (lf 7674476113383164837896) (lf 8523620447) (lf 8523620447)) (node (lf 3195139) (lf 1071953475720118320) (lf 3195139) (lf 3195139))) (node (node (lf 8117414155484147122316) (lf 963856087935844368) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13758963909) (lf 8265042165009354391606) (lf 13758963909) (lf 13758963909)) (node (lf 7047274535) (lf 6493920523659648335884) (lf 7047274535) (lf 7047274535)) (lf 3408183)) (node (node (lf 11745452171) (lf 8264852999531353325596) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947084) (lf 1130512367248523272) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298240007368015970476) (lf 1044913185855307790) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3449251)))) (node (node (node (node (lf 1597575) (lf 95660598910992) (lf 1597575) (lf 1597575)) (node (lf 8707709976289488486564) (lf 7379508363183486566428) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1071971074081079438) (lf 1130531059214909452) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 17114718383) (lf 792714902036152340) (lf 17114718383) (lf 17114718383))) (node (node (lf 24740957921293) (lf 1134993975838007326) (lf 24740957921293) (lf 24740957921293)) (node (lf 31339638464533) (lf 7896125284738862252062) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510288983) (lf 138005219033144) (lf 6510288983) (lf 6510288983)) (node (lf 140204310421687) (lf 792723698129174564) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 100615985488019) (lf 1080973874818842696) (lf 100615985488019) (lf 100615985488019)) (node (lf 8389107757) (lf 9298059828740921819182) (lf 8389107757) (lf 8389107757)) (node (lf 15101321425) (lf 7674584199774221926408) (lf 15101321425) (lf 15101321425)) (node (lf 3457297) (lf 8707755023276515573828) (lf 3457297) (lf 3457297))) (node (node (lf 1351717) (lf 810743593928343568) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 8855355999663247949896) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175145191) (lf 8707655913298387664908) (lf 16175145191) (lf 16175145191)) (lf 3342663))) (node (node (node (lf 4630814725) (lf 131952334995472) (lf 4630814725) (lf 4630814725)) (node (lf 91277957943850287122169870) (lf 9371846795140289593372) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027432137) (lf 85222083985428) (lf 14027432137) (lf 14027432137)) (node (lf 7583965233) (lf 1044916484390453268) (lf 7583965233) (lf 7583965233))) (node (node (lf 25840603766799) (lf 1135001672419401772) (lf 25840603766799) (lf 25840603766799)) (node (lf 1499191) (lf 7379481350381815316524) (lf 1499191) (lf 1499191)) (node (lf 1827019) (lf 1062958374113345606) (lf 1827019) (lf 1827019)) (node (lf 2089211) (lf 792724799788285990) (lf 2089211) (lf 2089211))) (node (node (lf 5972877321) (lf 1080981565829988419) (lf 5972877321) (lf 5972877321)) (node (lf 4228243487) (lf 9372080992216517935150) (lf 4228243487) (lf 4228243487)) (node (lf 1925315) (lf 7674728314962298044424) (lf 1925315) (lf 1925315)) (node (lf 3490079) (lf 8707800060372300988486) (lf 3490079) (lf 3490079))) (node (node (lf 10847144907794593103878) (lf 1080963973643681808) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874249) (lf 9371909871923351961676) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943787) (lf 1062926485121859596) (lf 16040943787) (lf 16040943787)) (lf 3440987))) (node (node (node (lf 2617368583) (lf 819740898585133084) (lf 2617368583) (lf 2617368583)) (node (lf 26941189365777) (lf 6420241643651337650206) (lf 26941189365777) (lf 26941189365777)) (node (lf 16443400389) (lf 1130533258909286422) (lf 16443400389) (lf 16443400389)) (node (lf 16443662515) (lf 792716001547780118) (lf 16443662515) (lf 16443662515))) (node (node (lf 44533509398543) (lf 1144021519413788718) (lf 44533509398543) (lf 44533509398543)) (node (lf 1107986125593821334) (lf 8855337969871575646252) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1843421) (lf 1130534364192292972) (lf 1843421) (lf 1843421)) (node (lf 140204310388959) (lf 8707746005082144538672) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1286299) (lf 1135039055815114819) (lf 1286299) (lf 1286299)) (node (lf 565315) (lf 8265105214304626065460) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 1062924286098604040) (lf 15638241445) (lf 15638241445)) (node (lf 3457325) (lf 1071986461069115480) (lf 3457325) (lf 3457325))) (node (node (lf 15637815433) (lf 1135024762163740688) (lf 15637815433) (lf 15637815433)) (node (lf 1044949476249731208) (lf 9372081028500401651824) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 132507057823949) (lf 9002686725987477143566) (lf 132507057823949) (lf 132507057823949)) (lf 3178857))) (node (node (node (lf 1122313) (lf 1144000075715338268) (lf 1122313) (lf 1122313)) (node (lf 3691421747) (lf 8264952079822667284510) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151174) (lf 1130538757541249062) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007221) (lf 7674728322658879438870) (lf 2007221) (lf 2007221))) (node (node (lf 1220629) (lf 963870386754863158) (lf 1220629) (lf 1220629)) (node (lf 1564851) (lf 9372026947921477763116) (lf 1564851) (lf 1564851)) (node (lf 8523603999) (lf 6493893499862860808200) (lf 8523603999) (lf 8523603999)) (node (lf 3350935) (lf 107758045659192) (lf 3350935) (lf 3350935))) (node (node (lf 10551960982613777399830) (lf 1144000075715018768) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13490495621) (lf 7896125297933001785398) (lf 13490495621) (lf 13490495621)) (node (lf 6912794663) (lf 8707529812508821061644) (lf 6912794663) (lf 6912794663)) (lf 3277113)) (node (node (lf 26941055131685) (lf 6641602571436743295004) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724033677) (lf 1044920334828765192) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826572574767) (lf 8560172033800502018062) (lf 69826572574767) (lf 69826572574767)) (lf 3391869)))) (node (node (node (node (lf 1335443) (lf 100066497314832) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488437388) (lf 9297969746852769595420) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712209) (lf 1130537656284774412) (lf 1712209) (lf 1712209)) (node (lf 7584211053) (lf 1044916484390191124) (lf 7584211053) (lf 7584211053))) (node (node (lf 81000834017446539126980612) (lf 1144021518340046878) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64324987297813) (lf 9371864810638310735902) (lf 64324987297813) (lf 64324987297813)) (node (lf 761939) (lf 107762542116932) (lf 761939) (lf 761939)) (node (lf 9372058511608756486326) (lf 7674728330355460833316) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 118209782210711) (lf 1144024269602144328) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548445) (lf 8855355985369596788782) (lf 1548445) (lf 1548445)) (node (lf 942181) (lf 7231916385199915925512) (lf 942181) (lf 942181)) (node (lf 3408153) (lf 8707800059272789360708) (lf 3408153) (lf 3408153))) (node (node (lf 10773348927598900822020) (lf 1080959575597105168) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535120453641) (lf 8855401035659521736776) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638241481) (lf 7305793435686459179020) (lf 15638241481) (lf 15638241481)) (lf 3457357))) (node (node (node (lf 13221568645) (lf 138546787147792) (lf 13221568645) (lf 13221568645)) (node (lf 131403519221927) (lf 9298077833243826683932) (lf 131403519221927) (lf 131403519221927)) (node (lf 16174948553) (lf 738675561106538518) (lf 16174948553) (lf 16174948553)) (node (lf 132507192107185) (lf 8707908119275567382548) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 9961448981879765196806) (lf 810743601377476654) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 65424633159703) (lf 9297942734051098345516) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056403) (lf 1062963871671484496) (lf 2056403) (lf 2056403)) (node (lf 8389566573) (lf 1071947978161979430) (lf 8389566573) (lf 8389566573))) (node (node (lf 5973155861) (lf 1144031961552699459) (lf 5973155861) (lf 5973155861)) (node (lf 1564847) (lf 9371765743541136310324) (lf 1564847) (lf 1564847)) (node (lf 8929278100447367282850) (lf 9076680864566774104072) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227941) (lf 1107994367903858758) (lf 3227941) (lf 3227941))) (node (node (lf 15503581351) (lf 963880277192015888) (lf 15503581351) (lf 15503581351)) (node (lf 128106595147973) (lf 9298239989218691383372) (lf 128106595147973) (lf 128106595147973)) (node (lf 59930564993069) (lf 7674512145478718750734) (lf 59930564993069) (lf 59930564993069)) (lf 3318163))) (node (node (node (lf 4765048839) (lf 963856087936163868) (lf 4765048839) (lf 4765048839)) (node (lf 11216124826914795126800) (lf 7895981169550786134046) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16443285653) (lf 747687708499165220) (lf 16443285653) (lf 16443285653)) (node (lf 2007157) (lf 8560081966206000955414) (lf 2007157) (lf 2007157))) (node (node (lf 44533509398537) (lf 1008905283517022260) (lf 44533509398537) (lf 44533509398537)) (node (lf 499755) (lf 8265060173910305767468) (lf 499755) (lf 499755)) (node (lf 1810637) (lf 1130538762238869612) (lf 1810637) (lf 1810637)) (node (lf 1148555359906676926) (lf 8707755012281399296048) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1286173) (lf 1144046259834699888) (lf 1286173) (lf 1286173)) (node (lf 1614019) (lf 8855446060660679245876) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 8707908112678497615880) (lf 16443547845) (lf 16443547845)) (node (lf 3440943) (lf 9003074085033454960744) (lf 3440943) (lf 3440943))) (node (node (lf 127555161342088) (lf 1144037459110920208) (lf 127555161342088) (lf 127555161342088)) (node (lf 1663115) (lf 1130481580922486792) (lf 1663115) (lf 1663115)) (node (lf 132507057627309) (lf 747675609374965774) (lf 132507057627309) (lf 132507057627309)) (lf 3342697))) (node (node (node (lf 109960357789828) (lf 819744752982736926) (lf 109960357789828) (lf 109960357789828)) (node (lf 12148170899) (lf 7379517371482252951582) (lf 12148170899) (lf 12148170899)) (node (lf 135804116164807) (lf 1062946279485440048) (lf 135804116164807) (lf 135804116164807)) (node (lf 69826975031351) (lf 7674737329858134196246) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10537312403) (lf 1080963977066709046) (lf 10537312403) (lf 10537312403)) (node (lf 1466539) (lf 8855247898978539700270) (lf 1466539) (lf 1466539)) (node (lf 1827031) (lf 6493920521460625080328) (lf 1827031) (lf 1827031)) (node (lf 3178761) (lf 114355115524152) (lf 3178761) (lf 3178761))) (node (node (lf 8191210140077751713934) (lf 1008893184392282128) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412634141899923931268) (lf 9371864823832450269238) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577847527) (lf 7305586270103599759372) (lf 16577847527) (lf 16577847527)) (lf 3473723)) (node (node (lf 59926672416781) (lf 7895981168451274506268) (lf 59926672416781) (lf 59926672416781)) (node (lf 8707854109071898132620) (lf 1130534357481406472) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175194347) (lf 936826793724870670) (lf 16175194347) (lf 16175194347)) (lf 3506557))))))
set_option maxRecDepth 524288 in
private def p25874 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd43c48ff8a143405484fd00b0b21413e827858ea13b141c755c3d908250dae1ab854706d51ede7558e9e88bb0d643db445988ba116284dc18d046206da3c4c7d906ae151c3c4509986ae0daa84bc6210b1d42560c681b8a0e706342b79072a127033403e501b80de0644167901a9d57117c755509189ae146a3dbc471070d152e0c6854a8f5712a43d587ef0f6d423e2b79058a11b18cc2c9508b8ada413a1c2c7d70fe21e441c250898b62131a813cf8b20713f6e38290270b1d120e30b8fda88ff120c23f508786c201c4243838ea10b019c03f5057827e3a7225bd0571d3d106e1ec84c6882f105c25b841aa1071fc43865057807e01fa3bcc8050ef20baa235d05708d541660c69058a0c313ec28d50579d3a345c03190569a2f3a748308d16a0fb3a7482bd07d1c8d3aa634a82d688d7415c68b8ea90b52420a233c467095a11aa841ce9d21033a9c09f8e1520ff00ec03f507180be41c283ec1391d4d41ee34a848ea0f312f425b8488a0ef0bc41245075807201fa839c2bb037141be1af804520dd41c62b9874f2029410e1ec8418a02b063480a42bf86b20afc821905b0e9f1d3c3ca506f87f20dfa23fc47f098d41b627f84c6a0d71a1429f47f38cae0c2a3e8c7f30fa2148a834c18d00a640562ba9014a0cf16bc2f6506586ae00b41b5506388da0adc094506182823a9a82fc7190e6141760f8830a892300b4248505b831a15dc0dc5059844e06da82bcea702823a722b9c3590ae611bc1c347df8fbe1d427dec02d06ae3ef481c47898fe61e241b5474f8f7e1d3a82ac5350c31414e2a18590a0a31644827c7e9209b40043eb454b845206da248c3570a960daa247c48f096a1242825c44f0919412632a855f0a7d411e032807ea08b0afc81d47df8f061f7c2c650438ae611d41c347038f7e1c0a16cc58500ce0e3a16bc2d705ee0b62810c03920413fee0c58ffaa077063481d5041831a0af40dc900b0b251c463a587eb0e2140fe0058007024540f60038124a07715bc02d81b8856b1a34347812685670ad417782b29f4b13fc1c4848882570d347d241278256004c093445b8d1e116a2f9c3d9082917be07681048a4f17cc29385ee8ffb1ff43abc7e70ead40e62b68590a06f079411b50358ac606b222cc459098d40ce2d78618a063026c6d941c5868e0d2c0e2502f868a0b42816c0ed024940ae29285270c3140a604d8a3aa04f1e0c3ef4f898ab63e22812c1030561408e04380caa043021c055501f81da021c01150039f0e0c2c32d82868feb0bac80187f4a03b064480dc5870389202616288090ee31fbc3b8501982ba055c054501788a21972804c0552011405615e81b8a027005429f50118aee1fa61ac83848e831d043f187e8a01f06442c1853ea01b1f3c37f473d80fa1cf43f987008ecb1fac3b2500b8f9e1f5a804c359070a01f43c887f10dfd401e29f86b90cb2131a802c0050e761fc43755003900a1de21b4c35706d140063f88790833b062c0ce4fff80c601fa7fec3570a8e0ea41b44ffb852e1524019819e9ff3151c1d685908dbf07ac04580ca8cf719ec36540af8a120d3c36f40ad815a00240574ff7885203927fac4df06de0ff27f9c6b70a021a6c36e4ff182a20ccc08681769fdf168c22286509fdb0d0c35b86850db93fae33c866b8cd614fa366c6b7068613f436e857f0642136c36685af0de13fa627e8fe78d6e0d0c36f4fe588f61be43994fe3955a1b8c5544fe189ca1b327efc3dd0d76141430586df05f216e2378c6b50d961b3432a85590a7d1bbe00286f10ddd3f7635b86850dba12d432e47218fde1c827edc34d0dc11b6e2a4819c88b70d2436d445788ae116c2634fd98ad218842c94fbf863e0622001c00300023efa7ebc4df07fd3f5613e82d29fa705ec065801902493f463f887d69f9f03b409446e18d6e1b827e6c35f031e012c0114fcb889e131a7e4c4df098d102620184090902131a7e3cfc10fb13f162b1804b06fd1e363df878c9f8705ec091801901953f063f9873c8e8b03bc18546f78dee1d12047c15d011d3efe2a385911f7b3e2c1b54fbb89b20f6421c83fc9f5b1b9c3728af48e5f3eb43974fb98d6e1b7a7dbc6b7038a160c2c386e09f4f185c7d34fb5832207127d9c31b06a93ec607681229f4f0f647d34faf8192093a7d6c8050f813eae08080ff00453ea626f84629f4f10dc20c4fa58d6e141430b86de9f4706442c481c48e131fac3844fa1830a2a6a7cfcf9f17a2177c5784f9f8bb6179c5774f9d8d6a1b327cdc7f30f111e9e3e088050f4d3e6638c87c28eab1fe43aa47af8f961eba37cc6f90f553e5e3d787cb0ee53e5613383549f271e343df87429f0b0c747c24f918ed21fbc3934f8f8b521aaa36dc6b70db53e362c88f8b8f121fcc3ec4f898b5e17aa3fdc7690fde1fea3f2c1eb04951bee37d87e49f0f064c0ca830a9f0b07ac10d4f8385e2092a392c6fb0e2e039238cc7f90e491bf637e87189f03068419182148ecf1fe43b34f7f86c60d942634825904e20940114f7d8b8608227bdc14f09aa05927bcc73b0f9f1fc43a346ed8dda1f3c29147618fce1d823adc8050eb53dde07680229eeb113c23247f78ff21fda7b9c8050e5d1cde3e58736900720144014f7185de0b4a7b7c6fd0e553db60a7809702ce03947b5c7250ff21c527b4c5b9060a131a7b3c3dd0825) (q (ReplayFast.packedGroup 6 0x429479781d11d6a075c7b090bb1e1e072c76290b3100a00ec7a98e411ff61cec80890b8a14b075c7b090bb03963b14852839107823d1480b90b0a17f42e47a950bb8ade42d2859c06100fe075c0e58f611d8a42cc2b78dbb21621f643eb8f9b202238547a283c31ea542ce01c90b31ea618c40e581d11d8a3ad42b790bb1e5e0ea485b50bb80c242ec85ec39100fd42ee2a4856f00c2163c3eb90111e8a0f0403f50b380c200e4859807ea17310347a250b7806e15242c787d91f363f041b4819d07c207d481050b3881e3d8c2b4839107863d148599011216b072c76250b38fae42c60e88eb50a921642402c039100a36ea74fcf531e5e382474f8ef30a8e15bc2c887d91f360744857ceb5215b00dc84c4e9f8ade3a7a854c76f058942862bb805f04523622725cf8b07b212ac2094247848e160e2c18fb49c9339242388e4a9d4f3a9c70a445d80ba1172847c33d06a942363ab8706a10f07c429f41c5838a3ff2840c56d0a8e41427fec50702fd3a962db8089811207ca722cea51c890f961f28ffca0fb0f641fd41bb821a06ea839c50b0311416e3f39060a0af016c83950498f021c8a723c5471c8d3a8626b84629d3f3a7c31a8ea0a08318d481ad0170b253e8e2b68fa2a02f1f5c808d0010db9402e15b906e9fe705b4263441b815605b420d4fe18a8e41ba70ac0311c292db67f08a8d021a2db27f0c111021e29fa7e9c111070d3f46283834702fd3f1601f8fc38aaa0dfa388c609082d02fe38880be9f6f00fc8424fa38fd23e3682685929c9711d47584e499c9211bc725474f85761d3a7c5c3d907f93a9623884731d49165639c84a88b27165428e85929efb156c8534f718a1205fa7b6c4fd0a353da61f383689d5b00143c34ea79f163a62750d00b1d313a7e02b908e9d3b15bc0db4e998a8e163a3a7c6dd0e9e1dda74acf7106a91c4638881b49c2b0f9c7fe4ddb8d5a195435547f180b21fc26c4c7ef0db9345e25a84bd082920161f380310a8e3e347fe47f9817a1c440db47f18dba15dc11387ef8f2e1d440db47e789561f9a3f6c4fb0be516262c4838e8fd715f41c747e7895e10523f1c56f20811f8618a8f6c8fb701047e847d58ade42823e9c0691f851f2e0348fd28f9306447db47bf8d763da23dec3171ef902ee1af80ba8f7701bc85647b9809e423a3dac35f20910afe02f82be8db7062c36d467b8d6a19ea366c6cd1fd105960a7816482e705440b9417982a205e2362c6af0d89067e0c5819e82cf053c0b34169829e05a20b0c14f02c1058e0a7816286db0d5c1b6417782a205da0bac15102e906ee0c681ba836b06340da438786b20e1a0dbc18d036d1b5635886d48f0b0eb482b47758f0a1dd239cc7850e711cb63c2872c8e371e1438d477f8f961dfa3d0c7cb0f911e0e3e587a08deb1e0c37a47058f061c12379c7bf0de51c2e3df870a810b1f9c042479f8fce1e7a3ccc7e70f311c5e3f387168ed31fbc3b4477d8ff21df2375c7f90dd51e763fc879c8f0320143c0476d900a1db23d9c7e30fd91e963f587a4800b1fc400245ad8fc216b2291c7d50a451e563e9852289531ef425447898f7212a23c0c7b309511dfe3dd84a88efb1ed425442eb8f020baa3bdc77d05d51c1e3bf82ea8dd71dec17540858e0e0212002c6eb00091bce37980048deb1bd4002477780be416a16cc36105b107160c881c48e8f063c81a470d8d72405a36ec05f20211b6635a8fe08cbb1ae432e41f3832607ca367c6b70db11b2e35b86dc82df055c0b741ad831e06b22dcc6bb0b711b2635a86ca8d8f1ad436444838d6a1b1a1c7c361071d0a1e0ca828682ff05640bf446b8d6a1b3a1bfc35f06fd0e1628284828707161484342dd86923fca057c6b7015d087e0398fa283730d7c7e240bb87ee0dfa001c21f0722000c750835908d615b405d846d07061e543df87dd070a017c74a8d170396423474c40bb80063a841c2805f1d2a01646ed8d1720fa018c0bd8fd3037a049a040c44f0911000e68b907d00c60d840dc8e9d043e3a9c09f8e1501da064401d8023010211ac1e08e9f0a8e0e441c490ad025240b475682b702e205ec2b58ddb0b221f5c3ed87f10fc61c343bb8003017642a2001c46b1a2e41f40dc8e9d043e3a9c09f8e1500c60e248568ead0ad60e441e080031d3d02ee68b803b20fa02ec0678d8905ba05ac14485ee843f345c83e8e9d00c642020dcc46b1a2e42bc1e08e9f1d4e0e4474a856f20fa1e247fc8e150fae03b43f8874708d615bc0c68d1720fa018c1c4821f024a06e40bd80571bb542be83e8ea708d63a542b78d1700c601fc01f803b1d3e385484fc3ad0f1141be2b7818d213e06e210fcd1707823a7c7538391071211ac2b782b71a2e41f4031812901da1e2470a421984320bc410f436b875a0daa82bc03506d53f460b581050032029a723c56b213e41123dbc5af0bd10e16753838520ae38521c2c46b070a15142a387b6870b41bc72380ed1a2e018c2358ea11d4e0e841c287918ada1e447e89038a0df3a9c09c8e9c896f156c837438588d63a8468b8e9500ca0e141c88397096d1cae39582eb0f961e02856c0ed21590e1674a8d17215211ac750856d06b218cc1c285928ea31e0c3a84791831a0d643a387910372418c1c350ad859e04a2855c03b1ffd42a60e58e98a14f0f641ff50a5807e428e030807e8f13) (ReplayFast.packedGroup 6 0x1fe637f900102b6056436e8cb700e2048a0dac2310ae21fe205cc18d21061f3c0db81b5017214840898004a23b13dc0bc511b82ba056403080caa233315488bc135191d44560ab81590311441634684888ab7156c01f83c92209444e1b08412a223092c065510f82b605741af803f004526264de896b013a2622886c18f007a008a7c9c3ab1e5a3e4c3c24cb39ef206da64ccc9907460e6464f4c9999320ebc65950df808e437a885c09d130d419e2ad9066a21301242f7506787ea419a807c5af201d441e2ad910587ea0dfa881c52d0be1440630e858ca1ff0e5466250fd875e331287dcbfb21f330ec09e8cc4a1ef00fc01d8462813f020c067809ea1eb00ec25984c108c543ce17982fb06a943c627090ef864e19ea876c09d02cd17362e685d70a7d43ae1b28361091543a62ad855908c1439e2818695023e1232872c32d09d2435c7ce86650ba91c4621f838901921c422dac6bb0b6a131a871c4cf1fb5438608c811d0045437e15590d48f9b07bc12745d58baa172c29f471b899e4372106c71b0f99081e10682df040d410e21d9042a1bb0c5404b8166a1b73c746a683991e69419e31e9066a1b3138c33790d6855307f415450d7865a1b2285ac4e9216943562b081aca1a713fc1c6841c84a31a3428086ca849b094417c824c870b1a341c250d18bb60fea867c4fd069a3ee2866c4db1f39432e1908f9ca1930e0c2c482d2811f0f7c04750558122080a297c52f20a9431e85f8236a18b14147f350c38d1e1b2a860c6eb0ede0b0285fc7370ec51fee3fd82a2a17b06bc0ed50bb8eb23dbc0b450b983ca096410450b78b92134436250b5865a3e72857c5a503c142b63798794a13f17642e7853e9fef0cac7fb50938d2a1232836c1c105a13e5e7cb82c4a0c706bc16150518ee21cca7fbc4db1fed41062af837ea03f113c245501181ee0ac27fbc5dd1f393f6e07d81649f8f0be410b4fb789460fba7bbc5c914a13d9619f824e9ec704441624f6184ee1de27acc2930415394672883ec8e3f1c7c0a14e518f3e1ca238fc7190e3d346e0f685e89a2306f41244d0b813602dc12b81791fee017638b873480a30144688805f00ba342a688c0511a36016c688405180a2014c02a8e509e5b153c31a4e9d8aa61554796424780d6091a36dc54900561c0437f8fc10f9e1b6c0cf8e9d061e07947ac4f0f8056036439e8f0e9eb315bc0298e9d212a09dc1988f53846e1d8438347b989fa1b2a117c56f1ff108b62a4802b0ade013c38086ff1f821f3c36d819f0f723a7484a8277061e08b411787a58ef21d4c10444358f4a18c421a402980520ebc84c46578cae0a1a7a2c5050d953cbe3d484769e1f152431a44818e061202779c5b703e53b161a486ca9d6b009c02790929d27009c2b480db0c463f6c03e4e4184623a7205dc3bd017538262aa83c70177011405d4dbb87de1e263cf87888a9715c42a54d638082029a402c2991009337e2a783688ecb15c401380cd0ec920162a6819e8f270e643f447858a9e3da23bbc27d05a91d96118807d201a06da02cc0591ac63c3c0a08f588e7f0efc1bf4635805e07ec0ce4035806a0a5c0cf458f80be15bc2a3839720a1121601b8397033e3f1c81c44818fba164a12fc44f20d9021e26f90a680b33d6402c8ef3010e3d1412f8eb50902009401f80391e5e36ec1ca81fb202112067498063217a3d6474980871e8a097c2408f611d6a018c2c7854f0909163e2408f611d6a163c31a8f2f01da00dc72090990f1e1bdc0cf82971e1d18d603186350e921e4c0e78ec500be15dc3bb9063070d18d60318f9b215a12162428f2e8b1f018c242c3cb00fd120675a856d0742152478785910fb21f5c7cd8fc120023fec72090ad1e5e120414c845f1ec912060cf80010fd1097e0438f451d263d640ea8f6104be0724762425f807a0e84031805f09023904076807f0f22097c2a38f2e890300f42b683a100c6427c797807f04bf016477983c920823d4a043ce9300c63d6402c8ef3010e009401f803d00723cbc75a8dbb03f6163c31a8f610fd6120424281fb0a9e337c66e9011033a0e9c7db873f0e863d4c70487650f1a100c20580cf06da131c7b183e10456135c12f861b089518d61d690108b1f0e4480840879d263d644028e0906c2018c02c8ef3203e3b147ff839107820f141e18f2f1ec23d4c2a3856f0c6a163c75387d91b763e6c04390b70f0a3ad4720818f1eed407e031807f03220d8403180591de60e441e083c507863cbc7b08f530c6a164c3ec8f9b0f0a3854720901f1b75201674980591de602c47ff839107820f141e18f2f1ec23d4c2a388050c6a3b142c987d91f36072485750b382d60622402c391100942c601e807ea023153c0ce8f9321313ede1d38395217d3a4e74990111eb13a7e17c821a80b3016485a480587820f0c74f4059900a016472081d703a23d847878eb50ade3fec7e390b0900b3edc7a988051c12015c02c8e411eb2075c7b083a10ade3d140e88f0f1d6a3fec39d87cf036e08c42058f629f6f0e440eb8f61073a0ea47a28fb71e5d016602c8f58a14b0aec83740598076201470490111d26018c07690a51e8a016403f839103ae072c0e88f611d8a3ad42a48790a14b018c40281cb00fe3b140eb839107820f0c74f8f60a02304e4787480583ae3d848528f2f100a0ea41cb90be900b))) (q (q (ReplayFast.packedGroup 6 0x564036414d8082329c879802919a200ac65f815d02b20534036c40d019632dc11e856d072e31c402f806c829b01046538035183200a4668802b197e0c140ad82f302ba309c0da8397076232dc5fd83610816008c1e2821d029906d601a8c1902b6057441280cd00fe2fea0a6cc27032231c4182815705f6335412982311032213c04b88a0808305345fd804100fd05360148cd102ba056c1af804100460644638856f21e600ac65f8053029a309c2068cb7074a01b20a6c15d02b60d7c0208023032231c401a8c19005233440158cbf060a0bec05880cd104a0e9465b840b19aa094c118881880830dec020406d82ba0564036404182ba056c7e6802919a200fc5fd8305006a0bcc10e90f31832055c0ac8041196e15b41d2805513120334613806d8196088411e87e90fde31c2020c03f17f60c1401a82f302ba056c7e6821d183200a4668802b197e055c2068c27019a26241dc8cc4806b00a4668802b197e03ac6538035196e102c66a8041004a00e45fd83b100da0dac662406d8ad200ac65f80eb194e151c7cd87d9212d01060148cd1005632fc01a8cb7081633542b4836101d6329c2a3815b02ae05740538549004610340fa8c71031e309c6318057046200dc21a4035805233440158cbf01d6329c2a3815702ba01b40a6803507c2010405381f5041e318c01b8cdf0f1e1bdc0ce40418072010487d40358ada00ac65f80eb194e151c0ab815d015202b40128039008607d45fd8c6300aa067401a873a81d70114075414d805632fc1d2839717f6329c01c80eb87ee4062036c02919a200ac65f80eb07ee329c1cb802b197e03ac1fb8ca707c200a4668806d20ea2fea036c5470ada00b4036836881d70c14179815702ba02a40568043042d01b602a8787006b40043c9402981d601b487c8029060a056c1798157008200d410b81a1020900d60ab815d014d00a60158cbf1c12329c01681d318c6323c01a87430f1a09b40158cbf1c12329c2a7815702ba029c0208c3b0052331201ac54f02ae05740ce803503ea358c61d406d805632fc60c90f3029a32dc206840b184e3354041806d17f6033402781cd036a31c20a6d0f3183205740ac81cd18e2017c2bb814d0dba1e5c3a88705036e08840658c271d6a03aa0a6c0b901d701b45fd40b987463312036c1d721e500ae26284bb083e01b420a824101723064022802b07824212015c0b918320904022835f00da309c0758c6317b205345fd802b01aa013c1df854918e2323c290807d0e021bfc1168fc10f9e3344402901519b21a8466e454982b605740c8807300450efe03684bb098a107c20a4241883e12cc26283fb194e01b461380eb18c602e460c83bf203207d401c8bfb01aa0eac027854f006e1cf40ce406d80da090221accb30339090621a8c7f083e09040358c71196e107c21a8c7f048201845fd839f00d231543a78c8e8483131425d815d02b2032c120841280db02e460c841f086a31fc1df815d02b201b413080ca886b03ac05c8c19083e0c141798255042e0efe26281570966057405680a7008a0fea075c0b91832107c262815b0966057402183bf01723064021815702ba10d462a80eb0c4510d62a4841f098a12ec21a84148c4731fc10780a6886b018488b8bfa81d7152465b843501d631c403487f1184d1526038806722322fea21ac521086a019c65b839d03aa334221ac0b91832010c0c7815b02ba3f340118361194e0e4c65b40eb883e131425d843500d603aa21ac0b918320574021841f096613140ad83bf9f9a0fec80c40b9877e188c05c8c71038e43ca05cc3bf017233440e990f287cf01a488c40b987ce2fec06d802700a601f437f90010f9e1c047cd83bf0172309c0ad815d0ade385484a8ca71f9a01b40348cb71fa631521dfc3e717f6009c06d80b917b2053463183bf19a20edc2a4843518e2014c749807d1e1e1b6a21ac0b9184e05740ac806b21e608f406543bf877e31c40e690f2877f318c21a8ca70c460c1404882f3043a0efa311c3e70a43420c5fd43bf87ce2fec029802701b6107c26284b301220ffc0ab807d0dfe40044c483bf0dba32da21ac3e717f6009c06d83ab1f261e1463f878f039a1c14638805300f90f9e05c8c27083e1314259809107fe12ec88d90f3048208f466a8c7108261484653890b0ae2188c1d48ea6878b056c0ae910c817302e45fd80b1083e1314259809107fe0c140ad82f30976057420a836100ce43cc2908ca707ce0f1439f87f9004600f410e43c5883e1314259809107fe02e45fd84bb016210542908ca707ce03441c883c519a2385421a878a8ff3107c26284b301220ffc05c8bfb097602c420a8521194e43cc06881570ff2242e0eb8cd08ff30ea44c4473f9216075c1d48cd08a43019c01f910f078214ac1bf40b9817243ca075c073082902e664780b9004e420c0e381cd1d6a318c66887011f363f043c288051ff6329c66c845f187502e68418eb5201a020c068804f18e21fe462a818d004e3ad438086ff1f363f0480080b90dba089c65b8c7f1ed2425481d852119a21bbc0758c3b191e1cfc0e98c628e7f107c26284b301220ffc3c28805194e3a74024873e9ed30aec64747f998e2009c02790831d6a1c0437f8f9b20021b7465b8f690f9e425415b87f89ed314742b7857519a233741c183bf1ed2329a841c3b51989) (ReplayFast.packedGroup 6 0x141416481bb1f71415637189529f2714bc7c9503b8dc62cc238fc3190e3e3dea817c43101cd409e3b68722a04b1b8c5c6501384fa404a80ec5f51f7140660318128807300e410a50138d1e0b4a66cc5f519b1403615690b31f0140266c98d25019a379a800c1e103b6019480e4ffb83c2076c2c1c0650b053f9608d906c9fbb1a3c1bd4e099c120512132c26503d63ebe1a58fae8143028410a40f99fba0ba4119823501621b4c07c817e9fbb0b0416181070da605fc05882389fb71a5408f82d48ff3043416246e189c61fe234dc4ff06921a6c3704fd389ee3fc20f4c1e90bf208d2052c0a509ce429a3a0c0b701cd198e3a086629fa314241a7806e9f9f2cbc555824117151b8630286e09f9b1d5c39a4fc58bee431a7d7c6091f5d3ef604b8fbd0406065c33b82b29f7b053c3a9877904ea19dc1584f938afe1a7a7c1c67d0bea1b527bec6710a913dc62e28bba9ed319d40d382b29297253c4a580af06f6182c0d44f0f8bbe0862762c1f10b71208e7bf86f0848f065c157406f848e01bc41145db8bb61b62756c5a90d593a9e1c484169d3b1824749c43b0c9d385628386091c2939062d2864a9c2b03248214e09820e0b526c4c2f70559358e27f904297b313dc5ec4d118d1e3d12685caa90f7a298266ac3250d5e1d54375876504ea33545dc4cdf8b8607941024699814a1a6266ec7191ef533662828fb899ab0ab4273819720aa05ba392c7250e69334607286fd0eb1329e55d8793141d031e6538acc8187031c0614cc584ea1de265fc33702f11fbe05b83370fdd32de3ab872899672c2405b8a82994f1e4c5134c8f964a3d8c5844c899d9a1afc7674c7f8a0a18147dc4c718eb61c8a07cc10701f1209626f882498330c9481240c38186008a123d01b0f9201ac0ce406f848e1f24037817e860b0bfc17883051831251e5c0810f15051976140865c9287250c4a3853e98c7170c56f4c55850219a47ee4c3b89a2135451d42138646040c271816f04260aca2dcc3dd0b71309e19b90c68d33139c0b746978d321a5a60ccf87210e0c2a5fdc35f06c20f3a5ecc0b702f126fe1b1911293130064094490b8162041c7fe46cf8a0a1b3a412c36f07f5208e284834f0dc11fe6081816e8c27184c29f46978d2e14fa3b2c5c90ec91fc635686a70b3e06a23f7c4f502f11fa619480a50435090605b824082db05b46ce4797822a13d40bb478d82061e323c9c4d521b91e3e1b885648f1b0dbc233478b834e14fa3c2c6890d2614fa3b2c09b04111d462d186fe8e8f107c03b80e88e7f065c13a82ae8e7b03dc13a82b08e0b17fc301853e8e0310fc32746ff8cee1ab237bc4ff08311b7619b8d0a817f015c05f43bf867e0efa089c397022512162a784848db70e5c84044c58cee13121ffc3d907fd020e2a680828d670c447ed468b80a63902311c05720b116b635985ac810b05540424607862a148210ec4fb04390da618c83688593141416442b989b20ae2248c3af0921179e18b90b6886b141c21a414d8aba05322c4c3212199152627490d687970f2c7e2407380e61622025c04b0e8d148626990ec896f06e425b8214898b09f481244c1837a40ba259c6890d261732240c4fd1d89117626c84470a3506d626981b4886b0d2c064817e88033b9409b8e5a87ff3df41fe43f78c0e02ba1fac11f1fa10f9e7f28176879b05e402e80e687931064257851a878b13d40878176878309743f043bf84d63e0c1aa4345868a34421bdc509069e1b2a1b5c605015d0da626a81668593184434586ce858f11bc6e742b987b210e41ff425388560392120c10d02e508f6220851a845b13f434686ce843b136421c851a8383179c36c41bb8c1614fa0dac09902cd06a6345906a833b0d3c7b8415d857208ca0a6c043042606b2089c5471f7903e616482e1058d03ae26f83d904bd02e60318fce81070a7c0cf407580be01d201bc0370a9e067203ec017202501d62bb8d8880db03ec0b0404f881e4442020c48100f900d61de910680630ef41fa81b8805704cc6444029805200ac65f803517f60f0c65b83cd19a200c4653804118c6153c1c89027005200c4653804118c6153c01b839121310106662804f007a2fec0238040809f00c425984c108c23314647804f027e30ea027c15b02ae0aac0824041827a30ea018c02b197e00a41e4803517f500a6018802900823154031807117f602e465b4041998a04e464740318052013c0398cb706b201bc62a806b184e01045fd8031194e01340158cbf02b203ac60c8027019a3ad4041897b10461c040e086ef022626c2027c04117f600a402783e7184d013e638804117f600c46538029005632fc0278c5500e232dc2bb80eb1832009c0669008809f02c463880410052041c03a804117f600c46538029009a00ac65f80eb18321d942058cd480830564014804d09761304020403182b200c4014804d0976130401a8bfb00830184032806700c6309c6388cb718aa3314245857708e211744df8a8d0f2e02dc3a881ba806b33140a08c8e806300c487e8bfa806300a403390ff196d00a60148cd10082329c01883ad198900c601a8c19005233448798041194e05340368c270106151c018835709661314200830505e6055c0ae8bfb019a26244b58823043a011c0d48c3b134a03e484c804f1d5905760a6804121e901b60158cbf02ba)) (q (ReplayFast.packedGroup 6 0x454627b833b02ed447619d911ca02319dc808514f8d7e082a821c609208508fe11f845aa29717245dc50d78122452a037c06f04ce435a8a4c0c922914536088810d1541452e07b816ea29318241264fa980ba05ca1b7c36f1f51451e2ac85eaa2830f7412f4ecd9d9a3a5c1008d8ca27715742f551358cfe1b5282ec6bb20b9046e30786150a7d045e08d81170045435e03790c3863643327e5c4df1f953bce8148a0101322b7a045c08b1de533de7c390c281a3034467b80cd01aa3642861c4e902ae42d486b85af015d40a604b9028a00b11542634fe5835e0b427f1c5a900fd3f6e3998fcf8e42051a7e2c5f719ad342e1a38fda98ab19dc2718d0a8f172bc412b8b2e8e7f0d2486142ad855a158415846fb868e3f92275d0ad17b108e65ea87fd177901be11c8f7d00dd08e6037832503021cfc1a1835504aa08e47e281e509d62aac05b83370a0a3f9c2fa82370ec61cdc3f78fcf05ba2f1a275cfc504720c8c802806f064a1cfc1a1835504aa19dc0c0878b09d641ac37d827d055e071c80946fb83ca2a0c198823718aa1d72275c06f200a19dc39f82391f8a0c941a1835504aa1e2c18b86af03ca054419b84eb0e621bac13a8fe289d70cdc8a3817909d61bea7f1c06f183319dc60c478b816e0c940c0815706861adc7c3888f0f153f160378677118e0c9439f834302ae1adc7c3878b8a0a3f9c30586110483040c60c82b305021e2a11cc32300de0c9439f834306aa095433b818102ae2aec530906b04720cdc05b8323115e1adc7c382af0616069c0f182370ec61a5c39b8241159908e61918abb14c20cdc05b828104fa2b3412087350ec208e40d783231576298419b8acd04821ccc390810d04a22b9c8a1913b034e3da42d080f722691cfe802806f03020c8c893873f165e2aac5ea8bd104ae07948898cd5816e3f1239fc06f030240147f1806f064a060480286772292444c191912703ca095c18b86af02a245041aa8cd522961cc43aa86eb0e7e337a8a5c0b7100a05cc13e8107055e071c8534cd582a2079412b831717a633545ec5149a00a40ea685c1031ee93156192875518aa342a66accd50e61451e19b82410fde2e2416e8bc4a28b3f8c5554fc59f8a2f6266ac10319a945060c09113067a201405b81e504ae05443578317204a04340ae8351204542b639b82eaa10717d4327500580de3ef633b832504e60d5417b8c1882871ccc39081429ef716940ed4ca7893a1b1262ac0910dc1252e0ed81e100ca3ed2402cbd904822e323c1c43b0ca11d7e02e80e08eb308243d28759094e1e0c1f7427f86aa0d040c4406fa1e201ba123ccb7041106c60d782d280df091c52683230cee44c489581890a1205641a18a011496170c18d86af062e283c0f2825710ce21944308863015e0dec2fa867d22821a347ee827504fe290c513806f066204444a582370eba1d7c3aa87f70dd61dc43de8cdf0942054c0aa82cb058a025436281b1200a20124a5c37b0d0a1a3443388630162067480c81bb034e16840ee46fb866e05441a1831b0d5e0c5c0f2901d1fce1d4c2fa8cdf046e065c3ae9083055d021e21d8086836706cc0d890ac8c7301a409142478c720c6c33b83232262448c123827d055e0ac40cb80f712962bc488783150df5252e891831903123dec39487571fba449404b81e50405091e19186392262448c18d867718aa07940c48ca717160cc412386b117aa252c662c5a10dfd091e04b8315029e3ef407b81610e461ca43bc875704ea091c1014ca783ca025c18a83232246053c35787930e461ca43ab82030f7a065c5c482af0662331262ac323226219dc5788aef03120d0418c8323159a329c1288fd115ce044462a82b301ee3dec39387212286051403b807b03ba16a456a514389323ab456a4c55864631540d3913aa2831adc157830b034e16dc0d44ca786461b8c57946fb83ca446c0b04639965e0c8c65387290df62aec33b9131165a445c12e85c3031202bc2fa86ad0b1616a431c8431162544fe0c4913d868244ba89dc8af115606ea89cc4df07f544de21880e8a26b0774899c077028944ae8958a4c8ffb0c5c2f387fd0ec944c6139818906823eca897c27306a944b619883391719407619b8f730eb605e411b84eb203944ae52791298dc6292a893caf1224b2bcc3718aeea247096c12b8aeea24310ec88fc5a50ca1446e65b820282bb1cc439a86eb0ec20572843c72d210d44661a18354a22f40ec5975113866e0ce45565111868631fa887caf1012e2932886c14f0e55441e0f2872aa1ff12fc2588462840f1ca43ab8206a1fb1c8c19c8f7317b143ee2848f7e87cf13d41f350f99ed603a287ac333079943b603080650491435e35a837b015e14242bf8822a19b0cfc1aa4fc79f8e0d5234bc5051f721b2c3058696a18f02640b150b7863206d284bc5a30e01403684b87329acb0c647bd43239aca42dc1a082f905ee0c8c806465d88a61a1c334865c8b73427c2dc853ea01b068480650b786a23592859c3971a81429e13e82d0a12f1c840a44e6588560fba730ce650d7e3982843c8010d8937960618ffc9acb09b4191835499ef33dc6b280db1bc9034667b8ce701a2348a811cde30fa6395a36fc6df2046086a841c2750dd5420627f8412a0db0024065506b8bea431282cc3691ed6038281dd03b165940968128b888377) (ReplayFast.packedGroup 6 0xb4c7c1824a8417099c19d84f7223a05dc058810702ab05541a2418b867a1a3c74a415585fe13020a9c3491a210016002818881f33f3c393408b83ca2c22036c243011500160028a4d221e01b45c5806f16c209dc188814f15e2054c5e8827301f20b6c07d8b2f02c245d41fb87230e4e2f543b486b1066a0a840fb877882a701bc5b08af104ba054c597826705b603ec8ba415380de03e61988af103ca2d8413b8311029e0b6c07d81610e461de460387db186501b6526910f1fba2f54358806f16c20c440a78af102a62cbc3c581e5067201b45e8827301f645d40b080878e461ca43bc8757077d01b60f28fdd17aa01bc5b08311029e0d042fb80870e4601b2043c3390d62200c3ad8779046a09d40d78d0b22f20b4a002c0871fba03e418b86af068201bc0a98155141e286c8958a4f04ae079413985a506720d5417782f5000a0a440c5829b02760a5c3fe8a3b04161d743758c8118c22f9414ac03d21a9062e2d2829123060ce42d281e504ae01bc50d83170d5e1ff451d820b0eba1d8c3aa87670fee1bac37e818b054e128410086c48523079412b806f14360c5c145828f0ffa28ec105875d0eaa08142dd878284170ce443188670876194432784b30bea03f616981af0469001619c85a503ca095c0378a1b10c621944308867062e1abc0ac8ecb18f2082c00287790e261d4c3b2818b1476024426f850707b210ec26383ff0c9e1144382400581fa09e414882951d2e1ff4767804b21aa3b1c01e80430a8e0db468e8d8d0f0e01e40498004841745d470b80912052082c64484b30d49082e86f917d1d99054e1a0815282ab021c07c87930e521d5c38b8097062e01bc0aa82730b4a062c57e80fb094e082c17182e1230a1e4c3948757012e0c5c8b58299229d082e1398317012e1e4c39487170eae16940c580fb1fba2cc41a0835505de342c59287270ed21c8c0a786af0552082c3bc81f723060a9a0e2c0b10389082e07d84f30f261cb440087270e421ca43ab87231006025c18b82e905160a3c10585e70b762c743258651088a17d458986d500f6126433e8e08855303ec3c987270ed21ca43ab8097055244a2253c7930e521d5c04b831722ea45a41dfc2e90516080a0c5c25703ca080c3a3820882ab021c07c87930e521d5c3918803012e3f7418b834102b201bc8b1911704ae079410187bd0eca08240c5819903362f4c5dc85bd06720efc13a827b05260a44145850707b2342c5e284f322ea055416981b3839a1aaa0aac339128a19f436a85fb0dda1e1c3eb836d0b1a05542d486a103ae2e9403d8d3282ab3be464684591c3d03e61a080f91576054e1338355028f0bbc17884c102f60d1207ccfdd15e601bc5618a01062213541a08339224a09cc2d2835505de45c468587230e5a2b9c4018801230613cc36285bb0c9617d477986d4810f051c0438acd15760cc4500834101f201bc5618277140245c416d87230eda44941bd82510cfa3d8c57340f980de2b0c5668277062209cc2d2917105b603ec3938769054a0a8432f819720021a92043c14700de0c5c0438afd1436095c0f280970f261ca43ab87bd04121d945af85bb169e031e1399120810f051c04383171612289c063825703ca025c39487570f7a08241018b890b76065c2d282731ff6192a043c317028e1abc1a08277191e283c430886504ae079419882db010e292c89585c31fa202bc1bd82510bea19f45218111058a1dbc3ba87550fee1bac66f84a70942054c0aa8c650332066c2d686c50cc206ca043c331068216941398c790ef61bac38387710eba1d5c043836b149d021e1988507010e03e40cb90bc991f09dc0a38341012e1e4c39187290eda1d5c88682db22522cb488b825d06f609443de867d05c6323a894c5a523090efe18b86af029e1cac3c94147877e051c56650638eda1de40f184350192041c12481af0581051e0378ac304ee28041888267068245c416d80fb0e461c9c3b687210ed20a94150865f032e418c892825115ce04448a18146a0c70fdc2d28af30d4a076c19a867d20c50efe1df812b0682099c1aa82f11f5e458a1dfc12b077e293c3869128877f0efc38682db20491c361a082670e1a0d528b5c097210e1e4c3938769062e45a40fe82a6a2d31e4c39387690e521c5c04b831722d2421c15387478b76065c328874703c145a614c916a877f099c1a0835505e23ebc3c98f6f012e053c18b86af00de03ec8ba825d17122f4c13b833522d207dc17542a9877e0c5c1549086877f0ba418b86bf1eb10b0e16186d5035e17d41df51858f261c9c3b4831701f60a948c1c65f0d5946060f18faea2ff197c352470d85e23eba142c2850cce1c328bec4b30d5545ee20f85bb0ca145e633e8bc709e61b5238fc0fb0e3d3bce33e86aa810f2804101820501223bcc2dd8086a2ef07dc8bacd8d0fb6385a8b9c6730cce184a8b8c4d50d6545be33986aca2db00ec082479786661e5a8b4c31322d21e4a8b5c0970f261afc103516981f6459e39387690541459601d80130209414608a84f5058a41440bb50cd84d64332886c1e5062e1e4c19886af22191ffe3ff8f6f0d65458e037916196c61b8c5af515f8ce614fa843c4d50632421c1b4515d86ca0d7c23046138c1a184a8adc41d0712112a8acc5b10839455e69186311a4d455600880070155454e00e800f014d)))) (q (q (ReplayFast.packedGroup 6 0x199c8af4207813a1714103860689070b2428284830ba23f7a241c5ad09060bb4365436d813a17141b642ff866e0f12102c5a104090b1632d8505000a26a439f89b5058a0b6c4bf873f136a26a413b83430d9619f41a18251100a274a162c5050e7e26d44d482db030226a44b885051fce182c308873f136a20d441883430d960b144ee832105fd0b16095899d0a0a0d0c365867d04a2274c188833104ee03ec08882c519ba1dba32dc29b000a277c4ed86e313b9016e13b8292800b016c12a80048b6f0c7c1aa4485a29a251a1dfc333077d106e1a18f4480fb322403e853e87f70184836807e850f15740d640938b361aaa02dc05b000b024c00280f5863e4462077c04b035a15741fd408b97a618e202dc26d04ce196c1438bd10026002c0108019012600140ab8bd9063e0d0c0378cb704a2049c35b8f870a0a182c36587c903e606a433e830b0b422aa407a80ef00b632cc8a6808b02de1fc427484e7178a149c3ae80b71b0a2aec04d8b1c8117002c00c81570835016e093805b128212140458acc850f024c1a18f45012600140ab8bd9063e09b4133834300de196c65b8251024e1adc7c3867d0d0a0a1c18581e315522f4436b85b71d4a07cc0048011003a1f240dd85a1128232cc8a687f1178a02dc16d8afc978b0b6c53b47f19afa39bc06686291a1e39c403f85590fe125062fa812700b6309c242cbc50c5218c48a68dd31b9a419c2ac855d128237246eb8dc11b960a642424c2795062e045848c270fdd016e6ee8dc71bde016c31486311be237b483389411bd21b6c6f54bc59bc20aec6e84aa996be2e245548bc504ee0b6c4024cb786861adc5e985051fce1b2c03690028143068c0504ca789c6118a647c34f02ae1adc1968cf698c70d3c7ee8251025103c616680f097b306040024bd38032004c0654bd1a18a024a03ec07d003a032a4a0c50508163f9a336c5e30cda1b1a32dc153012503c607882878cb60a1a402c33320a10a362708460810f053c043828d02d11a6619486988ffb17d43c5c3350f151fe605b83cc8feb0ce45ec47e98a06412a0a1c33509ee04340a181768f971a5409247a58642423a3b1c34b20c51d766318f7115e1130614184c08def047c21a46f5860e131a2e3c6870b8d1bb6343845309111b063438691213d1896271825e8bf3455483a45c78d221732291c2230581148617e80ea894f1614803449d884a03a207ec6d50cfa03f21dfc7330ee20a2a16ac33306762e32149c1e5061e1baa147c5df0fd10a2e13b82db0ff108e618986c4840b14942ae894a82db13fc8ad86f6812b0b6c1524093800a43640028181000a0c7c03791450cc2024c1368355211e0cbc04a8b2f16c22f445c580b704b6043416d9022812b054403786af2076458481280b7100a0c4c13b810d05b61cc439986eb0ee20b0411190228127001418f8661228a449c0498bd5165e2f440f284a68127001418f8661224e14848a2806f0d5e40ec8b0831703ca444c05b828b18c6024c3718205012a08e45de8625204a1b0404d82770eb1024e1458c630a4e001418f86612076444c89381e5062e01bc8b086af0a4245140a88bb90126026c3fe816d051e1e92145c005063e198481d9113224e079418b806f22c21abc290914502a2139c0498095204a09dc37587311009025618f8661207601bc8b080b7040a18942e181e5062e054419e908f012a0a2c38a873101ce04d40b9428b83ca0c5c35787550dd60a2c66f42058b86079418b86af02a23d4c11b875d0ec61d543fb873719be05e41498ca6812b1b8c05b86210c4a025432f82d717920b5427a8def040a0f3216bc6950d4d0b565e487cb09ea043c1e68e6f040b01ec2d48ba8812b081434a80951bde1a846f942058d5e05440d8817302f2041c24e82d50d8a09d43fa41b18e621cd4375876104ea06c4119409597921f2c0878e731cde1a840e682d681274514002831f0cc240ec05b9113224e079418b806f22c21abc290815102ae2f4c4a0894517b21cc439a87550dd61d8413a827704f609e411b8233204a17ec2fc81af067a0b4416986950f961bb41df828b01220254049820502de171c8168523009a1bd2376c27b04ea0c5c611830b0dda37c410285b30526451c6f946ed8b8e1afc3768df30fae1a842c68dee98c7323c2e08c62991f452c5774c898036005406542e985d209d47f2823299031a348254c65a0be1aca630c2db058930ce18e826d2231301e1988f6097cb3e443594ba584ee1caa596c31101f62bce8b386b2949740fc2f743c3878601fa404c3350f1619fc088880883b33f8c0ec4861863a19823edc2db0541094e12d8252894f096c253478b89e644d2002c00503110f561c483d48f0f1944207864a83830cac0e04783831e06440ed477b881e3ff23a3c6950d5503f6174827501f91c1e18e826d211d0016002826d06820c741aa44838352139424146fd8b4e194214ac1db052a077a36ccf9102c119ae1908661867e3e522dec3210d91120e2f0866d090516b627286d90d9217442f0866a8a4309748918b2c894f0cdc66a43ff8afa14fa1fbc0b107e90a3614b828d211a080a043c30f010d0db685c8cb70a410bfe27086f085531da43bd42a78e560582002c00505370c84148c66f09c21b22121c4e12195082e19d84f704ce0cfc0de820b0e6e202c1aa82ef05e2) (q (ReplayFast.packedGroup 6 0xb42c08c93036e3a64130c61b0c3a0e1c64841b780a606363eb87cf036e1a2c1108f44805b151c2ba81d117ce00b41ab8053031a1aec35c86b7031e14fc2ae85611922325413086530fb21f5c3e88f9b0f9e16ac1f281b71926321c11086430c3112461b086bb09861ae418484b909621adc1c184870b0a129c1c8869f0a82168415b906f191901460e8805117ce311c09b8c8a84c3151c1d8859080a323cc0e9805104c21244479805104c21a0c25f851f070e15ac13090690f9e1f5c7b1874e8a3f15ac130861b0e86164c2c683b707620e9428f854312220af4834874d0f661b4c340491198da31a4635803118e51d0e3eb87cf20d212fa341c05111e6098425f86830e86014c3f183b7026a31643218c4c8d071d0c1c386830a861d3e09a8c568d0715ac2c687d70f9e1d3c1db90690d0631d23a7c4bf00a61f523a1c743097d1a0e1d883a50d0631aa3a1c61b070e15ac02990150f9e1f5c09a8c5918ae414c31583b1074a1a0c62543878d761ad41c346838b023b947b042bf996a328466485811dc909860e981d117f22f8c5f082610d06122c5ff858117de0afc1d08bf48d0741143e787d70e9a1ecc15e856f03a2163428f868308e62fd2245c6bb0d6a186c30e8bfd070f084489d4261a08a1f3c3eb856f03a21aec35c818f1dca2fac2a38e470e8616341d48bef17e20d8429f855d17fa18742058bfe80a323cc0e981d100a209845fc8be317c2300c2b790570b0a1f3c77287d717d63fe45fa4261897e09842c2848a84c30d8435d86b9031e3b9429f85410ac20984248856f00a642942c88c4918b631441c387d8892304d462943879f361242130c261194a0ebc661426187720ec4650405191e6074c18182fd05a207441308ee51ee201441c3874f17f22f8c5f582bb1fc11d3e09a83878d721adc6298c5d18963124767869f08da0e1c826874284c307441308be3097f04d4620426183a209842bf8c03091704d462e426183a2014447981d306060bf4168826105762f846298c4b074a422c63b4261897212fc2458567212a1f3c3eb852503a6074435d86b5122231dc3a7826104d217ac09a8bf917fe2ff47b1c543220124460e88c4b026a2fba3a7c567212a1f3c3eb81d303a231dc3a7861b1ec604d45fc83a112213d8e0e885931f0531de5f08c5318b20e947ec474f98ee0e443a74c7798ee3d8c09a8bfe9ec71adc7b18b910c423e0e09a8bf89ec717dc5b88b8308e2244263bc6b70d6a2c2c58686e3161d244666183a517e923ce0e881df0b36063c18182fd05a207440ef85571ec61aec35c8ee50a7e0d847b885a9097212fc1b0849306060bf416886b711e6244448f867f192e31dc15d8c5c9ee33dc45fa8cb5073232827b8cf7117d60e8c64d4f71872a0ebc5f74f638d761ae425c86b70af61a7c875853e9ec3102c64e4f538b0a121c34f4f458fa6308a0e8c1d11de70bd417e83549dcb1aec35c818f06be158c29f4ecf8ada15bc6354ecd8aee188c7bc80369b1707f46c54ecb8f461cb4303474b8e9627842e489cc8e9717142e189ce8e87151c1cb90388e1715bc2c8467b80e6100c12f4327864e136c33d470986861b2a28ec10d1fe20b6c7ed409f87b23f22017c02f03f6027c384870b0a3a1d0c31a47098c46027c384874a9d8f1a5409147ab8f5611f2694c1351d052e5e77d8ef5075e34a225ec4bd095e11824e1cb97138610844e64b97885e10a45cb4df3863637cc1aa4ec589be11824dec42d086626f275fc00513953ade18e8fc69ab7355c35f8d5a9d4b3e6428a4e9b89ae3dd274bd0e90bd21aec8444e959aca417c0bb4def8d66417c1e246798642176a2f0c29b1bdd11ae2f0867908d539ce18881648acb15941d883a51da139c626990c683d30ce40f4478d8cee1e32336c32b0cd930ee2668c3a898b0c9426240838066020a70fc31121c5386e3078ec48f23017c3c84e0380e243226efc33306762c3a5e2cd390752355255dcabb1bbe380c1148de695772f1455d8eb699df0c540b34cbf89de13c42768aa681af02dc65f40cf81a2034c06780d719dd338e27f848a81bb037c06e8ce29bff01c41c74de18022001c0534d6989362b6a67dcde11dc92f468048e1b19f603646b445b997a2378406f8cfa8acb3b541cc8edc835719d40d5856483db14fc0f685b89bc32f446ff4d279bba348669c8de11aa9347e6938d1f072e348270dc0cf01a633c2704c5c91b6537ce17b82ed055d006600c800b015537c625c84c3082537be26684cf12e91b8619286e0829301ec0a44ded87623c6a6f5c4cf0fc120ae4158421104d37766ee8f2307323cea6f4cddd1a7237861cb8d429bbb0e941d88f129baf15742f84dd393a210844e34dd183fa07ec6d94dc981b2366a6e0c337161d2aa62558aa89a67406c2444989862a0c644c44d1d86fe003429f4d118a4a440a67bc03f06fd0aae0dc82aa99bb133426784cb147d335626684cb139d0aae23182ab08c132de38c860699671cbc0bb4c27899a132c54e4bd9885e2e625e8c0d301ae352a5e2c22b044e3afa55dc2311ddd02962ef843b01492aa625784129313126c56c494789362c5a4a0cd9304023a6a3f8c4f102e91f2621f807e8ebb3974692812f1c3510062008d228eb3126c03d842f077511de27684768daf01ec68a46678022262232dc1e50eb1174682f87968b5b) (ReplayFast.packedGroup 6 0x44c27d90908227044c096818710b60614441851909860ffc10886b5123e246c88e831909aa1cc438c83908987044c0c3818505e60bec096885b104e005c00e835504ce09b406588a322a6025c6024113825a061c42d800f002e01fc413836106c60d7c00e80b109f6105421c890d0152026426183ff17b6303460481131829130e1b0835f17ba303c6058113182d0e460b280f7072112c625889290b9222ca258c5c10b86229a0e8c1d11db5129e372884087230d7c1b28ea084c311d46c1412d801e0e4400b807f0259083e0fd8db6825b0d7c1b0826106121694253812d051a14b2096c15304c2147c261820f0042005c2a1812d026a12c22a1c3430042005c05781290ef512c6258826106c20d7c74083991cf1130e258826106c20d7c77d83991ded129e25384b8896309841af8361074605045cb43099bba0e8c1dc83af1e290986130830904c216941b0835f098612561ca83a11a750a36337828c86131694184420f841e12c2184c36106be3482130c4a706c20d7c13083091bd2355435084950836150629b85310a5214ec296894320aa253a296c52d0dce1b944ac452d92be1ba44b244958cde0982184c2610cde0d84130852d072a0eb46a286a1094e126424d85370a6214a41b0853b06ca250c49a894f09121b8c280895284c314b425385370a6214a41b0853b061215041ca84951286098414689270bd2253c2e08d468a8309841c884b1094e112a146c35f06ca0a32184c5290a8a0d7c253853706ca098423084ab09c217a46ab85410612356c2a145458a5a14dc294836106be0d941ca854504c2118427085e90a82351a2a2c52906c214b41ca8d49094e14dc1af836504c2118425584e1061217a46a386bf0a8725644a786e712c9150649189390b8224f2296c4a709720d7c24d8d388a3f141418444b9800a20d2253c35f06c23dc4253820f09720e541d18be907fd130e69a84bf875a351225cc4a7041e0d7c1b08f7109722fb41ff44b9894e083c1af83611ee232641ff44a786be0d847b884a709620ffe1b1836507fd12c61b0835f096234e46a183931a9512c61b0835f09620e7c1d58f1289630d841af8f1b07323cca253c36106be32645f9449192b210cc420448b89f626fa1ffc5190a2e131a107c20f06c20d7c1ff4487876242ca1ffc3ff1a6a0e6c69b43ff874e0e546a0420f875e083a15fc2bf216d0f9600b800f00fd0e1e18d90cc86130d841b29104857f0264728426189be4572117c83500de238a108c6b709fa3dfa107c36106be0ed41d18f1083a33bc423a8e5c838f149429685ec836f38e409d8f06831b159468f407588c64104232405589b616f2028c691091101062d18bfa805b1e9c28a40018002071c779400180820004028802d0282330a029c6e3123d014600081d117f201060e98ef2804f1aec35c836107fd0006016805103a2162c0ef802700822f8c5f5856f0a8e163c5f780530002015c5ef80550b1a122c2088bfe80ab07442a387d91f362fd41d6909880a707442c78bef0ade1ae435b80530fae1f3c80a909518060adc7a9405383a208bc5fa4041804e07442c581df0082015436d83a50ada014c0c6859280a70e9402a908a8083009c0e8858b03be00b4028818f00ea31a464d80530ade010483487cf0fae06dc1db8c9d081632ac7b18ca90c8e0e1a0dbc56f0fc60636829861b070e32a2020cc9b0d721adc6578041090e16141c185410d3e0e44805407583a2162c0ef8547076201d47cd87d90b261644385861b0ad23b3c1c38c7518e6102c3158c6c80eb151c1d8906480831aec2618309097212c46578c9b00630d842534027805a009c018818d00a20104076826100ea06dc2a28141199506de1d2870b0fba050438187911d6a01a4612418d88be010203ac1d10b16077c03a8ee50d6a150c2a28c1f19b6083c1fc8d1080eb00b4013803104c20e9480b870a8083050409d8c388063009c0e8858b03be00b45f181d11dca2fd41d09071180615fc5ff848b2069009e0e8858b004e06345f740279dca07442c581df005a1ad40188075036e31ac65c805304220e1c688864707f232c460783b701b6009c02041b78b1606362b1835f0d76130c18484b90962063c25386aa80eb00b40e8858b03be00c40c68ee50972158c0c7835f09621aec2618309094e150c2b381b700ea09860a08c6e836f0504667418d805a050465a40758fbe41a2018cee506ce186c1c3803118d632e402985430c3a32ec2bf8075197900c6772856306be1aec2618309097212c40c784a70b0200c4670861d00b100c6772858106ce00c466b8c750a86014c03ac7d507720afa018c61d0282331a016c05103a20bf4181818f17ce319c029802d19063b9403a8c85092215f42c082d303be323464982611dca1604649857d191a159c029818d1dca1604649857d191a159c2c983b7190e00c47b18c9080eb00b46418ee500ea166c646407583a22f9c63380530b160e940ef81b71f4500b663381d1005a321403a81df191a151c0e88be7073215dc029904f036f186c1c38629192101d60e88be7005a32141cc8c6703a631f403a8579036d01d663e8c6700ea06de8508c9280eb169435d86b70c32088403a402d8d761ae40c78361005a32342ab83fe805b319c0c7805103a22f9c0298491192e15d418182fd05a60d842c583b103be))) (q (q (ReplayFast.packedGroup 6 0x14c0b48565008219e41f284b9094f129c42344b980a605a421785a50ad512c602981690aca010433c85aa8083014c0b480410c820d7c25885911e3e0d8479b85630082153c0e784b88a9f12c42c8835f1e3e16f4001854f031a3d441b08f370ac63aec02f861d03ae3ba42a587491f8218d42d38db28c3b0d7c25885911e3e0d8479b8041097116f6258859106c23cdc1af8f1f0ac601040ea84b99a9e0e6425c45918ac614dc29485a50bd9158e29b85290b2217b413985628b2312c4020836106be3cdc78f8f4f072e12e648688a3001e00740559031104d12c62dd818d097219342dd818d06c2164425844b98082014c0b48273097204b437389168b4f408420b41fb840207ec77440418a6e14a402085ed00a606341b0859102d20d942a045919552432a2c5c5a70ac5161602990cb0a81158e0c6864e88d306341b08df108d21ad435b80530a8111a621f812d0d6a1adc02985ab02d10d8e183858a845f0e741db8d34831b06340298168831b142c1178189045e16f4372861d031a0d84010801706c6007486c88411132164406588d1082a02dc27f8584845f16f4372861d031a08bc2ba818108d2060431544698aca142c23485630c8b09c418e827e8c570c84285862b04fd11a624d84688c3b16f411785750a161b9430e90d90c870c8489f4641905610a4217890c8c3b2104214892c88d3159423480410b5516f62ba8565045e24c40c6800f003a211c214861d0c7e18ec2de815f013202a432145bd8aca0d84010801706be21e42de831f0302423c4848123021a39fc73b86411d09190e2ba822f031a187431d85651262211c214836106be36a46d08db10c830e5c1e7891e8c3b15d42b2822f1262211c0c6800f003a187443c80a90132190445e8271063a086c17c83548c8306342ba8565045e24c42148db30b92090c4b2462b84e615d230ec5651262211c214800f003a43644b2911f04e222f4055809b1c1117a618d908e8b7b21e40c0889e831b15d4321850b031a4364190827e8b2318242ba418d8aea10fc2ba85650b5616442ba86430c8214c41b0801706be0f944208609031a077c4688fb504ae423c18e88b88b2315d432185650b5619042988361002e0d7c37283e50b22211c0c681df11ae3ed412b908f063a22f22b1c563125a259443988b909de3a94303422f8aea10ec11745918a52003c330831d06360f940d681e0845f15d42b2822f0b22169402085ab07ca15aa2d5c91b0dca247a2c9c31f0cc116462ba841f0aca16443728041123e10bc4234591883e08bc2c88041123516462178840896312c44ac88b90b8a24b22c5c001042d0db618a836c8aeb014c0b4836500a60a6c2a044b980a605a40968491923e0d9614d858b069e14240c08251097213240ac85650d6e0d942c88491127220ec4ac849709da164c28a809f0ae9164e3e18719216e137c49444918aca162c1a784b909921424010801718c606040bf80b10b221ba44208491078230cc45c459190da1ba4439458f8276384a2c6c4cf0ab9162e28286b70a16062488a84e31efd1616092893d021e37322bac929085220ea2b7c9c3084e26f22b5c36106be15ac86d83970adb0e9469b456b86c20d7c78884871e6911a6010800f06be0d94270866f08d115a665b87c28973056425c4567869e09422b2c361002e0d8c00e85050c0a10741b5812b0195158e26684cb1259157628a8f991c3d155e39785148a8f0cdc6f7453b84ae35ba26ec3370ff1130e6c4835489731adc87d4469a1e2041423443ff86561774363422f89ca0ffa0b4c4b902d2219c18f822f098609cc2ab84dd05b614ea26ec27309ba151c70b455782d2219c18f84b9115e20d412b90cd118d130e25c8271045e130c2a3c16910ce06044478835063e005c00e8661211e231c06588fd1f6202dc08682db1b8d130e0b484c310cd14ee84788fc8a3f177486542a985520a820b4c4b904e605a44a783210a3e238c18884dd0a7612e42ee90cb099215740b2453b8a3e22bc1628547118e07940b4894f0642147c4718311029e19e488c8355124e254c197833d0c0e1ac45d288fc82d313740b48d650e463dcc29d82ed0aad15763918f730a774464847835512a623f41a08fd3111d05a60b48271097105a64578169012e20d20b4c547118e079412a84d50a3e238c18884dd0a6e14c4294853b02d21ca43ab87bd04e6250a2a3c33f0a8e155e28f88e30622057c26e85290042003c41a835506420c744a788af035a454c26a8d65012e1cb4400810503fb35c46b78d6d053207f4362454784d612e22a2c34304a1150e0868e0e8a3f0a2411744dd89ba03dc26144dd90ce03ec11744c386be0d94653448b865a05ba158c31b0561111e27290ee856309f4158428d867a0b42089c3492025014e08980530b460a321ffc36306be4342146c28d00a6044c096800f06c60d9400e83ff0c92145c322844721e6209c48684c70d6a0bd418380011236085c45180ab0b92026c60d43ffa0c20a360298361002e0d8c00e84ab0a3210542458609030a032a108c6191f89014e02985a90225014e096821d07fe1464146890d122e14dc294891b0bd21704014821100a50ffe0968827122e0874486842b09f614dc294800f003a146c26d84dd123617a442d80a90b8202646d9439184c63e12089c36106be044c21e83ce8227) (ReplayFast.packedGroup 6 0xac007404f907a20b440684d51bde0cec19988430902207a007c187030a00d402784d7089213ec10e800f0a35013e176833d0a85003e00f8015024a06440c9801b001e013c15d402b86a60d441de82230056215425a8f8701f630e22a1c32f0446215448188f70a0313546f742bb801a005403f801b063a0ef40538bd1096a043416d82ba896b23dc24c88f0801f14e4299852b0a7a003c87990ff1f0d112626b85c6877b06440ca828c8577383c09e8d0e8177007c00a8035024a135c43e88dd021e171c40d800d002a0aec46d403589ae13e422780bb0a3600d423140bb89f2005400f901f1d8e020201ac52b001a00d41de80bb05720dfa1b7c36f02d63fd2195c67f01b90aee03f84990dad08f627d823c8523436400f800d020a087426d852b001a19bc232829108ce12d41bf84490a350a4629c852b0522090c19585ec853b39247228ea2852f19bc7ba42238de2088c14b802b0326065414e830b068623ac1a882910f06239c2d286e311c90a7614e86b511ce1adc15d88ea853b005400f812310fa04346234223852e007c00686f1020a00ac28082231f0e1adc35a887510de1b94371886310d206148668c89101a212442780b71845088e13b8191002a007c0c7832f06820cfc1a181231092213c43a8151021a3f4c3588e0f1c9e390c398829d06a21bac1118e568a03064c0158195003e00343788105052e03ec61a830b0a020d0400a801f0246383c08683431135140607d801f001a1bc40828297032600ac0ca8c3506160c4413b85330a7a1b4414885011aca1b9439187271ee61da47e982a50cbe0d044458e9b0d3e1a9a280c015003e0d04091854311290af62808c80852f007c378802b002a0a5c09183411f0e1ad435b82db11d6239c15dc1850dca237a14bc01f001a1bc4082802b0322064c0ca829705760c2c19782db067e0d041a188bf10fa23ac08684f71fa6382c39b82bd06a2202c70682290da90aee61782bb18550a5e0988191052e04fc729429785b60af400f800d0de20414015813f0536239c29981930a7a06546288e8f06160d441a187830d3e23ac37185a50d423a6c3728b5e8057003400a801f02b2055c37881050d8e048c381802b10fa04346228c29027e313a015c01f002a05643638123052e31140158c30852f06440c78705052e30fc15d8c5e8e0b30b415d8c288e07007c00a81590d8e048c00681570de2041442a88d901f630c46148139186d1b1e17d81590322005400f81950d8d1bc60ca818f0d9b19dc157432d82ae1ad41968f868d8f0b443e582d28d830bb416840dd84ee3182068c0d1019e037467c80d91acd1a5e04d8099140d1a2e3a5898b132217044c946838f421dca124c24f0a5a0922340c06f1381192624a8d348003000435d86b903b61e0c0df820c8153004400380a88c8303e46b245cd8d6a03aa2d6c5ad030e2e222d6c31f0b5a19045c845ad8b9a42d42a485590b590d961b286ca8b5b0d0c47f85ac8b9b06045428157171e061c5c489b7099a13c43728b910d6e0d0c1288b83021e125c2e68f730f8214542148b7b09ce0f640958505098e2c2c365844d066e19f41f346478bea3fa2320c6e505222e3a31ad01900163ffa247c4fb091e123420584ad0a3518ae27880d68c3b025c123871a8c270e24671461189fa1c222f8c465221211822eac44f1f49173606b812b1615171e21e90608b7b136c27c851b048619bc74d8169203e012401a45ad8cca06ea2d5c6110c1608322d3c005106116462828fec8b17345c7d2457387423e342b943658afe3e742d7836489031a3c24045858b5e160410640e181c23dac0b343fd8b461a8a1b9c5a50c9d028e1b980a307f9020627c80808aeb13c46598514801f003c68e41ed801e07b2241c00f090515ae00785ac822f003c08b4565801e171a2b1c00f0d81046e007811a8a9f003c3094541801e45ca120c00f048114fe00787048377003c0dd4537801e3792298c00f0d2d030e00780c2860b003c18241a9801e06a2259c00f096514b6007900e8a53003c84f44eb801e1e12261c00f21c112e600790e4894f003c2ea4491801e1732234c00f1f5511160078fea87e7003c3664365801e1bc2106c00f0a7d008e0078022831b0c6c2614169889e1182055c16f08c61194022855f07e60dfa029c00b2079003e0078574803b0cf43bb4017867e098c3f2400f803a09c418e818d0a62005c007908f00a63ed42d2864f0f92077a029c86100390106139908e8043083428a401d8536014c0b480ab003a010420f805302d2063429b85290aca129c01088731172259426790dd09de1c643e18515093609cc2d2891b0c9611142f8402180a605a42b284a7003a454c2948021001e13343728879117a437404b83190e5a2004139827f063606b408288ef01f607f2055c3650a590076248852921b2014c0ab846909c63dfc0208017001e007405586e1035a12e421f807f07c912e6282854089630cec1e24491853612440ab846909c63dfc29b85290bd614142c24491887601021f2c273215d0d8603d80e886bf168c355412d86420d52065c1510d620cec2754041808206341b0835f1c9606341b08041082e42740968017003a032c1f2826b0b150f96007801d014e06341b08aa906be010483e85370a5243642f5412d87ca04b448b805302d21b9c24843e58962)) (q (ReplayFast.packedGroup 6 0xafa29fc44f043a0614442853f021a23d408384f9212514fe10e8185110a061c2a2829b125e14cc358853e8d03359426a90488a6714cc43884d31255169e1ae83590b4d198e27c904a8c0b24ec24c89188bef217c24c88588b7b16f433785f08bd7087444240e79f52039a2d5c4831e5d0eee1ab835900f60eea261c4db0a350dde1ab835907120f7c2618f1306ee07c22d3c4830f5211e22c2c719216d150e0a785428ad706140c3884a8acb136c2e34563878a24822a7c78907d9150e1ae835b09a602646dd454186ba0d6433f847c8a7f0cec27b853d82a20d741ad84a90e7205da29cc80f01ae214430b90ce8a6f1a347d2453389aa134442e411586ba0d6408a84790f621ce43cb452b89d61ec439c84b08a53061c42f44eb86ba0d6408784788987140c80f44c184ba025c2e286070e521c5c6ce80e9028236da25ec06f13b912ee5ec8bba8973026406b80b704b61c92259c26f03424002253c31d225d1246359902701b9120e1ad835d0ef911a621c87ec83f737440fd43918bbe0e42222c09b03ca095c66886d6880f134c3f0436586860c84272836487e71a045a243bd877a2ea43748bae877b1b9c3718ba6853f13ec21c8eaa833f16bc8ac4119853e198c0cf400d801a0462060c00d01810d960068364870b00342a14383801a16121bec00d0b55009e006802683db00340f64353801a120a186c00d0ad500c60068030822f003408b4307801a1592182c00d0ac5046e006811a85d300342a742d5801a1502120c00d04810b2e006853e837700340dd424f801a14da124c00d060d030e00680c2848b003417441a9801a06a2108c00d0965083600685288403003427541f1801a130a0ecc00d0971064e0068490831f003423440bb801a1ed2053c00d088900d600683f2805700341064023801a008a00dc7f30d910056099813d1a1900360068014801f13e422e400d801a09a400780350056006a03ec0f708c900ae095800c801f003c2d3400d84da00d40f8818f001a061c1398005003702ec4b086e712a9003601a8353031e064c1a881f10a7214cc006801b014e09cc015861900fa3e1c0ec88b512c2255404b85f718390766139818f03e2003c00280bb8dd2076203ec0350a5614e413985eb001a006c053818f03e214cc29e8159005201f4122800f017600142e181d98dca256a007c353001d064e46688d30dca003c461418f86a607c401a85390a6614ac006853d003608440c981d9014e12ec03e8fe7048a063c45086050bd623242e18028831f0d4c0c984bb1fce14f429585390a66076403e800d0036084405381f1006a09540c7887b109a02dc60283bd04e617ac15c80ba831f091429c852b031e092442480b71842301410086050bd600a2124c1e50f26025c3948c050eae02dc3de86051121091646688b510de225404b80b7180907c601a883d06a20d4c1228843032612ec7dc860503e109163728831001f1bc4007421182ae0c7c0c941f1906e00d441e85390a6614ac133826d103217ac40985c30052064c7c38211108504662b581f080a3113c27f838b00a103c626b823c8003182413485a50c961694134811d0d0e000435686910ab20c1419f8248800309a42d28783023a1a5434886870cfa0464304844f070a13fc05887870d5a04a432785bb094e14a42b2865f0ad619dc0008441081a101c8798295098e407c0d782450992138c08380f120ba0c3412782d505961b944ca89d112ee027484342cb9372260c4d6827705950b5616a87190fee1b141c18a1f145609dc4f882cb89e205d4399877106fa0b2a1c1c1b50e362b8a1bec33b06662e4a16ac7310ede1fc41be8a8715660cd416a437d8dca2a7c4f98697210d0b56543837d14f5093e12787310ede0b545418aad14ee0cd41bec27705950b5616a8172849f1c643fb86c515e229343038bba83e3138c2348f74823b169435541198c120d2c21a80c90e22047408c85a504d200548a4824f0f9a008c0df81f10ad61a8c2b584ff07061a1c20e820d06fa12f2062c64f0b5e1942060c0c50182008c08b84c08e871694134872f83be00f40ed470b88a2027a094c5a122dd002e005800702511c161c4907a8b6f38740978d2c83f707ec6c840a389ce028a24ac3a30929121e1d48486819f02c4067425984b216da146c4d705190a5e27082968e070cf47ea416989ae05a2235c4e508d50c1617c83048dbb16b4514436385ea0d8a043c315010d0576198815c85d31ad441142e185c20ba20f6c53f03d91b5e18b87648b6f0c5c66f4531867a16da145c33305150c1e1a48530860b0c1c182454386420d0c1b244b5889e184a1b2c3651fcd0cb612b84b4832b19f420d41938326065435b8343061500d62a18035002a0d4419681888d8f13c436e4641862206d22c5c3890b1517566c8862d1b2d150e193800e806b056435a8034896b18ac05b8724891703ec32043bd812e026445242bb8d1a1752148c4f11fe107660ac81d8851b13e428d4223812e05820ecc6b7069e3e1a0c8c4e9091502ee45a88ab0dd222c2027c7ff0d8900d61a083211f0d00ae43788690dc621d200fc67f100900560c8800d002a063c0ec8782801f007c0068187020a06141488191002a065401a81250176003c424888700560a3443f402b81f60b6c0888e0e801f007c00a8185006a04940c3804f0892) (ReplayFast.packedGroup 6 0x1abc0a7835d06b20d6c3d540a787120f6421b9080808b029c15f8045111a0604432404586de029c15f82bb129a21942718157063e20cc03782e5008a24cc7ba805101d61aec1864045814e0afc419806f07d6254419d84f7008a0d741ac8499021e0f1448a87330df211f433e835f00090dbe05382bf10ca05ac1b743eba2220b121b7c2bf014e20cc00282bf014e0aec4a6886502060c7c27188330302223417288e1062601141ec836f2222029421d88c512a222b47c58ff503ca117c48a80cb093209dc49982d711f50b960a886af057e0d741ad82e507d623141f6911112a213dc2ca87f487db0afc16243eb857e2384162836f857e4444000826b12a224cc847853311f507c62398f1882ff140c0f8817e85770afc05390d910c90a5e21b8824814f029c022849b092e216442f844f052e14dc43b4297814e14fa127c38d19c5029e0538045049e43644b1849b092e246415d893a849f029c02290d9049e060444b424f849e125c49d424f867613bc358849b1232144429e8107021a1c144824175869e093a0a5c35d06b6227448381510b2a3fc2053c6e5008a029c24d84970302227444082bb1111029e27886af099a054424187310dd2029c42284970a8a20ba053c62b063e11e4888812b1195011623580450dca05d4053829b1275029e14d83eb08d601140c08897014e24ac41f83d909fe0d5c1ac86e712ae10ec0a587350f321d6448c844f06dd052e88e87f50162410c46740a788d6054402284ef0d620d741ad84cb0f021f0428a8429107d011623583eb02ea0afc4998045014e14a415f8f7d11c20b6c0a540a7814e0afc4a686e31289029e15f8933008a029c0a5c8fb02430cf4066c31f225d029e15f82db18aa2382022c0cd063e0afc0c0888d067613dc358815709c6113c0b7804511f6043429e8297129a118c09082e4808b0afc06688330302223427b81510d62011424187310a550116271844f08c60afc271831f02de113c0ab804508ca157c09082e506fe253435a825f07ba3e9434e80a682430afc2e683f9129a03ac3618cc6819b0afc0c0888d02ae03dc090883302a21ac427b84830e6244741ad835d0f021c740a5879b057e0d5c29c80cd01aa0fb44924121857e03dc0c0888d09ee040c470851d11f6138c0ab853905ca253435a84ff04be0f7c0c78121071a407a29ccc8b01d514ae3fa820b118913ae274852a88d70fac0ba82bf21b211ac26484eb0a8a24ca275c54522221ba449b44c98a8a24ea235c3eb21b2258c422831f08d60afc4a884cd0d5e0d741ad815109e212a439c86e90c5611e64ae90cd11a911ae0c0889c87d711ac15f88650dca1ba443b911110d50b9615f84cd09a224920bac4eb02ea043c08882e51096215c14d88711fba1b9443b42e589d605d408783ea82eb13ac0ba82e507d7060414d88970dca1ba41f5889c85cb05d442584c905c90e16270838485cb14fc43b850906820d641ae84ed08f21ec43ba829b1fba1c2443888570cfa1abc29c82e501ba214c18d835504e61ba4435453f85361b9443844c9899a11ae14d887085cf14241b2417586b20d7427684790f621ce43d6879902a205dc3cb915105ce169c26484cb099a05d443b885d06a621c20bac177066e45440ba846b0536258a235c0b106ae0d6423587590a56233c49589190a0a3e9a295c505070911ae18f8829104220fc235824889d70afc432852b12a20afc275888d10660afc1b5800489d70afc27a84eb0f621ce441987ef02562312295c2bf09e60604295888c8a6713cc19a867f0222150416d82771f2d14a615f83ba87d7444444943bb800a20ca15fc52907d611241ae8359030e0afc49f891d030a227442284f5021e126423c87ad0f621e6439c83bb02ea1fbc212843101622354497895d09f6410a15fc0350892061429988810ad6225c40884d52222224c21882bf0bd514e61ae83590b5514ce308867d006a0fac224835d0a6624ec302810f07ce0cdc09588ce8a673fa41f584490a66243c42f882f09aa01ec8888617126e230421880b704b6039c15f83c120b223e449088a9012209242f282b88a67184433e84f50d5e05441ae835906b6043c23e87a90f621df439c84d50a7114a6299856b067614a4299853f07d6112408781770e661be427581870bed14a629983eb0a5114fe1f584f309ee217c0c088888a670a6c0af81850a7e0874299453f829e14fc2f586b107d60d741ad84f706761df4398821d0ac514fe0a786b106ba0d6c29f84f30efa12a4398872d0962225c85b88108a7f1ac41f58449121e222429f882e8a870d5c1ad809909a60fb2073c331021a02dc073453f884a13dc269854e87d7061c1f5841f05190fae2a2853f06ae0d741ad8543030a203c4088845029e134c27b833b0d621e0429e87230f36043430386b307d6208440a881d0b7617a42c48271107e1b8c41c45438a8a14fc27c81850a85153e1ab835d06b6053c04c854e8a871a8c1f085430a661bc443b82bf12c51bc61f0853306ae0d741ad86b10de2053c04c83ed0f361e8c3c0872d09ee0da444b46f181e221aa2a1c4db0b12146c2dd86f10d621c442a1844110d51c4627b844111251bc61ab835b10ee25742698ff707d63b2c45d46a385360f841ab835d06b614cc351887112c6225c0a780990d6213dc2a746a38dc621dc15fc35706b6))))) (q (q (q (ReplayFast.packedGroup 6 0x19a433a82ca88c701ec24e445d89b2110c7b643bf80f644da1bbc187010d031e5e68bb708562f345958bb704b613442e080c680bb447402e80e283771c9488e415d954e1b8c551414789f61172065c25b00f610c407340c7816e039438987151ee61e747db80d681730cc406e4087808a021c0ae8087008a00140438bc901722f1c06580c70302290a063c6af09aa0c64132826b0cc20114573809700de2d5c06381471701031e3598f6f01f6053c19a827705b62cb48bb82ea8173021c5e380cb164a06041a08045000a0114521806f16ae135435987290eae02e42538ae681730c6404b825703ca082436b85bb018e2ec2043c0b90256021c0dd837686e3098c86141bb81721c3406541ab8f2642dc56e40b9810e032c1df818122221ba42848fed1fba1abc1a08045164e2e0c522831908c63ecc05c8429085e2ecc5cf81bb06e2168433a846b0bca06aa235c255164e011457481e5034e18742dd878e88c729140a7833108c62d6439182770ef207946198ae8817314247f68341037630cc2d083411f6609547ee8fd1008a2ba46f58f69034e077405880b903390efe04380cb077e0dda231cb591c3e29121dfc3bf086f0d0425343bf86ee060402286e51656292457682570632079430e85bb0b92031c5db43778dca0efa043c0870256032c043818116523f745c283310a121c2433e804522222f2c2198a47099e0ddc5ad8491020e067405883c118662baa1bbcfdd1fa244441a08c33148e2f2c0228b2904b610cc57581e5062a37ac1b682bb0c3a02c45da85a1034e3da433a85bb033a07743c790aa810f0ddc02280cb010e10dc0c08a46886f118c132843688c710a470a8bb4886f2f3c1c38b5b099e09ac277855d09362e842d28ead1f1e376c14a8587037a1a7a043cbcf01962ca419c86b10682129c0c08a47099e2ca40228aeb03ca095c04b83f916b603ec043827322e90fe61a083ed863644ba1bbcbcb0dce2f3a1b7c3bf179d0576888800481970574022800502ba032c8888bc882bb032c0ae836f06ee04ac1df437782562f3a1b7c15d01960624022836f06ee0efc07a825504da1ba40228b2715d208de31580b7066e079439a876120d608da1dfc6e917990dde3748aa286df2a945948bcb179e18ac05b833704b60d0c39a876118662bac0f28cd9046d05760c4815d06b70cfc066415d819606241ad836f04e605720b2c5df1fdd05761bb80450c56057418f908f0e661dc488c85a5170e05943558b5d0cfa0a2a0aec31f02ba0dde8888b2a82bb0114315908f024e02dc0a886af22322bb45c3831704ae0794086815d1cad0dbe8888aa686b7032c8888bce8197062402280cb06b62f1c002836f10c22c921b7c27100de2d5c1898aa106761ac418f87f5154205448478b81024e121416d8277060e395a1adc35d0312164c0c480cb0dca2a940228b290fea3dcc3e0827109de0c7c8478127170a0d6c16d835516b60be40d08f8102d606321adcaa5063e09c48478b85021a011489782f9051e2ed421484cb0a2a39ac24d843f1741032e022835b178e00140c4831f0cc22b9c18b804500de2d5c5508189063e2c940f280cb04ee01045c0435b86b60d7637386e517950d6e1398189063e433418f8355065e1b940228aa515d62ca43fa80b70d8e079412b8735176a1d8421d85a5210608da1acc4e90a3d0c1e39887330dd61dc429141658b4a12cc3554045808a0d6c1838165060e30cc4c6835913aa0db44e4821d00890d6e0c3896e860f276418386e313aa0d66078804486af45fc36242bb8a0a0aea022c045060f0a6c4eb42e584e61e92022c9d30dca1ba402289d8857f0efc7f842bb8d961a140dd41658256266a0a5c271211d011688889d4805b00b414d82e502ca258c374895d008a0d0415d84a711750116357804505ca133c44e84f106de052c07b80fb11da0ac633b82b0857705940168845005a059414d896305ca1ba44ae86af008a133c0a7835706ba0d641ad87930e461ca43c087990f3e13b4286850f0eb224fc2a1891d089e0ddc7d2892f087e0c1c412416585360b9437286e712ae0aec3968045029e0d6c1ae82e5099e1ac4277877f1c3e23a418d8677070e233c19c82bf116e0c540f281650e7a0baa15fc2bb0e5a0b940228e1f11d20c6c0af82bf04e209fa15dc04505ca133c0a7835d06b61ac427784a8805b0b9415d86e907da0aec17286e9092e00b21f5c343022b164409481ba805b0fe41f582e5005a109c21b8897022a054c482443782a60d4c442811511e900b61f5819500590fe61bd867d07d60b941f6829b07f200b4219883e87f3125c172402d808a0b94267835d06b200b423b43ed853613221f5c2e5008a13b427884c90a8a22241a782e70b2204ac0dd8921118219b41b688a8857744441f582e50a8a24dc276841b0cfa044415d829b12ad0fae0a99111120107be34886870055045e0f78116803b1a5400e436f808a053c1ae835b0d010b9615f804510660b9426a83ea85cb0afc1ad835d06de25443588045029e0fb43c08723008a0afc03782e487db0afc1b7895109ee22342798933008a01bc47086b30e460c4422786b1029e439c47d833504ee1de415f836f12a213dc44684f3126601bc1a082c5000223140f284a711590fae14d894c877716c47ce436f857e44441dd42e58d66238215dc04509aa) (q (ReplayFast.packedGroup 6 0x7bc2d282730a6213fc227855d0a82077a010c49b0042118a0cdc19b0642142c89f419b867213bc37286b120e60034056819a86eb108421489c4833700341a0844f03de439c1f68375145628144ba8a35143e095c04d849b08c609dc608819a86eb0dd421483750ad6163428a8569158d15ae0a7849b131216c456c8b730ad62d221bac14f132626e44d681e506ea181a302c3390d62016a2fbc171031117ae0c08a9c86bf1a541af45e58536309a2f1c49b03de2e6a2eec1811309174e0c08a548b9b060450345b1931206d22d5c5c10b8a29922d3c6dd0c0e2b3a2cfc9730c0e26422ccc5990132026c4fa4599a21625a22cac69712ee02744ca452f84ae096c57b44c98992374a16fc25d05bd11f6268847c870714bc1c1459182ae189204ac3110129162e35c870a86570cd419541638c36058a2c3c00d06ad07f618781fc8657044419543c989f60f222c2c3150c3915e626785148adb03ec74a43cf8e4244ca1bac315174907be22784ff071210fc2d18fa50dda0f3c1ba81ef05963d9a2b5c277220d158e24d846309961c5438b879d0f8e0fbc25185148ac32bdc2e08af88abb138c03f4043835a011c0218190870740ac1c1455783b642c40ef454189fe087c2a08ce28a9f26144d782bf1375150e28583228a83087c699453f8d76450225bc1b9096e085a29ecde701aa349229cc4a91bbe15d229bc5af0af218ec30c44e188a63fca0d1c6b509c2097a01cc1a3007101fe22790f700fe018c033901e8a670e243f3452196a61ba45a843bd863a0ff2006c31d04da142c006827e82f7142c1de8bab0dca2eb20b6c6ab02da1ab2035c6e5177d0186035806103bd056e0bd81888157056c3a240a9815241d2006c29b001a09c4055846189fe168c21f83890c9e19443768603041902ae00680a504e20c741aa82f905fa055c22784e300a2097c1ee80ab061a05ac23081b9042913a653986e514e112a627885570c55105e58c86e5162d0e363748b9282db15840f7400d801a09b40ab831d0a420d52006c31d0cc20034136831d211e1f4c0c084ff02ae0c7422784e31d2e407c1c686de825f38bc6a5812f1d05003618e866109fe142c20b844b07121bb40ab8545089e138c028901f0a6e05b41ee83df001a1304254806306ea0f4a20bc18109fe055c2a2886109d20e242c58533082e345c348853689d313fc0ab8545063a142c22784e300a214dc20b816d071a13a229bc5b50c3114ce25683890c263e943f38695011514ae53886e914dd08e63fd8238812b09dc07d80948a530ee41d68d3687ff126c2ba43bb8c9e19342cb820c87170b2c1c583fe848b0eec1224523889e439a259c7e908271a4425943ff87b210ec209426f8bba19b41ff866503da0b2c2cb826f0c95147e5cc8a350c822d22288c15b2009143e0348fb08a1b436c243856d1e2113a61ef818f015513262178429173513062cc859f00551236229848c8967113c18681ef06f23b12254c6ed0055028619480a08787019c1e1449d88f2120e55886e9156511e637286e7155d117622e89e50dd2278a22ec6e50dce278210cc2150432154468d43fd84da09fa1bbc62b016e1d7a1abc29b018d066e1498714833316c420c402d8332066c01642e98d0a0ba216fc09b0b8a082215cc5e30ba600aa0d4c1290351059e18881668423117c1eb402d842200b2129d0fd216d058e3748004818f0ae40638bb5008a094c23c8aa506ee291c04c84d302c62ca40958357179d058e12a8337016e095c575831d211e2e1408681730e621c640b186b301ee2d6c0c6c1a10319094e0638bb5010e011423c8aa504a62ca419f82df179e0ddc52384d306af218457590dd0e463dcc7e9820b17090b7e0c382df148d094e1298bcf06ae1fd2129c343030e094c52343578e6a1c5c0c38a470132118c2248ba085bf094c0958b2884a7026405b82df04a631fc5e542df816e1c4c38a901d0e320b7c0da42b9843a021a016c02d0f29084601686f2835700b4377416581220ae2063c377018d057632885bb04220d5a0a5c27102c9031e043821d018d051e03d902e818f031c078808681af0c740a540c7818e051c23c80d70256117206bc045216e1c8c7b9812b01ae2a8c5e68fd304162e0a06bc045025610ac37188610a4e02b42608aec818f01140a3808708f2035c22e809902ba031c37183fd164d035e02284d5068613f4308873f0cfa035c58d8a9716ee0cdc05b810d02e612443988b4d0e323ecc13681aa81af13f47f68fe906fa011485b87290f3e1c8c3b68f730132184433e84fd0e7e13542d08c330906035c5358aa306da297a241c6750d59035e06b84a308fa2d641458b8288fb170473240d781ae3fc4583445d97661b8c5db43fd8fea1b8c39885851765051e043845d028e28e4220818507fa09ac304837287fb01144f69111149228343fa87310eaa0ff423b89fe88d7079412b820887fb28348888a49008a27b43fa873710161cc43fb833909ee1104268831d04e2423c1b985f50daa19f423e85a307fa194432f846b0b7608e450c447d93da28940868127141a011405b8a2f00f6109468983fb1b9911760438045148a1b8c52484fd08fa28e40c289ed08ba120a23ec18513da11f4241c12b141911f621580b7088a30cc4ff445d8e7e117451280cb145d11e60c2808688ef095c0f286d688d7) (ReplayFast.packedGroup 6 0x1f0c38c8755018211dc08b423b8996128438c87c30a2a10a426489e5132a168c2e49183210d008624b84ed068200841f686e5092e13b426582730b4a08ec2b18a1f07de28ac21485150d060caa11dc4ed09961c8c38c88030f86145420f84290c9e1ff44dc4021804207ce18d804080431b9405684cb03e60fbc5028429013614543e1871904e6030450982570042364421f851e83e71b941a084cb029e158c39187270e321c843e18515083e10a41ba8993135a168c18a80fb0476041c0a2807707ca09cc0f980c51bad08ee3ad86b11ffa10d405889a1067207943bc827505c20b4412a81af212e17d411d45338cfe0afa245c3390da9122613982cb212d1146178835480fb01f4285831d030244fa0dec111037907ce20f86fd06e901f6137805b197e142c03e808701ae07cc194c49709962acc5c989e50427043c19984290ae907ce06b8271092e132c28581f30c0a10a428a87c1064607b20f9c4970996043c19d84b10aea1cdc20f842906ea202c2ee85a321061e2a0f6cf730eda12c4543832b14f501f602d850b0dca41cc04383290cc2016c06b812704e2125c65f84cb03e6107c21484c90bba168c062864f0ca2180c2ec81ed00fa19a4109407d930a26bc28e84e3061a114403e41f381ae125c28585150f821f147b98721033a2a243028111064629f416d8e6b029210fc54a41bd85b6122a0cecff11b820f12036c06d03e6199c0ce40b9822202e20aac111021e25e208bcb031c3e2852060c269037a1d0c0608345022e0552225c321225d091686c8bc280b71874122805b0a8a112c37386e50ad1112e5e086e90cd62f0a20ac9cd21ba2b82122c44b0852107c2f2850302b2016c30e856f019204ac1c485331d4e117468b84150c2a0c841228488889718742f2805b0cd600340c0850b0a4e189470d844b00a219061868eac8c4b151422e800d01ca026c293834b015a36cc2e285c904ce1bdc7d98b8f1b320b6c5b2461d8bca016c285826b03023ebc178913e8c2701441864605930a1b944c145e580b6198418f9072871b1b9c1c640e58a163eb407245e3935e1b944d645dd93761b944dc45d39f7e423a2e6ca630b922aba2d3ca550dce29422b1c6b30c0e2b1a277c7c10f863dcc38c8ff10b4d128635986071591126e08683330ad90fbe4bb86e512e9016e2a2805b07de2c8c372829b16410fbe14d805b07de0ffe1ff8483966e1ba459a43ff8dca1b9c59943ef80b6120c59b83ef142a13bc241805b166e0fbc50a831f13460034560809b0c82132c2788563161e0ccc1ff43ef80b6003456085c91346026c32084cb216e1ca438c879f0f8607bc1f78b190946126a241c05b09061284277c18109d11286372805b09de2c3419a84cb07ff04341ff84a089df016c241831f0dca26840068abf013610a427785638996423c12a8021094307bc20b44838dca2684214800d157e13bc265850b1426181c39387190ed21f0c28a8947227e3ab41af831b0cbe2c3404a8b0080b7151414d805b099a132c2508cdd1786315418f81810dce2d4c2f28bbf001a335457187f50e6218140cdc273211e2df202dc54500b503362e28f7680b70a6c0cd805b0b6219040668a9f0906060452044838336016c2d8864113a20034572825721ba025c394871703de03a403d8b9a819b27442f184a880b700340cd850b00b6117429780cd090603942b185d302c60604529456383ca0db42c283f78b922f5a072caf902c62bda066c6c715f21ba457b405b8336016c06680e507ee17342b181811565158e04d8257033619042e48563030207bc54a45cd8336016c32080cd01ca0fdc04d825714aa17242b181ef146d0fde2ee897681cb00342e68a66819b066c02d8641019a00340af85950c261ca438b875701ca0fdc12b847708c607bc5d743f7862a07940a789e5130a26ec2e48341066215ac0d882551f6626ba072c05b001a066c53383410c8203345698af902be165430987190f861c9c3b487290f3e0394340857881cb128c1f786bf07da025456440cd867a003407280cd14aa281c4bb89f307ee1112072c695001a057c2ca86130e521c5c3ab80e50c3a095c23b84631f1e2eba30ec50b130a342c177913e81cb265453383f51a1602c417780e504aa423a02dc19b001a190428584f10c32187419b86250cda3fc408687310aea3154006805b0d0307bc6b4405b866e054436389e5135e1abc02d466d93761b1c569464183de1322312c00d0a161864090861d940e1b1c4bb461982e2057c0c4461386d2181c57c45b197821ba45e1456b8c0e027412341b1862e17243578607013a1c8c39490870ef21d5c7ac419b8dca1b9c0cd81b10ad30a6c5df41b1853606c22a0c17120e506c6006819b06721b9435889cf15c607940d88b7d0a822a741a0856907da2d4a2b4c00d15c6273c18782770aba060451f455d829e1cac86e45418dca066c4e784ef0a161fd47b987c103de2e6425d849b893614520d8c1e506721ac434a81b1153a06046858a3f04ea11e60a790dd062a1caa0d8c33d03ca095c19c86b102a21fd405b873503621d84187823316a606bc381419b83360a6c006833909de1b9c37286d10d62117457a84290d8e026c12b81e508f200845d58f8f1d5a060434a8a51171e053c30383150e461de413b867716c9108665b871487ff10841ff419b8336))) (q (q (ReplayFast.packedGroup 6 0x117421686e702c62da2216cb670dca2d921b0c42d06c1112e12d8257158910b6216842f13550ab621b82ad057719e403542ad80da0604035843b04e6169432885bb0bc605d40f282570b0a069a13ac1db0e5e0a1a124cb4b0dca2d220d3ca210dca287a0bacac70dca2b22055c2ad049101b60368c3304e901b613a803b863614241a786b70a8a1cfc7e880af0576182c03685a11ed2069c0ee80ab203200ec0ba427584ea01ac22383410a16112c0c0897714aa058c7d9827314a5112e18d83410dca060489785a684eb01ac22382748607095c213427584ea0fe422e427586060fe418d834106aa095419c86b1099e112c18a81e50e36025c2ae872904ea1d5c10181970d99112e285832301c90c0e223815f0a160c0c898845c8607057c285844b0b0e021c226830288b701ec21780e8889b142c898430382b214bc072831b062a079438d80970e521d5c101819701d619dc18182ae88970f641fc849709da133c1a0831b06aa09542a180e503ca1c6c2c287190b761f0c28a841f085e20940bd43798c060f642c582cb03260de489c442980b6323c035442783ca1612142c6890509105607b8698860f19c4877854909ca016a04fc44d013d08960a8810d060e05cc1138225218107e60fb81f91b190a4e13b8331052642a21f7c68f08b61a942fe860106190aa613b833105510fb638c9170879f0f6426f8fd71f123e2a170c0b105c10e161c283bb877614a410943bb874e0ecc1da8d3a870b2f146a5437580920dfa1b9c07102490dbe1b78373027e050468443739c7604ec6ac436f9e12388409e8d30802b1d7400a8e0d026e33fa194c57f0055002e00585ee820b001c08242ff98ca3f4a168c2ef0d810b2618a856a8573113c2f84263a17e40da0d8c1e50361090626b846483d716742ec8650837f0b2c1dd411b8fea3f3423b401b813a446c303401780aa16242ac832109b61ad419f826303d643cc00d82b9023606fc00b41998d923e742ac85ed0b5e066211dc40308fd084e78e8f49075e35320cdcd27061219220cac69502534544083866281f3066c02d806b004208ec17f80f90a420d0c08ac2c9218a0aec3058675048103e60c080f909e2065415f40f995361ba454e405b80d6016c08a907280b701ac01081290a16016c043849709da337401080f90dd2273c21985150f861c641de82d081f301ac095850b00b6021c010806b20e63f740cd82ff022203e41a1849719ba3f4415d85a1077a10547b481a70e4e03dc1e781dc81f341cc285805b010e125c66e806b00423f740cd852105fe0b6c08880f904250bfe5bd86e916f904a651f86e90251091616d80f88477054c0354213947a1ba451f40f981f21aca08cc54d02310766088810f1501066e888806a8253444451e406b82520084035829b0b6101ae14d8021025201aa0a4c0f7056101ae373806a825300840cd812902921334122419b83364364094419b829213340108129093e17ac02d8021176a125c087833b07ce19fc5be84c50335052601081d900b62edc094818113a20c7c24b84ed153e043c1098b55070e2c8c0a484a88427084c0208b7e84270ccc15f85750cfa3e3c26441d98252436437281290042016c5da819b03022a742628212833706040108b5300b62ed418f8a9d09621ccc3b8832b033504a683983f9047641cc01083410896076424b84ed05fe2d542c684c90b4604a46ed848885ff125c276850b0dca2d4c1888e1f0b1a1c8c394841f0eda1d5c1958b7d01ae273c57184bb012e168c13980c10ca22c842dd846a85a32b8c86e89ce8477008402d850b176e1b943218bb48427125c16884b10dca107c39b8b7d10161e2c2fa827306e5076652086e5147d0456284838480430a6c11d8181004208ec1a0811480430084265805b0a1601f42768497042614543e1871905fe1b9c37481d90c0e0ef457c42ff8042084c02d807d092e13b40f682ff099614543e1845d0e32181c07242ff8a160ef211dd07321b241cc11d802100b60ca417f849706ea1ba461985270b56054c093836f150d0dd602d832905fe2abc61985271866298c2e4849700b6054c09385ad06df044474643298996016c19484270dd20d5c24b810f0aea0cdc199815302562c32194c05b1866149c1ab8497021e0ca42148153024e1a2c746432980b630cc194835686bb054c2d64329892e132c276851502a613ba17fcaa30dd22a9211dc0210476436483942d1821e0cec2ba40f981f603e211dc21320e60c7c24e805b00fa043c24b84cb0aea0cdc19d86610905084e214845c83db294c3728a5083b3294c3748a5480fb0d741b74021a2220082021c7af094a11ea010c021030201f40108fbd008505263a884c8824344bc17b8c188087052409081d90a4a010c2cb831f04e619840ced0010d55052602d8357063e32fc0a48121033a10a4264854f0cfa3e3a0cec2130652125c26585150f821f0c7b987550cc206740f6847709d1084e24b84cb14ce26541098ad283db261417f89a282930d5c24b831f197e132c372804103da1f0428a8429130626b429989b8804301f48398021022f0d0422540218682016c06384ed092e008408b83ed0b2a125c27680ad099608ec1f78a2d144210a428a811105b61f1439081491b3210fc51b423b892e13b411d411783e61654265823b14aa0fbc50384290a2a) (ReplayFast.packedGroup 6 0x5d406b858702960a4424b810f04921ccc7b9842f00f61c843e08579028a10540d340a782e2444403e80430a16029c006826b0ba60a4439887190e36164c0d340a783ea444403e825703ca18ac19b80b704c61cd42fa8761046606bc051c2730b4a09d402d409f8086081203ec5e300870a6c04f804308ba01ac0648181093a13c403e80e50b0e1a641c6849701ee147408a407d813e010c0648181093a117418f866107fe18ac39987210e6a1d8419b80b700d6139c14481f503ca095c13182330bea06bc0b7841f0a2610bc0bd83d9014e16a4051807d01de043c0ee807706ee435c0a2416f813e010c0648181093a0c7c33083ff066e117412b862b0e6a1d8405b81e5046606bc0fa84f100d6139c26e832d00ee01ec048817b02de16a40ee90df1d59032604f804300d607b470f87270ed2150424e815905aa0ffc133866105e20bd4064847f018e140c37b8115012a197c7e586a707b6104a064c4cf013e010c28984350192041c1a2824502290b5604f804308ba07b428583bd01ca025c70f87290e2e01ac18182570b76116c14b817a84d3095c32d409f813e010c035826905a90b9e030855685ab169474e42ad8b461824380409f8086027c03540a58d62301a04fc289013e0c7c27380a500820ab2052c0a5013d0ab6156804b087641f40a68f8a855b169413983e503b6160c749409f813e41ca107c20f0c9d06f66f0907482a3065c03b83e481eb342c177804081bb056426f853f00a2113c259830d0be1027e21d850702b2162c1078273010d016e1398e40808730cc09580f505ce03d41bd867d1fba14240c081590a8a444435b850b018e13b40a880430866058c02d849708fe28ac1848331022203743b987af013d010e27682d50d5e016c24b82ad037a0cc4232811105b60374501829300861dca156c4ed159e1b745858303055a16ec14b8b7082a30544374897508ca26e20a8c97308ca26da07acc3320e613ac095854502a6049c1ab81510a16105c0b180f5150e044416d84971cd903d683980f504aa0544285841702c615140a9835709da141486287090bea19f42148263057e2c32131c62b016e0cdc1314429857e2b4220bc1530a8a41cc1ab815f22221b742a2812709da1414384867d057e2abc5318a6f0d5e044416d8c4305250b565288465171d06a630682d503521a9a0a8c12b082e054437484eb0a8a01144c189a1066e043c1e287330a0a054c3b88709137219f406e4417825617840a886e905361514022898312ea151c4d04151986604ac14d9111133e26042a280451322079419b830f13c21abc0a88153136d05460a8841685cf0b9c214447f892e13b42c6438d84da14c208ac38d02290a4623f86e5167a0a4453d447f967e0a4453e447b94f61ba453c4465899e11920decb331422125c0de4465892e0de2102ca7d0dca29ea0d6c94b04ea08140d680071f690de60888244841f10ec1bc401b862a006a0fdc42b097104660068afc806700cc08c400383f6000a0ffc20f128207fc6c5420f9d5e083c776444d81ee3a52213c5c31785105e13b90ad0f2d0fe670a803a87cf16544e843659d123d342388f3886130b9c509423f8ac22b92089c23f02250ab621782ac80db0c2419282890cc201b21a5c25d077d0c261849072848f0c541238cee852f0f6414b42ad855a15e2184c3090512099c0364309851201b41a58fb28337349c0cd8309092a12fa1b0c5b90a7a33ea191ce8308ea3cca183cf2708ea39e207cc31b0cc101b601d800d00da142c07c831b1f7a44fa08ac323171d03e6183811501f21272191c6e5172103e6183845d066e0f14398871901f2142c19180e504ae1c6c0f686e10f1a02440bd807b06ed0d762c78d14822b0d0c285811503110d4e1a18fb280db01b418380c683db169c37481ec869f095c81b406d807601b213fc5a50d59021e326864f0b2e064a036c50b18aa0622010c29b14250036006802116021ba4372806c80430084006867915fe1b9c1a98b0280430084006c03b04fe0d3c37280872222003459584cd063601044d1810f092e0c1c29c842f0ea2105a006c087069e444418d80410dca003456089a3161e0a4439887190f26315450a427f8076021c1a7830722222cdc1ae8b2909621cc438c83070636142c4d08fbd142609fc38d8271157d0d761ae8b3722a21cc438c800d13422afc38d8c5514250d76083810d003a2c321a7c087060e44442744087860e142c1ff80f90a56021c26686e9031215144cf835d164e043c24b83330aea10bc3c68b14810f0c1c29583ff0a8a142c5948497021e06242a28b2916660d0c7d989a108660d3c1998086869f15d424f83e70cee040c33e86a503a60aca043c153161901b657f9111160500ee036803b010e00860108afa810f01b401d808715fe0d3c3738b02869f01b401d8997010e2bfc285850906ca058c580403b810e01b401d806b088e0ffa04fc09f08f500ee619803a855b3e6438d408786d601b41fc8b0300d619e43728b0080db01b461982ac80db0ab4284806d0302021c02d8365135a1ba41b589aa810f01b41568181069e0944284850b00b611342258365010e11941b08ac702c62b121b0c4cf092e13b421380970e3616ec39487190e2e1f0c1b08515083e18b45a383d91049119650f86e9143911361b582ad85360ab4036842d8a16)) (q (ReplayFast.packedGroup 6 0x113c27c84d70d1a08b412882bd0102160417d85f10b6a0c320b3c4d7019603ec27a816715ee12047b68acf066614746f7849909a62b5c2218ae082cf043c27a80cb01f60cec74a829b15e9032e06589e7030a0e12065c1671406032c50384f712ce06644fd807b086208344fa86e30cd628120ccc3850dc61594502417989ee0cec80681768197059c2a289ff0196259a0b3c0f10709032e501838509fa1cfc4fc84f50e120d0c33e82bf13ee3ecc33b80051d5a032c4fd41478dc60c22085c31521760822084c0fb0db20fca012c0e91ed60582002c26704e6009400240bd9ed6118a012c4ed0042081c133818514e1008613382070042059c247826d04e609540c3821d142613a44d08b210a4e02b421585c50c0e36cc394843d0e2e118c58b402182ce09b4139826704aa0c8401a84db09f600844d1821d004a066421e8b19006a2c8c04d8187142a10842314025806a099c01089a3091e059c10e8b23085609540588187080e2852010c21d04da162402a855904e617b41ee84fb09b60c840b38207091e099c12a8025030e02b405e8199083e10f4277802114122c4430387230e523dcc38b915101d204d409b8d9a80430cec03d80e90e261c547b9871922a20f140848607004104265058b1b062a05840998c13034502f627d80b1223a1cd438b81470a36107c21e81bb0b322c42012c58900aa15642f683dd0b6616bc2dd84db0d6a266440b84f7067613ec0c380ad12d20b2430381e70e463dcc8a88179078a042408580b1008a02f404790d30a221c3c01180250355059e103848f04da09cc1338255157e261c01a858909b6061452b8383157210ac27d8ac10642061c4fa859909a606ec0588199087a2adc1df871521e21c640b38ab487072b0427b833b09f610e41ec85c7156e10c403d83cd016211a41c18418840f123c136827304ce09541038187043a261c4fa86bd09d6149c0568ab90856166485b8db30e5210f438b83bf156d081e0c38267091e1b8c10383eb1345081e133827304da123c371825509e2081a14ccd771b3a04fc6db42078b861af410e83eb0a4e02b450a8b0316460fdc6ce90870532081a278c26704e609b424785c30dc61af42248677043a0fac3568527015a0fdc58c81d700f633d2277c599012e282a247c26704e609b4247829b16663fa459a899f157a061c0c28a1114de1e4c3918f7322a212c47e98107164e2c2c34a81b383663aa2247c26704e609b40c3848f166a00d45998a1109f6267c55e873f0a8a061458580c70f261744537448f84e6099c136848f166613b63378054891f2af4508818514de13dc19d899f0bea1e4c3918f731006454436a81070cfa12c42478b2689d7170c2e08ab889d326845098097157d1236371848d06120cb4223836d095112363718f7d06110d76246835d028204fc67e448d9a1e39b409e8e0e884f2b8412d8ab887ef165404b8a40847f08fc1fb85c5084d0fde1fb8bc0882f27f42e18a3e854716ac52e85c315390a862e68a9a819b280c0668a3c82a3043c0888a84803f007c14d8308803f0b1488882c5030210cc264842909c60b6c08683130d7a09dc199824522a2007c3988733018e1d9c3b882c1035e054407b8f750cbe0a8c0cb82731ef5054613b810d05b6454439887670286054415043f384ee03ec3ed420d84b613720bac305091a083208ac417022a061453c41159356045450e841702ea2d9c01a8fe916ca17d426a812b15fe139c1f98ac489cf02dc19b90dd18e20d3a1f9c17518662d9a006c00d07e513960068ebe890b003424242c5801a0b1226fc00d2225133e006912c899b00347cf44cb801a2522264c00d13691316006899c897f003453644bd801a2cba25dc00d13b512e60068bba8967003452644a9801a272a252c00d161112860068a26893f003459c449d801a2de224bc00d16dd12560068b8a891300345c64483801a2e7223fc00d148511ee0068bc688cb0034547445d801a27ba22dc00d1531112e0068a82886b003453b4433801a25fa217c00d158510b60068b4e885300344d44417801a2d7a20ac00d16c1104e0068b6287ff00344c743f9801a2b321edc00d15e10eee0068a60871f003456f438d801a2bba1c2c00d14010dee0068a4e86ef0034518434d801a28ea1a2c00d14350cb60068970861300344ee4303801a2c7217ac00d141d0ba60068bb885ab003455542bb801a2e9a148c00d1559098e0068bbc849300345ea4245801a277a11bc00d1661088e0068ba8842700344894205801a2e520f6c00d138107760068b44834f0034589417b801a2b520bac00d16be045450e829b043a2d945a890b70e463dcc25891511fa62d640838b3b02df1a54331414b862a088a0a2c07d1ee90456006818716bd0386269809901c103be2a887b681cb1ae435d802a819303241a687b881930ba486740a785da3a7a04fc067071d01f629f861280df0e141dd806f04260eac791406f876e37b2036c00d097901ae006806e800b0034002899c80870034002403b853628d2006c06d053600340358043085a11ec05786170075003614d806b008610b4619806b008610b4006806b008610b404f807d089608da006c12b0019027e0218ac50dd22b1a03ec04313561ba44d6406ba2220aec0369111008601ac03e83f9013d01f6888807d008601ac0b884f1014e) (ReplayFast.packedGroup 6 0xa9a00cd0f10031040602880448033030c137801881ff2f9404a4019816603fc07580190896060425040eb877606040654019816603fc04d80c301d619e40448018813710d40c083448113029404d818108b5006607f80c3016600640c0828880330c3c16d80c301d619e419086b508ba055c85a85490b76172c08080190cae19ac25f808903ca095c235830b0ea60d4463c8c7b180d040622e85490cbe42d42dd830f05b609dc190819101ee0a943b5875708d6198425f40ff82be062408b80c281d70c8489e84328167030c14d80eb016503d62c9818881d71254184806b082a13dc06ec2bf016b19f408e40b3a2220922016c0b3016a00b2061c043003902f60d181d916ed029605284a9013a0cb2052c09b012e0d32051c1f507ee0f9a047c571213501e626b825e80a301e4271805080f301e40ac814480f301442818159089e138c08080ff02d6030c03c817f07be1bd40474079820203fc061816b089e0be40be808f049e063a028c001068203d468582ef225e010a000c34100f203d405e8313014630ec06e827700a20d34021836b06f60cd40f7800106ee0bd421284a70d5e042c06585c904d1014603c80bd0626053c35780dd04ee028c07a91710e4602942a28263066a1de40f1805105b630ec07d8af3032e140c021811500020814181807b03ca1c7c1c78107063a09c40ba8216814b02f403c80dd01ea45c4391814f05b60c4c1a080eb00860dac08a8001094e029208ac0f503de010a075c09922e21ca438b842500f6038c485871e81bb12840a780a3093a03d403c80bd0682010c1b58001094a133c0d884a707f1028e07a8043014609c406e40a38876028c139911e814708bc8888e150a0603ac10f80a31ac618fc29b82748147087c1178411014503ae075843b0be6056c2298687092503ae2eb838b032503760ac80ea817b037405e40eb8bbe0d8c07540dd845e03d41a080430002046412b84a7085d02f6117834501ea01e418c804303de003405e80dd085902f60da8099017901e607a8115096601e408f834c822b0ef403c80f5022a025c0fc411580f203d408a81f987b60e3c08fc6790085045607a822d01ea045402180f5045e385433c8415097a095c70a8315029e03ec0b087230eb60d04888867904a2092425e81e506721de4603849507ea047c1704115862a053c03c822f022a12e421680fb02c21c8c1b582630d620c840208273093a09dc16d83350ef21d8c0f2830280f303d403c80428217026404d80ca80f308bc03c829b082903867d7811880f30f8407a8289029e0c440da80990e4610dc05680790c8612541ed827705b60424888825104920cd413981f90ef102960d3822302f6125c0f280a4810b05ec12b81a680f303d421b82890dee0fd434d80b105ca006e18881b50e461d6c39484d3013203ec26584bd04a209241ed833904ae0794085834f01c21f842ae801b046616fc2b8807907c609ec13c808500590a2608b84b281eb08bc16280f50002131207ac28906120604196822f085203ec6b28723057a0ffc162814f06261abc0f28c0701ea132215ec18107790a2611783410642099e89782c4845f159c11742518d621abc124422f80d60604117831b07f908be1ff8341048a0c6c1aa8005225e123400e41bf83d606fa116c61b008508266af862d1a99081e0938b6d06b9079e7358d2b026e3bfa0ddceb91d8211d4729419983321434243822e834707640868a96833314340cc83ab072635120cccd3b073e3c52055c2e9022a0c9c5df81a31766066454d810f01562f0419d84f3030e28f474a80f70cee0ac40d5c4670d5a049c1e5835c83470ba47d080ab178206ec5bd833503462efc174811509ee04340c381ab147906ee08a81b38d2a19dc35341a385d20c9c08a4199830a0ba20b7c69503661e9208ac2e9022a041c0c28a9b021e2ecc086816f16f5045608a80ab17820ba40c28187153628f419d84f70ada15a2055c2e9030a00740558a9b05d2061c51e8035177e135427e8fe70bea139c6198ae0815704ac58f401d803a06644c0401d8156011427a801d0976068c4f186110cfa0afc24089b6834702ac022829b13c2007419d81a30a0225ca0d1c187097502ae25d81e7015626dc08683330536278400e84bb09aa03ec2488e950cfa13dc30889e2815712ec27c829b13c2007416e89e309ee0cec34a818712e603ec74a81072095007608a81bb0156278c19d84f7097600740d181e7830e25ca0d1c4bb064e278474a80f70cee068a00ec10d021e26dc00e80448377041c0b880ab13c60cec27b84bb064e27840dd8127030e0ac42268972837702ac4f1833b09ee12ec19389e1030e25cc0d5ce9501ee059e33b8e9a815706644c084bb030e25cc01a89e1063604ac4cf833702ce26dc16e827d008a13d40878e9501ee02aa0b3c199130212ec27e8fe7030e25cc01a89e106860c6c0b387310e320da4048835504da167c4e68439079d06660c284ba82cf1e5c2a2804482270e34089818514c5044e1c6819902ce045418d81ab065e0cec199833706aa2bdc5678113157906ae1c6819902ce04541938af515d2043c06584f502e23a5407b82b10cee049c0d1c2b30d5a07541ae4199830e0e320b3c0cb01f60a2426b816715d2113c0cc8af7067613dc0d18e950b7a2bd20d1c107021a198c34a8ace8333)))) (q (q (ReplayFast.packedGroup 6 0x91405a81f30185003e00b800f06121324006809901661514022811103020d0c2198fb3003e13d40bb800501861cc43aa81030cee0acc0cb81a104b20ffa00fd111002f003c1848099001a0c9412286e30242030a007c0991efa003604c801f067a0c7c13340018002061414d8017001e00040068021005a2d2404a90b7028d025600b89a4805b003c006802122e2000435984d30059021635681d3055d005e0068021001e005c07b8d6521e200044e28e71005b08745cc40178002135c33b82b11eea1ab415981d5040d003e000802d002e061453a8001064e003a00bc001001e136c8778001001e00d401687231ee62d2c8a884b101622d0a007c001005a1c8c7b9800f08da025404280010e463dcc007846d012a061454981850cee09fc54880f914d2005c52d826d034237ca00bc00d00420c6439487570b8642e404b897a801f005c063800f000200b4042c18514e9003e2a280010e521d5c0c2865d152604540078387151629a44bd847714b609c422081be802f000401687290f3e1c8c7b9800d018e151404280171fa60ccc7f8810d175e271c5a58173094602dc58c821d070e0dc45cd8bad0b2a11f2042c6950d5602142f481cd0e05021634a8545000200b43918f7302522d2a016c7231ee60004042829b005a031c04ac79709620252016c001030a0a6c042802d15262a4405786e3023d02be0008085151a1c8c3b686111fd2120433e8017017206a45344095802e120408f4085810a005c000802d001a008439387690a8a025432f8055015e061408aca91152a1b8c54940af8e4e1da40068021012a197c391876d051619f4353408580020cf404286950d561a9c2a9809301ca073484782f309ae0a3433d8080810b1a5435382d30602135c03e402d81e2000600680af03ba04ac11180850e4600b47b9876d002e3f4c1958000810b07b40068021015e0774188811d22e2046a016c11d01ae1ca43ab87230eb6055c09582230d6207b40068021015e077407d8311023a084c0bd809704e6010417786fb0b4a03042ab81a7010a06bc19c81e5022a07a411a8233040609e413d85fb0059055e0068188815f0034057412ba2220472000c4830002119208dc1b5057619e4102400d82360604095800d063e055c2ed82bb06261abc232827301ea05640d34157823a04ae10e811b830e046c0d3833f063e055c89780c28237055c061827303da06042328157018608140ad817b0256046c888822282b70604232800d063e0d6415d86af062605660f680b7001a0cdc847801704ee043416d8173044a1ccc3b882c1035e16941738de282af061c30d811c828f08745a0412b80760aea08fc11f0042061c111411f823e0a6c5d7411f974604ac5a58223030a2a5408f89c68257088c26a831922e21c8c3948f730eae061454a84f5021e05dc2a382e3163221844e38adb01e208745d682df1735047e08784f501f22c643f787310e32047c8788bae823f03e458c83370f263a5456d80f704da063201dc6bd0c360b9401d8018819f35cc6ba83b119c900ee26d823c8043008401d40b1820e04340b78016804302c40108a17019e28bc1bb84fd0c2219f40c289eb09ea0afc39f80168043047c0108353146d047e1bb811f146e1b8c0788a32823f09540678a2f06ee13f47f48611030a27ac4b584f5021e047c24082b5212204ac00b841f1b9e371c0a090f48257103c848411f816e04ac50440cf8a8a02c651b802180421b8c519402181e20dda00bc9b1092e047c5b9803516ea051c511818514fe005c565802116e219e45b580ad0c0e1c8c7b984410fea447458280b104d61824067864f039e0932010c021043a125a010c497030a29fc4d880171596051c511811f16e6186c2c480550ab22dac2f684d308560db42d785b307822c1405880211ec9005e24b811f16e600d45ba818514fe13dc0a38a2313623fdc0e08b7116d6005c0fd8b04828f061c24b411f892e047c0c38a22823f26c424b84d5023e2c140a38acb0f261c8c7b9818514fe1fd4273864716e9051e08f8b05092e26c40ab814714fe1fd412986e30e622dac5b887190bbe05941b4415798662dd208fc11f16e21b8c0958b74828f061424b411f81e2125a08ec04303d9007e00f8098815f01ac04cc0af013230cc12280c3016b0a6c0a340af8c8a026604c80af058902ce1978331000a3eca057c189016609142848fed015e33141be40b38132030c1ff8189065a1b8c1848341088e13947d9836d0009026605a8189023a091404c861b065a047c26283870852030400c84c9066a09dc16d83ed0165047e0c4834107fe047412286b1065a0c540a781e5067209cc2d2812d1f660c2421481b109aa45c425487230e5a301c40084c90876057208ec36b0311045e02880c682030eec12b84be8167201c3b782c2813313cc080406d821602941c740198166030c00c849505aa0dac18480c300da105413b818109660c4407d814f0492094419a8099097a045c1758f6f02c239c4048809709720e441ed4117818601b420a8309013212f400291808133092419a825105b609dc0c084b3062203ec061811507b609c418e811703c602640b087230eda0cac028847a81330f6c04880990436133425c4117862209dc1288249066a04541ed814f05d60aa47b7819702c239c40488f0f097104560a7809703ca) (q (ReplayFast.packedGroup 6 0xce40f2814b04ae008439180c101fa17d402d401b8036035c00b401b810e006c061408782c6003200dc181014a0a14139800f001a006c21d80868183064c0e18274810f169404386510bae14b413a40498076030425e4011809200420f9c3f108b100f601e802c82af36146db81391b3905360a68157015507be0c280af09ee07b603d84dc83d310246ff41e782da003201fc2f105da092c207803e83c73d5c7a181091e55078676b8edf02123bb20eecf251d5e3cf47008ecd1d79076e7708ed902123bba0ecc0531ffd074e7ad81091e8d07466ab811f1e7904a60e881d3024204a46ab41d39a8e040c79e41d19abe3d540918f40839b07346ab8d3d02b2357a0e6c1cd1e4a040c79441cd82b600047aa41c5838a351c6ab81091a7907160e28f2502463c5a0e2c001022e3cf2066c147025e3c92065c0cd0196171420b4165820e12ac2569092807b03ec01e40eb869231fc00b402d801a0624075802d0e1a030a075c0a501d600b400c40eb802e03ac2fb843708b903ae13986af0bee117417a80a5094201ac1a280cb01d60b6c888837b00a211fc088867f18f20a4a052c01704e6035c84780cb05e605942d282f5001a062412b8507004210ec1074021801a09cc05280ad004105be01e834482db09cc02141658182174a07ac31d211d012e0b78165022a056476d403f85da41da010c02106823ecc07a85a5094e365401f8d8f02b2364a01fc5a500960f940ed803f208d03d621f85a30c9e180c2d1843f018a1902010c5d301ea0624007831f225e36342d2802102da35ec09c8d9282db40fc0ce90d50d59008617c85a5014e085405085cf004235ec093846100f63ffc673402182da121200dc0210035023e036849d04c60e3c1a68277066a023c0fb847881d706040b882f504ae03aa0e0c365064611cc2378e7e836306c40e0847308ea37e20e0c2c71b9506d6343838907aa13043078f66836337f470284711bb106be0b5806483531ab47ba80b902d1069e6758ced021233c20d1c1a31bea05646fd41a3821204846fb41a1834236d46d681091b4906860d08da3022a36aa0d0c12102b2367a0cdcdb90212369a0ccc12b00e10346068800c83233a143168e90831f2a243718a86831b06340c7822b044e39520c7cdc3045237520c6ce4d1cc608c46e24183830e00320bfc1850019026e01e809a82fb006423b83f882ef1ab435581770c9d05ee18c8317019503f6401875b01fa1de205dcea1017609020bbc655065102ee2bf80ba82eb11cc6bf407589ae01d20b7ced51dba042477541659da604847684161860e3c4a0aec527047e028c6cb4001875e00020adc3b1000105661d6800082af1094000414d886200020a3c3ab000104ce1d48000825f0ed4000412b89320002094c3a50001048e1d1800082430e84000411f873e000208ec39d0001046e1cd8000822f0e640004115872e0002084c395000104161c9800082070ee400040ef876e0002076c3b30001028e2ca80a2811f0c44084405780ae023a074c63b01dd03861988224819f0c4c11c40b98aaa0dd2009c013020902d602985ee81630e9c0004047808e079a038d0cb018d01260e8847108de399a008ce5903a211cc7714009816a004403880ed087a0f5c02480230dfe117c00486a8802302c43564009801200442f7818301da048c34a902c816b018c07680b50306048c3a3902c816703b42d480b3030e02d637f916c81671ab421e82108163117c1e9400b8016135c15c407b80f60002057c2a305410196057806506b9028e0518ae4815f0d742db8133026e3402023c047028234a204cc12f013204cc09e8d12813338bc70881371a0501be03783d700010256211800080cb04c409c81351a09011e6a581391a2500b630d80168043197c13f401b807a0c4407d815f00da05843968801015a01ac00d8d79031200ec13985a5052a03046b781c3061a00841ed90870b7617fc02d402184ae12f42f3830280370cf401e815f00da00ec00d83db031209cc89785a5210e0bbc2dd86fb0ca210fc83f8020803700f407d803b0622057c03681610e5a200439188030036421c2f385bb00b600b413985a50bea0d7c2e983ef018e1aac060826309e619f42458302803700ec19e815f00da00f403584b9005a09cc89785a506be174c17783ef1d5a1aac06086fb052a1a4c3dd81c5003500f6035803d082a00ec021403d808601ac01e842f0c3210dc21a403d80d6011c08c84d50d7a025c12b81e5048e16ec2e4842d007a0a5c00040478086011c035861904ca10d2023c06b085e058c0618221000a1af401e82ad000100f60af818900d6105408b80970f261ca438b834b01861d5c3918803063201ec035803d093e01ac13985a50182046412b846b22f603a201ec34100d609cc2d2912f06d60bc4209878b0bea192c2dd846b01c100b60af806b01f609cc30d818906820c440b0872d100200ec2d2912f00420bbc0de802d0032030437d84bd20fe14ea016c15f09aa00f2010c5a502be01ac07d800100f609cc0f0804b008e016c328840b004202b40164047809605341438047019d00f60de803d04ea01940e4907f03f900f60de809503fa35dc35f803d21aa35e204ad16520fd008621d8020805b33ac676839719e500861e881990001007e0cd8000802f010c006400f80d60036006800f02a6) (ReplayFast.packedGroup 6 0x3060b080c108de11c473e40c183e239d203fc07700d601fa05bc0c1016d0366040812b06ad035e0e98f3081ab01ac040819881a7032471b40c5818a3c140848ef8818b0e0408a80c481a33bf477a81591df5030e01e823a8183030c07680c08187030c08d80b11e29030e0618f1c819f38a471281151c6d0326064810902b238aa064ce270242388a062cef702423bd2061c1091e69030605b812102b23c4205dc1db0c3e078205bc0b71e363c4c08e8f22816f02dc79981151e9102de08281331e7500360f7800c816702ec006407580ea0032053c1a90019029682d800c8143059c00640098012003203cc07900190276848800c8137130c00640998192003204ac6630019024614f800c811f03c4006408d851a0032045c4490019022611e800c8103020400640878792003202ac0550019021610e800c806b00d4006407789f20032036c4fb001901ae26b800c80c313f4006405b830a0032028c4410019012621c800c8087146c006403d8a32003201dc517001900b626c800c804b100c83c4023887a003200fc14d0092010200dc3d3003d00667dd800c802b061c006400f8fd6001c7e1400d801a0054035804304e6003c00d85d30031006e0078043002a01ac139801b0033169432786510c12180c0d6400f8086444400a806b04e6186c20f843f001e10ec00c86af0d7a008c00d818106820144016806d187605ec0638369007a05bc03d812b0e520094047912f06f21d5c178817d1f5e1292011c1890086003c21d845b003200541dd85c909a2022418b806b086a1abc20f8273063e14c42c9912f089612fc080832f04ee196a00cc0430c36006415b801b00ee43640c44015802a035c021401580860c740358273225e16941de866105f20bf41a08015014200ec3e98bd300c2008c0468591090a016c0df800f087e112c04d90a305b6343a02dc0430b4a376a01dc043077a09cc18e912f05f20a3c1a082fd0cc2169488c861b00324454035803b001e112c04d829108b612fc16d827709a2021427f819d032e0694043805b014e101427082ca810f16ec182917f019d0216021827306ae121409388091b8e08ac72b403b808609cc2d281eb007501de16a801b0929005e088818f02a100560c3816d010a06040458127002e02640b58014802f02140c0808b024e02440c3807b002e021c03b840101b23602048c18700ee041c09a813702da06bc6e48ec8810b061c0b685310109022e0c3816d0a6102160c3816d00f6022c00b80848117061c27f807b00ee060404880950c72022c22a8fa5036a02660c3801700f5025603d816d002a005e21f8016812301ec0c0850f0969021e06d80df1b2604dc6bd401580ee026406f8014810b01dc068836102d604f404280d301aa3862042cdbf01be36f202ece5b0c62397a027d0f906d1012604a814d0039002e14d805d003a0104269800d0016013c024833b0dc6019c4d680fb1ce637bc39180451ee60652033c31b0cee09f404285e880930034240829b030a0122027c00b001a120414d805d003a010426989e506321704033804505ae06cc32f804f135d019e020805d003a0a6c006800b090227942e08185130a134c0af84f5021e019c43089a3066e151c74a8149135d019e0568527014636dc14c8157016604aa005c29b00ba007400589b90dc60fac4dd405d81e20032005c00d01e2003414d84d7003a05fc1f5804100160c6c33b86ad0d4e15ec02e8169051a0f1c0d4405d801a135c15b869f0502196415784490555002e024800d09ae0adc269815f0666043402e86e3135e37bc07f8491008a197c33e8f750016198a02ec9e505fe26b2024c9850dc6260a020c00d02fe25f402089a7030625b402489d1006a0d0c30889cf090215147d982b51366011405e833309ea3a5407b867706ba075c356404982fe25f427b833b0082269c0c1896d063643c44e786e3003a09cc7d9908f05ee26cc08690111d290106020829b139d01060bf897d001a01244e884810a8a26cc02284f509360102024c17f12fa0cec27b805d0092011202ec17f12fa1b8c00e800f09ee0cec00684f9030e146c4b6849b0ada05944d94049801a043c2b68041830e25b201dc0c502ed00864e78975013a264a007c44102e209cc2e9843b087e0084007827307ca16940dc81df043e007a007c441001a444421d843f001e00840b88189009202dc020831f07f609cc20f861b225e423c17c8019007610b424f8445021a10bc05380a1042a18f47ff81c9031900ee220861b001a09cc0b88189063e423c00c91110076094421f800f0042012405b83fb0626019c24482db00ba378a033c4410c360034139817103120c7c8478019062644bc17c9111007609442d2843b087e003c0108049016e01041fd841f09ee1fd40f687310eaa017424e817d014e028425b82150c7a0f0c0d181c91575017613b82db01c101261398237023213dc29880dd094901060b8844103120c7c00682730042003c21f807b2222186c0489075009a018c0338041046e046427b908f0b4a129408682db057e05e473485731cdd0106220800d087e01ec8888171083e137c05b80e300ba1c4c7b98173021a01042444021888205c41ad8188803703ac291829b003611ec12484f3030202940a78251050a0d1c006800f082a0c440f3803d002e035c2d2804907b6))) (q (q (ReplayFast.packedGroup 6 0x19c05a400780b60024021812b000d004604f800d810a004c00681d7002a166c2d081cf03aa076400f80a9003a0fec353806d014a00f400886650486067c0154011801a031c02f812b01820a740088029036200640dd81ff03ba0fa4017401d83b20cfc330812d018e00fc0e04013801a075c01d80150b36004c2d081d50d420154004812b003a06f4042852703fe044c05d802101320cfc34f90ed0a6a196483f80b2804316840368f931fda0df200ec00d03aa075c01d80150b363adc18e88611866085481980910151004e00681cf03ae0764168908e801b0d5c009812b019e0034095801b003a18d406d81310189007612a801b018a1aac09880db005a0b3c2ab4013802a006c83f86ff0025003600d80c5001a016c0ec8021003a3a2c09880d2804304fc064401d803a045471481311d01007673c81311c49003600d804b2156016c83f826d039600541a881bd0026068487890a7018e00b4087811102aa296404b89e8801301540634007802e3452002c321048600d433085368007011402d80390012000c0208255011e075c2d4826d000a0534003800d008e08fc15a841a8013000c04780ab008a0074010804d0c5a007c7aa8f0d027e04e471f8009032101367808f49027e050409c8e31041201340c8401d808a023c05586290c6200e47818f4b027e050409c8e331a9e0074026c009215500e60478003004309b429340038082000c2d48021011e02ac02280f5011a016c02180388043023c0558045002a016c010841b02a6151415a8039817a013a010c0ad011e149c055804500ba09740ae85d50dc60082001c057011e02ac022814d0006013401d80390a4e016402e4039863a12dc01c9085016d0136022804c80b3097477386291dd1000e02b808f029a01140ea81cf00b60054054805f0a4e000c571805d0836062c02c82b50d42151405e8e6080bf0c7410c405d811e02ac57286e315c50166055825d0b420264619842680af023c05580450116010400f807b1a46015c31b862f0c4e353c0748d5080af455c31b86331a99013e02e86370c663a12026c06101390116028804507d602ac02686e300b62a7a022c3eb002a01440558041083e01145e18a3f09ee008c03d820d164203e41058b5316fa03ec16d8142808b01041f5801500a202ac20f86e31482015c5aa91710e521c5c02c8b7f008a010402780f510c209543a08b22809f290402080a315ca0974027405980820b6c08680450e3d015e02080510156107c02b84f5018e008c03d81b316fe03e4591825b01cd015e520806702e22dfc199810d1d2a03dc05086770355013602d8a9c8093008437180a2808b008c03d404380b6049a01dc2f908a100ce1f080ad021633c467481a7027e0dd46724031800e014400a800a80430084018810b012e28fa018c02102162b8a016c12b009a018c73c8e810db63a2a014c029005a09846d5402d88de05d2014cd871b7211c46d7401d832218a4743400b803a002c02085c112e90006014802d19820004651402d8206056c64f402997ee2fcc0ac8be8802f043c00b400f86e6049c1418e02800f001c0078029023e048c7a540078052001c0078f37025e0742014c007001e351c6a7811b03a1003e0038129000e0714018802d0aaa15ec07280290076003c0db80290aaa00b42bd80e50076003c0188007024604f4716402d806200cc0db8cc7005200b2019c00701a900c66978d57000e04a40e28bfd005204fc683802d8076003e0f980b8800f001c1b3800f0399009e019801c801f009c201802d001e00a45fe806d098e355c095844f00e1003e03d8007004e0d9c0078051003a00b42058403005200c41218033801600544bb86e312e900c603686cf1fbe1684018402d807a009e00380271a9e02c46ab4027800e00040a38f4a801f00b4024907c800f0214019800719a632a42aa8026800f00cc01480430806001c03c802900b206e4206840b00e6003c0448056800f010c003802900f63c9409b812b1cf6035c02240438086001c0668f1e8087001c0198029008601e40078f4f025e3d5202bceb31c0e3d747618f5f1c7e015c7bc8082808712bc06e4007806600a469e8d5f17fa1554042837f00d6001c3f580770086097a019c02900be34f45fe8d5701da353c0198d6100b301b420184568067355c0768d4f17fa00a40198059018601ac0cc40339aae03b46a786530092355c0768d4f17fa00a40dc8d190066341c044c06d0806116202fc07b01de040c7a58051081600743108f568087100c0214019803202242934037806e357402f80e0806f00dc05f8f4d011e007a01bc03700be036205fc037080602fc6668ccf00f102fe206807b0afa01140398dff081604ac7608e8f1eb63814118810f022202fa070cd5d1a7e04ac0588d5306ae00dc04a8c01180615f401e81e881b304ac03d812f000204dc0228f21195e32b473e80d7807a102202fc0371f86155405c8007004e01ac3f5809500be04f40978c3d081238d202fc06b1802051201bc0d91e7e03846ae81d70796073c0ea8ef11e4e3b04758810500be15dc7a680370e761f3c311854b1c0a103c06b40379e5a00dc0cd81f50bf1038679f8f0b022e04ec79380b91c7902ee05d862f0c4e078a06fc37506fe40fc03240dd80da010a068c10b0039031606280d081b73a0473c81151d15) (ReplayFast.packedGroup 3 0x1b4002800300a20272002c0150e0e02b2001c70700b600140a98015001e03dc14d80c70a4e00240ab800b047e032c05784b10e621c647388002801f01b402d800502a60054032800f0486026c2ad81c700460042007c0c70a4e002414c80af021e360c6b5813f1af90026001804901a10016029833d002a0214045800f03b20024052801300a20dfc00c801b0e0e00142938045006201ec019400980d2049407980850012014c03a401980da02140048053067a054c0438023001e076420e801306de0f741bf8201003600dc36987070bda090c11f81c480270cf42d086ad0d56157c166801b00de008c7014009802a)) (q (ReplayFast.packedGroup 2 0xa6c002802700f6016c00186730002031c09580171a2a33dc006801105b2024a000c67300d6025403f807d0d42037c000400580da0274011808500b601ac0018015008640fc22780a700ea19dc525400380da000c34a86a70d561c1c2d2809300d60a6c04e830d089e020401280850816149c3df4003810a) (ReplayFast.packedGroup 1 0x36809d00a2016c14d806b0006021401183eb004e01ec00080a70d4e1ab400382d907960032000c06d010a027401183eb00a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25874 : (runProg 6 (evenMask 217) (s25874,get4 s25874 0) p25874).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6249 := (m.poolC false [10, 27] [12] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h64 h72 h76 h80 h84 h96 h103 h106 h108 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u92 := (R u124 (R u96 (R u84 Z1457 84) 96) 124)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s25874 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3879,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1114,Z5097,Z1114,Z1114⟩,⟨Z1975,Z6022,Z1975,Z1975⟩,⟨Z2818,(R Z7153 u108 108),Z2818,Z2818⟩⟩,⟨⟨Z194,Z4215,Z194,Z194⟩,⟨(R u93 Z1287 93),Z5249,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2230,Z6481,Z2230,Z2230⟩,⟨(R Z3021 u60 60),(R Z7363 u108 108),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u106 Z503 106),Z4499,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u93 Z1494 93),Z5519,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2420 109),(R Z6753 u92 92),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3352,(R Z7706 u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u96 (R u80 Z806 80) 96),(R Z4780 u72 72),(R u96 (R u80 Z806 80) 96),(R u96 (R u80 Z806 80) 96)⟩,⟨Z1765,Z5693,Z1765,Z1765⟩,⟨(R u113 Z2613 113),Z6924,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4003 u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1148,Z5126,Z1148,Z1148⟩,⟨Z2041,Z6114,Z2041,Z2041⟩,⟨(R u64 Z2845 64),(R Z7244 u92 92),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z290,Z4314,Z290,Z290⟩,⟨Z1328,Z5298,Z1328,Z1328⟩,⟨(R u45 Z2301 45),(R Z6544 u108 108),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3080 124),Z7531,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z558,Z4599,Z558,Z558⟩,⟨(R u96 (R u93 Z1530 93) 96),Z5557,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u49 Z2497 49),Z6820,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3434,Z7746,Z3434,Z3434⟩⟩,⟨⟨(R u84 Z920 84),(R Z4824 u72 72),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1826,Z5777,Z1826,Z1826⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6993,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4044 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1184,Z5164,Z1184,Z1184⟩,⟨(R u103 Z2064 103),Z6244,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2872,Z7285,Z2872,Z2872⟩⟩,⟨⟨Z340,Z4399,Z340,Z340⟩,⟨Z1381,Z5430,Z1381,Z1381⟩,⟨(R u109 Z2324 109),(R Z6630 u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3170 64),(R Z7616 u108 108),(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨(R u12 Z585 12),Z4693,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u96 (R u93 Z1582 93) 96),Z5608,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨Z2522,Z6848,Z2522,Z2522⟩,⟨Z3493,Z7782,Z3493,Z3493⟩⟩,⟨⟨(R u84 Z970 84),(R Z4863 u72 72),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1848,Z5813,Z1848,Z1848⟩,⟨Z2748,Z7054,Z2748,Z2748⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4169,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1228 84),Z5217,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R (R u106 Z2183 106) u108 108),Z6353,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z2953,Z7338,Z2953,Z2953⟩⟩,⟨⟨(R Z374 u16 16),Z4451,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u29 Z1473 29),Z5477,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6696,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3263,Z7656,Z3263,Z3263⟩⟩,⟨⟨(R Z692 u16 16),Z4730,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5645,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2557 113),Z6875,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3540,Z7835,Z3540,Z3540⟩⟩,⟨⟨(R (R u84 Z1041 84) u92 92),(R Z4899 u72 72),(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z1924,Z5968,Z1924,Z1924⟩,⟨Z2777,Z7101,Z2777,Z2777⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1119,Z5105,Z1119,Z1119⟩,⟨(R u103 Z2008 103),Z6062,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u103 Z2823 103),Z7165,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u65 Z226 65),Z4231,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1307,Z5257,Z1307,Z1307⟩,⟨(R Z2236 u108 108),(R (R Z6506 u92 92) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3029 124),Z7375,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u12 Z513 12),Z4512,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1498 93),Z5527,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2424 109),Z6760,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3375,(R (R Z7714 u92 92) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R Z4803 u72 72),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u103 Z1796 103),Z5698,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2617 113),Z6951,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4015 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1155,Z5134,Z1155,Z1155⟩,⟨Z2045,Z6170,Z2045,Z2045⟩,⟨(R u64 Z2851 64),(R Z7258 u108 108),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R Z295 u72 72),Z4347,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1333,Z5303,Z1333,Z1333⟩,⟨(R u45 Z2312 45),Z6552,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),Z7540,(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨(R Z562 u76 76),Z4608,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1534 93),Z5575,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2509 113),(R Z6830 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3455,Z7754,Z3455,Z3455⟩⟩,⟨⟨Z926,(R Z4833 u72 72),Z926,Z926⟩,⟨Z1830,Z5782,Z1830,Z1830⟩,⟨(R u124 (R u84 Z2674 84) 124),Z7001,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4122,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1195,Z5182,Z1195,Z1195⟩,⟨Z2073,Z6256,Z2073,Z2073⟩,⟨Z2885,(R Z7313 u108 108),Z2885,Z2885⟩⟩,⟨⟨(R u103 Z346 103),Z4406,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1385,Z5442,Z1385,Z1385⟩,⟨Z2329,(R Z6640 u108 108),Z2329,Z2329⟩,⟨(R Z3206 u128 128),(R (R Z7636 u92 92) u108 108),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4701,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1592 93),Z5615,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2526 49),Z6853,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3500,(R Z7797 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u84 Z1018 84),(R Z4870 u72 72),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1857,Z5856,Z1857,Z1857⟩,⟨Z2754,Z7058,Z2754,Z2754⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4174,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1234 84),Z5225,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u106 Z2187 106),Z6412,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u124 Z2976 124),(R Z7344 u92 92),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z379 u16 16),Z4463,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u29 Z1477 29),Z5495,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2365 109),(R Z6720 u92 92),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u64 Z3278 64),Z7662,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z696,(R Z4754 u72 72),Z696,Z696⟩,⟨Z1735,Z5652,Z1735,Z1735⟩,⟨(R u49 Z2576 49),(R Z6894 u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3566⟩,⟨⟨(R u29 Z1057 29),Z5061,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1943,Z5990,Z1943,Z1943⟩,⟨Z2781,(R Z7118 u92 92),Z2781,Z2781⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3983 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1134,Z5111,Z1134,Z1134⟩,⟨(R u103 Z2022 103),(R Z6073 u108 108),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2830 103),Z7180,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z247,Z4238,Z247,Z247⟩,⟨Z1315,Z5273,Z1315,Z1315⟩,⟨(R Z2240 u108 108),(R Z6516 u92 92),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3033 124),Z7383,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u12 Z522 12),Z4568,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1506 29),Z5542,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u64 Z2447 64),Z6770,(R u64 Z2447 64),(R u64 Z2447 64)⟩,⟨Z3385,Z7733,Z3385,Z3385⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4809 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1818,Z5704,Z1818,Z1818⟩,⟨(R (R Z2652 u20 20) u60 60),Z6974,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4030 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1167,Z5152,Z1167,Z1167⟩,⟨Z2049,(R Z6190 u92 92),Z2049,Z2049⟩,⟨(R u64 Z2857 64),Z7266,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z300,Z4354,Z300,Z300⟩,⟨(R Z1356 u92 92),Z5309,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2316 109),Z6572,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7550 u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u12 Z568 12),Z4620,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1564 29),Z5580,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2513 113),(R Z6835 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3462,Z7764,Z3462,Z3462⟩⟩,⟨⟨Z953,(R Z4839 u72 72),Z953,Z953⟩,⟨Z1834,Z5802,Z1834,Z1834⟩,⟨(R u113 Z2713 113),Z7010,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4135,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1199,Z5188,Z1199,Z1199⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z6268 u108 108),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R Z2892 u128 128),Z7323,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z357,Z4416,Z357,Z357⟩,⟨(R Z1407 u92 92),Z5452,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2337 45),Z6654,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3211,Z7643,Z3211,Z3211⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4707,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u96 (R u80 Z1640 80) 96),Z5621,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R u113 Z2549 113),Z6859,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3506,Z7808,Z3506,Z3506⟩⟩,⟨⟨(R u84 Z1027 84),(R Z4875 u72 72),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1867,Z5864,Z1867,Z1867⟩,⟨Z2768,Z7062,Z2768,Z2768⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4183,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u96 Z1242 96),Z5233,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2198,Z6430,Z2198,Z2198⟩,⟨(R u124 Z2985 124),(R Z7348 u92 92),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4474,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1486 93),Z5501,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2386 45),(R Z6724 u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3320,(R Z7671 u108 108),Z3320,Z3320⟩⟩,⟨⟨Z724,(R Z4763 u72 72),Z724,Z724⟩,⟨Z1750,Z5668,Z1750,Z1750⟩,⟨(R u49 Z2588 49),(R Z6906 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3575⟩,⟨⟨(R u93 Z1083 93),Z5071,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1951,Z6000,Z1951,Z1951⟩,⟨Z2785,(R Z7123 u92 92),Z2785,Z2785⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3994 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1144,Z5121,Z1144,Z1144⟩,⟨(R u103 Z2027 103),Z6082,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2835,Z7230,Z2835,Z2835⟩⟩,⟨⟨Z262,Z4248,Z262,Z262⟩,⟨Z1322,Z5280,Z1322,Z1322⟩,⟨(R u12 Z2251 12),Z6534,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3043,Z7504,Z3043,Z3043⟩⟩,⟨⟨Z551,Z4583,Z551,Z551⟩,⟨(R u29 Z1510 29),Z5550,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u80 Z2476 80),Z6801,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3397,Z7739,Z3397,Z3397⟩⟩,⟨⟨Z900,(R Z4817 u72 72),Z900,Z900⟩,⟨Z1822,Z5759,Z1822,Z1822⟩,⟨(R u124 Z2662 124),(R Z6984 u92 92),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4035 u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1173,Z5159,Z1173,Z1173⟩,⟨(R u103 Z2058 103),(R Z6208 u108 108),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2863,(R Z7273 u108 108),Z2863,Z2863⟩⟩,⟨⟨Z321,Z4364,Z321,Z321⟩,⟨Z1362,Z5422,Z1362,Z1362⟩,⟨(R u109 Z2320 109),Z6584,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7598 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u12 Z575 12),Z4680,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1568 29),Z5593,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2517 113),(R Z6841 u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3467,Z7774,Z3467,Z3467⟩⟩,⟨⟨(R Z960 u20 20),(R Z4847 u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1838,Z5807,Z1838,Z1838⟩,⟨Z2731,(R Z7020 u108 108),Z2731,Z2731⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4151,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1205,Z5210,Z1205,Z1205⟩,⟨(R u106 Z2171 106),Z6280,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u113 Z2933 113),Z7334,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z365,Z4422,Z365,Z365⟩,⟨(R Z1411 u92 92),Z5471,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2357 109),Z6678,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3258 u128 128),Z7648,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4716,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5639,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2553 113),(R Z6865 u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3533,(R Z7825 u108 108),Z3533,Z3533⟩⟩,⟨⟨(R (R u84 Z1036 84) u92 92),(R Z4893 u72 72),(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5935,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2773,Z7066,Z2773,Z2773⟩,Z3794⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4188,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u29 Z1260 29),Z5243,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2211,(R Z6449 u92 92),Z2211,Z2211⟩,⟨(R u106 Z2989 106),(R Z7355 u108 108),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z465,Z4491,Z465,Z465⟩,⟨(R u93 Z1490 93),Z5508,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2409 109),Z6740,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3333,(R Z7691 u92 92),Z3333,Z3333⟩⟩,⟨⟨(R Z748 u16 16),(R Z4772 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u106 Z1755 106),Z5675,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2602 113),Z6914,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3589⟩,⟨⟨Z1101,Z5090,Z1101,Z1101⟩,⟨Z1969,Z6008,Z1969,Z1969⟩,⟨Z2802,(R Z7138 u108 108),Z2802,Z2802⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3880,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1116,Z5098,Z1116,Z1116⟩,⟨(R u103 Z2004 103),Z6024,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u103 Z2819 103),(R Z7154 u108 108),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u1 Z195 1),Z4216,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1292 93),Z5253,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2232,(R Z6496 u92 92),Z2232,Z2232⟩,⟨(R Z3023 u60 60),(R Z7370 u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u106 Z504 106),Z4506,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u93 Z1495 93),Z5520,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2421 109),Z6756,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3357,(R Z7707 u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u80 Z807 80),(R Z4782 u72 72),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1786 u39 39),Z5694,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2614 113),(R Z6925 u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4009 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1149,Z5128,Z1149,Z1149⟩,⟨Z2042,(R Z6128 u92 92),Z2042,Z2042⟩,⟨Z2846,Z7248,Z2846,Z2846⟩⟩,⟨⟨Z291,Z4332,Z291,Z291⟩,⟨Z1329,Z5299,Z1329,Z1329⟩,⟨(R u45 Z2303 45),Z6546,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),(R Z7532 u108 108),(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩,⟨⟨(R Z559 u76 76),Z4600,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1531 93),Z5558,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2505 49),Z6821,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3451,(R Z7748 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u84 Z921 84),(R Z4825 u72 72),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1827,Z5778,Z1827,Z1827⟩,⟨(R u124 Z2671 124),(R Z6994 u108 108),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4046 u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1190,Z5178,Z1190,Z1190⟩,⟨Z2067,(R Z6249 u92 92),Z2067,Z2067⟩,⟨Z2876,(R Z7309 u92 92),Z2876,Z2876⟩⟩,⟨⟨(R u103 Z341 103),Z4402,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1382,Z5438,Z1382,Z1382⟩,⟨(R u109 Z2325 109),(R Z6632 u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3172 64),Z7618,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4694,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u96 (R u93 Z1583 93) 96),Z5611,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u49 Z2523 49),(R Z6849 u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3495,Z7787,Z3495,Z3495⟩⟩,⟨⟨(R u84 Z971 84),(R Z4864 u72 72),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1851,Z5816,Z1851,Z1851⟩,⟨Z2749,Z7055,Z2749,Z2749⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4170,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u96 Z1229 96),Z5218,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R u106 Z2184 106) u108 108),Z6382,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R (R Z2970 u42 42) u60 60),Z7339,(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨(R Z375 u16 16),Z4452,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u29 Z1474 29),Z5479,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6713,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨(R u64 Z3266 64),Z7658,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R Z693 u16 16),Z4731,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5646,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2558 113),Z6876,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3542,Z7844,Z3542,Z3542⟩⟩,⟨⟨Z1042,(R Z4900 u72 72),Z1042,Z1042⟩,⟨Z1927,Z5980,Z1927,Z1927⟩,⟨Z2778,(R Z7107 u92 92),Z2778,Z2778⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1120,Z5106,Z1120,Z1120⟩,⟨(R u103 Z2009 103),Z6064,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u103 Z2827 103),Z7175,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u65 Z232 65),Z4234,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1309,Z5268,Z1309,Z1309⟩,⟨(R Z2237 u108 108),(R (R Z6508 u92 92) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3030 124),(R Z7377 u108 108),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u12 Z517 12),Z4554,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u93 Z1499 93),Z5528,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2435,Z6766,Z2435,Z2435⟩,⟨Z3378,(R (R Z7716 u92 92) u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4804 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u103 Z1808 103),Z5700,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2628,(R Z6952 u108 108),Z2628,Z2628⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4016 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1158,Z5136,Z1158,Z1158⟩,⟨Z2046,Z6172,Z2046,Z2046⟩,⟨Z2852,Z7259,Z2852,Z2852⟩⟩,⟨⟨(R Z296 u72 72),Z4350,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1353,Z5305,Z1353,Z1353⟩,⟨(R u109 Z2313 109),Z6556,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u124 (R (R Z3103 u92 92) u108 108) 124) u128 128),Z7543,(R (R u124 (R (R Z3103 u92 92) u108 108) 124) u128 128),(R (R u124 (R (R Z3103 u92 92) u108 108) 124) u128 128)⟩⟩,⟨⟨(R Z563 u76 76),Z4615,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1535 93),Z5576,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2510 113),(R Z6831 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3456,Z7759,Z3456,Z3456⟩⟩,⟨⟨Z927,(R Z4834 u72 72),Z927,Z927⟩,⟨Z1831,Z5784,Z1831,Z1831⟩,⟨(R u49 Z2682 49),(R Z7002 u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4123,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1196,Z5183,Z1196,Z1196⟩,⟨(R Z2082 u72 72),Z6260,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R Z2888 u128 128),Z7318,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z347 u72 72),Z4407,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1386,Z5444,Z1386,Z1386⟩,⟨(R u45 Z2331 45),(R Z6644 u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3207 u128 128),(R Z7637 u92 92),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4702,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1593 93),Z5616,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2530 49),(R Z6856 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3501,(R Z7798 u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u84 Z1021 84),(R Z4871 u72 72),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1860,Z5858,Z1860,Z1860⟩,⟨Z2762,Z7059,Z2762,Z2762⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4175,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u96 Z1236 96),Z5229,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R u106 Z2188 106) u108 108),Z6416,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u106 Z2978 106),(R Z7345 u92 92),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u1 Z408 1),Z4466,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1483 29),Z5497,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2382,Z6721,Z2382,Z2382⟩,⟨Z3317,(R Z7667 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u80 Z708 80),(R Z4758 u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R Z1736 u42 42),Z5663,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2577 49),Z6901,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3568⟩,⟨⟨(R u93 Z1070 93),Z5063,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1945,Z5992,Z1945,Z1945⟩,⟨Z2782,(R Z7119 u92 92),Z2782,Z2782⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3990 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1140,Z5113,Z1140,Z1140⟩,⟨(R u103 Z2024 103),(R Z6074 u108 108),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2831,(R Z7181 u108 108),Z2831,Z2831⟩⟩,⟨⟨Z250,Z4239,Z250,Z250⟩,⟨Z1316,Z5275,Z1316,Z1316⟩,⟨Z2241,(R Z6520 u92 92),Z2241,Z2241⟩,⟨(R u124 Z3034 124),Z7390,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z524,Z4569,Z524,Z524⟩,⟨(R u29 Z1507 29),Z5546,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u64 Z2452 64),Z6771,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3392,(R Z7734 u108 108),Z3392,Z3392⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4811 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1819,Z5707,Z1819,Z1819⟩,⟨(R (R Z2653 u20 20) u60 60),(R Z6975 u108 108),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4031 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1169,Z5153,Z1169,Z1169⟩,⟨Z2050,(R Z6191 u92 92),Z2050,Z2050⟩,⟨(R u64 Z2858 64),Z7267,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z303,Z4356,Z303,Z303⟩,⟨(R Z1357 u92 92),Z5312,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2317 109),(R Z6574 u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7552,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u12 Z569 12),Z4675,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1565 29),Z5582,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2514 113),(R Z6836 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3463,(R Z7769 u108 108),Z3463,Z3463⟩⟩,⟨⟨Z954,(R Z4840 u72 72),Z954,Z954⟩,⟨Z1835,Z5803,Z1835,Z1835⟩,⟨(R u113 Z2714 113),Z7011,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4139,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1200,Z5189,Z1200,Z1200⟩,⟨(R u109 Z2121 109),Z6272,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2895 49),(R Z7325 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z359,Z4418,Z359,Z359⟩,⟨(R Z1408 u92 92),Z5453,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2338 45),Z6656,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 Z3216 64),(R Z7645 u108 108),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4708,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u96 (R u80 Z1646 80) 96),Z5623,(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨(R u113 Z2550 113),Z6861,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3527,Z7810,Z3527,Z3527⟩⟩,⟨⟨(R u84 Z1028 84),(R Z4889 u72 72),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1868 u108 108),Z5865,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2769,Z7063,Z2769,Z2769⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4184,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u96 (R u84 Z1245 84) 96),Z5234,(R u96 (R u84 Z1245 84) 96),(R u96 (R u84 Z1245 84) 96)⟩,⟨Z2199,Z6432,Z2199,Z2199⟩,⟨(R u124 (R u106 Z2986 106) 124),(R Z7350 u92 92),(R u124 (R u106 Z2986 106) 124),(R u124 (R u106 Z2986 106) 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4476,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1487 93),Z5502,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2394 45),Z6725,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3325,Z7680,Z3325,Z3325⟩⟩,⟨⟨(R Z745 u16 16),(R Z4764 u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1751,Z5670,Z1751,Z1751⟩,⟨(R u49 Z2589 49),Z6907,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3578⟩,⟨⟨Z1091,Z5072,Z1091,Z1091⟩,⟨Z1957,(R Z6002 u108 108),Z1957,Z1957⟩,⟨Z2786,(R Z7125 u92 92),Z2786,Z2786⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3998 u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1145,Z5122,Z1145,Z1145⟩,⟨(R u103 Z2028 103),Z6084,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2840,(R Z7231 u108 108),Z2840,Z2840⟩⟩,⟨⟨Z263,Z4250,Z263,Z263⟩,⟨Z1323,Z5281,Z1323,Z1323⟩,⟨(R u12 Z2260 12),Z6536,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3044,(R Z7505 u108 108),Z3044,Z3044⟩⟩,⟨⟨Z555,Z4584,Z555,Z555⟩,⟨(R u96 (R u93 Z1527 93) 96),Z5553,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6809,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3399,(R Z7741 u108 108),Z3399,Z3399⟩⟩,⟨⟨Z901,(R Z4820 u72 72),Z901,Z901⟩,⟨Z1823,Z5760,Z1823,Z1823⟩,⟨(R u124 (R u84 Z2663 84) 124),(R (R Z6985 u92 92) u108 108),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4036 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1174,Z5160,Z1174,Z1174⟩,⟨(R u103 Z2059 103),Z6214,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2867,(R Z7274 u108 108),Z2867,Z2867⟩⟩,⟨⟨(R Z322 u39 39),Z4367,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1368,Z5426,Z1368,Z1368⟩,⟨(R u109 Z2321 109),Z6588,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7607,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u12 Z579 12),Z4687,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1569 29),Z5594,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2518 113),Z6842,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3488,(R Z7776 u108 108),Z3488,Z3488⟩⟩,⟨⟨Z962,(R Z4848 u72 72),Z962,Z962⟩,⟨Z1840,Z5809,Z1840,Z1840⟩,⟨Z2734,Z7029,Z2734,Z2734⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4152,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1211,Z5212,Z1211,Z1211⟩,⟨(R u106 Z2179 106),Z6284,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u113 Z2934 113),Z7335,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z366,Z4430,Z366,Z366⟩,⟨(R u12 Z1416 12),Z5472,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2358 109),Z6680,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3259 u128 128),(R Z7653 u108 108),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4718,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5641,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2554 113),(R Z6866 u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3536,(R Z7828 u108 108),Z3536,Z3536⟩⟩,⟨⟨(R (R u84 Z1037 84) u92 92),(R Z4894 u72 72),(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨(R u109 Z1905 109),Z5954,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2774,Z7087,Z2774,Z2774⟩,Z3797⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4194,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u29 Z1261 29),Z5245,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2212,(R Z6451 u92 92),Z2212,Z2212⟩,⟨(R u106 Z2991 106),Z7357,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u12 Z471 12),Z4495,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1491 93),Z5512,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6741 u108 108),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3335,(R (R Z7698 u92 92) u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u80 Z755 80),(R Z4774 u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u106 Z1756 106),Z5676,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2603 113),Z6920,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3591⟩,⟨⟨Z1107,Z5092,Z1107,Z1107⟩,⟨Z1971,Z6010,Z1971,Z1971⟩,⟨Z2805,Z7139,Z2805,Z2805⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1117,Z5100,Z1117,Z1117⟩,⟨(R u103 Z2006 103),Z6030,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u103 Z2821 103),(R Z7156 u108 108),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z218,Z4219,Z218,Z218⟩,⟨(R u93 Z1293 93),Z5254,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2233,(R Z6500 u92 92),Z2233,Z2233⟩,⟨(R u124 Z3026 124),Z7371,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z506 u76 76),Z4507,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1496 93),Z5522,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6757 u108 108),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3359,(R (R Z7712 u92 92) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u96 (R u80 Z813 80) 96),(R Z4783 u72 72),(R u96 (R u80 Z813 80) 96),(R u96 (R u80 Z813 80) 96)⟩,⟨(R Z1788 u39 39),Z5696,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2615 113),Z6927,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3620⟩⟩,⟨⟨⟨Z35,(R Z4010 u72 72),Z35,Z35⟩,⟨Z1151,Z5132,Z1151,Z1151⟩,⟨Z2043,(R Z6144 u108 108),Z2043,Z2043⟩,⟨(R u64 Z2848 64),(R Z7250 u108 108),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z293,Z4334,Z293,Z293⟩,⟨Z1330,Z5301,Z1330,Z1330⟩,⟨(R u45 Z2308 45),Z6548,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R u124 (R Z3100 u92 92) 124) u128 128),Z7537,(R (R u124 (R Z3100 u92 92) 124) u128 128),(R (R u124 (R Z3100 u92 92) 124) u128 128)⟩⟩,⟨⟨(R Z560 u76 76),Z4603,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1532 93),Z5572,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2506 113),(R Z6822 u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3452,(R Z7749 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u84 Z922 84),(R Z4828 u72 72),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1828,Z5779,Z1828,Z1828⟩,⟨(R u124 (R u84 Z2672 84) 124),Z6995,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4047 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1191,Z5179,Z1191,Z1191⟩,⟨Z2068,(R Z6250 u92 92),Z2068,Z2068⟩,⟨Z2878,Z7311,Z2878,Z2878⟩⟩,⟨⟨Z343,Z4403,Z343,Z343⟩,⟨Z1383,Z5439,Z1383,Z1383⟩,⟨(R u109 Z2326 109),(R Z6634 u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3183,Z7625,Z3183,Z3183⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4695,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1590 93),Z5612,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2524 49),Z6850,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3496,Z7789,Z3496,Z3496⟩⟩,⟨⟨Z988,(R Z4866 u72 72),Z988,Z988⟩,⟨Z1854,Z5853,Z1854,Z1854⟩,⟨Z2750,Z7056,Z2750,Z2750⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4171,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1231,Z5220,Z1231,Z1231⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z6405 u92 92),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u124 Z2973 124),Z7340,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z377 u16 16),Z4454,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u29 Z1475 29),Z5480,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2363 109),Z6714,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3267 64),(R Z7660 u108 108),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R Z694 u16 16),Z4732,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5648,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2574,Z6889,Z2574,Z2574⟩,⟨Z3547,Z7846,Z3547,Z3547⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4903 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1936,Z5981,Z1936,Z1936⟩,⟨Z2779,Z7110,Z2779,Z2779⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3978 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1121,Z5109,Z1121,Z1121⟩,⟨(R u103 Z2010 103),Z6066,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2828,Z7176,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z233 65),Z4235,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1310,Z5271,Z1310,Z1310⟩,⟨(R Z2238 u108 108),(R Z6512 u92 92),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3031 124),(R Z7378 u108 108),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u12 Z518 12),Z4556,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1500,Z5530,Z1500,Z1500⟩,⟨(R u64 Z2441 64),Z6767,(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨Z3382,(R Z7718 u92 92),Z3382,Z3382⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4807 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u103 Z1809 103),Z5701,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R (R Z2650 u20 20) u60 60),(R Z6971 u92 92),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4026 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1160,Z5137,Z1160,Z1160⟩,⟨Z2047,Z6182,Z2047,Z2047⟩,⟨(R u64 Z2854 64),Z7260,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R Z297 u72 72),Z4351,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R Z1354 u92 92),Z5306,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2314 109),Z6562,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u124 (R (R Z3104 u92 92) u108 108) 124) u128 128),Z7544,(R (R u124 (R (R Z3104 u92 92) u108 108) 124) u128 128),(R (R u124 (R (R Z3104 u92 92) u108 108) 124) u128 128)⟩⟩,⟨⟨Z564,Z4616,Z564,Z564⟩,⟨(R u93 Z1536 93),Z5577,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2511 113),(R (R Z6832 u92 92) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3458,Z7760,Z3458,Z3458⟩⟩,⟨⟨Z934,(R Z4836 u72 72),Z934,Z934⟩,⟨Z1832,Z5785,Z1832,Z1832⟩,⟨Z2705,Z7003,Z2705,Z2705⟩,Z3721⟩⟩,⟨⟨⟨Z88,Z4130,Z88,Z88⟩,⟨Z1197,Z5185,Z1197,Z1197⟩,⟨Z2083,Z6264,Z2083,Z2083⟩,⟨(R Z2890 u128 128),Z7320,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z354,Z4414,Z354,Z354⟩,⟨Z1402,Z5449,Z1402,Z1402⟩,⟨(R u45 Z2332 45),(R Z6646 u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3208 u128 128),(R Z7638 u92 92),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z618,Z4703,Z618,Z618⟩,⟨(R u93 Z1594 93),Z5619,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2531 49),Z6857,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3503,(R Z7801 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u84 Z1022 84),(R Z4872 u72 72),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1863,Z5859,Z1863,Z1863⟩,⟨Z2763,Z7060,Z2763,Z2763⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4176,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u96 (R u84 Z1238 84) 96),Z5230,(R u96 (R u84 Z1238 84) 96),(R u96 (R u84 Z1238 84) 96)⟩,⟨Z2189,Z6420,Z2189,Z2189⟩,⟨(R u124 Z2983 124),(R (R Z7346 u92 92) u108 108),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4467,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1484 93),Z5498,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2383 45),Z6722,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3318,(R Z7668 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u80 Z712 80),(R Z4759 u72 72),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R Z1737 u42 42),Z5666,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2578 49),Z6903,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3572⟩,⟨⟨(R u93 Z1077 93),Z5067,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1946,Z5994,Z1946,Z1946⟩,⟨Z2783,(R Z7120 u92 92),Z2783,Z2783⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3991 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1142,Z5114,Z1142,Z1142⟩,⟨(R u103 Z2025 103),Z6078,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u103 Z2832 103),Z7207,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z259,Z4246,Z259,Z259⟩,⟨Z1317,Z5276,Z1317,Z1317⟩,⟨Z2247,(R Z6524 u92 92),Z2247,Z2247⟩,⟨(R u124 Z3035 124),Z7493,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z531,Z4571,Z531,Z531⟩,⟨(R u29 Z1508 29),Z5547,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2457 u16 16),(R Z6772 u108 108),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3393,Z7735,Z3393,Z3393⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4812 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1820,Z5756,Z1820,Z1820⟩,⟨(R (R Z2654 u20 20) u60 60),Z6976,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4032 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1170,Z5155,Z1170,Z1170⟩,⟨(R Z2053 u39 39),(R Z6192 u92 92),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2859,Z7270,Z2859,Z2859⟩⟩,⟨⟨Z306,Z4362,Z306,Z306⟩,⟨(R Z1359 u92 92),Z5418,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2318 109),(R Z6576 u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7559,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u12 Z573 12),Z4676,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1566 29),Z5583,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2515 113),Z6839,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3464,Z7770,Z3464,Z3464⟩⟩,⟨⟨(R Z957 u20 20),(R Z4844 u72 72),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1836,Z5805,Z1836,Z1836⟩,⟨(R u113 Z2719 113),(R Z7016 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4142,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1201,Z5192,Z1201,Z1201⟩,⟨(R u109 Z2122 109),Z6274,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2921 113),Z7328,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z360,Z4419,Z360,Z360⟩,⟨(R Z1409 u92 92),Z5468,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2339 45),Z6674,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3237,Z7646,Z3237,Z3237⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4714,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R u96 (R Z1654 u92 92) 96) u128 128),Z5624,(R (R u96 (R Z1654 u92 92) 96) u128 128),(R (R u96 (R Z1654 u92 92) 96) u128 128)⟩,⟨(R u113 Z2551 113),(R Z6863 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3528,(R Z7818 u108 108),Z3528,Z3528⟩⟩,⟨⟨(R u84 Z1031 84),(R Z4890 u72 72),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1869 u108 108),Z5868,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2771,Z7064,Z2771,Z2771⟩,Z3774⟩⟩,⟨⟨⟨Z139,Z4186,Z139,Z139⟩,⟨Z1254,Z5237,Z1254,Z1254⟩,⟨Z2209,Z6436,Z2209,Z2209⟩,⟨(R u124 Z2987 124),Z7353,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u65 Z452 65),Z4479,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1488 93),Z5504,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2395 45),Z6726,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3327,(R Z7688 u92 92),Z3327,Z3327⟩⟩,⟨⟨(R Z746 u16 16),(R Z4766 u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u106 Z1752 106),Z5671,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2590 49),Z6911,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3579⟩,⟨⟨Z1095,Z5088,Z1095,Z1095⟩,⟨Z1962,(R Z6004 u108 108),Z1962,Z1962⟩,⟨Z2787,Z7128,Z2787,Z2787⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3999 u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1146,Z5123,Z1146,Z1146⟩,⟨(R u103 Z2029 103),Z6088,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2841,(R (R Z7241 u92 92) u108 108),Z2841,Z2841⟩⟩,⟨⟨Z267,Z4251,Z267,Z267⟩,⟨Z1324,Z5283,Z1324,Z1324⟩,⟨(R u45 Z2297 45),Z6540,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3045,(R Z7514 u92 92),Z3045,Z3045⟩⟩,⟨⟨Z556,Z4587,Z556,Z556⟩,⟨(R u96 (R u93 Z1528 93) 96),Z5554,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u49 Z2490 49),(R Z6818 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3432,Z7742,Z3432,Z3432⟩⟩,⟨⟨(R Z906 u20 20),(R Z4821 u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1824,Z5774,Z1824,Z1824⟩,⟨(R u124 Z2665 124),(R Z6987 u92 92),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4042 u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1180,Z5161,Z1180,Z1180⟩,⟨(R u103 Z2061 103),Z6226,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2869,(R Z7276 u108 108),Z2869,Z2869⟩⟩,⟨⟨(R Z323 u39 39),Z4368,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1369,Z5427,Z1369,Z1369⟩,⟨(R u109 Z2322 109),Z6596,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3158,(R Z7613 u108 108),Z3158,Z3158⟩⟩,⟨⟨(R u12 Z580 12),Z4688,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u96 (R u93 Z1580 93) 96),Z5596,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u113 Z2519 113),Z6843,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3489,(R Z7777 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u84 Z967 84),(R Z4859 u72 72),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1845,Z5810,Z1845,Z1845⟩,⟨Z2743,Z7041,Z2743,Z2743⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4155,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1217,Z5213,Z1217,Z1217⟩,⟨(R u106 Z2180 106),Z6288,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2942,(R Z7336 u108 108),Z2942,Z2942⟩⟩,⟨⟨Z369,Z4446,Z369,Z369⟩,⟨(R (R (R Z1435 u20 20) u32 32) u60 60),Z5475,(R (R (R Z1435 u20 20) u32 32) u60 60),(R (R (R Z1435 u20 20) u32 32) u60 60)⟩,⟨(R u109 Z2359 109),Z6682,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3260 u128 128),Z7654,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4719,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5642,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2555 113),(R Z6867 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3538,Z7833,Z3538,Z3538⟩⟩,⟨⟨(R (R u84 Z1039 84) u92 92),(R Z4896 u72 72),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5956,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2775,(R Z7096 u92 92),Z2775,Z2775⟩,Z3799⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4202,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u93 Z1281 93),Z5246,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2215,(R Z6452 u92 92),Z2215,Z2215⟩,⟨Z2999,Z7360,Z2999,Z2999⟩⟩,⟨⟨(R u12 Z473 12),Z4496,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u93 Z1492 93),Z5516,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2411 109),Z6748,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3337,(R Z7699 u92 92),Z3337,Z3337⟩⟩,⟨⟨(R u80 Z756 80),(R Z4775 u72 72),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u106 Z1758 106),Z5678,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2604 113),(R Z6921 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3593⟩,⟨⟨Z1108,Z5093,Z1108,Z1108⟩,⟨Z1972,Z6012,Z1972,Z1972⟩,⟨Z2815,Z7143,Z2815,Z2815⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1118,Z5101,Z1118,Z1118⟩,⟨(R u103 Z2007 103),(R Z6059 u92 92),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2822,Z7158,Z2822,Z2822⟩⟩,⟨⟨(R u65 Z221 65),Z4230,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1304,Z5256,Z1304,Z1304⟩,⟨Z2235,(R Z6504 u92 92),Z2235,Z2235⟩,⟨(R u124 Z3028 124),Z7372,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z512,Z4511,Z512,Z512⟩,⟨(R u93 Z1497 93),Z5526,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6759,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3366,(R (R Z7713 u92 92) u108 108),Z3366,Z3366⟩⟩,⟨⟨(R u96 (R u80 Z819 80) 96),(R Z4799 u72 72),(R u96 (R u80 Z819 80) 96),(R u96 (R u80 Z819 80) 96)⟩,⟨Z1789,Z5697,Z1789,Z1789⟩,⟨(R u113 Z2616 113),Z6930,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4012 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1154,Z5133,Z1154,Z1154⟩,⟨Z2044,Z6150,Z2044,Z2044⟩,⟨(R u64 Z2849 64),Z7251,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R Z294 u72 72),Z4336,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1332,Z5302,Z1332,Z1332⟩,⟨(R u45 Z2310 45),Z6550,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R u124 (R (R Z3101 u92 92) u108 108) 124) u128 128),(R Z7539 u108 108),(R (R u124 (R (R Z3101 u92 92) u108 108) 124) u128 128),(R (R u124 (R (R Z3101 u92 92) u108 108) 124) u128 128)⟩⟩,⟨⟨(R Z561 u76 76),Z4604,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1533 93),Z5573,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2507 113),Z6823,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3454,(R Z7752 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u84 Z924 84),(R Z4829 u72 72),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1829,Z5781,Z1829,Z1829⟩,⟨(R u84 Z2673 84),Z6999,(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4048 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1193,Z5181,Z1193,Z1193⟩,⟨Z2070,(R Z6252 u92 92),Z2070,Z2070⟩,⟨Z2882,Z7312,Z2882,Z2882⟩⟩,⟨⟨(R u103 Z344 103),Z4404,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1384,Z5441,Z1384,Z1384⟩,⟨(R u109 Z2328 109),(R Z6636 u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3205 u128 128),(R Z7633 u92 92),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4696,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1591 93),Z5613,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2525 49),Z6851,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3498,Z7792,Z3498,Z3498⟩⟩,⟨⟨(R u84 Z1016 84),(R Z4867 u72 72),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1856,Z5855,Z1856,Z1856⟩,⟨Z2752,(R Z7057 u92 92),Z2752,Z2752⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4172,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u96 (R u84 Z1232 84) 96),Z5221,(R u96 (R u84 Z1232 84) 96),(R u96 (R u84 Z1232 84) 96)⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z6408 u92 92),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u124 (R u106 Z2975 106) 124),Z7341,(R u124 (R u106 Z2975 106) 124),(R u124 (R u106 Z2975 106) 124)⟩⟩,⟨⟨(R Z378 u16 16),Z4462,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u29 Z1476 29),Z5494,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2364 109),Z6719,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u64 Z3272 64),Z7661,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4753 u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1712,Z5649,Z1712,Z1712⟩,⟨Z2575,Z6893,Z2575,Z2575⟩,Z3564⟩,⟨⟨(R u29 Z1050 29),Z5058,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1937,(R Z5988 u92 92),Z1937,Z1937⟩,⟨Z2780,(R Z7111 u108 108),Z2780,Z2780⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3979 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1133,Z5110,Z1133,Z1133⟩,⟨(R u103 Z2013 103),Z6068,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u103 Z2829 103),(R Z7177 u92 92),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z244,Z4236,Z244,Z244⟩,⟨Z1311,Z5272,Z1311,Z1311⟩,⟨(R Z2239 u108 108),(R Z6514 u92 92),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z3032 124),(R Z7381 u108 108),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u12 Z519 12),Z4567,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1505 29),Z5531,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u64 Z2443 64),(R Z6768 u92 92),(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨Z3384,(R Z7725 u92 92),Z3384,Z3384⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4808 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1815,Z5703,Z1815,Z1815⟩,⟨(R Z2651 u20 20),Z6972,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4027 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1165,Z5151,Z1165,Z1165⟩,⟨Z2048,Z6184,Z2048,Z2048⟩,⟨(R u64 Z2855 64),(R Z7265 u108 108),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R Z299 u72 72),Z4352,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R Z1355 u92 92),Z5308,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2315 109),Z6564,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7547 u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u12 Z567 12),Z4619,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1553,Z5579,Z1553,Z1553⟩,⟨(R u113 Z2512 113),(R Z6834 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3460,Z7761,Z3460,Z3460⟩⟩,⟨⟨Z936,(R Z4837 u72 72),Z936,Z936⟩,⟨Z1833,Z5788,Z1833,Z1833⟩,⟨(R u113 Z2708 113),Z7007,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4134,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1198,Z5186,Z1198,Z1198⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z6266 u108 108),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R Z2891 u128 128),(R Z7321 u92 92),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z356,Z4415,Z356,Z356⟩,⟨Z1406,Z5450,Z1406,Z1406⟩,⟨(R u45 Z2333 45),(R Z6648 u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3209,(R Z7640 u92 92),Z3209,Z3209⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4704,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1595 93),Z5620,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2532 49),Z6858,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3505,Z7803,Z3505,Z3505⟩⟩,⟨⟨(R u84 Z1025 84),(R Z4874 u72 72),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1865 u108 108),Z5862,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2764,(R Z7061 u108 108),Z2764,Z2764⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4182,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1240 84),Z5231,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2197,(R Z6424 u108 108),Z2197,Z2197⟩,⟨(R u124 (R u106 Z2984 106) 124),(R Z7347 u92 92),(R u124 (R u106 Z2984 106) 124),(R u124 (R u106 Z2984 106) 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4468,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1485 93),Z5499,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2385 45),Z6723,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3319,(R Z7669 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z722,(R Z4762 u72 72),Z722,Z722⟩,⟨(R u106 Z1749 106),Z5667,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2579 49),Z6905,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3574⟩,⟨⟨(R u93 Z1082 93),Z5068,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1948,Z5996,Z1948,Z1948⟩,⟨Z2784,(R Z7122 u92 92),Z2784,Z2784⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3993 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1143,Z5117,Z1143,Z1143⟩,⟨(R u103 Z2026 103),Z6080,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u103 Z2833 103),(R Z7227 u92 92),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z261,Z4247,Z261,Z261⟩,⟨Z1321,Z5279,Z1321,Z1321⟩,⟨(R u12 Z2249 12),(R Z6528 u92 92),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3038,(R Z7501 u92 92),Z3038,Z3038⟩⟩,⟨⟨Z550,Z4576,Z550,Z550⟩,⟨(R u29 Z1509 29),Z5549,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u80 Z2470 80),Z6798,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3395,Z7736,Z3395,Z3395⟩⟩,⟨⟨Z883,(R Z4813 u72 72),Z883,Z883⟩,⟨Z1821,Z5757,Z1821,Z1821⟩,⟨(R u124 Z2659 124),Z6977,(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4034 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1172,Z5156,Z1172,Z1172⟩,⟨(R u103 Z2057 103),(R Z6206 u108 108),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u64 Z2860 64),(R Z7272 u108 108),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z308,Z4363,Z308,Z308⟩,⟨Z1360,Z5421,Z1360,Z1360⟩,⟨(R u109 Z2319 109),Z6582,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7571 u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u12 Z574 12),Z4679,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1567 29),Z5586,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2516 113),Z6840,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3465,Z7771,Z3465,Z3465⟩⟩,⟨⟨(R Z959 u20 20),(R Z4845 u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1837,Z5806,Z1837,Z1837⟩,⟨(R u113 Z2720 113),(R Z7017 u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4143,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1204,Z5208,Z1204,Z1204⟩,⟨(R u106 Z2170 106),Z6276,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u113 Z2928 113),(R Z7332 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z363,Z4420,Z363,Z363⟩,⟨(R Z1410 u92 92),Z5469,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6676,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3254,Z7647,Z3254,Z3254⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4715,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5638,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2552 113),(R Z6864 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3531,(R Z7823 u108 108),Z3531,Z3531⟩⟩,⟨⟨(R u84 Z1034 84),(R Z4892 u72 72),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1870 u108 108),Z5871,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2772,Z7065,Z2772,Z2772⟩,Z3793⟩⟩,⟨⟨⟨Z141,Z4187,Z141,Z141⟩,⟨(R u29 Z1255 29),Z5242,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2210,Z6444,Z2210,Z2210⟩,⟨(R u124 (R u106 Z2988 106) 124),Z7354,(R u124 (R u106 Z2988 106) 124),(R u124 (R u106 Z2988 106) 124)⟩⟩,⟨⟨Z459,Z4490,Z459,Z459⟩,⟨(R u93 Z1489 93),Z5505,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2398 45),Z6736,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3328,(R (R Z7690 u92 92) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R Z747 u16 16),(R Z4767 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u106 Z1753 106),Z5674,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2591 49),Z6912,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3585⟩,⟨⟨Z1096,Z5089,Z1096,Z1096⟩,⟨Z1963,Z6006,Z1963,Z1963⟩,⟨Z2796,Z7131,Z2796,Z2796⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4002 u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1147,Z5125,Z1147,Z1147⟩,⟨Z2030,Z6092,Z2030,Z2030⟩,⟨(R u64 Z2842 64),(R Z7242 u92 92),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z270,Z4252,Z270,Z270⟩,⟨Z1327,Z5284,Z1327,Z1327⟩,⟨(R u45 Z2298 45),(R Z6542 u108 108),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3051,Z7523,Z3051,Z3051⟩⟩,⟨⟨Z557,Z4588,Z557,Z557⟩,⟨(R u96 (R u93 Z1529 93) 96),Z5555,(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R u49 Z2492 49),Z6819,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3433,Z7743,Z3433,Z3433⟩⟩,⟨⟨(R Z907 u20 20),(R Z4822 u72 72),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1825,Z5775,Z1825,Z1825⟩,⟨(R u124 Z2668 124),Z6992,(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4043 u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1181,Z5163,Z1181,Z1181⟩,⟨(R u103 Z2062 103),Z6238,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2870,Z7278,Z2870,Z2870⟩⟩,⟨⟨(R Z325 u39 39),Z4370,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1380,Z5429,Z1380,Z1380⟩,⟨(R u109 Z2323 109),Z6610,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3169 64),(R Z7614 u108 108),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u12 Z581 12),Z4691,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u96 (R u93 Z1581 93) 96),Z5597,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u113 Z2521 113),Z6846,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3491,(R Z7780 u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u84 Z969 84),(R Z4862 u72 72),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1847,Z5812,Z1847,Z1847⟩,⟨Z2744,Z7045,Z2744,Z2744⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4167,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1224 u20 20),Z5216,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u106 Z2182 106),Z6350,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2946,Z7337,Z2946,Z2946⟩⟩,⟨⟨Z372,Z4450,Z372,Z372⟩,⟨(R u29 Z1470 29),Z5476,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6684,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R Z3261 u128 128),Z7655,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z671,Z4720,Z671,Z671⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5643,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2556 113),Z6869,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3539,Z7834,Z3539,Z3539⟩⟩,⟨⟨(R (R u84 Z1040 84) u92 92),(R Z4897 u72 72),(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5960,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2776,(R Z7100 u108 108),Z2776,Z2776⟩,Z3800⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4206,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u93 Z1286 93),Z5248,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2229,Z6474,Z2229,Z2229⟩,⟨Z3018,Z7362,Z3018,Z3018⟩⟩,⟨⟨(R u106 Z492 106),Z4498,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u93 Z1493 93),Z5517,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6752,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3351,(R (R Z7705 u92 92) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z776,(R Z4779 u72 72),Z776,Z776⟩,⟨Z1761,Z5679,Z1761,Z1761⟩,⟨(R u113 Z2612 113),Z6923,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3594⟩,⟨⟨Z1111,Z5096,Z1111,Z1111⟩,⟨Z1974,Z6016,Z1974,Z1974⟩,⟨(R u103 Z2816 103),(R Z7145 u108 108),(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3878⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25874 ok25874)
