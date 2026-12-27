import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1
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
private def s35978 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293511) (lf 1071984262045827080) (lf 57349)) (node (lf 131953073684648) (lf 918844280247222339) (lf 1044953867785797712) (lf 131953073684648)) (node (lf 48933972369429) (lf 900814488306450476) (lf 48933972369429) (lf 48933972369429)) (node (lf 139104396091621) (lf 138001997414408) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3422724115) (lf 3277173) (lf 90165322481678) (lf 3422724115)) (node (lf 516139) (lf 1144037463741677664) (lf 516139) (lf 516139)) (node (lf 119311441764553) (lf 7896107279136445759534) (lf 119311441764553) (lf 119311441764553)) (node (lf 16443662515) (lf 140754333892628) (lf 16443662515) (lf 16443662515))) (node (node (lf 1288081172555022350) (lf 900812289282998307) (lf 972858889278717972) (lf 1288081172555022350)) (node (lf 46734412128261) (lf 1008893184392560670) (lf 46734412128261) (lf 46734412128261)) (node (lf 17114587351) (lf 9298167918430513791028) (lf 17114587351) (lf 17114587351)) (node (lf 140753999036632) (lf 140750777180230) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 2751782921) (lf 98960543318068) (lf 8781623046772594769956) (lf 2751782921)) (node (lf 127557845983430) (lf 918826688061112360) (lf 127557845983430) (lf 127557845983430)) (node (lf 7047274535) (lf 1144046255204073536) (lf 7047274535) (lf 7047274535)) (node (lf 3211529) (lf 972858889278226440) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3277139) (lf 17179983884) (lf 1089541)) (node (lf 3557072917) (lf 954875276826345539) (lf 1153056759033544792) (lf 3557072917)) (node (lf 134704738771141) (lf 7896125292435443646508) (lf 134704738771141) (lf 134704738771141)) (node (lf 69826572574767) (lf 17181925384) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5704687637) (lf 3473789) (lf 1044942872669356046) (lf 5704687637)) (node (lf 1400987) (lf 7527028273677414498334) (lf 1400987) (lf 1400987)) (node (lf 12765696389844770111562) (lf 8265105211006091182126) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 134706483601589) (lf 1130511269615927332) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1466531) (lf 1135014319756378152) (lf 9002749780780306956310) (lf 1466531)) (node (lf 8412670172895966150788) (lf 8855392005370522796062) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1153045214564942040) (lf 8265042165009354391606) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141304224719085) (lf 1044953871208480856) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 90068884478223274941366282) (lf 1080962874132160564) (lf 972868784883367974) (lf 90068884478223274941366282)) (node (lf 59928551661581) (lf 8265060171711282511912) (lf 59928551661581) (lf 59928551661581)) (node (lf 15503777959) (lf 9372026963314640552008) (lf 15503777959) (lf 15503777959)) (node (lf 3522845) (lf 882795691481792520) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1543577607) (lf 3440987) (lf 972868784883023884) (lf 1543577607)) (node (lf 1499191) (lf 963886874261880899) (lf 1499191) (lf 1499191)) (node (lf 65426781003799) (lf 9371954890327439704108) (lf 65426781003799) (lf 65426781003799)) (node (lf 1144046262788341934) (lf 137999849668622) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 100615985488019) (lf 810734798842003486) (lf 140753058463758) (lf 100615985488019)) (node (lf 16980091053) (lf 6641611579735509680158) (lf 16980091053) (lf 16980091053)) (node (lf 1810525) (lf 9371765743541136310324) (lf 1810525) (lf 1810525)) (node (lf 69826975031351) (lf 1044926383417786406) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8412526040113757855906) (lf 1008900885470511148) (lf 8781623039076013375510) (lf 8412526040113757855906)) (node (lf 1646665) (lf 8264916056523206393896) (lf 1646665) (lf 1646665)) (node (lf 1892515) (lf 8855446061760190873654) (lf 1892515) (lf 1892515)) (node (lf 141304358887615) (lf 1130534364192292972) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 130303739125925) (lf 1080971125167358006) (lf 7969885260326791331908) (lf 130303739125925)) (node (lf 7449747471) (lf 9298239969427482083368) (lf 7449747471) (lf 7449747471)) (node (lf 16175145189) (lf 8855401042256591503444) (lf 16175145189) (lf 16175145189)) (node (lf 3260711) (lf 1071947978161569800) (lf 3260711) (lf 3260711)))) (node (node (node (lf 5033287691) (lf 3211625) (lf 140753326931980) (lf 5033287691)) (node (lf 1107989974220062870) (lf 1008923977362178134) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076770979996205891734) (lf 7527091332868290822190) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141303419363561) (lf 1130485979774369812) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 5972877321) (lf 1008893184392585246) (lf 8707601874500905631764) (lf 5972877321)) (node (lf 12819226783) (lf 7896017198347805163550) (lf 12819226783) (lf 12819226783)) (node (lf 16980353229) (lf 7822338320538517733428) (lf 16980353229) (lf 16980353229)) (node (lf 135805189939383) (lf 1130533261996294212) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 127005338443943) (lf 107214061174830) (lf 8560172045895129923620) (lf 127005338443943)) (node (lf 57729259970569) (lf 7379508369780556333096) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564517) (lf 1080976068271767616) (lf 7852564517) (lf 7852564517)) (node (lf 1157564759124345056) (lf 90162369511432) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 11142328850567594819598) (lf 117653516083264) (lf 9076861041537218084932) (lf 11142328850567594819598)) (node (lf 62128917192781) (lf 7527082324569524437036) (lf 62128917192781) (lf 62128917192781)) (node (lf 68727060930667) (lf 9372081028500401651824) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522875) (lf 1098987168514752520) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204357) (lf 3391821) (lf 140753326931976) (lf 1204357)) (node (lf 7717969971) (lf 963880277192015939) (lf 140753058463824) (lf 7717969971)) (node (lf 64327403610133) (lf 1008900880973955116) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104127590605) (lf 138003205521416) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10134659219) (lf 3211639) (lf 1098968476816801806) (lf 10134659219)) (node (lf 1564861) (lf 1144046257687216240) (lf 1564861) (lf 1564861)) (node (lf 14564384969) (lf 9371846805035894243374) (lf 14564384969) (lf 14564384969)) (node (lf 9224480056519836713138) (lf 1130512368188047382) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12819095703) (lf 918826688060915747) (lf 1107966880113098772) (lf 12819095703)) (node (lf 117111747322053) (lf 7527172388865490616350) (lf 117111747322053) (lf 117111747322053)) (node (lf 12986944728738600517712) (lf 9372080995515052818484) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1007731) (lf 127553751547984) (lf 1007731) (lf 1007731))) (node (node (lf 7046766629) (lf 918833290969448500) (lf 8781695104366632828964) (lf 7046766629)) (node (lf 876619) (lf 1080956277062369320) (lf 876619) (lf 876619)) (node (lf 7986798663) (lf 8855355999663247949896) (lf 7986798663) (lf 7986798663)) (node (lf 3178765) (lf 1098959680723648520) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630585349) (lf 3391829) (lf 882786895388639244) (lf 4630585349)) (node (lf 99517816152213) (lf 1008918477656555596) (lf 1153052362329145452) (lf 99517816152213)) (node (lf 9003002018649834406084) (lf 9371864818334892130348) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523735087) (lf 138001863180300) (lf 8523735087) (lf 8523735087))) (node (node (lf 116558232961156) (lf 3383707) (lf 1071965570347876366) (lf 116558232961156)) (node (lf 4362575925) (lf 9297915704756752678942) (lf 4362575925) (lf 4362575925)) (node (lf 2056413) (lf 8855446057362144362542) (lf 2056413) (lf 2056413)) (node (lf 16443547861) (lf 1130522264732368932) (lf 16443547861) (lf 16443547861))) (node (node (lf 88253503491431971867082756) (lf 819749701120606252) (lf 891795194960723990) (lf 88253503491431971867082756)) (node (lf 5839052807) (lf 9371909846634584522782) (lf 5839052807) (lf 5839052807)) (node (lf 843843) (lf 7822338321638029361206) (lf 843843) (lf 843843)) (node (lf 9445872513900345000124) (lf 1130534362850115672) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11745452171) (lf 1144013272338382900) (lf 8560262118987189125158) (lf 11745452171)) (node (lf 130305886871749) (lf 7896161319033439420456) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129454227497) (lf 9298113888429124780108) (lf 62129454227497) (lf 62129454227497)) (node (lf 3473695) (lf 1044925280483049480) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2617368583) (lf 3318163) (lf 108857020432396) (lf 2617368583)) (node (lf 7986405399) (lf 1008922877850550356) (lf 7986405399) (lf 7986405399)) (node (lf 103367511432038939215151126) (lf 6715425586424339398702) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129856946257) (lf 10402529294) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118208171532423) (lf 86865915412510) (lf 6051207677487115059220) (lf 118208171532423)) (node (lf 4362592303) (lf 7527055295275178770462) (lf 4362592303) (lf 4362592303)) (node (lf 794717) (lf 963869282075672628) (lf 794717) (lf 794717)) (node (lf 16577880247) (lf 1130534359494672422) (lf 16577880247) (lf 16577880247))) (node (node (lf 1368103) (lf 1080958479508570156) (lf 1153051257046138902) (lf 1368103)) (node (lf 40136939708425) (lf 6715398561528040243240) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990851) (lf 9372026953419035902006) (lf 1990851) (lf 1990851)) (node (lf 9445881521099197104318) (lf 1108015258960576620) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 130304812884133) (lf 1144014371850010678) (lf 1044942872669454404) (lf 130304812884133)) (node (lf 12322920488879407054918) (lf 6715398563727063498796) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16175145129) (lf 9371954912317672259668) (lf 16175145129) (lf 16175145129)) (node (lf 3375405) (lf 891820483057057800) (lf 3375405) (lf 3375405)))) (node (node (node (lf 3020005381) (lf 3457387) (lf 81369229328398) (lf 3020005381)) (node (lf 450613) (lf 1135024764781297750) (lf 450613) (lf 450613)) (node (lf 53332287348821) (lf 8855256906177794457646) (lf 53332287348821) (lf 53332287348821)) (node (lf 16175177961) (lf 1130512368053829652) (lf 16175177961) (lf 16175177961))) (node (node (lf 729109) (lf 1134996726899245086) (lf 7305658332095684329492) (lf 729109)) (node (lf 175926223028284) (lf 9371756724247253647390) (lf 175926223028284) (lf 175926223028284)) (node (lf 794719) (lf 9298077846437966217268) (lf 794719) (lf 794719)) (node (lf 16577896665) (lf 140754334285892) (lf 16577896665) (lf 16577896665))) (node (node (lf 127005875364007) (lf 1008901984982138926) (lf 8560181053094384680996) (lf 127005875364007)) (node (lf 57730333745161) (lf 8264952085320225423400) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638241477) (lf 1008922871206674496) (lf 15638241477) (lf 15638241477)) (node (lf 3219847) (lf 5368823816) (lf 3219847) (lf 3219847))) (node (node (lf 16040583343) (lf 123151745310784) (lf 1071965570347958342) (lf 16040583343)) (node (lf 5839167571) (lf 8855247897879028072492) (lf 5839167571) (lf 5839167571)) (node (lf 68727060930661) (lf 16844439560) (lf 68727060930661) (lf 68727060930661)) (node (lf 3473729) (lf 127550328799240) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204359) (lf 3359055) (lf 1108019656671526920) (lf 1204359)) (node (lf 16308936883) (lf 1080973872671359048) (lf 140753461166160) (lf 16308936883)) (node (lf 102762974708232082422267924) (lf 7527172396562072010796) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 9298240007368016167116) (lf 138004547862536) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14161207443) (lf 3342711) (lf 91264834125838) (lf 14161207443)) (node (lf 2056381) (lf 1144052852273938499) (lf 2056381) (lf 2056381)) (node (lf 15101272265) (lf 8855355985369596788782) (lf 15101272265) (lf 15101272265)) (node (lf 13724936101522781798452) (lf 1062934734277804054) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1835166) (lf 954870334661230632) (lf 1153040261795479572) (lf 1835166)) (node (lf 117111478853765) (lf 9298059819944828796958) (lf 117111478853765) (lf 117111478853765)) (node (lf 1585320401457315920) (lf 963870381587300406) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 2056435) (lf 138004547862608) (lf 2056435) (lf 2056435))) (node (node (lf 128104447402149) (lf 963869282075574307) (lf 1153052357497307172) (lf 128104447402149)) (node (lf 44535388921925) (lf 7822320299542938452008) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577798375) (lf 9371900862525073948744) (lf 16577798375) (lf 16577798375)) (node (lf 3244303) (lf 891795194289242120) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483200005) (lf 3408215) (lf 747687700647411724) (lf 2483200005)) (node (lf 134702859460757) (lf 1080976068271767619) (lf 1153055660998295662) (lf 134702859460757)) (node (lf 9003002017000365523092) (lf 9298113870836938735660) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192058031) (lf 138003205521420) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 116560313360516) (lf 3539327) (lf 127550328799246) (lf 116560313360516)) (node (lf 4094074925) (lf 774706001621647390) (lf 4094074925) (lf 4094074925)) (node (lf 2056415) (lf 9372080992216517935150) (lf 2056415) (lf 2056415)) (node (lf 139104664461493) (lf 1130537657895387172) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 88255274414894044026257412) (lf 107213926957100) (lf 1153030366324899862) (lf 88255274414894044026257412)) (node (lf 118210990497927) (lf 9372026940224896368670) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892581) (lf 9298077847537477845046) (lf 1892581) (lf 1892581)) (node (lf 14093884496544902529118) (lf 1062977065811017832) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1417261) (lf 107214598045750) (lf 1153040263003439142) (lf 1417261)) (node (lf 129756131049668) (lf 9371900844932887904296) (lf 129756131049668) (lf 129756131049668)) (node (lf 108807456308923179341512744) (lf 9298122895628379537484) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3195173) (lf 1107975676205760520) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4765048839) (lf 3490145) (lf 130849266335756) (lf 4765048839)) (node (lf 135801968418967) (lf 1080980471888609364) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804250415303) (lf 7822230230848925761582) (lf 135804250415303) (lf 135804250415303)) (node (lf 1657386792662171752) (lf 138004279394318) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 963857191810515078) (lf 918821190502998046) (lf 7969669061156398088212) (lf 963857191810515078)) (node (lf 4228309023) (lf 8855220868584682405918) (lf 4228309023) (lf 4228309023)) (node (lf 8389369933) (lf 1144013269854847028) (lf 8389369933) (lf 8389369933)) (node (lf 16577781975) (lf 891820488761327684) (lf 16577781975) (lf 16577781975))) (node (node (lf 30239724199943) (lf 1135014320024813612) (lf 7969741127546529169444) (lf 30239724199943)) (node (lf 57730333745223) (lf 7822203205952626606120) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315726437) (lf 963880277192015936) (lf 7315726437) (lf 7315726437)) (node (lf 141304359002337) (lf 140754334629998) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 61026049810471) (lf 109964249595968) (lf 140750642348100) (lf 61026049810471)) (node (lf 12322920488879004368910) (lf 7895990184446622285868) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 109412288176133265261412394) (lf 8855446079352376918102) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3457327) (lf 1062957271447273480) (lf 3457327) (lf 3457327)))) (node (node (node (lf 25840603750411) (lf 3375473) (lf 891795194289242126) (lf 25840603750411)) (node (lf 4362510377) (lf 1080987066810892384) (lf 4362510377) (lf 4362510377)) (node (lf 6510288983) (lf 918829986595995694) (lf 6510288983) (lf 6510288983)) (node (lf 1990771) (lf 1130522263658627092) (lf 1990771) (lf 1990771))) (node (node (lf 1269907) (lf 1144001175226966046) (lf 1153012774004375572) (lf 1269907)) (node (lf 614467) (lf 7822239229252087496734) (lf 614467) (lf 614467)) (node (lf 8523604055) (lf 8855392017465150701620) (lf 8523604055) (lf 8523604055)) (node (lf 17248985321) (lf 1130522267014070342) (lf 17248985321) (lf 17248985321))) (node (node (lf 8486322024707362447522) (lf 1135002771930857507) (lf 972867685371740196) (lf 8486322024707362447522)) (node (lf 119310502125765) (lf 819747495453573160) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906676901) (lf 1008923970718318656) (lf 15906676901) (lf 15906676901)) (node (lf 3326211) (lf 134148203331592) (lf 3326211) (lf 3326211))) (node (node (lf 16174669997) (lf 131954482479168) (lf 8781623065464292442182) (lf 16174669997)) (node (lf 16309199059) (lf 7379517379178834346028) (lf 16309199059) (lf 16309199059)) (node (lf 62129722466349) (lf 137998775795720) (lf 62129722466349) (lf 62129722466349)) (node (lf 3178821) (lf 17180524552) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597579) (lf 3211601) (lf 108856348885004) (lf 1597579)) (node (lf 8929043885775664726162) (lf 1135017070347386952) (lf 9076861052532334362712) (lf 8929043885775664726162)) (node (lf 134704738771155) (lf 8855337969871575646252) (lf 134704738771155) (lf 134704738771155)) (node (lf 9298226494919463764140) (lf 138005084798984) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 172037) (lf 3375485) (lf 1098969576328445966) (lf 172037)) (node (lf 2056383) (lf 6641584558137745408030) (lf 2056383) (lf 2056383)) (node (lf 761931) (lf 8265096203806836424750) (lf 761931) (lf 761931)) (node (lf 16980549875) (lf 1130538756467507222) (lf 16980549875) (lf 16980549875))) (node (node (lf 417827) (lf 1008913530189774888) (lf 9076861015148939018260) (lf 417827)) (node (lf 8412670172896167502018) (lf 8855355976573503766558) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 141302345474265) (lf 1144014369366474806) (lf 141302345474265) (lf 141302345474265)) (node (lf 14020088513050675347516) (lf 138005219033168) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1400875) (lf 1008905279020490804) (lf 8560181054193896308774) (lf 1400875)) (node (lf 59928551710733) (lf 9298059825442386935848) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040911047) (lf 9371909869724328706120) (lf 16040911047) (lf 16040911047)) (node (lf 3391773) (lf 1071939182068416520) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221666949) (lf 3539287) (lf 1062939679260966924) (lf 13221666949)) (node (lf 1098981675319574676) (lf 1135019269370642508) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 65426915254343) (lf 9298122878036193493036) (lf 65426915254343) (lf 65426915254343)) (node (lf 1144046262788374758) (lf 138004682096652) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 3691241495) (lf 878296495940796446) (lf 1044953867785797646) (lf 3691241495)) (node (lf 8389107757) (lf 7895981169550786134046) (lf 8389107757) (lf 8389107757)) (node (lf 1728667) (lf 7896026217641687826484) (lf 1728667) (lf 1728667)) (node (lf 2023543) (lf 1130511269750145062) (lf 2023543) (lf 2023543))) (node (node (lf 125906229469349) (lf 954857684640227372) (lf 1098960780235767830) (lf 125906229469349)) (node (lf 963880284776317062) (lf 7379472340983537303592) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1876131) (lf 9298113876334496874550) (lf 1876131) (lf 1876131)) (node (lf 115457101795695841518534718) (lf 1130537662458789992) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 11068532865973856059428) (lf 1008906378532118582) (lf 9076861025044543668262) (lf 11068532865973856059428)) (node (lf 5436432399) (lf 9371909852132142661672) (lf 5436432399) (lf 5436432399)) (node (lf 16175145191) (lf 9371954907919625748556) (lf 16175145191) (lf 16175145191)) (node (lf 3326245) (lf 91264834125832) (lf 3326245) (lf 3326245)))) (node (node (node (lf 108862792450183) (lf 3260771) (lf 140751984590860) (lf 108862792450183)) (node (lf 855784546461073558) (lf 1144030862041055299) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 135804116066455) (lf 9297969756748374245422) (lf 135804116066455) (lf 135804116066455)) (node (lf 1657386792527921232) (lf 138005084798990) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1543675913) (lf 954870333990141982) (lf 7231862348601457147924) (lf 1543675913)) (node (lf 8523341855) (lf 810734798640676894) (lf 8523341855) (lf 8523341855)) (node (lf 15101305037) (lf 8265042163909842763828) (lf 15101305037) (lf 15101305037)) (node (lf 140204310421687) (lf 972885282054144068) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 88859811084653856798556166) (lf 810743601377476654) (lf 1153012775078117412) (lf 88859811084653856798556166)) (node (lf 57729796874309) (lf 9297942731852075089960) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852630117) (lf 1144024264971190336) (lf 7852630117) (lf 7852630117)) (node (lf 17249050865) (lf 939622408) (lf 17249050865) (lf 17249050865))) (node (node (lf 11142112669538808283150) (lf 116559171977280) (lf 1153040265016705092) (lf 11142112669538808283150)) (node (lf 6510223433) (lf 9371729710346070769708) (lf 6510223433) (lf 6510223433)) (node (lf 16040943819) (lf 9372081014206750490710) (lf 16040943819) (lf 16040943819)) (node (lf 3309875) (lf 972886377069330440) (lf 3309875) (lf 3309875)))) (node (node (node (lf 3154239495) (lf 3539313) (lf 140747554865166) (lf 3154239495)) (node (lf 516157) (lf 1135030259721961539) (lf 516157) (lf 516157)) (node (lf 5973385289) (lf 1080959575597252654) (lf 5973385289) (lf 5973385289)) (node (lf 7986896979) (lf 1130534358286712852) (lf 7986896979) (lf 7986896979))) (node (node (lf 156136825651212) (lf 783718705078321192) (lf 8707745989688981749780) (lf 156136825651212)) (node (lf 1663171) (lf 900806791725056030) (lf 1663171) (lf 1663171)) (node (lf 8523603999) (lf 8855401024664405458996) (lf 8523603999) (lf 8523603999)) (node (lf 1153056760913527000) (lf 1071965573368102982) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 1384489) (lf 1144009973803499566) (lf 1107975676206120996) (lf 1384489)) (node (lf 1044953874296258756) (lf 7896026211044618059816) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1892455) (lf 1080987063388209216) (lf 1892455) (lf 1892455)) (node (lf 3482023) (lf 747678904554258440) (lf 3482023) (lf 3482023))) (node (node (lf 1417385) (lf 139646432968739) (lf 1153049061244076102) (lf 1417385)) (node (lf 16309182611) (lf 8264961094718503436332) (lf 16309182611) (lf 16309182611)) (node (lf 139104396091627) (lf 137999849668616) (lf 139104396091627) (lf 139104396091627)) (node (lf 3293509) (lf 1098997064119549960) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 90119) (lf 3375433) (lf 140753058463752) (lf 90119)) (node (lf 1466419) (lf 918844288233209928) (lf 1062968266563715152) (lf 1466419)) (node (lf 64327135158293) (lf 918828887084367916) (lf 64327135158293) (lf 64327135158293)) (node (lf 132507057823949) (lf 10402529288) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5570207763) (lf 3309941) (lf 972867685371379726) (lf 5570207763)) (node (lf 1007679) (lf 1135039058432458864) (lf 1007679) (lf 1007679)) (node (lf 14564384981) (lf 8265042160611307880494) (lf 14564384981) (lf 14564384981)) (node (lf 16577880275) (lf 1130493676490096662) (lf 16577880275) (lf 16577880275))) (node (node (lf 1288081174635470870) (lf 900812295390167080) (lf 1044916484390387732) (lf 1288081174635470870)) (node (lf 97926681079912863791333380) (lf 1080950779504230430) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14967038111) (lf 9371954894725486215220) (lf 14967038111) (lf 14967038111)) (node (lf 140753864818904) (lf 140754334302278) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 7046766631) (lf 107214463828020) (lf 9002983975657512042532) (lf 7046766631)) (node (lf 127557845983428) (lf 954855485616947240) (lf 127557845983428) (lf 127557845983428)) (node (lf 7986864231) (lf 1144052852273938496) (lf 7986864231) (lf 7986864231)) (node (lf 3227913) (lf 1044916484389896200) (lf 3227913) (lf 3227913)))) (node (node (node (lf 872488965) (lf 3293523) (lf 675621309442588684) (lf 872488965)) (node (lf 7852171301) (lf 954875284275494988) (lf 9076861061328427384936) (lf 7852171301)) (node (lf 119311307415701) (lf 8265060173910305767468) (lf 119311307415701) (lf 119311307415701)) (node (lf 7584210991) (lf 137998641561612) (lf 7584210991) (lf 7584210991))) (node (node (lf 117110136283283) (lf 3506557) (lf 108857020432398) (lf 117110136283283)) (node (lf 2056347) (lf 7895963155152276619294) (lf 2056347) (lf 2056347)) (node (lf 1827037) (lf 8855401021365870575662) (lf 1827037) (lf 1827037)) (node (lf 16980549861) (lf 891802896575283236) (lf 16980549861) (lf 16980549861))) (node (node (lf 1351717) (lf 1144006675268616232) (lf 7305658333195195957270) (lf 1351717)) (node (lf 1630279) (lf 9298113863140357341214) (lf 1630279) (lf 1630279)) (node (lf 843877) (lf 8855337975369133785142) (lf 843877) (lf 843877)) (node (lf 139104664527037) (lf 1130531064315183192) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 11745468587) (lf 1135006073083625524) (lf 1044926379995037734) (lf 11745468587)) (node (lf 100344827939109294114947140) (lf 8855355982071061905448) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9076870068535266164902) (lf 9372081006510169096264) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359007) (lf 891802890870751240) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617319431) (lf 3473755) (lf 972885277557686284) (lf 2617319431)) (node (lf 7986405427) (lf 963886881576763476) (lf 7986405427) (lf 7986405427)) (node (lf 65426780905495) (lf 9298239971626505338924) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144045712696983726) (lf 138001863180302) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 118208171532435) (lf 819744752982736926) (lf 1108015258624950286) (lf 118208171532435)) (node (lf 138551150149804) (lf 6715398556030482104350) (lf 138551150149804) (lf 138551150149804)) (node (lf 6510321749) (lf 900818886352961588) (lf 6510321749) (lf 6510321749)) (node (lf 13798700558169410289718) (lf 1130531060959739942) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 8412490009117514285188) (lf 1008900880973979692) (lf 1153040261929697302) (lf 8412490009117514285188)) (node (lf 44535120453701) (lf 8855211866882985787432) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990891) (lf 9298167919530025418806) (lf 1990891) (lf 1990891)) (node (lf 9445881521099734106334) (lf 1099008061853302892) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12684992677) (lf 1135007172595253302) (lf 8560181070686570725444) (lf 12684992677)) (node (lf 5033746447) (lf 9372026945722454507560) (lf 5033746447) (lf 5033746447)) (node (lf 15638241481) (lf 9298122900026426048596) (lf 15638241481) (lf 15638241481)) (node (lf 3309863) (lf 1098969576328445960) (lf 3309863) (lf 3309863)))) (node (node (node (lf 111062084173963) (lf 3260777) (lf 140753461166092) (lf 111062084173963)) (node (lf 9076653868811560468630) (lf 1080981569252753494) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061472918) (lf 7822239238048180518958) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16175194345) (lf 1130493676355878932) (lf 16175194345) (lf 16175194345))) (node (node (lf 729111) (lf 1080953531370700830) (lf 8781388850795878055956) (lf 729111)) (node (lf 17114325167) (lf 8264952079822667284510) (lf 17114325167) (lf 17114325167)) (node (lf 1135030266232471756) (lf 7896125296833490157620) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 9372058511608756486326) (lf 1130534361507938372) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 100616656707719) (lf 900815587817930787) (lf 9002893903664964468772) (lf 100616656707719)) (node (lf 57730333810761) (lf 7527082322370501181480) (lf 57730333810761) (lf 57730333810761)) (node (lf 6778560549) (lf 1135019264605519936) (lf 6778560549) (lf 6778560549)) (node (lf 3162371) (lf 91262015356936) (lf 3162371) (lf 3162371))) (node (node (lf 11745452199) (lf 117660831105088) (lf 1153051260133146692) (lf 11745452199)) (node (lf 62128917192777) (lf 7822230229749414133804) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722712109) (lf 10401972232) (lf 62129722712109) (lf 62129722712109)) (node (lf 3350935) (lf 1107994367903711240) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3457357) (lf 1099009158747635720) (lf 1335429)) (node (lf 92487031301390908245950482) (lf 963880284506996808) (lf 1071986461069115472) (lf 92487031301390908245950482)) (node (lf 64327135043605) (lf 1080958476085624876) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104127590573) (lf 127553751547912) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12013707411) (lf 3252619) (lf 140748494503950) (lf 12013707411)) (node (lf 1548467) (lf 1144046255204073539) (lf 1548467) (lf 1548467)) (node (lf 123709622493385) (lf 7822338317239982850094) (lf 123709622493385) (lf 123709622493385)) (node (lf 2007157) (lf 137998776270870) (lf 2007157) (lf 2007157))) (node (node (lf 14966579351) (lf 918826693899681832) (lf 140747421122580) (lf 14966579351)) (node (lf 125907840344261) (lf 7896107270340352737310) (lf 125907840344261) (lf 125907840344261)) (node (lf 12986944728738600517712) (lf 900819985864589366) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1007723) (lf 138004279394384) (lf 1007723) (lf 1007723))) (node (node (lf 57727112224777) (lf 918841538447507508) (lf 1153049058962374692) (lf 57727112224777)) (node (lf 15772262603) (lf 1134999473396121640) (lf 15772262603) (lf 15772262603)) (node (lf 7986798631) (lf 9371864833728054919240) (lf 7986798631) (lf 7986798631)) (node (lf 3195149) (lf 1107966880112607240) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409392645) (lf 3424597) (lf 891794094777597964) (lf 1409392645)) (node (lf 134702322573477) (lf 1008918473160097859) (lf 9076897092324469669996) (lf 134702322573477)) (node (lf 8117540287063797563540) (lf 7896161321232462676012) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140203907735787) (lf 138001997414412) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 116560313360530) (lf 3408255) (lf 1107994367903711246) (lf 116560313360530)) (node (lf 4362575917) (lf 9371702681051725103134) (lf 4362575917) (lf 4362575917)) (node (lf 1810587) (lf 9298167915131978907694) (lf 1810587) (lf 1810587)) (node (lf 16443547829) (lf 1044925283906158628) (lf 16443547829) (lf 16443547829))) (node (node (lf 88255274414894044227608610) (lf 94562295316515) (lf 7969885235038023893014) (lf 88255274414894044227608610)) (node (lf 6912794631) (lf 8855446048566051340318) (lf 6912794631) (lf 6912794631)) (node (lf 876611) (lf 7896125297933001785398) (lf 876611) (lf 876611)) (node (lf 9445872513899808129212) (lf 1130537661385048152) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 15772016811) (lf 1144013269854871604) (lf 8781623047872106397734) (lf 15772016811)) (node (lf 130306960629957) (lf 8265096200508301541416) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129453998121) (lf 9371900864724097204300) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490079) (lf 1062939679260966920) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764852231) (lf 3375457) (lf 1044943972181000204) (lf 4764852231)) (node (lf 65424633258023) (lf 1080980466318344227) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038939215052822) (lf 810743594733699118) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 62129856913489) (lf 16844980238) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118209782210711) (lf 107212987432990) (lf 7231799298206673846292) (lf 118209782210711)) (node (lf 4362592287) (lf 7822203200455068467230) (lf 4362592287) (lf 4362592287)) (node (lf 6241820749) (lf 1008905279020466228) (lf 6241820749) (lf 6241820749)) (node (lf 17114783975) (lf 1130537658029604902) (lf 17114783975) (lf 17114783975))) (node (node (lf 30239724216359) (lf 1080971124496269356) (lf 7231871364596804927524) (lf 30239724216359)) (node (lf 48933703852103) (lf 783718698434543656) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990819) (lf 9372080996614564446262) (lf 1990819) (lf 1990819)) (node (lf 9408965512754617893054) (lf 1130538762238869612) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1062952877763674276) (lf 109955995140131) (lf 1062957271447371844) (lf 1062952877763674276)) (node (lf 12322848423588385046542) (lf 783720897457799212) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 15638012073) (lf 9298239993616737894484) (lf 15638012073) (lf 15638012073)) (node (lf 3391789) (lf 107757508788232) (lf 3391789) (lf 3391789)))) (node (node (node (lf 5167489029) (lf 3195245) (lf 972858889278226446) (lf 5167489029)) (node (lf 4362526761) (lf 1135024762163740739) (lf 4362526761) (lf 4362526761)) (node (lf 48934106603593) (lf 9297978763947629002798) (lf 48934106603593) (lf 48934106603593)) (node (lf 17248952557) (lf 85222083919892) (lf 17248952557) (lf 17248952557))) (node (node (lf 729097) (lf 1134993975838007326) (lf 7969741118750436147220) (lf 729097)) (node (lf 1597507) (lf 819741997895434270) (lf 1597507) (lf 1597507)) (node (lf 8523620447) (lf 9371864822732938641460) (lf 8523620447) (lf 8523620447)) (node (lf 17249001705) (lf 108862053679174) (lf 17249001705) (lf 17249001705))) (node (node (lf 127005338427527) (lf 1008901980485607470) (lf 8781541981979301953572) (lf 127005338427527)) (node (lf 99135164195684672269221896) (lf 8855247895680004816936) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241445) (lf 1080980466318344256) (lf 15638241445) (lf 15638241445)) (node (lf 3260675) (lf 118753161494536) (lf 3260675) (lf 3260675))) (node (node (lf 1071961176664260774) (lf 123158389325888) (lf 140750776565830) (lf 1071961176664260774)) (node (lf 7718232147) (lf 9297969755648862617644) (lf 7718232147) (lf 7718232147)) (node (lf 62129722662957) (lf 85222083428360) (lf 62129722662957) (lf 62129722662957)) (node (lf 3506497) (lf 129749620490248) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335431) (lf 3408207) (lf 140753863868424) (lf 1335431)) (node (lf 12282388627) (lf 1080973869248479299) (lf 1108019656671526992) (lf 12282388627)) (node (lf 102762974726246480931749908) (lf 7822320301741961707564) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9298240007368016167084) (lf 130852286480392) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7748434236364146507923) (lf 3449251) (lf 972868784883023886) (lf 7748434236364146507923)) (node (lf 1564851) (lf 1144052856904466556) (lf 1564851) (lf 1564851)) (node (lf 1008925627905638600) (lf 9298077843139431333934) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 13724936101522781667380) (lf 1130533258909286422) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 303139) (lf 963877533915988008) (lf 8707908119275567382548) (lf 303139)) (node (lf 125908377247941) (lf 9371846796239801221150) (lf 125908377247941) (lf 125908377247941)) (node (lf 1585320401323098192) (lf 1008906378532094006) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 2056427) (lf 130852286480464) (lf 2056427) (lf 2056427))) (node (node (lf 15637749927) (lf 963869287243235380) (lf 7305793449980110340134) (lf 15637749927)) (node (lf 44535388921869) (lf 7896107275837910876200) (lf 44535388921869) (lf 44535388921869)) (node (lf 15638257863) (lf 8265105225299742343240) (lf 15638257863) (lf 15638257863)) (node (lf 3424531) (lf 82468740972552) (lf 3424531) (lf 3424531)))) (node (node (node (lf 4630683653) (lf 3424599) (lf 882795691481792524) (lf 4630683653)) (node (lf 134702322458773) (lf 1080976073842098252) (lf 1153056760509939822) (lf 134702322458773)) (node (lf 9003002018649834291348) (lf 9371900847131911159852) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140203907735727) (lf 138004279394316) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1237015) (lf 116561319460899) (lf 130849266335758) (lf 1237015)) (node (lf 499765) (lf 7379472335485979164702) (lf 499765) (lf 499765)) (node (lf 1826971) (lf 819754092523339828) (lf 1826971) (lf 1826971)) (node (lf 139104664330421) (lf 1130538757407031332) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 99517413531813) (lf 900814488306286627) (lf 972859988790345750) (lf 99517413531813)) (node (lf 127007083520135) (lf 9372080983420424912926) (lf 127007083520135) (lf 127007083520135)) (node (lf 1925349) (lf 9371864823832450269238) (lf 1925349) (lf 1925349)) (node (lf 14093884496544902529086) (lf 1130533264412213352) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 59926403964941) (lf 918834384642531382) (lf 8707908129171172032550) (lf 59926403964941)) (node (lf 129757137707210) (lf 8265105207707556298792) (lf 129757137707210) (lf 129757137707210)) (node (lf 13282128667113555558440) (lf 9371909871923351961676) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3227941) (lf 140748494503944) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208417415) (lf 3514795) (lf 17180524556) (lf 11208417415)) (node (lf 105015642742935) (lf 1135023662652096579) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441649815) (lf 7896017207143898185774) (lf 119311441649815) (lf 119311441649815)) (node (lf 13577312605488510992464) (lf 129752774836238) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 963870386419851410) (lf 918841536971112478) (lf 8559964871516177481748) (lf 963870386419851410)) (node (lf 8523341879) (lf 9297942726354516951070) (lf 8523341879) (lf 8523341879)) (node (lf 761933) (lf 7527172400960118521908) (lf 761933) (lf 761933)) (node (lf 16577781943) (lf 1130512371275055172) (lf 16577781943) (lf 16577781943))) (node (node (lf 56628540203047) (lf 1144008874291871788) (lf 8560036937906308562980) (lf 56628540203047)) (node (lf 48933166964745) (lf 7895990182247599030312) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852597349) (lf 1008916274136809536) (lf 7852597349) (lf 7852597349)) (node (lf 17249067249) (lf 1130538762775740532) (lf 17249067249) (lf 17249067249))) (node (node (lf 34637770711055) (lf 112155286831139) (lf 8560262135479863541828) (lf 34637770711055)) (node (lf 5436448841) (lf 8264925065921484406828) (lf 5436448841) (lf 5436448841)) (node (lf 16040960235) (lf 9298167937122211463254) (lf 16040960235) (lf 16040960235)) (node (lf 3506479) (lf 1098986069003108360) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2080497675) (lf 3408241) (lf 82468740972558) (lf 2080497675)) (node (lf 532533) (lf 1080987063388209219) (lf 532533) (lf 532533)) (node (lf 5973401673) (lf 954858784151830574) (lf 5973401673) (lf 5973401673)) (node (lf 7986913395) (lf 1130531059751780372) (lf 7986913395) (lf 7986913395))) (node (node (lf 1269899) (lf 1144021518340046878) (lf 7305793440084505690132) (lf 1269899)) (node (lf 680003) (lf 8855256897381701435422) (lf 680003) (lf 680003)) (node (lf 6376054815) (lf 9298113875234985246772) (lf 6376054815) (lf 6376054815)) (node (lf 17248985305) (lf 1130531063107223622) (lf 17248985305) (lf 17248985305))) (node (node (lf 8486285992611741450374) (lf 1135002774548742190) (lf 1044925280483409956) (lf 8486285992611741450374)) (node (lf 128106595147973) (lf 7379517376979811090472) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547845) (lf 1080981565829988416) (lf 16443547845) (lf 16443547845)) (node (lf 3350935) (lf 17179983880) (lf 3350935) (lf 3350935))) (node (node (lf 1433769) (lf 138549404860480) (lf 1153040265150922822) (lf 1433769)) (node (lf 14295916691) (lf 7527091331768779194412) (lf 14295916691) (lf 14295916691)) (node (lf 68726792429645) (lf 90170355646472) (lf 68726792429645) (lf 68726792429645)) (node (lf 3195205) (lf 1044953867785797640) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335443) (lf 3244369) (lf 5368823820) (lf 1335443)) (node (lf 1482805) (lf 1144024267454660680) (lf 1153051261475323992) (lf 1482805)) (node (lf 119311307530389) (lf 9298059827641410191404) (lf 119311307530389) (lf 119311307530389)) (node (lf 9298240007367613317292) (lf 135250333057032) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 434197) (lf 3391869) (lf 140748628738062) (lf 434197)) (node (lf 1466539) (lf 6715371534432717832222) (lf 1466539) (lf 1466539)) (node (lf 778323) (lf 8855392014166615818286) (lf 778323) (lf 778323)) (node (lf 16443662549) (lf 140754333909014) (lf 16443662549) (lf 16443662549))) (node (node (lf 1351843) (lf 1080956280485314600) (lf 9076870022348193775636) (lf 1351843)) (node (lf 7822338331541218279556) (lf 9298077834343338311710) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101305049) (lf 7527172402059630149686) (lf 15101305049) (lf 15101305049)) (node (lf 14020088513050675216444) (lf 17181139024) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 3154485291) (lf 1008913530995081268) (lf 8781541983078813581350) (lf 3154485291)) (node (lf 59928820162629) (lf 9371846801737359360040) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911015) (lf 8855446071655795523656) (lf 16040911015) (lf 16040911015)) (node (lf 3440925) (lf 1098960780235292680) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221798021) (lf 3277145) (lf 1071946878649925644) (lf 13221798021)) (node (lf 1098977826827436180) (lf 1144026466477916236) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 48934106488855) (lf 9371909854331165917228) (lf 48934106488855) (lf 48934106488855)) (node (lf 9372026984762366017710) (lf 138005084798988) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5838725143) (lf 783715955963707422) (lf 1071975465952673806) (lf 5838725143)) (node (lf 1024061) (lf 8264916051025648255006) (lf 1024061) (lf 1024061)) (node (lf 2056395) (lf 8264961099116549947444) (lf 2056395) (lf 2056395)) (node (lf 69826975260759) (lf 1130512369261789222) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 99517413499013) (lf 954870334929666092) (lf 140747555340310) (lf 99517413499013)) (node (lf 1035937878814244998) (lf 7527046293573482151976) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1925351) (lf 9371900852629469298742) (lf 1925351) (lf 1925351)) (node (lf 141304358953199) (lf 1130538761970434152) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 11068532865973856059404) (lf 1008913531129298998) (lf 1153051258119880742) (lf 11068532865973856059404)) (node (lf 7449747527) (lf 8855446054063609479208) (lf 7449747527) (lf 7449747527)) (node (lf 132506789404873) (lf 9298239989218691383372) (lf 132506789404873) (lf 132506789404873)) (node (lf 3162407) (lf 972868784883023880) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4899282953) (lf 3309923) (lf 1071984262045827084) (lf 4899282953)) (node (lf 1107989974220161190) (lf 1144030866671910996) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9076798002144061571270) (lf 9371756733043346669614) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132507192107241) (lf 17181138958) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 188437) (lf 963857187447791646) (lf 7305649324896429572116) (lf 188437)) (node (lf 12819292335) (lf 7379508364282998194206) (lf 12819292335) (lf 12819292335)) (node (lf 16980386013) (lf 8855337974269622157364) (lf 16980386013) (lf 16980386013)) (node (lf 135805995245751) (lf 1130522266879852612) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 88859811120682653817520134) (lf 95661806960675) (lf 7305793448880598712356) (lf 88859811120682653817520134)) (node (lf 44535120437257) (lf 9371729708147047514152) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693637) (lf 954875276826345536) (lf 7315693637) (lf 7315693637)) (node (lf 17249050849) (lf 81365202731016) (lf 17249050849) (lf 17249050849))) (node (node (lf 11142328850567594852390) (lf 116553870237760) (lf 1153049061109858372) (lf 11142328850567594852390)) (node (lf 7583965257) (lf 6715425585324827770924) (lf 7583965257) (lf 7583965257)) (node (lf 16040943787) (lf 9298240000213807661152) (lf 16040943787) (lf 16040943787)) (node (lf 3359035) (lf 1044943972181000200) (lf 3359035) (lf 3359035)))) (node (node (node (lf 3154370575) (lf 3178869) (lf 747687700647411726) (lf 3154370575)) (node (lf 499755) (lf 1135030264486920288) (lf 499755) (lf 499755)) (node (lf 6510288969) (lf 1135002771931004974) (lf 6510288969) (lf 6510288969)) (node (lf 7986896947) (lf 1130537656821645332) (lf 7986896947) (lf 7986896947))) (node (node (lf 1279072875734794252) (lf 810740302842593320) (lf 1153029266679037972) (lf 1279072875734794252)) (node (lf 1728707) (lf 918821190502973470) (lf 1728707) (lf 1728707)) (node (lf 15101321431) (lf 9298122882434240004148) (lf 15101321431) (lf 15101321431)) (node (lf 140753999134952) (lf 1130534361642156102) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 2751782949) (lf 1144009971319988270) (lf 140748494864420) (lf 2751782949)) (node (lf 118760746303684) (lf 8264961092519480180776) (lf 118760746303684) (lf 118760746303684)) (node (lf 7449944167) (lf 1135030259721961536) (lf 7449944167) (lf 7449944167)) (node (lf 3514795) (lf 882786895388639240) (lf 3514795) (lf 3514795))) (node (node (lf 16174653609) (lf 139648916504640) (lf 9076861042636729712710) (lf 16174653609)) (node (lf 8929188018558074372242) (lf 8855256905078282829868) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104127639757) (lf 107762541953032) (lf 139104127639757) (lf 139104127639757)) (node (lf 3342661) (lf 1108004263508508680) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408201) (lf 1071986461069115400) (lf 77978150488493595035746308)) (node (lf 3691421747) (lf 954873077803057219) (lf 1071975465952673872) (lf 3691421747)) (node (lf 64327403610181) (lf 954857684640202796) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104396091597) (lf 16844980232) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5570224147) (lf 3342709) (lf 1044925280483049486) (lf 5570224147)) (node (lf 417835) (lf 1135039055815114819) (lf 417835) (lf 417835)) (node (lf 123709622509769) (lf 8855337970971087274030) (lf 123709622509769) (lf 123709622509769)) (node (lf 16577880243) (lf 1130494776001740822) (lf 16577880243) (lf 16577880243))) (node (node (lf 1288081174635470862) (lf 900812289283219496) (lf 1062930883168305172) (lf 1288081174635470862)) (node (lf 97926681115941660810297348) (lf 1134993975837982750) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 17114587295) (lf 9298239976024551850036) (lf 17114587295) (lf 17114587295)) (node (lf 1024123) (lf 118757658394704) (lf 1024123) (lf 1024123))) (node (node (lf 57727112241161) (lf 900818892459933748) (lf 1153040262869221412) (lf 57727112241161)) (node (lf 1663051) (lf 963862685005905960) (lf 1663051) (lf 1663051)) (node (lf 7449927751) (lf 7822338331533634011208) (lf 7449927751) (lf 7449927751)) (node (lf 3293449) (lf 1062930883167813640) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409359877) (lf 3342675) (lf 738671705165299724) (lf 1409359877)) (node (lf 7852171285) (lf 963882476215304259) (lf 1153052362060709992) (lf 7852171285)) (node (lf 134704738771093) (lf 8855355984270085161004) (lf 134704738771093) (lf 134704738771093)) (node (lf 8523735147) (lf 90170355646476) (lf 8523735147) (lf 8523735147))) (node (node (lf 117110136283269) (lf 3539325) (lf 972886377069330446) (lf 117110136283269)) (node (lf 9224227824150015983770) (lf 8264898036627138740254) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810643) (lf 9298122879135705120814) (lf 1810643) (lf 1810643)) (node (lf 16980549845) (lf 1130512369127571492) (lf 16980549845) (lf 16980549845))) (node (node (lf 29140078370853) (lf 783720896249823267) (lf 7969876227838769135638) (lf 29140078370853)) (node (lf 5839069255) (lf 9371900839435329765406) (lf 5839069255) (lf 5839069255)) (node (lf 942181) (lf 9298059833138968330294) (lf 942181) (lf 942181)) (node (lf 9445872513900345131228) (lf 1062968269717995608) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 11611234443) (lf 1135006070465912884) (lf 1071947978161913894) (lf 11611234443)) (node (lf 100344827939109294114947084) (lf 9298077839840896450600) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1908841) (lf 7896161338824648720460) (lf 1908841) (lf 1908841)) (node (lf 3408159) (lf 90165322481672) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764803079) (lf 3490139) (lf 1044942872669356044) (lf 4764803079)) (node (lf 3691307031) (lf 1008922875703066708) (lf 3691307031) (lf 3691307031)) (node (lf 103367511432038939215151174) (lf 9372026947921477763116) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1974385) (lf 108862053597198) (lf 1974385) (lf 1974385))) (node (node (lf 118209782145171) (lf 819741998096760862) (lf 1108016358136594446) (lf 118209782145171)) (node (lf 1564735) (lf 783713200876404766) (lf 1564735) (lf 1564735)) (node (lf 6510321741) (lf 918833285130879028) (lf 6510321741) (lf 6510321741)) (node (lf 17114783987) (lf 1062940781927301158) (lf 17114783987) (lf 17114783987))) (node (node (lf 8412526037914533249156) (lf 1008913530458210348) (lf 1153049058022850582) (lf 8412526037914533249156)) (node (lf 48933166964805) (lf 9297933724652820332584) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925315) (lf 9371954895824997842998) (lf 1925315) (lf 1925315)) (node (lf 9445881521099734106302) (lf 1130537662727225452) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 15906218149) (lf 1135007169977540662) (lf 1153030369411907652) (lf 15906218149)) (node (lf 7449698319) (lf 9372080988917983051816) (lf 7449698319) (lf 7449698319)) (node (lf 15638241449) (lf 9371909876321398472788) (lf 15638241449) (lf 15638241449)) (node (lf 3326247) (lf 1107976775717404680) (lf 3326247) (lf 3326247)))) (node (node (node (lf 3020005387) (lf 3309929) (lf 738671705165299726) (lf 3020005387)) (node (lf 4362526773) (lf 1080981565829988419) (lf 4362526773) (lf 4362526773)) (node (lf 9076798001593970114710) (lf 7896026214343152943150) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248952559) (lf 1130494775867523092) (lf 17248952559) (lf 17248952559))) (node (node (lf 172041) (lf 1080950779504255006) (lf 1153011674492731412) (lf 172041)) (node (lf 17114325151) (lf 8855247890182446678046) (lf 17114325151) (lf 17114325151)) (node (lf 1826911) (lf 8265060178308352278580) (lf 1826911) (lf 1826911)) (node (lf 17249001717) (lf 1130538759554515012) (lf 17249001717) (lf 17249001717))) (node (node (lf 127005875314855) (lf 900827139535339566) (lf 1153029267752779812) (lf 127005875314855)) (node (lf 48933703852041) (lf 7822230227550390878248) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906709733) (lf 1144026463994478656) (lf 15906709733) (lf 15906709733)) (node (lf 3187075) (lf 107756703039496) (lf 3187075) (lf 3187075))) (node (node (lf 12819226791) (lf 123151745286179) (lf 972886377069412422) (lf 12819226791)) (node (lf 12396716473473078755400) (lf 7896017206044386557996) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 68726792478797) (lf 16844423176) (lf 68726792478797) (lf 68726792478797)) (node (lf 3375425) (lf 140750776483848) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597573) (lf 3490125) (lf 1108016358136594440) (lf 1597573)) (node (lf 12282405043) (lf 1008916274136809539) (lf 1108015258624950352) (lf 12282405043)) (node (lf 102762089264516544363790356) (lf 1135001672419377196) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 130307497500845) (lf 138004279394312) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14161191059) (lf 3277175) (lf 882796790993436686) (lf 14161191059)) (node (lf 1548459) (lf 1144046259834699888) (lf 1548459) (lf 1548459)) (node (lf 15101272277) (lf 7896125293534955274286) (lf 15101272277) (lf 15101272277)) (node (lf 68727329169461) (lf 1130522263792844822) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 999903581552459926) (lf 918841537642201128) (lf 8707836061681529323540) (lf 999903581552459926)) (node (lf 112713432342661) (lf 8265042151815214858270) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585320401457348696) (lf 918834384642506806) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2072827) (lf 129752774836304) (lf 2072827) (lf 2072827))) (node (node (lf 7046766601) (lf 954862087988478004) (lf 9076861023945032040484) (lf 7046766601)) (node (lf 13758980235) (lf 1144006672785080360) (lf 13758980235) (lf 13758980235)) (node (lf 6912794663) (lf 8265096218100487585864) (lf 6912794663) (lf 6912794663)) (node (lf 3244301) (lf 140747420631048) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483134469) (lf 3539285) (lf 81369229328396) (lf 2483134469)) (node (lf 103915996881045) (lf 1008918479804039244) (lf 1153055660864077932) (lf 103915996881045)) (node (lf 9003002018649834406036) (lf 8265096202707324796972) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192090799) (lf 16844980236) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 954862087049461892) (lf 3473791) (lf 140750776483854) (lf 954862087049461892)) (node (lf 532541) (lf 6641602572536254922782) (lf 532541) (lf 532541)) (node (lf 1827027) (lf 9371954891426951331886) (lf 1827027) (lf 1827027)) (node (lf 16443416757) (lf 1130531060825522212) (lf 16443416757) (lf 16443416757))) (node (node (lf 88255274378863047984037892) (lf 94568939257900) (lf 8560181045397803286550) (lf 88255274378863047984037892)) (node (lf 98531217821732469624815622) (lf 9298167906335885885470) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 942147) (lf 8265060179407863906358) (lf 942147) (lf 942147)) (node (lf 9335178535360133824700) (lf 1130538760896692312) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15771984011) (lf 100066497396790) (lf 9002983976757023670310) (lf 15771984011)) (node (lf 1062970472097464516) (lf 8855392010868080934952) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13282160193960349040712) (lf 8265105227498765598796) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3522847) (lf 1071946878649925640) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617434119) (lf 3408225) (lf 1098987168514752524) (lf 2617434119)) (node (lf 65424633159703) (lf 1080980469741125716) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038389123694614) (lf 7379508373079091216430) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 62129722695761) (lf 138003205521422) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118209782145159) (lf 900806791725080606) (lf 7305586274501646270484) (lf 118209782145159)) (node (lf 8523358271) (lf 7895990176750040891422) (lf 8523358271) (lf 8523358271)) (node (lf 8389369941) (lf 1080962874132135988) (lf 8389369941) (lf 8389369941)) (node (lf 17114783959) (lf 1130538757541249062) (lf 17114783959) (lf 17114783959))) (node (node (lf 25841275035655) (lf 1135001675037114412) (lf 7305658340891777351716) (lf 25841275035655)) (node (lf 57729796874311) (lf 7379481348182792060968) (lf 57729796874311) (lf 57729796874311)) (node (lf 8929278100447367282850) (lf 918844280247222336) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249067261) (lf 1130537662861443182) (lf 17249067261) (lf 17249067261))) (node (node (lf 1433647) (lf 109962102112320) (lf 1071964470836330564) (lf 1433647)) (node (lf 12322920488879407054862) (lf 7527055302971760164908) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 8855486620552901755048) (lf 9372026969911710318676) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3457325) (lf 972885277557686280) (lf 3457325) (lf 3457325)))) (node (node (node (lf 5167751181) (lf 3244397) (lf 1044916484389896206) (lf 5167751181)) (node (lf 532535) (lf 1144031964036055126) (lf 532535) (lf 532535)) (node (lf 5973401685) (lf 9371765740242601426990) (lf 5973401685) (lf 5973401685)) (node (lf 17248952553) (lf 137998642053140) (lf 17248952553) (lf 17248952553))) (node (node (lf 1261056275651919880) (lf 1135014319085289502) (lf 9002758786880050085908) (lf 1261056275651919880)) (node (lf 565315) (lf 7379517371482252951582) (lf 565315) (lf 565315)) (node (lf 6510338079) (lf 7896161325630509187124) (lf 6510338079) (lf 6510338079)) (node (lf 17249001689) (lf 138001997496390) (lf 17249001689) (lf 17249001689))) (node (node (lf 127005875298439) (lf 1080959575597105187) (lf 9002902910864219226148) (lf 127005875298439)) (node (lf 99135754491495030974873608) (lf 9297969753449839362088) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16443613413) (lf 1135023662652096576) (lf 16443613413) (lf 16443613413)) (node (lf 3293443) (lf 127550328258568) (lf 3293443) (lf 3293443))) (node (node (lf 11745468585) (lf 131952334995520) (lf 8560262136579375169606) (lf 11745468585)) (node (lf 102158438002440724053245970) (lf 9371756731943835041836) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727060930637) (lf 137998641561608) (lf 68727060930637) (lf 68727060930637)) (node (lf 3522881) (lf 130849266335752) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597575) (lf 3457359) (lf 81365202747404) (lf 1597575)) (node (lf 16308953267) (lf 1080973874818842696) (lf 8781695132953935151192) (lf 16308953267)) (node (lf 102762974726248130400518164) (lf 7896107278036934131756) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8855504637150434525356) (lf 138004682096648) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1220629) (lf 3187075) (lf 1044926379994693646) (lf 1220629)) (node (lf 1564843) (lf 6346436652957855711262) (lf 1564843) (lf 1564843)) (node (lf 778333) (lf 9371864819434403758126) (lf 778333) (lf 778333)) (node (lf 13724904574675183108148) (lf 1130534358420930582) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 319523) (lf 1008898686447255592) (lf 8781695095570539806740) (lf 319523)) (node (lf 117111747289221) (lf 7822338308443889827870) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101321433) (lf 1080963973643763766) (lf 15101321433) (lf 15101321433)) (node (lf 2072701) (lf 138004682096720) (lf 2072701) (lf 2072701))) (node (node (lf 15637749925) (lf 963869282075697204) (lf 7969876236634862157862) (lf 15637749925)) (node (lf 59928551710789) (lf 8265042157312772997160) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638257831) (lf 8855401035659521736776) (lf 15638257831) (lf 15638257831)) (node (lf 3424537) (lf 972859988789870600) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630814725) (lf 3473751) (lf 891802890870751244) (lf 4630814725)) (node (lf 846776247694688404) (lf 1135019267223158860) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1761367) (lf 8265105209906579554348) (lf 1761367) (lf 1761367)) (node (lf 140203773485231) (lf 129752774836236) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 2080563219) (lf 756694358199435294) (lf 135247849717774) (lf 2080563219)) (node (lf 8389107765) (lf 7527046288075924013086) (lf 8389107765) (lf 8389107765)) (node (lf 1728715) (lf 7379517383576880857140) (lf 1728715) (lf 1728715)) (node (lf 134705544077493) (lf 140748495478820) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 125905692598437) (lf 900827139401121836) (lf 1062931982679932950) (lf 125905692598437)) (node (lf 127008023044231) (lf 6641602578033813061672) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990885) (lf 7896161326730020814902) (lf 1990885) (lf 1990885)) (node (lf 14093884496544902398014) (lf 1071984265065775208) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 59926403915789) (lf 954863182198366262) (lf 8781695105466144456742) (lf 59926403915789)) (node (lf 1062970472097464516) (lf 8855401018067335692328) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13282160193960348811304) (lf 8855446073854818779212) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3260709) (lf 882796790993436680) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355901063) (lf 3539297) (lf 1062968266563715084) (lf 13355901063)) (node (lf 135802505322647) (lf 1135023667417153620) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804250415255) (lf 8264952088618760306734) (lf 135804250415255) (lf 135804250415255)) (node (lf 1657386792662171728) (lf 130852286480398) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 963870385950048390) (lf 954849988058570782) (lf 8707538824106122330132) (lf 963870385950048390)) (node (lf 4228243487) (lf 9371729702649489375262) (lf 4228243487) (lf 4228243487)) (node (lf 1024093) (lf 7822320306140008218676) (lf 1024093) (lf 1024093)) (node (lf 16577650871) (lf 107762542051396) (lf 16577650871) (lf 16577650871))) (node (node (lf 88858040197222780681601030) (lf 1144008871808360492) (lf 8707610890496253411364) (lf 88858040197222780681601030)) (node (lf 57729259986953) (lf 8264925063722461151272) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258181) (lf 1080973869248479296) (lf 7047258181) (lf 7047258181)) (node (lf 17249067233) (lf 140754334679156) (lf 17249067233) (lf 17249067233))) (node (node (lf 61027123585063) (lf 112155286855744) (lf 8707836088069808390212) (lf 61027123585063)) (node (lf 6510223437) (lf 8855220876281263800364) (lf 6510223437) (lf 6510223437)) (node (lf 15906726091) (lf 9298239994716249522262) (lf 15906726091) (lf 15906726091)) (node (lf 3522863) (lf 140750642249736) (lf 3522863) (lf 3522863)))) (node (node (node (lf 3154239499) (lf 3457393) (lf 972859988789870606) (lf 3154239499)) (node (lf 434217) (lf 1080987068958376032) (lf 434217) (lf 434217)) (node (lf 53332287332425) (lf 963865983540789294) (lf 53332287332425) (lf 53332287332425)) (node (lf 7852679251) (lf 1062934734143586324) (lf 7852679251) (lf 7852679251))) (node (node (lf 156136825323532) (lf 774711505823563816) (lf 882786896194338836) (lf 156136825323532)) (node (lf 1614019) (lf 9297978755151535980574) (lf 1614019) (lf 1614019)) (node (lf 1040479) (lf 9371900851529957670964) (lf 1040479) (lf 1040479)) (node (lf 16443580633) (lf 1062958374113345606) (lf 16443580633) (lf 16443580633))) (node (node (lf 8486322021408760414342) (lf 1135002771931029550) (lf 1071946878650286116) (lf 8486322021408760414342)) (node (lf 128107668906183) (lf 7527091329569755938856) (lf 128107668906183) (lf 128107668906183)) (node (lf 16443547813) (lf 1135024762163740736) (lf 16443547813) (lf 16443547813)) (node (lf 3416479) (lf 675621309442588680) (lf 3416479) (lf 3416479))) (node (node (lf 16174669993) (lf 138546787147840) (lf 8707908146763358076998) (lf 16174669993)) (node (lf 16309215443) (lf 7822239236948668891180) (lf 16309215443) (lf 16309215443)) (node (lf 68726792233005) (lf 137999715434504) (lf 68726792233005) (lf 68726792233005)) (node (lf 3227973) (lf 1062968266563715080) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597587) (lf 3293521) (lf 118753161494540) (lf 1597587)) (node (lf 64324987412517) (lf 1144024264971190339) (lf 1153052360986968152) (lf 64324987412517)) (node (lf 134705007239381) (lf 9371846803936382615596) (lf 134705007239381) (lf 134705007239381)) (node (lf 1957999) (lf 138005219033096) (lf 1957999) (lf 1957999))) (node (node (lf 696341) (lf 3416479) (lf 891820483057057806) (lf 696341)) (node (lf 1466523) (lf 756691603112132638) (lf 1466523) (lf 1466523)) (node (lf 778315) (lf 9298113871936450363438) (lf 778315) (lf 778315)) (node (lf 16443662517) (lf 747687708499165220) (lf 16443662517) (lf 16443662517))) (node (node (lf 1368227) (lf 1080971124227833896) (lf 1153055654958497812) (lf 1368227)) (node (lf 8412634141899923931268) (lf 9371864810638310735902) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17248821469) (lf 7822320307239519846454) (lf 17248821469) (lf 17248821469)) (node (lf 14020088513050138345532) (lf 17180876880) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 3154468875) (lf 1080962874132037667) (lf 9002902911963730853926) (lf 3154468875)) (node (lf 44535388872717) (lf 7822338313941447966760) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781959) (lf 9298167929425630068808) (lf 16577781959) (lf 16577781959)) (node (lf 3473693) (lf 140747554865160) (lf 3473693) (lf 3473693)))) (node (node (node (lf 107763146588293) (lf 3359067) (lf 882796790993436684) (lf 107763146588293)) (node (lf 9002857884217955877012) (lf 1144026463994478659) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254295) (lf 8855446056262632734764) (lf 65426915254295) (lf 65426915254295)) (node (lf 1080995317913796782) (lf 17181925388) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5838921751) (lf 783713201077731358) (lf 140751984590862) (lf 5838921751)) (node (lf 12685058221) (lf 8855211861385427648542) (lf 12685058221) (lf 12685058221)) (node (lf 1663131) (lf 8855256909476329340980) (lf 1663131) (lf 1663131)) (node (lf 69826975260727) (lf 137999850012710) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 125906229502117) (lf 963864884029186092) (lf 8560262110191096102934) (lf 125906229502117)) (node (lf 8486466154191170060422) (lf 7822194198753371848744) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990887) (lf 8855401025763917086774) (lf 1990887) (lf 1990887)) (node (lf 141304358953151) (lf 140754334580840) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 11611234469) (lf 1080963977066709046) (lf 1153052357631524902) (lf 11611234469)) (node (lf 5436399631) (lf 9298167911833444024360) (lf 5436399631) (lf 5436399631)) (node (lf 15638257865) (lf 9372026965513663807564) (lf 15638257865) (lf 15638257865)) (node (lf 3211559) (lf 1044926379994693640) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9740205152082650513412) (lf 3342691) (lf 1071986461069115404) (lf 9740205152082650513412)) (node (lf 1107989974220161174) (lf 1008923975214694486) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8191327264458147414166) (lf 819750793988456494) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303419363565) (lf 17181925390) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 5972877333) (lf 963877533244899358) (lf 738671708118220820) (lf 5972877333)) (node (lf 12819292319) (lf 7527082316872943042590) (lf 12819292319) (lf 12819292319)) (node (lf 14832804045) (lf 9298059832039456702516) (lf 14832804045) (lf 14832804045)) (node (lf 140204310323415) (lf 1130531062973005892) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 88859811120685952352403462) (lf 95668450885678) (lf 882795692287361060) (lf 88859811120685952352403462)) (node (lf 57730333745221) (lf 6715425583125804515368) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315693605) (lf 963882476215304256) (lf 7315693605) (lf 7315693605)) (node (lf 141304224686305) (lf 91262015340552) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 11142328842320922066958) (lf 116561319460928) (lf 8781713136357328388164) (lf 11142328842320922066958)) (node (lf 7584096337) (lf 810742495222071340) (lf 7584096337) (lf 7584096337)) (node (lf 9224444023324234301610) (lf 9372026976508780085344) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391803) (lf 1062958370958917640) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9961448981879698046982) (lf 3195253) (lf 882795691481792526) (lf 9961448981879698046982)) (node (lf 1007677) (lf 1144037461594194016) (lf 1007677) (lf 1007677)) (node (lf 12691792317210438565960) (lf 1144009971319963694) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16577896691) (lf 1130538756333289492) (lf 16577896691) (lf 16577896691))) (node (node (lf 1302559) (lf 92369916002344) (lf 891794095449096212) (lf 1302559)) (node (lf 1613893) (lf 954849988058808350) (lf 1613893) (lf 1613893)) (node (lf 17114603743) (lf 9371909858729212428340) (lf 17114603743) (lf 17114603743)) (node (lf 140753999134936) (lf 1130537660177088582) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 22542605918217) (lf 819754099167117364) (lf 8560262117887677497380) (lf 22542605918217)) (node (lf 127556839325892) (lf 8855256902879259574312) (lf 127556839325892) (lf 127556839325892)) (node (lf 7986815079) (lf 1144037459110920256) (lf 7986815079) (lf 7986815079)) (node (lf 3547567) (lf 891794094777597960) (lf 3547567) (lf 3547567))) (node (node (lf 1974445) (lf 139646432993344) (lf 1153051260267364422) (lf 1974445)) (node (lf 1744981) (lf 9297978762848117375020) (lf 1744981) (lf 1744981)) (node (lf 139104127639725) (lf 138001863180296) (lf 139104127639725) (lf 139104127639725)) (node (lf 3162439) (lf 140751984590856) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 1106053) (lf 3457353) (lf 1108015258624950280) (lf 1106053)) (node (lf 3691405331) (lf 954873085252239432) (lf 140751984590928) (lf 3691405331)) (node (lf 48933972254741) (lf 963864884029161516) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104396091565) (lf 118757658394632) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10109185075051545919507) (lf 3162487) (lf 1071946878649925646) (lf 10109185075051545919507)) (node (lf 11585104751533025017898) (lf 1135039060579942512) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 15101272279) (lf 9298059828740921819182) (lf 15101272279) (lf 15101272279)) (node (lf 16309182643) (lf 1130511268676403222) (lf 16309182643) (lf 16309182643))) (node (node (lf 10551960982613777367054) (lf 900827139132686376) (lf 1071938082557263892) (lf 10551960982613777367054)) (node (lf 97926681115943859833552900) (lf 1144001175226941470) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1843297) (lf 9372026952319524274228) (lf 1843297) (lf 1843297)) (node (lf 1040507) (lf 138003205521488) (lf 1040507) (lf 1040507))) (node (node (lf 2751766537) (lf 900827139937992756) (lf 8707908128071660404772) (lf 2751766537)) (node (lf 630859) (lf 1008898681950699560) (lf 630859) (lf 630859)) (node (lf 7449927719) (lf 7896125307828606435400) (lf 7449927719) (lf 7449927719)) (node (lf 3326217) (lf 1071938082556772360) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483101701) (lf 3375445) (lf 747678904554258444) (lf 2483101701)) (node (lf 64324987297813) (lf 963882483530252364) (lf 9076870070726705397868) (lf 64324987297813)) (node (lf 134704470204565) (lf 9298077842039919706156) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523735143) (lf 137999715434508) (lf 8523735143) (lf 8523735143))) (node (node (lf 98966046916740) (lf 3359103) (lf 1044943972181000206) (lf 98966046916740)) (node (lf 1548349) (lf 8855193846986918133790) (lf 1548349) (lf 1548349)) (node (lf 1810635) (lf 9371909855430677545006) (lf 1810635) (lf 1810635)) (node (lf 16980549813) (lf 972867689868099620) (lf 16980549813) (lf 16980549813))) (node (node (lf 24741763391493) (lf 783720904101576748) (lf 8707745990788493377558) (lf 24741763391493)) (node (lf 6912925767) (lf 9298122870339612098590) (lf 6912925767) (lf 6912925767)) (node (lf 827459) (lf 9371846809433940754486) (lf 827459) (lf 827459)) (node (lf 9445872513900345131196) (lf 1130533263338471512) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 15772000427) (lf 1135014320561684532) (lf 1098969576328790054) (lf 15772000427)) (node (lf 100344827939107644646129676) (lf 9371864816135868874792) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129454227529) (lf 8855392030659290234956) (lf 62129454227529) (lf 62129454227529)) (node (lf 3440927) (lf 972867685371379720) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1543626759) (lf 3539291) (lf 140750642249740) (lf 1543626759)) (node (lf 7986405415) (lf 1008922871206674499) (lf 7986405415) (lf 7986405415)) (node (lf 103366625961301253300994070) (lf 9372080991117006307372) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 62129856946281) (lf 138001997414414) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 100615985488007) (lf 89620801388574) (lf 140753461166094) (lf 100615985488007)) (node (lf 4362592311) (lf 7379481342685233922078) (lf 4362592311) (lf 4362592311)) (node (lf 8389402717) (lf 954862082686713908) (lf 8389402717) (lf 8389402717)) (node (lf 16577880279) (lf 1130533259983028262) (lf 16577880279) (lf 16577880279))) (node (node (lf 8412526040113556504708) (lf 1080958476085461027) (lf 9076861016248450646038) (lf 8412526040113556504708)) (node (lf 57729259987013) (lf 6641611585233067819048) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925283) (lf 9298239977124063477814) (lf 1925283) (lf 1925283)) (node (lf 9445881521099733975230) (lf 1108015261108060268) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15906349229) (lf 1135014320695902262) (lf 972885277557784644) (lf 15906349229)) (node (lf 7449665551) (lf 6641611587432091074604) (lf 7449665551) (lf 7449665551)) (node (lf 16175145161) (lf 9298167936022699835476) (lf 16175145161) (lf 16175145161)) (node (lf 3309867) (lf 140748628738056) (lf 3309867) (lf 3309867)))) (node (node (node (lf 5167489035) (lf 3342697) (lf 747678904554258446) (lf 5167489035)) (node (lf 3691421737) (lf 1080981571400237142) (lf 3691421737) (lf 3691421737)) (node (lf 1777753) (lf 8264961095818015064110) (lf 1777753) (lf 1777753)) (node (lf 141303419347177) (lf 882790749048438804) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5972860937) (lf 1080971123556745246) (lf 7231871355800711905300) (lf 5972860937)) (node (lf 1144019320927797406) (lf 9297969747952281223198) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 6510338135) (lf 8855355988668131672116) (lf 6510338135) (lf 6510338135)) (node (lf 16577896681) (lf 140750642962500) (lf 16577896681) (lf 16577896681))) (node (node (lf 100617059360903) (lf 963865983540813870) (lf 891802891542118436) (lf 100617059360903)) (node (lf 57729796874249) (lf 7896017203845363302440) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443580645) (lf 963886874261880896) (lf 16443580645) (lf 16443580645)) (node (lf 3195139) (lf 108856348885000) (lf 3195139) (lf 3195139))) (node (node (lf 16040452263) (lf 123156241842240) (lf 1044943972181082182) (lf 16040452263)) (node (lf 1728595) (lf 8264952087519248678956) (lf 1728595) (lf 1728595)) (node (lf 68726792478765) (lf 10401988616) (lf 68726792478765) (lf 68726792478765)) (node (lf 3408193) (lf 118753162035208) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138823) (lf 3539277) (lf 140753461166088) (lf 1138823)) (node (lf 12148170899) (lf 1008916280780783688) (lf 140753326932048) (lf 12148170899)) (node (lf 102762974726248130400632852) (lf 1144008871808335916) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104127393965) (lf 129752774836232) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12013723795) (lf 3309943) (lf 891803990382395406) (lf 12013723795)) (node (lf 1548443) (lf 1144052854756982908) (lf 1548443) (lf 1548443)) (node (lf 14564368585) (lf 8265060175009817395246) (lf 14564368585) (lf 14564368585)) (node (lf 13724936101522781798484) (lf 1130531059885998102) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1843359) (lf 954855490918711336) (lf 8781623037976501747732) (lf 1843359)) (node (lf 125908377215173) (lf 8855337962174994251806) (lf 125908377215173) (lf 125908377215173)) (node (lf 1585320401457348688) (lf 954863182198341686) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2089211) (lf 129750627352656) (lf 2089211) (lf 2089211))) (node (node (lf 11342766245) (lf 954862082686738484) (lf 1153051257985663012) (lf 11342766245)) (node (lf 1679437) (lf 7527172394363048755240) (lf 1679437) (lf 1679437)) (node (lf 16040927463) (lf 8855392028460266979400) (lf 16040927463) (lf 16040927463)) (node (lf 3211535) (lf 747680004065902600) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630618117) (lf 3359063) (lf 972859988789870604) (lf 4630618117)) (node (lf 134702859460773) (lf 1080976071694614604) (lf 1153056760375722092) (lf 134702859460773)) (node (lf 9002984002601856041108) (lf 8855392013067104190508) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140203907735783) (lf 118757658394636) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 954862087049461892) (lf 3506559) (lf 118753162035214) (lf 954862087049461892)) (node (lf 8389140541) (lf 6715389548831227346974) (lf 8389140541) (lf 8389140541)) (node (lf 1827019) (lf 9298239972726016966702) (lf 1827019) (lf 1827019)) (node (lf 139104664461525) (lf 1062939682415673380) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 88255274414891845003001860) (lf 94562496806956) (lf 8781541974282720559126) (lf 88255274414891845003001860)) (node (lf 127008023060679) (lf 9298239963929923944478) (lf 127008023060679) (lf 127008023060679)) (node (lf 106994141370981130044981282) (lf 8855355989767643299894) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2089087) (lf 140754334449752) (lf 2089087) (lf 2089087))) (node (node (lf 8633859947400709554314) (lf 100060054945846) (lf 9076770953051996094502) (lf 8633859947400709554314)) (node (lf 120960038027460) (lf 9298113868637915480104) (lf 120960038027460) (lf 120960038027460)) (node (lf 13282160193960349040680) (lf 8855401037858544992332) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3178789) (lf 1098968476816801800) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764917767) (lf 3473761) (lf 118753162035212) (lf 4764917767)) (node (lf 100617327796375) (lf 1080980466318344259) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748119) (lf 7527082325669036064814) (lf 119311441748119) (lf 119311441748119)) (node (lf 13577312605488510992464) (lf 127553751547918) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 819742003734659206) (lf 900827138461597726) (lf 675621313334919188) (lf 819742003734659206)) (node (lf 4228309039) (lf 8264925058224903012382) (lf 4228309039) (lf 4228309039)) (node (lf 761941) (lf 1135006070465888308) (lf 761941) (lf 761941)) (node (lf 17114783927) (lf 140754334040102) (lf 17114783927) (lf 17114783927))) (node (node (lf 56628003282983) (lf 1135001672419401772) (lf 747687703466000420) (lf 56628003282983)) (node (lf 44535120453641) (lf 7527055300772736909352) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876069) (lf 954873077803057216) (lf 1876069) (lf 1876069)) (node (lf 141304359002353) (lf 1130538762373087342) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 25841409253391) (lf 109955995164736) (lf 1107993268392165444) (lf 25841409253391)) (node (lf 12322920488879407022094) (lf 7822203208151649861676) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 7449976939) (lf 9372081013107238862932) (lf 7449976939) (lf 7449976939)) (node (lf 3359023) (lf 1044942872669356040) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9887797121270128132100) (lf 3285391) (lf 1071938082556772366) (lf 9887797121270128132100)) (node (lf 450601) (lf 1144031961552699459) (lf 450601) (lf 450601)) (node (lf 53332287348809) (lf 900815587818078254) (lf 53332287348809) (lf 53332287348809)) (node (lf 1153054011731837160) (lf 972858891627593748) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1302683) (lf 1144003926154002462) (lf 9076545763175022510100) (lf 1302683)) (node (lf 581699) (lf 7527091324072197799966) (lf 581699) (lf 581699)) (node (lf 778327) (lf 8265096207105371308084) (lf 778327) (lf 778327)) (node (lf 16577798361) (lf 972886381565771846) (lf 16577798361) (lf 16577798361))) (node (node (lf 6715398561535624495238) (lf 1080959579020197934) (lf 1153030367264423972) (lf 6715398561535624495238)) (node (lf 99135754527527676485877768) (lf 9371756729744811786280) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676933) (lf 1144030862041055296) (lf 15906676933) (lf 15906676933)) (node (lf 3318163) (lf 130849265795080) (lf 3318163) (lf 3318163))) (node (node (lf 1433773) (lf 131948912074816) (lf 8707836089169320017990) (lf 1433773)) (node (lf 14430150867) (lf 819749694476828716) (lf 14430150867) (lf 14430150867)) (node (lf 68727060930605) (lf 85222217662472) (lf 68727060930605) (lf 68727060930605)) (node (lf 3547567) (lf 134148203872264) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204363) (lf 3539279) (lf 91262015356940) (lf 1204363)) (node (lf 16308920467) (lf 1135017065582231619) (lf 8781713147352444665944) (lf 16308920467)) (node (lf 119311307530437) (lf 8265042159511796252716) (lf 119311307530437) (lf 119311307530437)) (node (lf 9298240007368015970476) (lf 134150821412872) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 172051) (lf 3219847) (lf 1071947978161569806) (lf 172051)) (node (lf 1564827) (lf 6420223629252828135454) (lf 1564827) (lf 1564827)) (node (lf 761939) (lf 7896161322331974303790) (lf 761939) (lf 761939)) (node (lf 13724936101521842143284) (lf 1130537656955863062) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 352291) (lf 1008898681950724136) (lf 1153049057888632852) (lf 352291)) (node (lf 125907840311429) (lf 7896125284738862252062) (lf 125907840311429) (lf 125907840311429)) (node (lf 17248821471) (lf 1135007169977516086) (lf 17248821471) (lf 17248821471)) (node (lf 14020088513050675347548) (lf 138005084799056) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 127554691580068) (lf 1008905283517022260) (lf 9002893904764476096550) (lf 127554691580068)) (node (lf 42336231399437) (lf 8855337967672552390696) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577847527) (lf 9298122893429356281928) (lf 16577847527) (lf 16577847527)) (node (lf 3375389) (lf 1062931982679457800) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074183301) (lf 3490135) (lf 90165322481676) (lf 11074183301)) (node (lf 1098981675319574692) (lf 1135019264605519939) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 48934106587207) (lf 8855401020266358947884) (lf 48934106587207) (lf 48934106587207)) (node (lf 140203773452463) (lf 138004547862540) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5838659603) (lf 774708756708950046) (lf 17180524558) (lf 5838659603)) (node (lf 499757) (lf 7822194193255813709854) (lf 499757) (lf 499757)) (node (lf 2056403) (lf 7527091336166825705524) (lf 2056403) (lf 2056403)) (node (lf 9298262528114529304756) (lf 140754334023716) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 99517145063557) (lf 918841537910636588) (lf 1071939182068891670) (lf 99517145063557)) (node (lf 1035945575462789314) (lf 774711499179786280) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1876163) (lf 8855392018564662329398) (lf 1876163) (lf 1876163)) (node (lf 14093884496544365527102) (lf 1130534363923857512) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 11068316684945203691532) (lf 963870381587324982) (lf 1153049059096592422) (lf 11068316684945203691532)) (node (lf 129757137707204) (lf 9298122875837170237480) (lf 129757137707204) (lf 129757137707204)) (node (lf 13282160193960214593576) (lf 9298167931624653324364) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3309861) (lf 891803990382395400) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13356032135) (lf 3162467) (lf 1071975465952673804) (lf 13356032135)) (node (lf 135801968320663) (lf 1144030864524427348) (lf 135801968320663) (lf 135801968320663)) (node (lf 118211661586583) (lf 8855247898978539700270) (lf 118211661586583) (lf 118211661586583)) (node (lf 1657386792662138960) (lf 138004682096654) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 963870386419851398) (lf 954849988058832926) (lf 6125057704176870785044) (lf 963870386419851398)) (node (lf 8523341871) (lf 6715425577628246376478) (lf 8523341871) (lf 8523341871)) (node (lf 15101305045) (lf 7896107282434980642868) (lf 15101305045) (lf 15101305045)) (node (lf 140204310421719) (lf 138001863278660) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 88859811120685952419553314) (lf 1144021519279570988) (lf 8781397866791225835556) (lf 88859811120685952419553314)) (node (lf 48933703852101) (lf 8855220874082240544808) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047258149) (lf 1135017065582231616) (lf 7047258149) (lf 7047258149)) (node (lf 141304358904033) (lf 140754334695542) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 61026049777679) (lf 112163272884288) (lf 8781623064364780814404) (lf 61026049777679)) (node (lf 7583965261) (lf 9297942734051098345516) (lf 7583965261) (lf 7583965261)) (node (lf 15906726059) (lf 9372026971011221946454) (lf 15906726059) (lf 15906726059)) (node (lf 3277107) (lf 108857020432392) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2080497671) (lf 3482023) (lf 1071939182068416526) (lf 2080497671)) (node (lf 532521) (lf 1135030262339436640) (lf 532521) (lf 532521)) (node (lf 6510288981) (lf 1008901980485582894) (lf 6510288981) (lf 6510288981)) (node (lf 7852679219) (lf 1130533258775068692) (lf 7852679219) (lf 7852679219))) (node (node (lf 156136825651220) (lf 878296496611885096) (lf 8560172037099036901396) (lf 156136825651220)) (node (lf 1630403) (lf 9371765731446508404766) (lf 1630403) (lf 1630403)) (node (lf 778271) (lf 8265105214304626065460) (lf 778271) (lf 778271)) (node (lf 17248887001) (lf 1130533262130511942) (lf 17248887001) (lf 17248887001))) (node (node (lf 8486322024707295297670) (lf 1135014320159031342) (lf 1098968476817162276) (lf 8486322024707295297670)) (node (lf 128107668906181) (lf 7822239234749645635624) (lf 128107668906181) (lf 128107668906181)) (node (lf 15369543845) (lf 1144031961552699456) (lf 15369543845) (lf 15369543845)) (node (lf 3449251) (lf 738671705165299720) (lf 3449251) (lf 3449251))) (node (node (lf 1974447) (lf 138551552344128) (lf 8781695123058330501190) (lf 1974447)) (node (lf 14430134419) (lf 7896026213243641315372) (lf 14430134419) (lf 14430134419)) (node (lf 110016382146554406048989228) (lf 91269867290632) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3260741) (lf 1071975465952673800) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 7158066364012550996100) (lf 3162451) (lf 127550328258572) (lf 7158066364012550996100)) (node (lf 4094074917) (lf 1144024269602144328) (lf 1153055659521900632) (lf 4094074917)) (node (lf 121510599237781) (lf 7822338316140471222316) (lf 121510599237781) (lf 121510599237781)) (node (lf 8523751535) (lf 17181138952) (lf 8523751535) (lf 8523751535))) (node (node (lf 5704687637) (lf 3441021) (lf 107757508788238) (lf 5704687637)) (node (lf 2056371) (lf 7379454321087469649950) (lf 2056371) (lf 2056371)) (node (lf 680011) (lf 9371900848231422787630) (lf 680011) (lf 680011)) (node (lf 139104664576181) (lf 1130494776941264932) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1400995) (lf 1134999476013858856) (lf 738672807629848598) (lf 1400995)) (node (lf 8412670170696942895236) (lf 8265096195010743402526) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 17248821465) (lf 7896107283534492270646) (lf 17248821465) (lf 17248821465)) (node (lf 114852565098911132447113276) (lf 17181925456) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 7181033515) (lf 1080962877555081268) (lf 9076689888258703278118) (lf 7181033515)) (node (lf 59928820162573) (lf 7896125290236420390952) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577781927) (lf 9371954905720602493000) (lf 16577781927) (lf 16577781927)) (node (lf 3490077) (lf 747687700647411720) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1006706695) (lf 3391835) (lf 891803990382395404) (lf 1006706695)) (node (lf 1098981675319459988) (lf 1144026468625399884) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 65426781003847) (lf 9298167914032467279916) (lf 65426781003847) (lf 65426781003847)) (node (lf 1144046262788374702) (lf 137999715434510) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 47832447049751) (lf 810737553727979550) (lf 1071984262045827086) (lf 47832447049751)) (node (lf 16980091061) (lf 9297933719155262193694) (lf 16980091061) (lf 16980091061)) (node (lf 9224371956932425629850) (lf 9297978767246163886132) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 69826975162455) (lf 1130522264866586662) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 6641602578041397330052) (lf 1008900880973791267) (lf 8707836062781040951318) (lf 6641602578041397330052)) (node (lf 1035945575395639430) (lf 7895981175048344272936) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892547) (lf 9371909859828724056118) (lf 1892547) (lf 1892547)) (node (lf 141304358887647) (lf 1071986464089030764) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 15906218155) (lf 1080963973643788342) (lf 891820483728162884) (lf 15906218155)) (node (lf 6376005647) (lf 9371954888128416448552) (lf 6376005647) (lf 6376005647)) (node (lf 15638257833) (lf 9372081008709192351820) (lf 15638257833) (lf 15638257833)) (node (lf 3227943) (lf 1062940778772611080) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1006739467) (lf 3178857) (lf 1108015258624950284) (lf 1006739467)) (node (lf 1107986125593821334) (lf 1008923970718318659) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076798002144061571222) (lf 7379517380278345973806) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16175194349) (lf 698140415546802196) (lf 16175194349) (lf 16175194349))) (node (node (lf 188425) (lf 1008895937332641822) (lf 7969732111551181389844) (lf 188425)) (node (lf 17114325175) (lf 7822230222052832739358) (lf 17114325175) (lf 17114325175)) (node (lf 16980353237) (lf 9371846808334429126708) (lf 16980353237) (lf 16980353237)) (node (lf 140204310192311) (lf 1062957274601717828) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 100617059377319) (lf 95662008434734) (lf 7969876235535350530084) (lf 100617059377319)) (node (lf 48933166948361) (lf 810740296198815784) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852564549) (lf 1008918473160097856) (lf 7852564549) (lf 7852564549)) (node (lf 17248952545) (lf 81365202747400) (lf 17248952545) (lf 17248952545))) (node (node (lf 11142328850567594852366) (lf 117658683621440) (lf 9003074065242245660740) (lf 11142328850567594852366)) (node (lf 62127843418185) (lf 7379508371979579588652) (lf 62127843418185) (lf 62127843418185)) (node (lf 1941613) (lf 9372081019704308629600) (lf 1941613) (lf 1941613)) (node (lf 3440955) (lf 1071965570347876360) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1543675923) (lf 3228021) (lf 891802890870751246) (lf 1543675923)) (node (lf 516147) (lf 1144037459110920259) (lf 516147) (lf 516147)) (node (lf 123709622509781) (lf 7527172397661583638574) (lf 123709622509781) (lf 123709622509781)) (node (lf 16443662547) (lf 140747891441684) (lf 16443662547) (lf 16443662547))) (node (node (lf 34636696838159) (lf 92363473551400) (lf 8707754996888236507156) (lf 34636696838159)) (node (lf 46734412161093) (lf 963857187447767070) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321375) (lf 8855446060660679245876) (lf 15101321375) (lf 15101321375)) (node (lf 135256306680024) (lf 1130538759688732742) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 57727112241189) (lf 98966985769012) (lf 8707836070477622345764) (lf 57727112241189)) (node (lf 1044953874296258756) (lf 900812289283194920) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7047274567) (lf 1135039055815114816) (lf 7047274567) (lf 7047274567)) (node (lf 3178761) (lf 81369229328392) (lf 3178761) (lf 3178761))) (node (node (lf 1974441) (lf 139651063988288) (lf 1153052359779008582) (lf 1974441)) (node (lf 48933972369477) (lf 9371765739143089799212) (lf 48933972369477) (lf 48933972369477)) (node (lf 130307900154029) (lf 108862053597192) (lf 130307900154029) (lf 130307900154029)) (node (lf 3260743) (lf 1062977062656868360) (lf 3260743) (lf 3260743)))))))
set_option maxRecDepth 524288 in
private def p35978 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17da9abc59305ee0dd49ab53958a7e150400f539385de09349ad937f26e34dc440053918d8a15329c7c04526f14e3632d938291230dcc2e6488f8fc622423fcc849111d05d608e81748edf1dbc3fc538b90f6221e44a8886a713045402193318b164cc29c3c5d30c294e16176802906094e0e2e9863ca703196c2c7863ca6f70bd49bd537d8f321e92990c1ab05491fce99087f2a2e700a49b44463a2e64df4231537b80724dea9bfc1150b1a056a9bec6f722f54dee1bb831ea6f30bbc2c4843906594b5e0f392d6a6ef19cc361535fa6be1f129bac007002a15cc210831ea6e7037c88f537190921f0a81bd03700b94dbe2a885b2a6db165c37185430c854dae98c885ea6d30bb42af84050609118e075917088c311842568462a55f015c957536787de117a9b2c67d0ae615329b1c40706091fb617a87eca6c3093419b535f8fc6219c2d7535d86820dc42d9855522b940de0138023206d4d6e2c4844306590986424878484bf097c1498260a61f044c9874337822a0cda9acc115048e060c0ad931f0b691efe31e86430ea61d1a3c8c07d0f7e222c3c8535788a60cf29aac009000e033a9a9c00701a10cde2c0804d02b508fe17b8336826f04dc052823b847e0a2c11d529b80ae4a6a9a8c451066d4d3e9a78ccf05722f729a7c2af05520aac5f540d78952128c16f874681a7035c00880d2a69b1b3c96d461b8112029a30bc61b0a66185a9a5c4d9076d1f3643b87cca69315fc2d953478336077a9a2c577028d4d0e16d8258a6830224068533fa40a48043239202a4af077c3839256a67b1f8c433533b8ade4a2a096c113005a06d409641778b3e05da99cc2f509ae1364190533791621f8614387ef0fc14cd61f8868890fb225c43e5333823e069400f5331848e056a997c0130a9907a60f487410c754cb6177805106594cae3da888190de2202994c03901514c9e08e859b0a994c96320877e889f024422783faa64701743d8c7b12643225c3c0531f8c82217a40ec84910391ff602e87fd112a1dfa98ec367069a380298dc2211cf5494e44f882b912620aa44dc70524a51a0e2a687110d0612fa3bac89b0eea2134286430385da0c0a98cc8950ff94c5e25584bd075d4c561238b72a627044c09647198e0a1c6233fc7110cfd4c46176855506b20c0a3d9c78d0f6519fe33f84bea61f08842ab8031025d4c362aa835d0b654c2e3598728a613022405453078a0a0b943a45305a5ee1432981c4dd06120eba980c70f0a021b7c3a352ff85a202e408152fd85aa01ec08252cd85924b3297dc2b90bea1c7297cc50f25ef0ba497ac85110a61faa979c70d09be1a9439652f189a217b492952ef88924bb63bb87a6a5d7143420480f68e57138439552e987ba187c90840b18e1a1ca4395867d0ada1532055c0ab001202c23b4c03906351d9e00287690ecd0cfe02a833ea5cf1c3c3628747095a1a22972c50f0e6e4b8e922884a8f2b224c3ca433f85ee11642ce833ea5c30b8c3a552df8ad20c6296ec55702594b6e16f8744a5b316540ba52d7823a16540c98172a5ab13741d952d38d5a1bfa968c20d04b54b3e01c80aca59b0abc17452cb80724b2621380aca58f022406a474b8e1e1d2a962c2f5023600ec00f52c387de12fa441c56f07560c823b7c76f1105395672b8e55097d4b0695b8860a57f15dc01d831ca56f225c3d847b98b260cea045c08b05491dce3b987b880c703cc03141e383ca078c152483b90de20ea19cc2f706710cee17b833aa55f0bdc95b4681845615d434086b68f474abc3d143cb87964af63bc87a8a4b715c430a47178e0a1c5a40ad25b10294aee2e98638a5731c3c0bb859b0b3e1d2a95bc5a106754ad62cf8174a56704740bb52b18112033a408c811255f22a442552ad89ba10aa955c2f7067d4aa694b850ea54f0bdc2d0833ea54b04742d081768f1b222c3c652a391522042436c88b10d94a8626c83aea53f1c34395529d912e1fca94dc5a102e920be454882ea5331e6442647798ef220523e5c89d0f954a5e928884c906f214c41b47778eee20ca94ac7f910921eda949c4e107694a462e583828e8b1c3c3a2528f8fe6225c430528d859a0b5c637528b8ba6184a944c8a70ca94a1e2cb8638a50b14f42a18638a50714c42998638a5031dec45148a7914e22a4438527f814a0c54219527da4c617bc450865510eb1de443a5263856e498a93dd245113149e638384f50c3e1cc293bc263053607aa93ac11f02420a92921c7070c3e490a939c70d0582183c39648578e0a215a938c7e70f3322743cc526f855e0aac60d526d85f20bec25f526b87d21122934c0950d1610b2933c2f70b32015419d52658bde06ea931c4d50bde1c72930c20d0347068c15e82a4a4bf135407b525da4a21f9a42bc4d50e351fb62b9831e8f771ebc320c8950f7518fe31f853b0c811df63be87ec8fab1df43ea47658eca215c2975257a4ae1cda92dc877115949660ef9257915a1f4643b87d08f9f22a43e7525587de10b2929c6550e3a21cc928c89d1135492e383924aa49f1f94926c8a90f45492e27b861f05b21cdc924c105248f22bc3d5c8530f55491645488a6a4870b3427a873724830ba43cfc8a711521f923bdc77b0f3d48fe1ee923d89d2143a91dc4c924730ab407b523789da0b2c08152358c46195a289c38b0759144628984950a21) (ReplayFast.packedGroup 6 0x4b049a453e3a7c621829f7c20d05b609729f6c4a308bd4fae2b58142a7d316542b5817502e605148b38142a7cf15dc0a253e58aee050a9f1d2b7025d0ede1a0837123c24834325927e87630ec425383b6a77715549dd9264a2c34584932441f85ba097220dc41f08354f8610d80aa90cf013c43353df8d3215329eec0fd02211fde33993690d8620f43fb53db8a1a1f7442653d9841a08d29ebc59f02e54f560d5854ca7a71ab43558320a7a3109c19053cf8722207a9e6d28f0b594f2e3568428a793141c08853c787364c429e2c40721ad4f0e16f82a4a50b4a1437153b789b61c929d6c79924754eae2cc92aaa2bb01348ae5393903e1e5a40ec81d0b694e3e0518092a6ff154c2d95265805e49929b9c55f06092c2e9b98b0b0172347a9b9c0bd01762bb29b2c42327414d8e1448262a6bb15a418e535b88564d6625a83ae8b6f206c3fa45b58b6e148c2da530b884e1fb297dc50502193a961c680629d473a8c75284bea4ef0b6c93b52f1873a0c0a975c6f508614586947927ea2b745848b4835922b54b7693f85550066218494e8304a5734934081481d903a219293fc5550b6149f62cc833ca4cb0e74988467d8e0619f43804cbb84da32ea8b0c34d06864582931c56f06393e962e286ef0dea1a242a648a9877a22761dd9086912f079c2cd8172912b1bac34448938b420cf2447c5930679223626492ea8cff49b433f488b8b024d6243bc70525e121be382927c90d316047d2485d823a4ae242dc2b924c92166123888e90a70bd49b2485180a24e4a424c2ef26b507a633281e8908f044c96e48458e0a4bea421c70d261520fe26e927e8e3f1c1438f412b822604aa098c113026104a60898128825f044c097430785da0c1a0aec11502b9055608a8154865b0bbc1964159822a05620abc11502ad1cce38387328e731c1c39c47358e0e1cd2398c7070e611fbe38292628e371c1438d471d8e0a1c7239bc7070e6d1eb63f787ac8f431fbc3d047df90a61f7a406c85310a11f8e429880c8ee31f8c3b847878fc61e1a3ebc8490fad1db6424876c9003212440045d190ee1742405c8771015201e43b8806810f224c04347dd913a1f723c9c89d0f25202644e8808903f22a440f47c790de1f1a3b5c86f0ed520f6437888c9037222c40d478b912e1e2a3ecc8950fb11d8e44a87628ba321a42e8452f90ba14ba412c85b0a5d208e42c852e8943211c25048219086128240fc83d09411f7e42284a08fbb20fc25043ed904a0fb23ecc81f07d91f5e41183ec8f8f20841f642878fbe0a1a3c9c7dd050d082e3ec820a8ed71f5c10541a18f8e0682043c793010d00163b580048ec71d8c002476d8eda00123b8c7710009150e2a18612a6a3166411f534580a24dfa99ac353271d4c3e08d93448abb1c4499a412d8aba04b2227c2fb089d1cae386872aa5fb13dc97e530783124c3a3b4c2f50ed1220e17a8882a5bf0bd496f409381e2024a344c7110d1106be08f81ae8e871c3c3a147478e1e1d1a3a4c70f0e9105ce08e817282e304740b841478236051a0a2c11b0289050608d81408287046c0a1416f823a05ba18dc2f506350c8617a83208bbb1c4c2ee47298e1a1ca2393c70d0e4d1c963868724867b0bdc19e4219824208621fdc2fb07f504fe08d813e821b03bc086472d8e1a1cb242bc2bb10ad0c7617a831c86330bd418c446380a6118a980c59d276d4afe16f9300a56b1c3c98352a580ae4a92939c2f5257d49862709272a2f70a6c14a825aa2f30fbc22d503786ba40da8bbc6a50ec1056e2c081151082056a8bac6470b5945c62cc833aa2cf0b6c93047c58fc61f128aec18322f5453e21a80d4a23f0e341d950818a024b8281bc033261a4a3c81b4fa583064cc4420d31f0b65118e08e8257256905de2318fa5031a05da18fc59d26a105de7d2846302ee0d848ae82f506d245c41aa9167068242042118039063e14c49d5911f08a6210286ec0570675420686e8fa490532274414503785da15549b1486785de4f0a0bbc177278a45c233fc67f097e02441fd41779f4a45dc0bb845326e51e1608a81d702b10c16176830482ef3e943c28177206e3e920bbcfa502ee1e1601f908082ef45dc17b84630f0e1e143f1884910ce1f0c9d6805502ee45e42be933126ba453c2d0833c82ef118c2ce93b726ba15ec2c0917502ee453a9cdc11502b545ee08a8581273545de8bb916682ef079c0bb51779f4a01148bb87e30f0e40da8bbc46310ce4f048bb86f322f505de029811d04ae05da9e2c0eb1f494f0e21d832c9083015419e4833894220cc4498840a783154c9a453bf8ba61cec31c53bd90ca21243c2805ca54f015c95353bba51e4d2299ec787267a16c29dcd33d0f0d4d5e02a93568837106c25f53b785ee015422c833ca76b1374216488f8302010c2c5888ea5cb13ac97253b38cc61732435c89710d54ec62af840b0d294dee2b4937aa75f1f1434a87e31109437607290dca6f7108c9bd47db91521f6c14353ada23e4eae06f8fa4a75317142a653a78ce61fe29d2c5430c79118e2318fa4a537047494d488fa66219cc361888f0f894b6636a825e8867047496c442f885e1294219539980a24e629d1c6d508c14e8617a831ea73f14cc31e539d896a12bc22d424984921b0a9cdc24502b51fe640087f90d854e669bc93712663045499853978b9e)) (q (ReplayFast.packedGroup 6 0x35daa4bc38306f6164c95548358ef220d2a4ad2990a1d524e08294918f461432a47d1c91fd20d248f3548d86b60d6480151dba3a23f541b391daa8731c14a1c5253899a1a3438f925329170fa4236840ea9130aaca2b54879f56461c0c29154828f15d40a34391893e0e44206548585c6520e36685010e8d520630283aca8ff0fa440f547d82be097aa3dc75728f318cca3a5439a8721c72a3bc4fd0eaa51d61718748a8e701ec31481dea8e31e7c39a52598c52496439c546f824606e2a36c59f02e151ae252845ea8d3066c0a581daa89f066c03d81de913f513c44f54678c42519616c84f90e6d477e2b88142879b077c8ef83cca7f702549fd546389a21c72a30c7d303bd517e029816ea8bb15c40a0545b8d9e1d1a3e9c7ab0fa551660a581d8a8af066c0dd484589a221121d2c387074951563ad94538d4e1ca2a28c2cd0c3e13d4944544f9056103aa26c1490d72097a0b3c1672685512e3b68824a8930b3439a541b89ea506a41bc2b50d1a1c6a224c83708914dce1609372a88f0c8c22d544589ee0b64a0d54438c421cdaa20c20d047150fe352942ea87b12bc1d9543b8ade4e82a1cc7df1145058e0b18258a86f497438e54358c3e4a22a19c42d286312d41d9542f85821d6c3f1c4db0e510e8e3f183a2a85b0e1c1d1464f914e193a9b9c4db26e550ae2cd8170a847491439b541d8f4220b29b9c75d26e5506e30f8736a80f13dc03d8106a80304cc11b53fb8d1608e29f0c38707994dce303929ea6d301549585289a5121cda985d2bd07994a162cb9284a5931f440ed52638b3a08fa40ac815079148be3148736a457026c07b5227893a0e92911c7df115d106620c84bea4331b0439a520da50647ee2c785cca3c316540b851df8faa205a8dcc80b0f3920de41b88aea31b1ae439a47e38fc6228a891c57502814466450880b0749430e216905f8852401e01c92629e9302cc35c825c912301b455e43ff8ad605021dbc07b16ad0a1e02a8338808301041438051009e3e3a143c0411f6e01347c840418082010c0229122843f15a444842138ace15a48ef41d3806a504494a9368839f13f43a3410988164dca043d2c9283a401c861803f245e4784014805d0efe19043c092b7253a0bb488c8095076e46e408a8f4902120a1c120825f04b6084c9cd934502aa02cc101820d0a4616048fd81cf03a60c1491183fd26ae02b490c803707fe417c8c6805f025e087c0434287a44e4464044941d200e430c01f922f23c200a402e8781253a48348fd805501aa114c90c936924560a1c98593fb0155483690690c2a28f16049864109a83a401c861803f245e4784014805d0efe19041db91b901d6037c90c914702124f84120939b268a16048fd935724454f8688c8089283a401c861803f245e4784014805d0efe4c641db91b9019e034c02a843523f61634196530b850e507480390c3007e48bc8f0802900ba1e0495b911904364c2a143d22f23c244642b18555231a488c0ca9364810f0a1c0438766a61704bc119918ca45f48bc82f52c9876e46e40c09006a45f446401c83b72372430c803922f244606142c092c9261648ac2a993e124320da4a1393b90b654f869179223223200e4964930b2456154c1db91b9200e06148618023007e108c9d08577231a4f843c0941b00b94f868038023256e4f8409752c9876e46e4803922f2446160486181850682509c3bf8641007e4e6c130886525914e9629e93a4a5930edc8dc8581200e061488c8039048a451c2d980890aae154c8c6922b04664b22917d0c3245e44641b9937b2432401c3dc805501c2451a9ffc7e505d14ff62bb9422a7f7401c01483fd084a50041825365806e15d41198144a67b0dc49b250dd8aee00ec1904f4b8afe0d54013855726790ede1db900721ba3d2c33193fa9e970edc0f3859b273e0edc0f3859b02f205cc0038f4b02e14fee0c692229e9705e480383b71e963d1c0c3918d028605140e181bd041a0a9416f863ea1bb0edc86e922325ae014c913d3fd228d43761db859b2186401c91393fb06820d5486e91faa7f7401ca13905ea44f0edc0f3859b2186489c8c6818f02e6015c917d1fb241b0ef49065227876e166c2ab922723f6015c80392ab067612249ff522784c22194803835526910ede91393fb245e488ca0e83b7231a50ac2ab857b280e16c2a15d41d20be4fec803886504c2509c861542984c25082a13c023284b00fc02e43b7a44e48bc91183b7280f192c90643b7a84a4864a03826110ca5074913922f244615ec9fd927f0b6247842a78553241a00ec91583bb084247ec1db93a0a84b03ac8035407a00e501ca0e900720be008c9fd805ca84700ec9d0542180460172a0fc0230af6192c99ed33d00b950769179223200e506e1b3920ca83300e49855417874a202c41053e983224fa2a08c2232821505602a87b8a827158c181522fa00e48bc9ff54118ac204baa07c56325e150361c585dca817164c2e65409841a09723c3c7fb0f0e017288cd11901ca401aa03c03f218550161228b72a807161c02181d700ba4c940ac522f8dee48ba9fdd3fb244d50061af9218a7f74fec91190c3078e47ec803940101be451aa00d00726ae4ffe0759218a7fb037c80353fb831a401a9fcc37306394fde2d08172a7eb1d8c3c4c78900dd4fce026824527354fc601a8347025e) (q (ReplayFast.packedGroup 6 0x55470583751c3615f410985d3032203c414e84b901e6385c34485530ce616cc43092b710fa383c3478de305ea15bc760854d0c2a184c962800b06121c546f986910436089c0578dea9bc7382c70d857d0aa616cc430929d1bc6380a347c1551c160dd470d857d1c2e3abc0c885530b66218495b8e0f10fa4a7433984b9053a1a2410985d30d1e378e6fd92651bc51a3e17a856f0a9a184c005871528760ff43474eaf9d560dd410985d302aa382c14e84b90682535c17b8de71c06530c1b1856f1c0e378c02f8eaf0d123b042a6833d0016120ca1d4eaf8426378c2b787212832184c3088deb0362383c1c7802b0f653aae1ba82130ba612cc14b94c09c1f05547058191042606c40e28de31be600b442347ff848a056a1bace1f277e084a0b8c6a50e51055676f82130cd20bdc2c9815503263b140b880571c1e087c0ba834106ea384c95580211bf6090436a8e07086a386c2c18f3082ab37dc2c982130cd215940c88e031bce01241e08ed91c2607342e986390ffe3aac6f983751c0e05541b987bd1d5e37ea0aac19102b205542c58e1b067e09146f74eab8b260cec7558ec09d5f0d5c75747ff832a1ffa757c035253a4adca098f35071e06c47574ed987824e347094ed19db23bbc77583571da13b6679f8ed906963b5279fc34506863c12753c563006a3a9a79ac0350ac64c4a790c3c71dd53b0600a932e9d5712cc14b829d09721b143a386f10d113a9e18192952625393e960884687ff4aa438e419184263aac0c88e9d032205e471a803707fe15940e281411dea19a435393170c2d1ffe2c785d30cd21594147829d023638d40e28037001a0504309869f047105c62ca889703ce005402994d102e106460bc87ff1c6a3bd4003931703211ffe3ff8e4f030e3a9a3ffc1791d82165476283411c9e381c25984b91e4237bc029846325ae05d470d8e130482160c3ff843508b60bdc1b98e0f1bf60084798c7f71c2e1bc470f47ff9bce16549558dff08724b5c70985831bfe012c9bc87ff107a387c36186f10ce6385a790c1791d8216546f38f21253605c46ff81e7078e384a790c0b3052e0a74a63825c9d8305e47608e9d1e1300dc71a4ef5807638d2760cdeb1c9e3b021ffc179051e0a7474e8239038a0ffa755ceab04253b7e6ff8de7077a380a75ac65f1de93aae75a8eab1dbe382a75ace4f02f238d401b8eb51bd63b060748e069d6b06340758f209c9f05e4147829d1d6a15c471a81c5006e050411c86f51c9e3b0470581831bed393e25e84ab1d6a05e471a803b075e001c44b81911e4a3cc4727818d1e113cc60c68f349c9f0f040c68e4e9e4b380c6f383c11c2506460e286690322185a75aceb51dbe53147054eb5830e3aac37b8eb49d3b3a746f9817b1bed3c3636f82628edf1dbc9d84ef58b36079c9c14e9d830e060474e4eab831a3aaa760c18d03023b0276fc189031a37ca755ce0b030e3aaa762c6690b2a533a757c6690aca1852748c6690aca502a73ac0f101e615142a3801e9ca7165c31e4e35838a477a109c2131e191e363c687828f771eec9894213842638d2707c0f101e6047402b801e8a474c8c98942138426394a19bc17d00b9084e70785230426008c07883371d2205e40c78193284e3abc79887810aae4a7495b812f281e5044983821b1dbe3d0c9658e749d23536444b42139d8a0604109452387823cfa109c3c11e7e0cdca13932504250cde25e84ab07660d041a7836706b60d9477a8f311dbe3c942b493f925be001c241927c8427017c01f8ec507823cfc2918e91022a008c25e84ab07660a5c14e94270f024a7495b83bd1dea1664122939b066e14a479887670cc601fc73a825904263abc0ca821f16ea0e7476f4213897a12ac1d9940f28223b7c109803927f1148e7628023007e53849ab94270f021dfc94e83bd1dea148c320939b0482538a291c5230b02162c7988f4726020dcc9788edea6af0d3c1b383651dea3cc49ab8f24a9c703c407783bd1dea015406754e183023b12a6fc4f9020916de2db8302a9bb15440c285b0a9b716b49479264a83f135415d871ca7ef39141e083bd1df1395602b93f69c930d9c2ab818b283d391625e84b3095612e47248e5507763912a6cc05301be3a42a6bcdff069a380aa6ac5992705534e1cb881ea9a3174c14b829d0aca4c9c364825ca99f15942e654cd8d9a116a929c09f24a54e062e99380a9971d3439447b18f6204a2a64c6990d1152c607781109d4f03ac75347b38f6601ba0c8c28f053a06441ff94b10d4e00dc11c4147806e051a3fec0450ffa4cd2a63c6eb1c3d531637b8e1ea987530c1b083671da9530e70183591bf53d2e0228f4a8cbb19742cb93bea9831d1c31c54bf8072186aa5ec04506590dfe17a82f706fd52ee2be85b2a97303c4077845301a14e5607880f327292d761238b5ca96f0e841b083028f0f1e1c18154b59bf600ec6f9549389da524aa59c59502e552c607880f30286046c29b801ea95f120c22d410181760402125c7390496076a421c4df057e210aa56c06d01f1526e1ea84c500da03e48dc949aa95715bc2b68428a953140c36a80cb08bd529e38985d9097d5296264922aa9471ab421754a18186032400f549f89d61c1c26487dc828f08cc0a3549d85ea0be41d6549b898a0e92358c6010bf2153234fc69f0d621532a4cc4e709d6) (ReplayFast.packedGroup 6 0x8d42ba8238ab070b7412d558180aa03520b1c2dd02c54fce10693f2aaff066cab2557d846e0a940ccc123033206e2755c4f308da3aaa38fc4d10bda1c7aabdc2370ae2535a92cc4f524b155e6a7a81baaad315c49455509aad21c720a9c2cd05d105460a98151289506dea8481b6a45f0b5c917557789064952a84c0952a1155d6281810caae71b3c12e55718b8e1c0aab7c2e924e25562ab6d25d05d155ae3cd879501d955a624a8736aacf140c065810caacb188ca3055638ef622ba7decf9f03123ef2ab0c62f0e89557e25b84a908555576282926caab3133caac555b899e0ab4aacc09d01ed54563868e13256a14142cb9514aaaf0274a4555558a7e151431c5553801a007405455518b3618eaa86c6b901665432aa7c2bb24bd55361fa86c70d3a5362755c3e91d55552e231940aaa170b6427c950b28c955261a38fd6a9830aeca60550785761354a835529aa523f1aaa3c86d0bed55167b081891ed9550e79e818d1c41550627982d91e6202fca85422984520a92a9fc8a30ef63d0aa9ecfc7030e4562a9dd14301be3ff2a9cc20d2a6f1b3c12d4163818e058aa9ac6cf1c2554ce278932eaa630b840d1526b88da49aaa97c6d501960972a96c4f925fd54ae268839f0e3954a67d9817f2005547e106813d22ce1c44a8f54c1a4be215c04a94c0a8671374a194b7b84ee09b45bd5527a6561a5242ec50505ca2172a92c2af0e35548e36f874aaa43181c3ac8e0aaa3f08348b382db0e264e42a8ed2fb0475546e15e937104694b8631b92e0aa331d3436780d70e51545e3558139047537ce95a862b1be5545693680b0aa27181439555118c3a1ae4a05522f89ea48baa87c5cb0e0554368ba950ba48e040a7a4d1751e92040aa84c1230475531609094c4aa0f1c749408e06aa0b128ca1e55038e26069c152413d857a04f43558236aa0317bc0cd81b8a9ff53bc92f54fd8fce0ba2a74c4f329d153ee3a9934ca9f3493c08154f789aa0aec07b928110ad5226a4494f58f9a1e720b9c05302e553ce16f820d0b8e1d4ca63934d0d9e530c95f862b0c5e384c12d825d1d824c9c00e80d0a9e313dc97f54efa4e20ba2a76d24f05d153a6a7482e8a9d708ec97d842ea9d3493c08254e785920b2c56754e58b964faaa71c7e529c3493497e539f8a624e7a42ec85d00a60432a6ec29b051a08daa6cc2110d111dbe3b78108a9af08dc11c94d5806e050a4a2c2c705d125064a089450a9929c65388a750a9953462f78c22a98f084434e92e6a1031b3484054c5841e007aa61c6ab0df54efe26e8309277e10a2a30d2fd05aa5182a60c68b047952e600392ab070152d61c5838d035d4f5693a93d5054952b616482c718cd526e10882a4a8c74dc411e5443854a49d40d3854ca86b005c06a54139c26394c95a540f90f61a52a05c50505ca1d2aa00c6370a994fee0d3940ca763123c9d853f990ae0254345842ea7e70b7415253f185c207aa9f2c0bf27a313cc08153bf896a0eb29ddc5ed28c54ec6184842ea7231534318816904b54e361069322a6e30a6c0e546318d921b4c2a6441f841a107a316c62d0c621532972c70725c937ae1a38dea8d23163434844998b0253721c8c49907214d5e15b949a8ffb0d4c3fe53438ac64fc299ec34d277545861ac9160a65f0b5ca214e1789ce385a6f1c57b1bc54c962a994baa4a70ad4929410189e60402915c2b32455451e0c19146a6470af4a004f4b83163d2a3ecc02d281d1f5e17987d68f8f0bcc3ec470b85e61f1a1f6c2f307d9082e08c820a8ba31c2c2e8476b82321daa0d0c11703414c5e15b92a8a2eb13e48ba4f3185a63cc2705c2bf1c15381e15d8e06a61f00d4a094ec583263b1241bc4cd106d087e2c9821ea2e70d7c8b9410980660422424c03926790c7e17b831e809f013c4244de78ae6379a97dc03b27c9224e02b8892a5e300ec98752cb85b2493492292caa5df5114971923ea59713e48ba81030d7202cc22f52c1898a0f8428752a989a652b290cc4eb07ba50d28bac2d90e693d1e15d84d50f32494407b93fb10ad3d0e266809d057603da79fc15f26853cc627892189e4b13f416f87469ddf13642904eeb89d6143276fc6ad08593b6627384c90a193abe3198e318ea64ad2717ce311c5e12fa755d2ef0205387e27980bb0205386e28692e30e69385e234926a9c27141417287469c1f0e1c26584a09c171a9c3934e0789aa03e2701c60f0e5537fe17186330e8937ee21f87dc9bef1b2c9c84df385ca141495a87470c5e4e426f7c2e525f50eae1d483ab097d37ae2bf8555269200a4430885f253a4c64182846d2979379e01c93d09bc715448ba469190ce4dc49f9468f8cbe535225cc5d30543166431c4191a56607cc0ba40af842602bc3358e1e82ab122438040af9c0602bc6ff83bd1bcd02be05781550b32384c14b84b30b3a1d2c70d85a11bee0a8414e80551bce07ac6f7826303ae093425c4155815e166470985a11bee15e40aa8e0b03224e5434794b91c0e379c0eb804902b2190442f930d296a155c701864b0b5d1a3e0578599052e12cc2ce874b1c36168414e8def04c6379c6fb824d1c260a8414b81d703d612e6636861f18d102be0578f2486eb0c241c140af9d5e3aac0aa8e0b06ea386c2be82130ba60644057856d0e42184c0e28e0f1be64adc2ab80f390c216ca057ce031d5e)))) (q (q (ReplayFast.packedGroup 6 0x5afe06f91f32602450a90fd185243e00d4a089295a52a0c1ab5ed21b080a478ab5dc47523b15ae65d6847309ae10a41f78bb4a65717c45a24693a6561a4ab5bc0f52532142ab5ac0b905a2454a92ac4d708fe4952a31c2bd0266518ab59c4d50a124a5c42b56b1909a4944aeed5dd283d5abeaa796ada6fa040ab55d22b26fa387ab54c2af0bde50dcac3565f8d4e597ab53c3dd0c3e5a9691f96a38caa21d442756a18c0a5a6aaf8c74d2bd2384c2fd95f0ad3f0b8c3a2569d8b2608fab4dc7592bd15a662de8378ad2f17eca0646af8c121abc396530b80f64c2a99bc70703364cdc997569580f6559244fc8370d1a227ab49c2b301ed593e16b8e1aac1b0ab4b2754a5858258321fcc2b32949085e10b83f8a8730abca1c4fa58b7e3e921ffc4c707fd5a4623d84771a9d57de07895f6a84713aca11850cad1f114cb36568d971a2dc4aa08a9cad170b3416482c718d95a2623d847717215a1e7e683591fe55a1611b941904695a0e15c871aac9f0adcb275681a59a2b52b3ed67d141611a4503567f8b3a1b8ab3ec46f08ea290ab3dd31717dd59e63cc8f42acef15cc1905675a5022112b39c2cb1c3d59c617382a4acdf2134287566d80aa0cf2b35c5a10a9959a623d8c1caccf599c5c884691725599e23a846f1751591eb228fcd2c8e3fcab32c5310679598e25a84a70859598615b80f6acbf0afc3965621ac4222bab2ec4eb1dd60b34a11d4231095596e2759448acb30a4c1448236acaf13ac16692f8811b02340545655891e0e02b29c37d05ea0c2c2a65651859a4b92b27c2bb18195676004820f014656729c7c3f3271d1076108841cac9b0d848e353f381de4fcab25c6072b71592615680f8ac8b59148e9834923d9591e1a38fd8ac8b0d541b091c0ac87131c2618a5482a70abc0a95641a7fa0ec2b1fc35f03a51da693983190ed215cc11d563d8ace15ac11b563b8ad24e82b1cc2cd260958de23b84711acd58d6166956cac6711dc2388dc2ac6313142618a228d3f0afc34f872c9c3713ac70d562fa7ca277ab16d31715614e3e107938eac570b545a5562985960ba2350c6b5046d1076350855c8833107420c562780863922b12c2bd0471510e15e9442abf31e6498b5491a3ca48041aa8fe6a78715bc18c46d985be1b64afc515389da52440814fbd8e1e08349e14fa99f5206340c18fbc9f533ea40bd81871f793ea68a981811f5145f68be962502fe062c7dd56259f4e06148a8517da2fa3fcc0be91a8ac47131c2628d62ac432034287561f89da143aab6c2af2ada5492b0ec50f0f460412a1ac4e70889003e0079434ab931a6cae45271a62e49c4ac3558d85ca5632af4c4df2bd1513627c924d248a1f3c081873903b602cca26561b85121d1a954c06d0be24aa2b0cc2d51c3d583e077960f0219567eacf88acac2f4beca2e83b0a4f74cbc93d93baac2b49ec38e55cb89aa572c3f752538bde494ab09c5650ada1beab08c5652515583e10c82a4abb70b94a9a948301a908661288218aa8b55140c695daac1b182c3518726ab1b03bc38792752b19086604786850431582e2819366997709cc65d5609855e1c72b03c6c707ea116a341c59d0d05581604f948aab5b1ce435c8202aa1b02cc93b4f3f85b6057c16c84f91e7e543412d421da4a21c643e58793043a06e2a68d4d11b6e30fc2f88ddaa9a356b42f694d0ab5b56b461e4e038582380ab01c2c10d321ca2b00c2c1054957fe2b88610abfb125407b551585ca1c3c07792752a2a4a7aaf9c6cd2be557ee367874aaa2b17f4a8a55f9842a096a1fcc3f90d1157de3888217054957d62a085470c710dd62e5848f06e9579e15682e8a4bf497c42b80952bcd576635c95d8abc757449408836850b1b54380417189be05c2101c2850406578aaf5d5f52bd632b2afac6290c3e32a2af9c48326cd57c66fb95ef89c21824a91c6a30e494f7e16f95228e57138439587290bf618249ef55ed8b261532af5c6231bb957a63528724aacf1d34a9a54f585ba559a954d45729ea4aa2af3c68b2aed57963a99534abc7096caf0c14903b5577e10a81e18d3615720eec1e105020772aeec5df0761576e0c39084ab47568c25a9302abb31a2c37e46a98d521a6ca0055d789aa48aaaeac6a90e05574e33192b4aba30acc26780a101ed573e1f786b908bd4f9616893e4ab9b1b2c2e653e785a6506a01dc03b27cd572e451877b24555726354854cab8f13e40814697895e0eba349c6970a4a1a4aae2c2cd2835500631a9400ab87031c6f755c1800e02a2adfc2bf2af61cb2adec239006e08daaddc4f905b2040aadcc2bf0d66137c39654df85b2537a956c315014a4ab2adbc4dd076a12d421855b58f4220e25bdcb7b1a2609bc5c355b3895a04327e3c1831f8d56c60759008ab5f226442b55ad8bea36d2ad5c32f070106a60d48ea4ab5321d43d455a7855e490aad2c48107de568e18492ac82cf031c0b355a18ada184aacfc8750ca14926a3282d909f24922acec2352b0a050aacdc5710c254c863899320ab330fbc240959789ba0c2421455958a76184aac9c0c70182007aac8c4dd2aed563e451877b2ab1526e388949aa9970afc35394caa5871374961558d89c21cac2fd9514ab1702cc6f755898f3e561e15582e8aa5f0b74a974a29945228b400f4f4989f20b6492692451e91516e16f945aab0b) (ReplayFast.packedGroup 6 0x3b74371835f08a23c8a122c7110e1e0da41b08ee51db6074622886e28083065414f829904b205e40e896c500825b04b71824526d70d541b08ed2848b0754700404180824dacb768e0d1bf237f4122855502b55bb606f936b8e221c3c7478e991d123a1cb6186e3086a0cb49b5957e83a307446fc96e981be3a120e8c1d10b2e387492cc0df1d3107460208195053e0a6412c85a303a209147448e9507763a2a730c0eb01ca3a342118e6083a315e40ca8179096212dc9cd87c31002074421a845d24b23a2406f8e00a4b30cb41a081d506aa3a3cb6080db27fa075e2118e7283ab0d047068df1068e036c6fe8ded08464ff20e8c1790af24e6c320885f0a620654389870d03ae07540e881ed03ea184c06f8e0d1c2a3844348c5510c8e16ba0ebc57902f23bcc0eb937f1e061b9477e41d79c020da4b6d8ef083a305e42bc939b0c82217c0ca81d503a219140eb80df1c1a0d3470241d782f216d406f8e0c83ab37c4747835526fe3a6c3728e9683a31c3c0e883410d2207546348c6d0c3e3ca43768f5083ab1c3c0eb8d490c4607520ebc62903a90746b7681d103ab037c70a41d18e1e075c0e881d524b234fcb748d26addb317c63296e988765ba437696eb9e460d5470456e99e7a0d5471056e79e065b9677483491c415b8eb718e091de20d2476d56e3adc637f41a98ed2adc70d141af8e00adc30ff424948498aee2122b6fc453050d5b6e3768f02adb3167422c86e2ad9f3af40288eecad9b1bb479e56c58e261c4408d82f50aee1532b61c57f0b023aeab60cef31dba0d2470645b78736156c2db83e4ad7f0f84b5cc5ed07fd55fe2aa8347269154f6202855f0d2951562c085b28edf08943b7535989ba4d64218532d8c424b9294ac2cb09da4be2916c07b2afd47f615c85ef07fd099e13385910b99478e15f84db28a945963f387eb111b1e64928880d111a215a234c09d2a9e4a6423441318062158409841a3857a068ca81863ca22344447fe80e91f19444607580e52221404ea9e81812d9d1a4e34991eb238a0d5c8f94fb38dd61bbc7d9834120265afc7fe501386821bac3778fb301d61bacb624fb39f660d2c1a98ff09f673ff41a792068d271a4c8ec8343240d1a4e191834b0d250cde0138336906720cc226458d8b1a4cb2349d1d1068a47aa237c5690dde1bac23791d90dd61bbc2378ffd0dd61bbc2e182672d8211be8b2826708de15a42b2856b0a9e1b9c37591e301d647f48098fb3006a10141118693282147f6375856901d63f528f1d1fd20120d7c8f151fd81d617bc2f68fb320263f542028f35006a4a528b2c2670b8a15a42b585c30b221bbc3759165230a0d7c1a296cd1f661b540bd953d1fca015c0ba518f806a04c2133c46f0b8a15942b585c30dd6099c8c78d5716fe382ca5295ef198630046a6812500da17c481c518f84ce11bc2e285690aca170c37386ef0dd647f45cc95e9294a57bc5c88b39231e2e3a8fec6eb0dde1b9c2e185650ad21714237826704e247f47058277173147f666e95e9294a57bc66a8bdf19a6463e2f8922c84cf11bc2e285650b8215ac2e186e70dde1bac8c7826723fa5ae45b0826b19695ae68fe86eb0dde1b9c2e1856b0b8215942e2846f231e099cb5c826516e55ae623786eb0dde1b9c2e1856b0b8215942e2918f04e2099a8fec46f0dd61bbc37385c30ad617042b285c5231e099c35c86d50d9e47f4b5c827117355ae635c86eb0dce170c2b585650b8a11bc37785c1231e099c36a86cf23fa5ae4b5dc27117255ae637586ef0dce170c2b585c10aca1714237918f04ce1ae48af51fd99be457c66b42679986099c3678d592506187c8c882232461099e5bf8cc304ce342a8c7d6b9231e342c1378b7ea31f2dfc36a820d1aa204f411b8c012db617bc90d91fd231e10ec2319148ad7309b413b86b916e61b543678b9322be2e6aa7fc2af29fd51c6a77923aa43f487c36a86cf1b31487e68f86cd1a4d11a62348ed8982b5aa460a515f859a13c4a38815288df17142e085c308de2e5c13b8d5488df1bac37786e70b8215a42e2915f23b211bc13b96e088df2e242378bb50daa09b45be446f88d611bcb5c8bbaa2bf457c37586ef0b8611e4b61515f8b8a15a42e086e70dde457c1ab83452dbe1bac37785c10b8a5b8413596e30dd61b9c2e1856b2d761b5410682372db647aa8afc6eb0dde1b9c2e1856b0b8215942b485c522be5b64b5d96e10a9e09b4b71820d027a09dc5a1921b0bea487ab71c27716f95b865c4805b04de345436a8d7308e63ff2b6fd6b908f62eeab5dc5c10b8a5aec66696dd84ee2daab10c4eb2c425122b5dc2750b8a17041398b88a2bf382caf494a52bde1c9426d96bb1af235846668c0b1aaa2e246b582ff024a11d48af56bbad762e5c1388cdaad775aec5d68b4317462eec23a806d05fe410ab5dc27119fe33c4b5d8cf105fe339ab6dc28905164c044498258adb317142e08d7f2daf09dc5e056d589ae10a27dcc17b1f715b4e04a842ea2cb45947ea56d18f32553ab66d6cd2d9f05ec7d956cdaa7a3f5444983451fc95b2e25a84a708515b2661785f51b4d5b1e26b84292d7b12b4290522dad7a48b28aad1551f5605ec7df5155830e06048aa51bb89ba10a28b2c18722c9463e8c7817b237546168c281871ff9570600895c0ad8b038c7f293011f395b0e7fe96c18692)) (q (ReplayFast.packedGroup 6 0xeec78541d79de605e402e83412d820d4c07293fd03ae3c8a122c0eb1e45056e0728e7282b304240ca8e0c82af1c4c38882f72bd904260208157021237e46fe8159009237a20acc1591c0216040bc87110e1e056c42f864126624e6c70e82412db1056e0ac8e0100aa15542c08179228e3824229815b1c3a21a42d783411d1a49f470a415ba6020d042d941598aaa16040bc8051068e21a470e815926fe38643728e2082b315541a3805110d238742c0870f10be190498c815927360cb40e68241086a4db4122410982ae05e4084804506aa056c01482a1a77a55fa0adc355008a15fc75c815b1dca109c15085b4884f0d54022857f0e1e217c320931902b24e6c19681cd048210d49b68ee3078e390a0add389263e109a084c157008205e408d81091d72010c0ad93890c82217c21383671dad109e2c0888b05434dbc32285251dc1056e76987110e1e3b9421384590b3a4c042a786e3068209040ad4109808205e42aa83611bda3934084929d10c216cca2a96c3067e3b32084c179008237b47268361054221247158ecb02123992715c3610aaa1c44387804302b609040728e411cd21154b3f42a18aaa00a41b08303071e4e141fe8179008237b472687130e1a046c01b80891d0e010c075815b048202b409c81330c323a6477b82a11c553a6638984bb054612c425482f72b021a0c2298f2c9d0f022401b871309760a8c25884a902363aec76682f70d0604e40564e4d86c2155414c829f0d7215f412d85b310c2217c94e864127123aec765805522e6042475f8e6508a64b1a6f6c3610aaa05e4388870d0aea37b42be85b310c2217c94e8641270a4e241fe86b704663a1a6f6c57506c2155438984bb0e220a8c25884a90e1a046c6f682f70a9a1a0c2bc85b310c24a749c2884907fa08cc35b4ded9dfe03ac3748ef09093039473e44278e2612ec15184b109523b9476982f70d05055e0ab88491bda109c0bc8e991d9239342a98e8b81d63caa726c35528aa21940758261284e3932213ce41084e3a2a764c8491bda12ec25884a9096e03ac7174e8b8aee1c4438686b70466390607580e51ce137b60ab8ded1d7a0ef47204e8781ca39926f6c1572d8a37b42cb8e4b9d0a3c541e38e4a9d0b0ef41dd8e569bdb055c4248355008a0c8cb6285790b4a05e438785a31bda3a147a9937f10be19040ac81cd03fe18fa742c6f31ead37b61aa80450e1e21a444585510aa61914292863f1e8a07b40a38e869093055c0208df91d0a21243798e2090930144b62817905220a7c70c855310924ff41fe84231bda08e411292f103f63a2c70e93310ce64eba745c70d0e1e1ae42cb84551c2a3a346828ccd1a0e457c67c484980a20d0443488489d0b5b140bc8e0906a24e64424ce1d0b2e091670a83c71bd1055eb6285790aee0bd40bc871309760a8c258829909521c3c14f811b048a37e470086830b32096c70e8e15048e3a344248e091d0a3a2c2928d491c221a4442f86410c52055a745c1fb028e03a46f64e858b4a1bfa424c291053e21241b88ded27fa108470c8239044a4bc40fd8cbc848b3a141228ef70a4a19ac78142459d0a09142bb82f50e2612ec15184b10952046c3418e8b1d2a07fc2924e959d8e021c793804306d2222a745c291053e21241b893fd084208e497881c51d0d3a160bc824500823a5402a8e852d8a12c42bb811b05ea12a438984bb05461a0c2a885791d2e3a2c74cc0eb1d7d3a5e0758f2c9d2b15440bc82452d8a15e475d8e8b1dfe5b6c0758ef09d174d7c9c44245ad8a0bf432285251d123aec77b80430aa2191c77d85971dfe21a41a0836927fa091421180e51cd13a26b62857705ea1c4c25d82a3096212a408d86830b323a247a78647010d3a26b62859905fa3a247a08ec90aa2010c4348369048a21240728e789d13191c0758f2710923a1e0728e769d0b114c1b883389cc3322430f8c848f831c3caaa42a180461544a5b41d587420c0a020c19500820754b77804103aa0a84b7487c10a4a15f40ea81792712190442f869110a11f060ea81790c8a1f042da834106ce0d8476b93fd01be39823e0c85f0c824e24b7442a1808207540bc87c1054237c676486651d9d0a86150804311160d9c06f8e8a8f830a8429287c10aa2214606f8e928f8315f42d7885f0c821f049c488511d911f06b74804310d10a862be86450a4a1f047638e851d92154442885b310be4c6402782a090a30d54150c2a11d751f0632285250afa010c998864110be037c74a8e9326de0d541508e888a4b1c4c3868e8685431c4c38782a0848b3bc476d8f290b325b120eac19502f238346fc8df1048a14947468e150b32380442881d506a23822292c17926c2190442f87c1107a01341238581111616bc1a085250aaa154c3618dfd1c3210f49fe84211c113a36389870d0c8a191c7088e87838a566a122c17926c2190442f85810e261c44387811b2d8a37f42aa957f0b5e380432282f70a9a15c470886470c723852020c195053e0a6412c81790e221c3c02082451c1a37e46f88e1d0b0245742ce86412d8a1b8c42f8dfd08a24c347044245add209142ce9258848b010c17b87130e221c3c08d96c50a9a153c2ba82452dde3a3437184511d0d3a363ff8e989d0f160402187ff0b663a1c74b8e8d2dda2182b77c0df1d1d5bb694e9172848b1c4438782451e76) (q (ReplayFast.packedGroup 6 0x5140728e0480670a840a28033012a38ac0ac804109521c3425b85bb0aea10c435e857f12223c5c2058baf173a17b496e4911a78e4a3c73c46bd9e163ce41cd840b173916ee150855b028a00cc71582ef02b2010438987110e1a1c3c08d85bb12223c2c1cd8ba5121a24245d38303174617842a687f10c9215e43208f370eca4c9c2cb8ec31e761af49a249118b760a84715804112220e6c3268ba292230a842ad81591c5a075494e88612afd16ee15081450066056432285bb054238ac1918159008239ec78545bb8ab615fc2d88861253a4f1c292c1d51c590a860a28e2b02b21c4c38682a11e2215c4308864512263c2c2bf92dd080e102c7838f1706031bcc78f42a1828a0254715832302b20104389871102360a84aaf83010aea14942dd84071722244476545bb8e261c443868f271e4618442dc85c7120e1532292c4bb096212a425b857f206e4cf47174301828a0254150955f1c560c8c0ac80411c7a38ec205837b17210a860a28e2b02b2010415083010a4a38f471d840b172224442dd8e391e6516ee38987110e1a046c2b88e330a9a16ec3084e3d80820e7404e8b9c8a4b38ac1508301028a01042bf8e3d073a45845ce864b08163d342928f449c7b051415083010b4a0c8c0ac80411c76102c1be8b9086031bcc37a8f3d267a38f2150ce2b02b20104736804102b20f54247848d1729075e0e28618828b38ac0ac8041095212dc0a29365054210a418081d7073a39b20ebc301008205149b284b709520a842148e2b03ad39ee1cd837d171d39e62bf864d24fd075e02093651c7639e41fe81591bca075c7194e799c720564020839b1cd90c06020814526ca12dc25482a1085238ac0ac83011e1639e47888e6d074238b2736c48f171d0c060a282a107fa01049b28f1702b238140ebc1d727810a860a28e2b02b20c047028045005238b473682a11e1539b602093651e2e05643898711023615ac73c8f11074239cc7364e798ad639de389870d12261842739c90d0d2139b65c884051e0e1bdc78f41d5805e0752489c6671e3d0c06715891307360e741808e398ad61c4c3868e370c22196c1dd8e3886030e7402081591c462e441808e331bca01141504e2386460df2489ce2b008224340ac8b8f06461c4c388811b06fa15ac3484145828a39b471584a9096e10c4aaf85750dea39cc389870d0afe388c8b086450c9a184473b41459c5639b476489131ce205143798e80828b39b4191815900821c4c38882910e1a0a7c08d8e7b04723a640a2800d0a9a0df41dd858f1cf13b26020829109521c3414f84b70ae215d4ac28e771cf610c41cd8b9d174a1a345b149138646056402082910e1a0a7c08d84672abe244c2ba856b2b0a39ec1bc8e989227119c19187130e2212c425b8ec908b639f421c891317263b2eb4c854c9d93119c73687130e221c3c1dd8e790b2e153431c890706ff171c1bf4e9997322e443468b609d1b3b0c35c8299053e096c0c0824716f93a1e389870f03ce5542732c1812711393631186291b411a462de854c82b30d04348927302b239341a783491dad393670283431bf905661a0869124e605647008ed306b63bb2348c3410d224ff4715c4bb09520eba348c1591c565b8c34886f72dcd38ae715869102b24dec720ce411c023bb41b28ef09c833904702834b1c1139061a783531e0d38ae3488159008212a425b8e2b00764bacb714e2b85220a7c35682388d231a440ac887f9c1a3bcc1a78f0a90d74dac70083471bf91a460ac8421a63a38141aa8eec82b3108471581570682056476e85f7a4e614ae02084bb09523bd41d941599c560d041b381590a5606142fb92af1d7117de08d85770b5e3af2295ced72d8a166478a96c50af201042fb86910a5517de939838f00824bec0d8886110d621fc2e786470bed21fe020852b9dea3c420acce2b06823b5c020803b27fa1ab40ac44219c56055c1a080411c1a37f401d93fd0842154c3568e18884338ac6fe96c50b3238541a093fd07fa49cc1c780410076086c97d81b102ae3834726852b0a5a38141b1864b1c12108470c869510fe21b42fb8e409c9b046c7158dfd0aee16bc6fc96c50b32385425882f709521c4c25d82a30d0638740ab8e0d1c0a04541a093fd07fa5b142bc80410076086c1b18e0908423864339869510f61d942e78e419dea3842715ce2b06b20d847024e2b82ae38ac7064157823615ac0ab4e2b86b63c2a0e8c7110e1e16740e84ded8ce61dba3e1c029278d16be389871105ee59aa020c18f0081163622a825683af4a3c0eb42578e221c3c2cf82570dc50ed670283631c11075e2aa8361270905662a98f16826b4a3ca2a4109a7361b042c6404185320a7c020810902b2065476185af04b6075c77981350f8612ec25481c5076a222e1d9927290931d8437d43b586e2091209ac2f70b5e3cec123871309761c44254870f02363b743e181fb026a07140f6854d1e660ed471985990742318479b8d330c4234ba3e1c15b0112051c37f84532b01075e0bc8109032a3b0c0ac85af1e764e243e1826100860c8c4248edd0052075a424c1950212056476185af1e7605e49c487c310024cd479183230e1e5b142d18849111607b431f488b8e1a1c3c0728e73028e1bec434c51f0ec121260fd86650df6051c0ad45258cbe14922d7c0eb2d9a3c8a213cef31e6e) (ReplayFast.packedGroup 6 0x102e3cc92512a9e102c42b45858aea161450382f705f6043c4e888cf1e861e5c9269673141609b427d92cb243e116a2c2c2f505f6135c2c2842b0b1b1a2c04a94f68b0b0bd417d96d48aeb16bc23385751406161415d87150a8a14dc2c68a150c2217b4b5f93bb0426283c44c88a30ef64c5c49a85b1143e17de28d85ba8b634914a9981ef12c916362d784670aea280c2c284d50e0a007400682f50b1a16c450383e901523d0c04e875f0f2e43ec9e7910a8b6316342d784d70b621e9408789d12ce6233a2ddc70f09fa49b22d8c2f505f61e64928954f10ae025434584308b1b119c2ba8a030b0a1354507850d0b1a21322d7c4670aea280c2c282bb09aa282c2438a0f0a1a5afc4268a150b1b1e6498b81fd126916162778a0b090e16122bac5750aaa13642c2c4e9141d15d626a82f50aaa136450796b10a19156eaac8a068aab0be417a83ae8aa3101420394f68a570be417a84dd075d149617b82f506ca0d4c8df430788160c1a291c17b03a50c0e1b3855500520c0c3f98304893349941ac93cc88a314c429d861486e302745b24305807e0d9c02e4301808a0a8e01385228543155c2d841d781ca44320eac2b90bde131c38e41d18ab607520acd29f09b6044202bc035060900ce02b80331e0e03ac70240418da2116a019c057008200cc78b404180ae0c02019c033008200ec148829f0d1608e4211815882af2e041368b7480af074402b80330aee0bd4020871309760a8c25884a9023617dc77a8ef71c22055c2d7868306e23ccc7448e9483a3015c01996c500820c8c2fb852b1dea43740e883bb1e8107462c7965480af015c01996c503a2055c2c78e01077638520e8c0330a5643742fb9655006614ac86e80410bee00ec2bb82f50e2612ec15184b10952046c341837125a5015e019804125f607f402b4087aac648ba02bc05700665b142fb81d10c92075c1c08599010d075e2c7852483a3015c01980410bee0744b62857705ea046c2de871309760a8c25884a9070216bc3418e8d1e7507460e885f700650746258803305ea046c2bb84a90e2612ec15185a500ae0e0434185df008200ec1d992d321b9056629590dc826b07f497d40578066015c1b883770a56595486e40878c9a192479b40578bbe00cc25d84a9111500ce0ac8041023604d42a8803302ae021c0e885a12536015c2d782410aea225c95792ab070610d422881d705423b8c1e08e4285431f0c3f8929d110e21841508f4d07823962150c2a107823d3c2be93768543378c72b41d18066055c09a811b03a2075c17b87130e221c3c2cc854d2506199479e41d79ca20f0479b41d1810e154409a81590c9a075c75c8581030a010c24c885f0c824e6c34882410066055c715815900821c3c5c78ba70706074477286c109122e7a0ebc551031a05642a88087026a19343e1929d10c212641cd8e2b00822e8c93f857b1be1021e09a80870b763b841ce8e36810f38ac04381d71dc1021e01981571c56021c0eb8f32810f1544014803302ae04d4150838326224a7443085bb0aaa16140ac808728aa3b1a043c585006615440ac811b0b5e15d47a29325010e16344284585831a1542150c03302ae1544715815900822e3c0eb8f33030a4abc76340339c5600cc15081d71ded0a860198ed305423bcc09a855106fa38ac0ac8041073606345c742a18aa200cc7698029026a38ac0ac87130e22046c2b582a11dee156c1cd83030fea21b42c281b10c763bec2c7854d14063c0c37b837a8c7719249cb458580663b4c09a82a11dee0e6c2a8802902b2156c18187f10c8215ac02087130e22046c9f5800d0a9a16442ca8eff1cca3aea2a8c0330aa2055c70042a18066055c71582a10cce3c0a2a8c0330aa238022b8c3c11c8d1546715855103ae38422a8c571026a05640208e0d1c2a37f46f2864d0aa2499494e88610b5a16046fc8057112d15c609a83c11bd114960758f28828b03ac79741359c5604d40eb8f10826b3b5c0198eed02ae3c2c2aa81590a4a00cc77681571e163b5c2aa81590e261c3c2cc8585028a191431d81e71c5a3af409a81d4828b00cc77681571e16161476b855502b205142da45259e2a378c0a2c861253a1492019c0330ae205147858585831a38120a2c5711c5615ac73b856b0ae2051419181590e261c4408d8f110cc23c542c285cf0f8215342c885951e323af4b678e2d022a156c17781d50fe24c643b293790ce63c1c37a8f168f8315c478886611e2a173c0a2855b1c560564020870f001a4fac0d88e2d0742075451f87f50c3e551a330c5710f82198478f47c18e26163c38786388ae31c4c3878e850ae2163c33186388ae305142b8839b073a38ac0eb8e368ae315c41de8e508ae31f04715832302b215c474287c11d0e38ac15080330c9a3b1c0c28e108f833a1433283bd1cb91af62bf855529b516ee71581d68ae30df46c442a18e261c34aff41d78e261c340eb41459dae0ef47214033806638ac389870d028a3b840ebc57103ad05160198ed71c56056402081450d222e3a0a2ce2300660564020811b0ad6051476b87130e22241c2a6858f054105162b580331dae01043898711023616ec0a286491dc6163c3e0854c8d230e7c71445bb9dae3ba433082a187763b8a0a2c5c7123a1a42019ce2b02b20104389871102360a84019856b028a0e6c7398b8e828b))))) (q (q (q (ReplayFast.packedGroup 6 0x29ea2adc5251472151429b82f50c3225440369317208e41843cc839b0ab538be099823a9c5b4a642884935940601b449a4e2b9bd203da714c09d1445388e274881e9c2b13acb1c4a558a4a027452a4e058b8e0df26f8c3dd150d37a63cc8b9f909a2142530c2d7284529262928a5494870b3470d46838d061432516c2df2a7128a6059923692af0274b5b4509a5c61422348c3070d22274227fc69109fd241e17c82f5290123ce17c82f50a4a2a4c26d9373120e255c47982cb24e2520451f498b80f6431a4b2c4d32d55241e26d870d05f20bec48347f58fea0f1c1dd90908feb46941de90968b630ab4921454989b613f43a8852089ff0c1c4e8830705ee007400a8549142a262c4b287f514321d7429084fb09fe282c46780d1017644c42d8913a93170c1c3ab84fd12ca14822a4c3070a92287c27e89650a421d443fa8a1892cb136c3e1c5251431152632285450a7e1cbc30f95c50c7222c43be896513161f0c2a4921109b2283e1eb8a0293171c340a98a188a93259417b926d0f8613fc908854923fd259617b80ef1e26152477c490781de241a4a5c965146617d44a549658bda17bc49b49418a4a27da48cc52514f5244e26d891189f61482483c4ff097d222e37292b48ff759141a9836906be470a1a2c34506a23f3a183c3070ff5100e28084028ff70bdc17a87fb1f9a3f641a18fe68ff70bdc17a87fb069e0d6c8e047fb85ee0bd48e3834923c91a4e2e383788b6313fc2a4ca1f119e0ef41dd92488a571364a4e45258106006421bc43705ee0be417d85251166147c28a851b06863c0478184be8a4b0bdc17a852b1da21492295c2f705ea5b8a292c2f705ea1f0c349443785ee0be417a82fb068e1a4c28e85172dc63b4425f434785ea147c28a851b1dd23b9c936401981060064183c52505ee0bd4488401981060bdc483801906b60d0c1ac8913120e020c00c834306b60bdc7ec4019920e0d1c183801888170d84aa440198106007400a800d05ea006420582ff14520ec42ef888a88170d1c15d85450a7e14dc2a4852b08161e844528845277625040fd8a70881714ac1a385450a7e14dc2a4931703f22502183c17905ea1444426879924a2102c21b954f1c0e215ca0f802b0abe177c1d883070ff61dcc09681772bae262c099893703fe16c2483c2f5120e474417b91bf238e020c7e583550dee4722483c08305ee0bd44838919238624761b38fc89233241c17a82f723821bdc8e2490781060bd41a78fd501060d341a782f51f9e020c37b834f05ea3f321a3c08305ee0bd448383471223221c7e4834b1f95221e1ab83451fad0d1e17b82f512223f9c7e58ff11fae0d1c443491185ee24441a183591fb2244e7f286f71fb5244617b82f51faa3f347e4834d0dee3f3a483c08305ee0bd44888907109a1494288835b069e0d9c8e291c10dee470a292c35f0a49241e04182f524a2241ca0f85df0762016c48649118106016c48c490781060bdc17a8661086e14948e891bf06aa471c443c6f7291d16be2d7954e8f8f59d498b45b190ae1a2caa780950e2a151429b82f50362184c98b81d5146656dc528455b909a14422a8c7c7281d0cae26a83a3283d020e2d880830656221c3fa8a490aa2156c524801d001a02a404e91008ab7221c19587f51492027444385b10ab60bdc00e800d05ea02a488586f706f91fd62d887f51167147c28a851b1e363c7c936488baa7e507a443c55b0d22123c2ad47c1841a3d1a2bac68b29ed100e17b82fb29990cae2d884d5247a100c19582f52d61100e0418403109a10de3cc92511c0e0e84a0f44038b62135491e432b8b621354201850f09ca0caa201c0830ab60bd4426840b0aea288a195c2f705f61444287846709ce13ac51394cd147d0baeb3c884c810716c4445855b057613542a2853f0a6e0bdc2a482f505f647448df8083110e471c1bc85c70dd629c48e7843914c2116c2808a812aaa187c8e640838b620bd426a82eb120e020a175c5b10ab6135417a85751221020e17b85b105ea46fc76a8ed723a2222c26a87150e0a0bac271926d09ca143c425884d0f324944aa78e0710ae507c01585590f82019c2f28399103e020c33a843708061f5c1f688b3104a0cac3b84437887e10dc8e786ed238d15d624785749223213491e4907876213a42ef850f252e507a445c2f523a23b5c76a87c28feb1a442ad45b18ab60aec26a86910b621fd4443c467091212442478a6114920fa4aac809d10db1e6c415840c8feb0f5434884d50fea213444347f585ea1e64928941f0bbe0ec43488f43111516c62ad86910b621fd4436852b09aa221c4269251283e0bd42ef83b11117123c511488788ce2142436c69109161fc4511452b949214ac51647f58b62156c34884670576135417a840b109a1fd44288a2d2ab21e8445295dc90a313a428647f589221a423f8c4d90aa91f0e28b851d24d91f067a18a228d230bd417b837a8d0711c423b8a428cc30aec3cc92510c2354ac703458587aa0f7451945758f3249449fc954e8ab71614507857509aa0bdc17d86110ab6143c27284e709d6282ca668a1e8ab715d415d82f5109a1e64928954f10ae0254345842f0ab518462c28a0f09aa184442684e907aa1434501852b0c7711dc503461185760bd43cc92511c0e507ca9585df0762280a2d8c39d0736541a2d7d281283d) (ReplayFast.packedGroup 6 0x146429f89190eae14dc00a800d05ea197c33181ff03fa225c2ad81430bee18ec093839f0736411481e817f2065049e006851903fa14dc0ff8143002a225c33182f705ea24dc093915b06fa280a093c53f0a32191417b82f5024e06d4476817f207a16dc81f48ed8a7e146432282f705ea411482585b7868616da2fbc53f123213fc10985f68c77243449085f511ed0e461f4809d0722207a1bfc53f123222cc27f430788ce0c1c1bf863a8a7f266c4a8861d0992594429f84c913362544275861d25ca143c16c894b11da53d4465499b8a3214fc507899b12a218744f584c92cb9283e1ea83d91405266e233837e92af408c1ce90ca92a314643328519010614fc51f83d50a32020c29f8a3f05ea197c71b494b859a0b4c4d848ed8e0e1874425884d248a4a8c39b8731059a275c4f1838711cf37ec1e448d385a64b9245cce2d07f11fc623b89568a7f1464483853f0a32020c30e82f905ea3b2c27584c925ca143c13c884d0f3203dc1d784dd14a914fe17a853f076115563cf81528a8b5854a32453f8a32196c483850700321464041861d1526132417b82f507b228641bc846728460b344fb451985f20bd42a2851909c20eba28cc53f123214642928df08a8b14fc48c85850a3114fe3f8853f2aaa1464764801d002a15142aa848b090a554c068851b0b760f5c4698e29144e02ec72f45559d92555428c853f0a8a0f6c76495550a3214fc50785459466151450a848d05ea2944aa9809d05fe399c2fb454591ce007400a848b090a554c52880d114ce027405d8e5f0bed14feaaa8ee11d91146628c85450a7e55547648555150e156e26d8ee3051e4a7a2aac55b0a8a14fc7648467123215544988e051171155628888550efa213429288ed0f320be417a894b252615524a5c2f905ea4a4c4e048ed928223b44a8893b8596561a2adc5190a7e55547648467021e2464288884d0f32266c2ad84dd09c2149475d89f68ab7266c2ad84df127514662a2853f2aaa3b2439f894b0a32100a49dc511109a1e644e0893b262e38a491d493b9276027491d45558a2221343cc93170aa92706498931713ad252e387899b24da084ca4e894b0ea224644e089f1126217c44eb49c18aaa381447385f11171155670288d28a8b14fc4e085450a6e155430a49c18a8a14dc4e08614950f1c3c27e851b0a8a14dc30982f905ea49b410983ad1297252c54389510be228e229fc5450a7e07bc31e4ee389b616ea770c51b13353b56b5185109da752348ed4ed1857e514a435c86b2d813b3615b92a89d9714945494ec9aaaa13fc201c403123138de71b920e9d7b17c49ab49c189c2184a20dc01d001a0bd417d95532796029a201d3c908060b94282801d002a106c4a044e381ca4342201c40313824f244cd84c1003a00546f795db0e9a48fc426879909c6137475d44e38a0e0bd427187a324761ab4b694403a7920b94282801d002a100c20dc74d2bb60432201d3c90806266c17285050e1e106c9e4899b0982119c7638850883713042338851109a03bc17c84190c3204343798015003a035426082f90f323af420d84dd0a4a0ab43d180f9147208340368239057a25423e1c2af2775100e4e093c905ca100c24194830912119c3a687c307c61444763c84d1d7b1e6475dca552475270604193c91382559c75cc525150d270604189f104da2702746c2af260939de2648e789cb30f747024e5788e24c12702c4c9055a4a52503c4c71d1925de2928976926b4ad4376940a8d270d547e5408381060bdc17a8e59140e38141838a0b120e1a4c15689349c0b281c72c850705ee0bd47028492940f1d4c28389871416281c3748e5694170bdc17a83070d261f0a503c753130e123c3e184c908ce1d4c04182f505f613a41ec850b109a1e6491d80950862128c30c4987803a003417a82fb09be1a9473b4935acfa13245058a071406139c1ea850b109a1e6407c95d1126a54844c34e598ea6396274ac4710176454a746c2af25293a26afc884c9d0b0f54287499b81de266a4d3d2992ab1260e3cc95588f47149491d809b134d119617294828107020c46582e50a0a04343a9801d002a576a041c94108ca020c3a7869108ce1e8c25194ca88cb131c26289f7120e275a041c08308c91e8e274808328f225843d192fc88cb03f47448e8508ca278c4ee898301fa007400a800d01a202b404f80bb219d3a2617b82f5060e1a4c4e84e8581fa0bdc00e8015091e120c4e880d113c60c9405d91289cf705f40bb4e798a164a641fc47a38f46142a53ac2d52d55020e4f583d9120e020c4fb48ed8a4a23b24f5c3d513ad26ee1eb83872231266e387955c9233246453a89eb04e61d644dd899b1086554a73bc843014e10c2739c2c10c0e1c9a483c4e1120d103eae8941d081d3966a4182e508cb0bdc00e801505f61d4c95f85010d9a033c2324a81833601eca304a7b8d7250221d2c3d7074929d64f5852514f626ec53a89eb0a4a29ec72c82ad003a003405484df2996490c54049bb84da09cc4dd899b1cdb08347214e59803a00340534e579c260442728c1430475391e27094ca9c871a9c71ec2bf047138e610682df2ae538de8e883a120a5271e15789448c33119c26b84df09ba12a425582f90836149451c8a7b0ab61864288884d0f320fe44d382bd0a4a27dc292826d047208344e3461987aa)) (q (ReplayFast.packedGroup 6 0x199c30944278b7e4ea2122c0331d66088473e415b80663ab40a28e0d030e009c0ad8ec30086091434884271e764cc43de92b728223ce478583650de63c8a213d3012ddd09160ad8ec30066065c7568e0d030e0a6414f86331e7609149808e8f04b25012122c14502b63b0c0198ead1c1a061c0cb86331e761c4c38784270cca4a1a0adce0d2dde38340ad889308a609120adce0d0f5e00cc148829f0fb2056ca0c8237007202b407584231e451f66044815a8f5f383477980451dba21ac71980331d5a061c78587d90fe650823b9caf30bde2bd219bc043066d1b66922922e8a4b00cc6fa8713097612a43868de5005a04b44238e11036219ac29286128aa700cc2ab85531d610ed61da836706d23c1a348c42110fd1a0e01a87f68b431684651861f194d168631486231bad159e7268e60884b19cc2b0953d110a17043b98cf10bde463a0a2ce21028a3cf421285671e064c04348456780663adc2ab8187004e0d549a480eb10c23cbc95b8682884b00cc75b81451e7a155c21286d91c42061c7ab857d0ace4abc78183552692037c072885f1d363a0498c8089229e52f22b3c1451eae1bec79e80331d6e38840c38ecf032e399431987bd06c24adc774930728323a020a2ce21028a159c3778f568acf003421286d900663adc7108187004e1c4c14f84b70dea3d54a0887af0c823994767811d0b2a3e940ba4425912e109478185a11c42037c0758e9b2d1e3cba212c00d112e04743898711084a3cf42ca854d0326159a341c683025d10960198eb70aae38841aa8187004e4d2407580e510c23cbc74092b7282204bc7aa821b084a02aa44bc24100663adc7108187004e0a6414f8ecf04b609649808f03268a1ef495b941101d63d547978683025e1b9c2ab8f3c8acf00cc75b8e21030e0a4414f85670ad258f47aa96e50f47088c5b046d98db2015472e8f03077a3c7a36cce210d23037c74d468380663adc11186e91ea918ce14c829f0d72096c98a4619813a03d22ddc29b051a08d22c2c59108de1732292c6170ade0eba27fc09b06e110ae2158bab08e22ea2215c47708da2eca17dd63705f5106e004935288330f641ee8d888807003436c9400860f0c1c201904f0736410a201c39f0742471a183d20320aa0e748ea42fb9ad211b46b842f9812a48ea17ad22f248e4bf2089c1130ac600d4a2541279c061bcc9304083841a3d2200ec7592a25006616684eb010500569d6884c801b003400e80ef021e246420184e9024e119c24184c900321434425884d248a1e6400a89f7130e1a942924015803a043c48c800d09d2049c23384c90a1a21343cc801505ea0bec91d809508621ab435287a2852f1df4ac34127802a003417a82fb083610aa00ac01d001a043c201891909be3b2c26e84c1002a1a4409382cd0b0a225c9724015802a003400e84a9094603bc17c84190c31049e00684df1415005600684df003a043c201876114160074087800d09be100c3b08919098213a423380148107131c746401d803a00349e4848d1231007627f8110801b049c48c800d052e020c18384e92c860056286884b248a07dc319400d824e246414b83070106241c00689ff13d61444425884d248a1e64917896103de2702006c297120e049c48c800d002a0f547144015803a1d6400a42f7a3ca0f1c9024015802a0bdc8f583c7242100763ac90b6801b0a5c0938919120e13a4b1883070a1a003428a8a22801b049c48c801505ee007400683d50152441c87e83c720d1145615689a6851f18a4a11412789fe146c28a812724da00541474297802a1a0c45984ff0a3e146c28a85bb052e1d22459c4030d051dd695a81108d07005417b801d001a1a0c27f810f0a3e146c28a80a90eea237404e88d914a2187c459924b077a47fa3bace811cfe49b2341c9190d0627744ff89f1098611dc275850d109621349228799265e25840f78931013a5982341c111123213243418a8d14a20ab423b87748d07246426480ef11da1c3447984eb059a232c270926d0a061a0c4259245283523ce2648a5b11ba11dc6f4923a91db250448c964314923b2c23b84eb1d8e1432292c525003a003417a82fb13c627fc4fb870d0eb2137c21889f1012a029c79880f72a6626c415b896122ce24c246ec09d14b5233e27e874291971614b28850f109a1e6430f955b14a1225e30f8eb88eeb269c77546338c663b2a31dc2df0e9118ce91789768bef132428745b789d64cba2b8c2d72659156e04a80f68a7f0b6470f4537898e5a0a295d52902fa062c8db451985ae4cda21bc2b72ab10dfe3ba871c868f0d3448e428f9c96005417b8efb0ae23bb2093c01505ee4fdc7228f211e25005628c80150a7e246432f852a802b005409384d5051e28e2093c4d3002b005429f89190a32049c3198961021e232c97e87a50f3207f44e04127802a049c46589ff0a7e246428c89d706fe0d1c4e0937312810d1e16c84f90e0e14fc48c84ff0c3a1e5c3d0924d248a040c39c83d3070e274425084850882278a00ac53f123213fc00a88b2824f14fc0878918802b0054093428f8a7e246427f85150a36147c28c870d24da0a3c32f929e824f14fc48c810f0a3213fc30e8437068e049c245848511e60b3429b88ab0f3259241ce8e29247114dea32873709e22372093ca1f1406233c1ce82ad28ca558c07c401586fe) (q (ReplayFast.packedGroup 6 0xb04b0194a5253e17f40e840b18b2e4a7c2e980b08b5b1b3c792457f8ba616640e8457d82e25a6c145828925ce1d1431782908af70abcb144573898614322b6d221048e46c22a9c4fb22f1013e02784430ff1153e2b9872c801b0034af8454d801a510a292c00d0d3d12ee00694c4896f0034ae44499801a564a23ec00d0e5510ee0069400884f00343544425801a4f52210c00d1be50ed6006951e86ff00346fb432d801a4e42150c00d0c590a7e006863085330034a504291801a1ac212bc00d1f4909160069332844b003499340b1801a02c20e8c00d0a99007e006801e82b716040218557030e009c0ad939b04d24f8ca2a415b8b02155c0c38840825b07fc0fb81fd0c8a04b490b8669242a056c0c68ff682b73fdc90a92052176415c1b394270f02098494e886524ca0ef48eb91f125f639548c091ab0b020a82096d20503fe07f485d815b1fee07448c0802720ae0e7c02f812c83f71404366874283a34bec8eb905706b607443f99426825b06d43d9812c82b707fc0fb815b242a19b490e415ba40a3fdc0c291ab1caa056a0a2c1452176056e1de91f0828b0eec1e090a480af00dc9f4400180ae056c000814509620a6428f84212dbe0434088405780ae17120b7c4c709d60dfa02bc033053e0a4402b823503f6051400084670e1a1c3c379822519ba337c28f8cd90032330a02bc145000200cc148829f00ae1bcc11b4057828a056c000816f03f6091438686f30aa61c3c43486450cd6199437680570b5a218495b82570aa60624292802728224c4c71d81b51e89095e0198ea102ee1264713424585320a7c01c8423274214c4967801101124acc376825c83f7056c957842082df0514000870d0e1e07dc4344161899a227a02bc57d0af63d3a000c00102b600cc0c4818d1be900d69eb825d02dd00061da92af001a015c01a87a3076a04740ad85a500661c4c25d8711096212a425b80011d4615fc0b081fb0b3e15342a7934910be4c64196804b1c7d07ee01986ff283203a47314161806610d421c843b1d66095c7414001801a056c1da80350f46047401987130e220a44258870f053e12dc2ab81fb0ae650642a682350af2167c2d9845b10c24adc0008b6119be335c0978165006232d43608e7c800300340ad8557076a1e8c3888713023a00d40fd85730a9a15e42d988631076217c98c8861256e1c34019829f0522506411a86b707fa12dc258859f08b61a2c02b870f048a10949bc843900022e4c6cc8d9708fa211c0b084c72d06320436c8898884b088473441fb801a056c1da8035023a1694389871103f615bc2a6859f0dfd07ee0ad8557076a015c3d185a503f63bdc7a2857f2692088c430885f256e4c6437f812f10ce0004749832d086a095a0fdc15b0aae1e8c0fd84252692218495b812d044638ea0fdc033053e0a4411b815b0aae0ed43d185a516c21bfc35c842702562f7c95b81fb10c23a1c9a48de31df5109e38787a319be1c3466e81450bde336c3af8cd9198613ac0e9c2cd2b12512202bc0350f46056c0198ea90aae06243d78ef12692218495b93071ce250647959411004e382201ac7a3076a056c0e98edb255e00cc75480350312155c388870d1de24d0c9a4821b084e218494e805707fa1adc2b68f27278e3c1a0e9c7a302b605143d787bd03a603ac6fe41d38aae06240e987f71bd63bf43ec80350aae1c44386929d256e015c09783fd04361adc2b68ef7278e3bb23fbc5570e2212c438684b71c0238649a193490436218494e92b700ae4c3c79a83fd0d6e15b43728e1108b638742fa84391b2d1f6643094bb0dca3bfa3dec033097612c425484b71d423a8c6fa818d1bd51ebe95783b48f47056c1da87a3255e1694b758ef08f470da41a892af1c010ed60ad83b50b891a463be89448b8b056c2d28033032e1c3c2e28b9b0e1a2e64148829f16fe1a445b082370d5a1a2c5c884cd2c691a460ad85a50066065c38785c517361c345cc8299053e09945b9825b0daa1ae48af8b928ccf09945bf45c5806606240c18e9e884f088c795442584463bf21d6c3ad084a2f842f68be8884b17d42f78ce6875b33a45f585f11a09056e0ad81450cda00cc14884a90e1a0a7c25b83ad1bea1bdc70484270b0a1bc470e82371c32088c2e285951d8a17347088569085237f4202842519e5171670e80331bea0a6414f8df904b605ec5ae44278326109c3788e18884f37e40198df50e261c441488299053e1a2c1118237084e1bac70e4427801a1ae4123825b12fa109a1d6c15b028a1bdc019866702b605141d681930b8a1a443758e970dd63a2c14f829904b600cc148823701d63afc111824719691a460ad86f102891716720815b028a164c37883ad03261c4c38886eb0b8a3b04447843501d63cac79688591d7d0eb633686f70b0a1bc434887af075a39041b2835b043e3b6a1d6c033053e0a4411b84bb095212dc3d187bd043e3a4421483ad030e1c345cb8b991d322e3c2f68f448f4700cc14f8291046e3cac0c387a28f7b12dc258845b00660a7c1488237030e2d845c982231ea610e477e47af8066199a348c03302ee19b42c286f70d2215a410f85cd1c82061c14f82990b2a096c25b84b108b61c3c5cd8b9316e61b0474b4691830e1bc437b8f071e2e58fc76b466781d63aa2112c0330cce3ac41128e628ccf088c98d46338aca) (ReplayFast.packedGroup 6 0x268c476800b1096213492692450f32494491d89b1012a1a2c19e899309ce59cc45f82dd003654dc4d4401b823a0484a2486b904b5002e476800b068a1a2ca7b88dd1361002e005801b014d0d1647684c9055a0d144a680f8868b23b41a2894d8f2e493419e884113250cf619e83ef090655dc36a88bf094628a422f434591da0ab491d88dd068a507a46ec899249a21044c9833d117e036c91b4345899221044c9925f067a137445f8987073e587a0e9c1d3068a09cc4d1434584e626344b0923b08d21e644c987e7109a271c4c2897d09da0cf445f41d3802629dc4cb95e31489004e0098487002602b446e8289057a074c4a6898909f60ab49388a3513a22a0c4d68755068926b627d89d11506520c1a2d243151d074e00980ad11ba0a2415e8345015a046c3af875513d6074c1638575067a27221a2c0ad09f6046ca4189eb1dde0d124c4c2cb059a0b1c4748a8f135a270a461c68b13111f66a358520868b28ec3e3895284b3135415682e90fb255b20e9c11b13d6278a054c7552905004e0e9875509fa516c087825900260d143a386b9015a02a446e82bd118624a626b85209187135446189ff2d5224a24ffc8e314c61b645264345851227fa054c75509fa02a4b0d88dc8153002c00d811b0151004e0e9875509fa02b4005801b023627fc1448747002602a624680a913ed004e3aa84fd0a72002c00d811b0a42135c99c80a90476004c2a092ab023a046c373838303fe0d147d4890293ff237405649f78dd208ea490c3e9081d09660e9875503a616b413689c283a702b446e82bd04b227dc534894d09e209b44e189210d72074a4fbc259015a046c4f5c4d52c6a054c3ecc68b0fce1f6411d4259815a2374144811d0026006c090826d04b227224f1c4d515125aa44f189ea93e35714917896e93d7048408d82370b1a08d24f1c2bd12a5096612c810f01a1248608e892104bd273627e89cc93bf13f4a3d49dd8fd62766406923e93af0af40e549d18ebe3bba4e6c7571ddd270608e812105be096a4d8c4c72a4925de0778976935b0b7408e812101963c32461c2cb058e230a465c47f1195266e263850c9313025492a498787f226224c2c4770ae5260e263956c92ef1c3c172927492c3027404d898c92a31f94ac348ed91da2542494c92d04da24a24a8c97d04e626b24a0c7370c92143a490c11d0026006c09080d12b06035248cc4d50bbe20ea479c75508c915d616582cd11dd0cf608e812105ba032c36a8262815b02b404e80ad021e0cf400d80130136263445f848d119603444c980bb01d2450a19ec0ad021e1d543af809b117e26a44cf861f01b6542a056c10f067a006c00580a7015a15d413989f313b2231c26a954f09ae1e5c92688f30eaa53dc4fd868b05b255dcb5589de91e71234465891913be16b470f82d913f5232e26b89108d6f135c24685208aeb02b44c6897f117e268c26b954f0f2e4934b3989930aea55da19ec0ad023a0cf43aa86b712fe22fc4d189a9059613e4b5788ed016602ec4be92d913251adeaf188ca867b006c00580a7067a25fc45f955b0f2e4934b3989930d6e53c44be46b78596250219ec0ad067a1a34465433d8a72152c05683fd0d6e4472056c8f3091a121c248892112a2004c2a0833d0a72002c9d0801b015a02744a54951930a09cc4e6494b9296254487e835b21e525461a4834f21e9252e7be8f7b06863dfa490c8f3091a25844c6490d89ee2482479c8f30016006c053894b121a25444b0c27313b125464b0846d0eb6136c29084fb12a125863ad84db1222028407e80130036034486880bb12a309cc4ef490d8eb6136c486494b929623ca486c6a51219252e0878273118d24de26d8eef0c0a50f248cd62f135923ce49b811d0242246436a825b2a5e23cc45f491991da25f2479c75b126e0a2416289190f2e49344798941823a16b496c89a90166571a49bc993021e1d6c45f89190f2e49349f2897d0b5a14fc4d4491992322634aad897e91e723cc4be493193061e9248cc00b0036029c48c4921870e505a489c75b12252476352957692331d6c26d86a5091a2436b5e842c920f132426a8a7d0eb62a3a47bc5012be523b613488ec91e709a446e88ed84da25fa46ec00b0036048408d8237046a1ab405448d98fca125495c48cb934609cc4f948b38d961b14148969a852b17e414a8749094612bc94f828d0bb90a561448295253e129c2ee489f87ae4f8244bc15f25a1221e4438f9301ca433a443c0db01be3dfa3fdc2bb07ba0ffa1a2c7fb2c8e221c1a28fc891271c1426687dc910b0b2493843cf864a0f3a43fc7a510d71e64aad4867a9c21e5a432c1ab2d2d218e2df819690c31b2c31b969e90b311c428640c387ee030c22f46d78dba1b5c0e8484188e23b6241dc2af286e0ba23fbd48b0392387a3f9c79924a2497a3ecc0952da11ef621694bf08511eee451877b2ab51ebe92692368f4714043a147878fba1e9470f449f893e111a395c79924a2553c934871a816313f426d874701621d22376d30b25f9103e26780a1081d1b6605d8eaa839320ac3d34043804e05f402187bb273507060e081c905491ac626b96c70a4212b4a5f842c8d0b164434281d08d5313f431f469f87ae21da318c729094612ac3a3927506fd00a6014835b00861e1a316c53b041a14f4298832c8b8b08ec97d95b68b67)))) (q (q (ReplayFast.packedGroup 6 0x2a1a08dc6cd2815004e16b9256801709642ef800b03fe07dc08d88f903fa23d447e8297122a004c3028a8d12150a5e2ef800b03fe046c47e81f711f20b240fe88f5055613a44b0891f0c0a242c1ea84c525f1096600581ff0236096448a84e911fa07dc47c82c903fa23d415584c9052e247c3e382e925f24c14a38890b22ca0f642338095121e568c481429780161d6400581ff023623f40fe88f5055607dc47c82c904b22454b4d8e0b09fe51c212cc00b03fe046c14b88fc83a73f040c591b4823f19b4ae9411da90e04748d9817d1ffd04760c5817f1f7d046e0058a5d14c5002e08d85390016152c2a08547023a22d4538411d8236002c4f684e9055a132408e896f05924be412c83d5068a28ba08ec00b023627b42a38541023a047c0f981ef1236074c0f5863904d626f412c82cb2ace238a12cc4c9055a13a4a38894905d24be498287e7012a28bc1ec84670f322844ad1955b1499074e16d826d1379046e08d800b123609dc4f6411b80162a0c4f681f302362a242aa89f08237046c00589ed03e625bc16481f9150625dc12c82c28237002c0f9896f150627b447180ada9c64b32005c00b015a074c4638977021e279c264923f109a1e6492883f912fe0afc08d41d3801602b4387811d023e074c0f981ef05c623f449681eb0c3a17dc5349275054e1d343aa89f30552279a2fbc00b03a607cc53188fc855317bc2fb41d38016151c2a0863d12ba01ec9168623125a07e415488fc801722ec0058013116e0b2c45f8a7703a60abc4b482e9249e226a45fce59116f23a446f82af098e22dc45f48ed901a241a45dc00b116a0442090c6231315002e056800b1176043c09048bb92ee0afc15384e907ba22ec26492f904e60b244ac48bb83e609cc13b88fa824302b44bb800b057e09cc4cb400b8016043c09081d383e609dc48a4121815a002c0e9810f12d20b2412c89c111d9002e0568977054e002c27483dd0242132497c4121859225cc0f98277123d002e0568977054e131c0058121059222ec0ea89d9114522ee49381f304ee23d2090c4c7117d002e17280ef0e1e150429c854b02421534139800a916f0b2c45d88e903de13a41ee91fd116d248e26482ad117f2774174489ba5fa237a2fbc3dd098e226a2bad30501d251c20f4c2ab248502b605685b103d10a5e45a8012815b07a4afa84f5052e22ac4579251101a02b44f383dd0bed02b645a80ad023727cc08f811b283e1fbc2ef89d712590a5e917944512ba2a4c46341e9852e27ec2ba81e9117e0aac4a948bfabea27ec2ba8a9312f2188c4be829705d21f943f59245101a07a445f8a51116a29f4477c3dd242122feafa89fb0aea2a4c4bc810f14fa1d8427483dd0a222614960847b117e295c51d8a1b10f31a94acc41e981de047c09081f91246299c0f4810f0f661d822bac57511de21e44bc92fd2d2a493413d93fe852f27ec14b897910f307cc13b8922852f0a5c491827713f50a5e4fd82c90b4a07e42e5895314360f6c91a829710f1294654785470a7229444a94a93823a047c9f84a518c262942546c06d29124c5a543c05f0ac529b68ed8ed324120d847f84949a4e22522534c11d02363a72533c11d023614aa531c11b023a404a45dc2c9059622ea52ec11d023619b47d44a5b89a220ea295c52b2a5245640c2918a94ab0af47de4a518bde48a2524c3ef08fe117a522c4fb2b9d28fe97d8037085d28e6a15946d0e8528d63af891094671d6c9db44bb827612ea514c253049e0a923c6c78d00dd289e35686fc944712bc981455d89be1a943ac969b0c0217e439486f9051616e42ae81d0943f11bcaea4a198dfa3ecc3814a158012001c06a4a0f8b1e15ac0ca93b291b30b2cac388d92d51282e5b78bbf1772006e00d83f894070ab498249ff8a021b343a682e30e8d22ce059950a8fff0abca76457d8e9a22cc352857c809b01343ff41c18066070249bc75d126d10661ea84188c33133c30c40578066015a4f5c0ef2a61102e1ac840a868b0b041a249c18d9e270214ac74f05291a16090868493c7196cb08491d89be24722a9c47f0aa5030e28180c28d5f13843574131844e04c22d6c7550b5927262ff93fa84ff0b5ca2641518576497a08ac11502a1080e13f8202865b0b6c19647ff83061ffa4e1c1c52c8126b615c950093530b04a8a44218ea610824d1c2150d11267e3a6817093271d3ca89498d859658aa4c4d4e1109502c63a880b08f671c34b004259823609622b1c02d0f664c4a014c56300510d1608f811b0689261e156947092fb0b34164897884c70b6c13148b5a3c602b21a2c60f039507a6144811f023607a40e542a9823a046c4be41e983de07e42a3854103d2047408d8345055222d44ae88fd13da231c03d862312fb3dbc4a6d09702fa421a45ac75b00250aa608e811b129a0aa445d88b511c6237c31183dd234a39ec7f64961898e20ea154c2a912de39644b442a9858a0a24090811b25fa01ec92687e505d24b3413d82a92aca267c5418721046d25364ae89ed118e279c03d862307ba42ca483c4c9247d237615684d301ed22fe45f953308e229f245fca6d0b6e29721a2c1ef05ca177c162810f068a0ab417487e50fd6491440689f1151229f4483923e868b27b44fd921913cd0cf6acf946483a7004c53b401b8f322134420400b83a6004c08e8121132e) (ReplayFast.packedGroup 6 0x22fe52c84092a9d22ee2f6941e916b17b4195489b8e0a0bcc17884a10efa054a429c4fd0eaa1482400c2f305de02fc22388390f5a4f923ffc46705da0bcc42988291002133c3ff4889858a387a43ec8390f5a14fa400c4850916214c414880108ce13cc3fc88390f5a59cc4ed48019482133c400485389161214233883110a612543fc84cf1481214e245848509ee20c423387f91482200441687a1106f556c4f0480188ce0bb417987ff813a10323fcc2f305de02ec223441585e2105427b82f30e0a1f7426884c1112601ec1778521095e13f497e87a90ef20f443148a3d2606296220ac7a525f9104620884970829093615f86a72a31010e12680428e8b400c0c091b68d07121c51a45f7841a38f22f4c2f105e61f722dfc4dd29ee02549ad449b8bf607420b0c477106e0584451849b101a26122d9c657114e51922bcc4db0e591016a7780f8848f18a497242239e86042623b8e2c80a300ec35693fc806f042411180370dee1bc420285bf0b22165402891af21d637b48ca824700764bec0e1944104de17da123d151030e3eea028c6f70f8a060437b86f1080a16fc2c88ffb1f0237b41238fcd00a217da202c595235a06047fc403782121bc4111803701d21012028c03b00a24bea202c59521da06047c440518386510201bc223006e04242c885950af203a402890ef03023e2a028c5b300a210e43398247080916ce0758f788a5f0834b1244058ff24de2111c0370de21bdc08485bd0b22165429885790a5e16cc2f4826f0e8a3e7c7dd8fc3044610e433985610d061b0c7da8889007221f420286948e8b061c07591508b67163c2ca86f70a5e1d148d580eb1f8114be01b86f10dee04242c7857900a205ec0c0852f048e1ffc3a28ff70b66402a3ffc0510f8a16cc7d747458b7e1d12297c109030205ec2df85910b1e14c47d8900d0a5e53523e2c17b03023e9a336c18722a110161fe840527423ed22f4d1af01d63f1201bc5930b2a04243e2866d030e45342df85e9006e4fac2c7852f23351f16336818102111d1601b852f27d519b62c98595021217a42df858f1fbe3edc0bd8fa31e123f743248fd68bd31bc437b81090b7a16fc2c885950b2617a47db919d233e43a40c38ded229a464c93993fd1dea50ca2f4c6f1021216442c785930bd205ec0c08fe11fc63df47d18ded1f9216fc29792fa8bd306047ef452f8b7a16e40f7852f0e9a159a297c52f0b6217a2327c7eb101a1f9492282cd09d6131c4a089608bd314bc2de85b90b1e16942f48d570c3e193c57c9445115a21d40f786510bde3002327c72f021e354c3b092e88bd316f42d2928d18de1884a0d82f5115a2be443a865707ba043c6a9452f8b7a16442c787450a5e35646ab85e92816131c57c84ed23fa143c600884b249a07bc97e8c6e8a5f1d142de85910b1e193ca05852f09d219b415784c7140e47f497c8ab3059207bc563466d8b22163ca0585bd0b4a2c443368c87246a56a497e466d8b7a16442c781090b2a5a7c33685f7145a09c466e464f8e8a16f46d182af0c9e367c26384e923fa4be460e82c903de3222327c5bd0dae16f46d185bf0b2216542c7864e8e8b16f42df85910b2a163c1ee85e90a5e368c6cf810f1626193e2bd82cb09ee02b43f28c89249a214c081950d0bed14be2de85910b2a163ca0588b71b3a2c342bd82cb09ee02b43f28c83249a5a7c081866d016614ba2f4cd59116e354a084c5bd0b7e16442c78109172a2dfc2f48b9b28162a7c3a284c905962e643ff96a9167207bc97e8b4c8bd316fc2de8109172a0f742df85bd02122e545bf861f099259422f0c4c925dd14be12f85f6821316fc2de85910b1e22dc5cd81090eb62dfcad38b98821316fc2de858f0b2222dc5cd861f0b7e16f42c78591116e2e6c48089050b2a164c2bc85a5246646f48ff8051113648c4339864f173222d42f485e1104a14bc40087c5021122d65cc88b7173622d45bf464f8c9e177c519489b8b1e16442ca85930dea226a45bc755119d22d615782cd0c3e19444388873248a4944a84464f8b7a16fc2c8858f0eb6478c5b088cf1736193c7018b390562490c5bf464f8b7e16f45c7864f16fd226e91991bd23fe4e6490e464f8b7e16f42c785910eb6233c5cd85a507ae571430f864e8e8b16f42df85b90b2216542c7874d0f461d0c3a292db2d3e128c27e82890bee05c4394929f0dea15b444d96671729226e10081c52025214e44d924303de49ba336c5bd0b7e16e42c8858f0b4a19b43ad874d10a6226e1358b9a90a7571430f88ad10ea195c13583dd172919b6336826b173119b633682c7055e0ba43f5880d10a6502c3aa8b0d098e48fa429c2af24861d8436bc10f162519b6163826b17320abc17492430fca2e6c926908127ca2e4a316c5ed14b517de2de8d0b0b7e15fa2d9c439274e4de22bfc27716e5157604d809d19a904bea93812e8017002c2ae457d801615f22aac00b0afd152e00586d68a8f002c2d940b1801602c22a0c00b0c59100e0058402801b002c00645258016149229cc00b2ca512de00584b68933002c24c447d801611f221dc00b0875109e00584268843002c21043b580160ed21bfc00b06fd0cb6005832c8543002c150429f80160a7a14cc00b05310a46005829084af002c12b43458016214a0e8c00b03a1007e005801e852f18a454042598aae)) (q (ReplayFast.packedGroup 6 0x11cc520452783e213f43ab88b5125107c645a886b071e078446b81f10a4e1d74545452783e21d6c29685268ebb135c3ae8521095a1a94b4d96c7200e10b2296c8d7116a07c43ae8843021e20c4460452790d6235c0f8884304e62682124c2af05e20bcc38387df11461c6c16687dd0f4a14b42938e1f04e609249c5869483e3043c43581e105da0bcc17782f103e2284c54588e5150a1c1c16684f509a20f4c474881f1006038c06f836a83e3043c0f081f1143a23c416583d310ee07dc4bd41f189ea249c3f2879709a61c1c17982f10fba1e940f8815311d507c6a6f8153262e01ec4a781f112e9249e38384d305e60bc4493870705e60bc447584d1127313d440f48d7821e24f438382cd1272254c46b84f905e60bc4269881f11d21e5c06e88dc92a707844ac84f912a5256623c88cc92a70ab4265870705e60bc44a4c81f12831e5caac493990d6246c49e890111ae13e438382f305e2134c40f8797262e07f449c493d94b224040f08479143922f616482cb117924ee08788f511c924b653588f511d5249e27c881e916b123445a491f86360c640039664916b22d4233810f1209246e4808a4e916b12342438467113723d44808a408a530bcc178852887470bb417883a290d722d407e838f10d6226c23381e1120223d4502847f1411241e53794cb1329226e45a80fd071e21ac1ef851f09ee226a47ac4f30ff24bb4b39489b916a0ab426982cb05e60bc478e889a91c71c1c17982f109e2488c79848b583c222d4449810f120d22d61ef810f1199224e17682f1116921de03d88e290d721dc449886b123615243ad8843123e13dc47a491f8e0e09cc4d5491b89ee247c2d6826d138921ae27b891b0a9221ac529491f95221c1c47a491b91ea1c1c52c886b90d62456156962891eb134c15682cb05e60bc440f88e90f2e036c07b489390ee0bcc1788a37112613dc2a48a3d0e0e1f7c457944491270ab41658495099e288417487e5249a491416581030166224cb3992ff09f64d9c47a86df136521de0f08877121f135438282af05960bcc17884f711371f7c3f582e890ef0bb417888cd11a20f7c45a4815855e0f5c43b41e1902a0784087889b120f241c475489b902a0784487810f11e2135427a889a921f20540f0810f0b5a09b446248778c4621da485c491126d241e8f188c184e62302482c90111ad0e8e15784d10745240e76888c105e61814b50872511ae1a2c207490185da0bcc436c4cf013a21b4aad48fd82a621ae43587e691f70834a9743a38bda0e8c9dd45bf861216fc34596cb260523e640583a6902b07843ffc10f11911136345871d0bbe4efa0f0c815089a07843ff854913f920560f087ff0a922052471c2ef05e213dc1e58104902b0b2c22681e109b61ffc40a8e1f14de13ec41bc75b0a41205622681e109b61ffc3d287992ab629643ad85211086288c4d58a3d01362372226c1e10eb620dc26787ff03c2136c29084fb102a0b6447187a70f561ddc45788f909f20bcc1778a2513aa288405d95c5089a28c435c800a91f31ffc0f082d9102a136c29084fb11c61eac4578a230ffe07844ed95c5126e293a471c8e3112520de3ff81e109b6148427d881509f20b6438382f305e212843d68893106e238e70f8a23148120de38382f305e213e425087ad103e1e5c16c84db0a4213ec70f88369127387c51248158ffe078440a883189b6148427d8ed109f20b6438382f305e2134c40f88e90f2e02ec9158994902b1d6c0f0432d865a571220ad445065b187c40a41e1865a07843ff88fd082a12c426b8521095e13f441884d1260628f2418c8fd082a07843ff832d0962135c29084fd14de02ec272870511c623a2258c70505e60bc42588a41099a3d0c3cb84f7103d12c638282f305e213cc05d84b114b2135440f88e90f2e0b442d688f8896313cc17982f108da224c418441591fa0cb438282f305e213e448080bb082a290426688fa882b23f448080b9017626dc27c81e10ffe0cb426b8521082a259c25984b10e0a0bcc17884d5103e1e5c9158a23132a28948b393171279240627c82d9065a1c1426a88e891fb07843ff84fb0a42136426088cb065a13dc38282f305e2207c250879711321eb497f88f9257e23f452c8a210576553c70395bb01ba54ac90348fd8e0a0bcc17888fb903e1e5c7a148f99e8626d2474c2f305e212843d68102865b07843ff82f3065a29ac27d8521119613645298a37013a27d446e87970f42493427b8e0f25fe1c1c4e292bf15210cb61968a9109fa07843ff852113ea135cb39887f14a50cb616c80bb1c3e542c3d588af0c3e48bc54281f712e9078607e82f305de23a43aa8a9109f223e453580bb0ebe27d4542967304e65504a8587a7249a26944e286210eee1f941068975089a1fe449d82db0d7211b44a792d104ba294c1da813d00a6106c0f08e75065923e647489f511d21d5454888f90f5622bca32861f0ebe2a1247cc4fb11d21d5454887ff2b7654b405989c50ebe1b54542936714a6511443588aa91d313dc3aa88e891eb28f45128a45289123a638282f305e2135440f87dd0f2e1e94aa780db2b76040c471c2cb13f920c641887f891bf17b441d48bf8e0a0bcc17884d5103e1e5c44c8151055e1e5c44c88bf0e35231e45d89ee8a5313442f6943884930b2c296852911561e948ba82490205) (q (ReplayFast.packedGroup 6 0x7842228a7f2b8a27a21d3c1e113d20ab42228a7f059a0ba40f083a7088a29fc4f484d314e61ffc53c82ad0fca1f9c3fc879914be03dc04a891c8fff07842228a7f13d20b3431643a789a607842228a7f0e0e0bcc17883a714f21f1c4a187ff12721f923ffc1e113d209cc4cc89c7137209dc10689170d5a4c8a1d3c4d303c20bb417887ff0f3a202c418894300da1de41d3483183c227a4b25827313311ffe26981e124564c5c3ff482183c227a4156844514fe1c1c17982f1099e2522400c1e102211de62ef969a8a530bcc1788830888b07844f481e1088a2384165877914be13cc4108a470a5229e43a68801137209344cc95d10f2e493408192fd116a25aa400c1e10ef2297c22288e109e62084523846d100111160f0852914f21d34ab38e1313721b1436588bf145611141488e0b117911160f092b50c3a384c53983d7088922fe0f0852914f2559c4dc84e1299622f61328998888b07843bc8a5f0d722084523846d088921de2289382904307842948a790afa29cc4f4899f0582250c144874d0d4a0a2c97384df29962664af4882111c209944dc86cf269a48b44b59613087520860f0852914f227a426f94cb1332559c13289b88ef307842948a790e9a1b3428081e10e8e0a2417189e912d61de40f08e1311c214a453c872909c228ac39381e10a5229e42ef8a8d128639cc53983d710ed1de60f089e9257e26e42948a7904ca1a9c4cc42958c560a52396c60b0e5919967098665281514a60f088bd05ca141429487530e8e520c35c88be8a530784460861d117a29cc29484ef14be1de44dc80cb1c7223dc4cc95e3148d1de60f0826d13d114a60f089e909aa1c1417982ef05e2207c410852928721e5c3bc8a2b0bbe0f241ed83b1141a0c247a18a469183078445e940b0d721b3445fc83314bd22f60f088e103c2243c4f448b585c602cc0f0948314be02fc4dc86cf1c7251f44cc8271122d224e31182d5289d20ce277958b09aa1c1417982ef05e220ca3c3c5030f0d04d609a8fa886db0f741b6483989be1a94a6587bc906b11dc4ed482d88ee11c452045e98bd22132413c30910235b2c1d7436da47e20441b6480585da0bcc261840c8fff2664b2589428f0f0a6408643d18d9a14040f08a7905de0bc43a9947903f6384c4ba88bd0c3a23ac274807b07a24af408243a387c20e8a1b6c2ef05e213a41e441f18c5e07ea0f0c78706da07c44f081e1139e11ac17682f3099e02742068827105a49343d087f913fa3d0c21b80f713ea24bc13c84db0ea226a470f88c88ff30bcc178870709e2207a3c3c1f10ffe0db40f889e109e61e1c4fe81e1139e11cc3fc88390f5a4bfc2d689ae888b0bcc17782f109de0f2441a84448f0f07c44ed87ff06da07c44f084f105e20bcc383878713aa134c3ee87a50a7d1e1e1b681f113c213c40f089cf05de0bc408788c905b21e1c4fa96a113de187c1ed83c9102e1eb470f478785b20db40f889e109e21c1c17982f109aa1e1a1b6c48706d910563d08f4286db07c41b689fd082a043c464887712be277c40289ee90ef0b5443b480583e20db44fe854913ea20144ea8415112520160f8836d13fa184626c8852882b07c41b689fd03c2273c20a89d5139a0f6c4f7441583e207841e989ce86db07c40f089cf05e60bc4383841513aa0db41ef89ef021e232426984f9103e1e5c44c9317125e4dcc4fa82bb0c210db60f8841513aa1c1c0f089cf05da0bcc17782f1021e232426984f90fba207c4028797262e24bc0fc88ff00b60dac1b684790b56276c4f784d70d0510560f884fb082a27444f7489ba8ca0f04a6f441583e207844e7810f119213e417782f107b61052435c38b03a120c6aa784d52725200ea8883c8896349443cc954f1186215a196c4fb14910926359926083e307c4124810f0962200c429832d1479200e0f884d709b220c44808a208963119c243848d11362412196c4d90492043c0f08a1d11e20cb423c847314b229bc465875b152213dc45f432d91e20b2c156890111ea296453788cb0eb62a443f994fc849307c4087832d0962234447a8901049228945108a370fbf1d6c46544b1865a078426c886b10061f7c44d86830962246a401c86b09b20cb40f0848d116a13ec34183ef11961d6c96587e51006092454248038af6200a45ac8f503c228241248a6b2d4212c4532486b89b20cb408781e105de2414246886b11b622d449d875f120624b426a91f311c64abc931828704be231245ac1e109622332435c10f03c2233426c886a865b043c0f881e110620cb4466847311b621ae34184b111c920c60f084d709b2280423c8a20865b09240f08467065a13ec290875b0d062a14401c4b1142d0cb627c84670e5e07c40f08803055a09244358937065a20c2435ca6b08e6285a124c4f90e0e0bcc17884d5103e09243cb955a85431a6415044b187b612c2196c47314de0cb453248319426490c50e4803940211cc512432d87b60cb23efc901140914b63ad8e02896313d4196c2ef05e20cb20f8c1f10eaa12c218ec23f067214c4003831c896312c426b81f109fa22d429044b190d612c40f08a13149e11e448d452786761172258c1f109fa1d5c25888b503c2148425281fb0d9a18bc22f845b00aa0cea258c1e10a4e043c258852d140a11b450444b1916a07c42a4872f120a12c4496452d88f2) (ReplayFast.packedGroup 6 0x22324cbcd6b1e8635fa4cacd6f1e86360a4c7c3e10ae1262e23b8d6a911b22ac44688ae85d70bac4c24989931248fa4c0c6a71c8656f4984497fa6aa4c224bed5632cb525ee2ce8591070125e61f7845b00aa4d9a4b3c4830d9a1d4c37c85c70f45182e241954d07de56e44b3860b065e01024bbc2cd058e2bda12ac25505cd25d664a83a31921162604e8daa8a4b1384292404f8b12013a2c6d5990b1a56924b9c5010e9a516a4b7d55919e925ae24194a892d32bf4ae88ad892cf120c1f784df05821a9448e92f324c2417a3d1c48307de140436688f70ea61e8c4b0d26708b5257e241960b125b120c368892c92bb1d6470149598ea611924aacd4f2ba2330a4a9c74d08c9253e303969a8e5b0b04351872c92930ab41e8494389da5872323cfe91fda191c7f5493d819a031400f48e5894a4fb22ffc60d0bfe0742122c245003d1d16472874492771a9c93047b384561eca114c033045124e6b538d548d27523c2058693237d24d62de85c303a1058623d84771b21027e04f8160925f529c4e4492d87de12dc2228313237509161228ea492530e8c68243f587ea1a22493c33106f5246e23b8dc4922f11dc6e0426382d2098a487c5fb053d241e1608170920b52941bf4405855a1012481c37f2d3d24063a692b51c2657bc47a48ff8e9a529495a88f51c2523e63a694a50a8e580c21d86cb2d3d23d6362843a8c17182c2fe81d091e31a9c9c648eb8b3e1b8a2a1c5350a85099e37e8a1904ce1c0a209c68b08251db63b6882491d3131c2879297108923960c68fc691c706f40e182a491c3065c46dc6f10475235e21b8dc291a3172437d48cd859a0b1c69f48c98d2a2204411483d859a0b2c59446c38ce61b0c41e882283c348bc6e2411383c2044a08ac1e1022900160f080048ee307843b8476383c21d8a412c1e11049208e0f088228ecb07843b2476d83c21db23b3c1e10ecd1e7e3cf922e918f069424c48c585960b2456648c389ee20e2460c4912ae120e616880b9106b0274b57483389b220b62488852900b09dc1398b668e63189c398858907910aa615c82a8889b113438d48018b8e361a3ffc0952761193e0d4801e8bd313dc2be45d3858202c22bec62300f64bf495e889e849f0b34920932e81ab1f9c4e3408f849e023c06a4529859a0aac920922e87a30b2497c40d580a603521d3c3d50c5259421d1c3dd0c3e59421b6c3dd23f901c6023807100ff1e6492881e105761354aa780f9277601fc01593f4827f04fc8918a3e85e7083479f42f18c9e054a177ce8925810bb61448f4885070c54adb40cb819637ba0f0c83503c2132417982f105da13a4177828315221c1440f93db1096119c742852914790a0e17782ed106a0a0c54596a12d361ffc51e428383c20bb441a84e913fa0ab426485e907ba0a0c97c42ef85da20d44fe83a714b10bb640081e109920bb417786cd08ca502c3a9861d07460db452743a3874e200417784650ea61b34a05861d03c213241b689ee85df0bb440082e503c2132417982ef118220b4425884d105e1e64414922b100a263c4ed8a4104da139ca1a89b5088e1ae4059940885db20040f084c905da0bcc17782f10afa230c38283a30ea6108470984650d7222d42e991c527b620cc187847b14110e8e2be88c307a220040f088c5281624d436686cf1072231c46483a309ce2782462c57d11860f4440081e10992187446288f701960db4464c9ef138e26fa1d1c1e1138e0e8c4d948c58afa230c38288c4918f15f446182bb0e0a078426482f305e24f6c40f846708e2226441c8a6527762892462c1e109920bcc17885d327b611c42f48a648ba713a40f0457d90020bb4177874d2bd215f426f800d256a384c4d485d30c2a15bc45a91c4918720044fa826d138a1b3ca0588c32a6a1d4c54248c38c3a0784264836c90730784274852985761c140f084c905e60bc440f85291132025442b871d0d16177ca1943d18fce1e640f088392476025446187eb101a1324420922b118a231c48e83d0918f20d453584df120d23160f084c90fca0bcc17888c49073230c3f5880d0fce49443cc880103c221044f088f708ca0fbc24188390ea627d4463815109ba2752461c1e109920bc417987e510021fac40688c108ca1d3446188c58e0a388a461c9f5074e294a460c1e1105a3b6452083a713c10f4691f83d08bd3078426484e90bd248fa402c80503c122f63569598906b078427584c905e60bc4a4f884d0a1e1c1c9ed88bd0f42230441a8841245611ec4f08981139e1ab4acc83d513a923060f084eb09920bcc178870727b622f43d088bf81d248ea3ffc1e109920bb417885df0c0e1ffa402c09d100922f60f084c905e60bc438384eb094122d619f8dee906312dc37d85c12bbe074206bc6cf28b612b441080d7269a18bc31582912a460742410c21529911d0e38694cb1c160afc35384a5094618042fc863106fe0a4c34487430c5e0a423ffc95500da4c5c3fcc8f90f390f461e88a848d8f002c30085f9088b1b4436381d0874f078423b890083c307842228a7f074e291c27a8820874f07844f4844514fe1ffc53c84d5074e28ac26e82ad10621f943f387f90fe6297a418c1e1088a29fc4f487ff02a629e23ffc1e1074e28ac4f4844514fe0b343ff86a524c2561c4a147ff83c20e9c51587e5248a1ffcb508a728fff)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33ac147c477051d182e4a985031b7a324416686290a5213241399423184a339c23b826d0c1623ec694492585920b3464a488d809622341ea83d91a9922360258967111a13a41ea8c7115f64bf4926884b05ea26146b28d5b0ea624940fd496d81365aba446c04b12ce25b4b11895909120f546388d631aca1c1427482bb05ae18a491788ab115a22343cc92510fa2356c07b8e0710ae1c741f78099012e1564a5481fd1a1a300c4b8c19b00ca179c3c981db041204520ecc11503b60f040ec496d92e226546b284eb18e20b5c4b6804b07b218a46a687590912171c3688cc507f21e5c92287390d721c024cac3d500951b46353954d1c161be4368829092e3254c9e4496d8096259e1ee83d51ac124960f8862b12cd209698b8c0e8d8717942f986c28faf17b4b0440679c0e507c03580670bca17cc3b6478fabc24b623b3d2f52599012e02593c88c4b08f42ef9370848f303c3e38d64841702744c34205a62e48ac5ee404b904a0814025820b048e3254649899909d6143c42a877d04e6271c62788fb18c1091e27482470c4a143c2638c270a5236fa312c84b10aa49143be922f12ea30a2123c4e90992143c4259245245e09dc0fc8ba68417012c41282050416324c4cc84e90a1e21543be89c701963182105c9950409068615589448097081441284350096068428584c509d23a1442692510f32212c9519245070e4c5c91d955b17b22f5c49280972ca25884a4f87312c12189433c87d713b10686025850b098a13a474288550efa2134928879910960e1c0d88435055a48ecb24955b2456025c03382470e0a5824a9289c7103e179433a87d70342082c3ed94f52d15091e62c826d11f631aa03ecd0911f6352a025c4c501fa13a41c38e8510962134951879924a2256408d861d079226dc02582472476592404c809700ce01f43c7876712da22ec4b8496fa45625ba4bac2c92b0d20964a98205104a265427484c90a1e25d442687992ab6276c6454995855a132427483d0904b254c1028825098a26542748e85109a1e6498b923b2ab6025448e8bce932b131427483a71d0a21343cc88852476556c04a891d1865145628a8984904b254c10281fd1049262eaad922b18a1209626284e91d0a21343cc884b248a142c91d955b012a24743bccc9f2b8a326a285c4e9048f13144a44205840a588c27487790a1620946b18c0323fa35844ac82471ac920962748503086a1b1c41283fd07de120c2a883871b06303498b8797248a4a8c4f9482589d227bc23b89948d8f0e1c27485030d9a046c30e8e8510962134951879907920c8c4f686c68ef313a4b11843518e2256c63d83870e0a0aecb5f8c7912b231f474282231096213492292a3103e1e6492887312a9e215ca0f80970cea15642f287d71049142e10296231316358c285846708ee356c1f794a91a1a1de46b2862911a51de64ac8d61247e21343cc92512a9e48ac42b8095198a1a2c4f4842e8a17358c27496230a1639e4425884d198a49143cc954f1e8602546ad84830d5a10bc3bc89e98d5a120c1f785030d9a046c4bc845b22e20dcc37f498bac4610d44f48477131627c42a8c705070e13a4742884b109a1e64928941f10ae553c915881f0be619d404b855093e3091c6c149ef848e35ba4c5c467070e13a428189590d9a046c30e8e8510962134951925107920c8c22d83ef131622ec6b649e9ac4610d44f489ef07fa588c1c389f093e70b5c314873907921ae4a2349f189d239e4285884d24a21e644259245245e360c382954f2d66507c9ed80970cea15642a849efac4627a427489958a1621343cc884b248a48bc4ca49e989d2142c42592a3070e140c4ac86cd023653d430e83c9064627a44f6c3ef295d27a6285884d0f32265c285884d24a222ec68b826f0fe307e45c546c7ac1a4c5caac8c04840b081426484e90d8e276c6ad84770a1639e44268cc50f32548421b8c028ef348bc6b246c7840a13246388d610ae2254c6b24205898a254c10284e90d8e276c63984770fe239e40368c4b2a422f2a363cc7d098a31e430f88d329ea3172102c9e903fa1d644a9850313da119c23b87790e0e0b5c36394f5180a343c15b935703364c5c2ef87971c161f6c1028cc68ef3303c6b7877926ad27b61c384e9098a142c73c884b109a4914951879910124c5c6078bdd05ae18a4a4f87391c16210c1e483e70d72177c6028323285a116c17f8489180127a64a984c513da53d44f489ef1d9a36044698d1493df302c2b88c0e93d3254c4f449ed8c4618a46c049e989d21314742884b248a48bc4f3cd1904de07e45c649e1813a331a123c2d7048d276e24186c78d8e5a6a4ecc5f310491426284922e93af31142f68c4693ab36f40ea8dbe939f0b1c1648c6a938b553435581d088af140c197845708b212fca0585d90c792706b0680f8890312049b349bf8c3e234a4dec62114c126e62ab83008087162c02149b789d24f824dac50127bd26ce7a38bc49357037c8994041894a128c02047c582ee061c7dc466d93561f143364407936626ac4da817b1ef2101c7da49b59f42101c7bb49b3830e06048a893c5229526be0bb818902f6468a078c4771b1d022e078808a93571f147dd49a9a2023f9c06c9132934b1294472936908b52686031801e9333131c2628c9286bb0da41ae8fca92cf12dc4b3488d8576) (ReplayFast.packedGroup 6 0x245a2f2c467085629145c945838016012c2c185e50be70ab427584c508e258e22f2c273098a17941d18cf88bcb1d642f2846708f611dc66b8ced0b8e1a9438145e5898a3bac4268799055a4c5caac8be5129e33b22c1c00b098a012c283858308e2290c35d86bf04e61b0c3b08929098a3bac139884d24a2290c35c85070fae0abc0b7871b133a17942f9868b04ee1d9437e86fb16d621ec2e596e10d291b0e00584c50096160c2388eeb10aa1df4139884d24a207f413b89ef0d862fac4ba81f518b11b0e2628eeb109a494442281f5074e2f1a2c1c3d509d61314b10850f2ca2160c426885524a21df4139899119f60abc4e3871d0d861c6a13ec40d04fa534a224c6c1089117de35985f68aa34c5c5e84469908a30da005c00b0096141c23494991aee3604088884108e20f84177884d1cee303c9288cd11176360c4f3852f8e1a0af407782dd041a4fcca8181a50d4e04f4ade829f09325022234c00b0096154426284eb08e21434426879910964a8c922931708d214bc0f78c0a88d3131427584710a1a213442592a3248a11a4297c3e10a5d11a6275846918f1154627584c51ae60f842b882ef18ea07bc603452f8e0e0e1c30f88e724f114266ea87c7186d11a626283d50a11002e0fb800a848f0b6474a400b8096091c29793c90eb21314005884108e2212c42692450f323cc498b81fd17de2f2c102964f057e210c10686b91302107a005d499098a31d416b81fd180e11a498b89850a1a1e5c6b38467248a463400542478096091c297cd77108221343cc81fd1049091e02582470a5e210442592451e6248bc62e452f89d6012c2a84469909a1e6498b8c06848f13142348d771b06210415d8247109a1e64928922b2a9e1c6c66880950d1614ba234c4c5149e2104238884d0f324944915931703fa3034b06892b179611a40b7871b2c9e17942f986bb11931afc4644a4f89d615462628d7505d61542523d69b001618042fc829e94831c0412e825b0b9216e40b94a259bb21f1c61d49ff85aa3a521f1c3e30a21241613b827316c517861398a46894f187ca85436f8b56016c1b74109ac465ad4686404b80964f24a7a85e1144a042448284a713fe248e1368d32894f53d40f784a712460b1c698836d17e524162f093c929ea289408484c90746115a3d7c4c909da0b2c3d7850d120a454a30ad299247d1786512804b0212358452089ff0bc22bec170957503de185452445e193fe17846b24a418212289402581ef148129369158cc4934321343cc955b134129266b28c031ab613ac5044a4784da32da522c5c725a529066b18c0306da358251fc88d167528d69158adc91d317c451a410987aa0422363c5f11afd042651281092792012ca7a86c712a607bc156826d147a13a44748ebd1a8d28f65fe8bfb09d25ae251dc4e91d1208b2363d3c900960424262895303de1b1a4fecccd1176333a0d0c3e7103d04269e4804b05c253d4aba8a2513fa07bc08483e10342185451e84eb13324c5c3cc826d109a261469b499984da2fea0d0c3e103421f1c1368d468343310c4cc8bfa8213012c9e48a2513fa07bc170957529ea28fc0d081090c2b1c3428180ef07de120c26f86a5097e1ef4214965f0ade175430a41a194764c5c3e387991a961f9c0d04a3f898a0ab4b2b49fd87aa012c51281ef098a28fc6c08c0f104a17c4177806d13fa1e7251fc04b279228940f784c509d6143c4268799262e1314a7a84eb0a1e21343cc967b109649149f38c0a947b09b46a4410984da26dc0848d3a947709b45ff4a37909a265251ac2ab24e20a045064a31957a17d45974a2f859a561a515c88d2b7d28960fb804a94430254a2047af917e1e5c07187ae943b48ac98b8bea943748ac98b8aac943348ac98b8bec8553188c1544a17859e51a2509c2bb24f528462fa8de0941b4c5c03695789413261494c8436940f48ac6274a05822a076a500c62907b24b92020c32f008127f6405922693f70fe462b48b9917231624fad17108b527c642692511096493497e89f093e7166c0b949f1955222ec55349ef966a21145b649ed91722b9a4f4c5ed0be22afa4ecd317179103c623d80f0936f4c5c5ff499589d208b24bbc61f15a9241606d8014874f13141d3482789ba209a014c17d005108b62628e84845308b411448c18e9a24121b6c4e906d9225e3af88c090430b2c4bb47438e9a1d0a0f8c75303e11d3e364882081af1d3c06b488d85b6225a2a0c2db0a811fce15d87f28c631d3431846bd869a1af23d1c2c905962b2220cc2c9059a0b2c56a40c385920b2c568404b932a012c0618419111a0f642748c7f136e2c2497e82f5249a362c42587a3130a36124dbcc7f12b2362c29481fd1821266633080d492cf4bf4492d24d122b1f9448a460b80f6524a061d3c90c162654446804b01860f74253899904e6249462788fb04da3182492c4e905d6249424483ef295209b4699852903fa2fca492c92512ce23ec4d0c26d1a5126661398ce911f609b469844a784e6339c47d845784da34ba061c95907ba13a46dd895909121b3406182e502361c3c28180ef04e60bac6738da711f60fbc47b86ad12f234bc22d89c7065e115c3f387bf094e1e642ed923b012a10bc18889a08da34a644c2460b932a22340258953124a12241ee860b13b61d642e386d112cf13241398ce1189e)) (q (ReplayFast.packedGroup 6 0x1314420884d0f32237404b82ad10aa1df44a2931724a2212c95184e707aa09f417c83a7147a160c51686cf02be502c30e832704ee2d12193c7992c924c5c92887052c121f5c1cc894707d61f7217cceaf0ea654d44ec427d89ce13141e8422d898a08b42828995109a1e649289317187215443eb945b0ea61422116c7af064e1f1c55c42058096002c033822d03fa1314283820509ce11c4286884d0f321d34483827d02220b9447f85fd131509f6262847109ce1434425884d10521e64139827d07c2252213ec74d120e4934b39827d05ca17f4aad8cf084fb09f4590420585f2081417288ff0bfa09cc62942f987aa142a102c1ef040908b6033800b009608b40fe82f90bca07bc26284e708e2143442688290f32212c156827d247602542f983e104ee0f445ac8329193917ce2628caf07aa25222f2c4c509ce11c4286884d0f3217cc1f082770bca48ac0f68b6c8bcb0ab41e888b885f307bc17c43eb92520f2217cc4c509ce11c4286884d24a226c434582af2d7e21543be89c705f20fac2f28c690cc225222f2c0ef14aa04eca6e43eb898a139c238850d109a0abcb5f87990bca27ea17cc4c509ce11c4286884d24a226c434582af2d7e21543be89c710964934b3982f915e609dc568820d264627c2195c2bd27e50ca63568e2e845b07f40f784e9045a213442a92510efa07e43b38277259a2eda193c7af164d08163d78acc80cf0cac005804b040a4f2445f84c509ce11c4286884d0f324c5c03382bf098a139c238850d109a20a43cc884b04fa267c6024067898a139c238850d109a1e6498b84c509ce11c4286884d24a21e64425882f254624ac6068705283e553c70386610732025c9ed83eb2b16019c401844a80cf0ca41938066917f28ec6034619a62e2ae2288c34128490bbe97e8c74840b0cac262804b05de139c238850d109a1e6410243a7943a48ac1d6941e865714441d3800b098a012c9e482e503fa17f419584e708e2143442692510c3207e413788be8c6306f42dd45fd857a1c3c3a686a71c1652942fe8630917f2e2c45d8b888c33345445d8d16865735cc1958d74874f1444005804b03de131417784e708e21864286884b109a20bc3cc9251117e02f40fe83a70e9a241c70986b924d60fe466348bf87f232ca2f9c3f91a090be6262847109ce143442692510f320be41f088bb13d91446005870f0a0e17cc106851113d60442288c5f30016012c288800b049a07f4262847109ce143442692511096083415e870f117e4fcc09d81a5118e20a43cc827d11e235b2463c20d118e08d2478d2510f32530245fc4c5117e22ec63c89ff1605231e05288c682771c3c15e93f3034a04ec463c4991bdd22fe63d89ff160914460fe8d73065609346ba449d82ca4b42195c3e111760aec11185ed11465afc6b3877b101a1274aa785110656025423382fd29451d9e65188bb194917ce0f7800b098a1d9c27384710a1a21343cc92510c32559c2f995348c33139c238850d109a1e641fc86188ecf012c177461995b227fc62545f38ea60e9a13ec3e92ab2186404e827c874f131491589fc85f348ac57242ef932a1314426879924563322005c3a70016012c17c82ef055a17cc420884d10aa1e643be8945136d0bbe1d3800b00960be417784c509ce11c4286884d0f32286491d80951cda002c26284e708e214344268799074e4c5c9288c470fae31142f281f717b1179627384710ece1432177cc3b144a179427493170f32213417789851bae231c6e242f9898a0be42f984e708e20ab498281ef2d1517ce1368d3e85f317cc45f84c509ce11c410688f105f21432478c2770a1a21343cc82bd2476025411a8133136522fe3d78b29117e14bc6ec48bf87aa08341118dc50d5a4c8c13b8bb88be722fc2f984c509ce11c4286884d0f3223c428381ed04ee282a494c329064e0fac03348f187f2316a45fc4c519fa48ac361c799146d17ce26282c90bca139c2388a028bcb09cc67e43a7801617cc1d3458397aa1f5c5eb423985360a3411c45718ed6208a1d3c5710016012c1d385830fd62034275822c8b070b34ac3855184da2fda1d3c5830016012c27583a70aa21f9c3f58799101a4b0498b8c368aa30b3413b85e50aa21b0c45f84eb0f2e1e64922884d2cb64b0435c888d17691b0eac38bd08bcb13144ba898f186d0e9e36183a70aa211dc478847b0a0e09dc07485e511ba1ae44be48f1992e231e3ac88428aa313145218eeb0d7221343cc8551111a4c5c13b8b3e8d870e9c46384c50a0e09dc361847b0bca1ae41ea96208bcb22342f248c797a21f1c65246c3898a290c77586b9109a1e649288551111a2edc4228b3e8ae3160c005804b0d86231c2b884c508e2290c36088f104ee07bc0fc8b4891e313142388a430d823baca90884b248a09dc2db81f916f915c60fe84c511ce0f842b881ef04da3192473c26d1a79231e36185830016012c46384c508e23bac17cc84d0f320be2463c1fd118d0be617c8e6c918f131447888e7041a13ac13b88c7115e20349608917176a1acc99148f19dd6212c92288c711cf09dc47881ef16a5231e2db827711e22ed2361c5830a0e002c0fe8761009617cc361487b918e107a412c4710ecb3bac42a877d059a579a361c6c302a613141d18dd48d8713ac26287e50fd64914406965b1dd64b0435c8467144e) (q (ReplayFast.packedGroup 6 0x1046415841085f31d6417c4405855e093a1e6c7212af507762698404833f17a463b419d96560bd4654414f829e06744128c3c833b0ab412784f91d9a2aea0a7c82517a502163d080fa805f188c1eb83870bda134438284f705aa227c1e68813102e09ec0ce819f101249443ee87ad0faa0e94a16871f020e0774017855f0cea02140a6814f0ed904663a6811890630b7cafd455587ae50b2230c46111ca155494f474b85be4b44a0489f30e95046617188f9094651d43a386351181045e08b81190fb520964128c7711d232a2412cecd110a35e2401c61f0a8900163b58004900313bca3f47e18c421512058c2bf01611f5e3a9945a834313e438381a125951d9e26b842c8e570aec395476583fe4bea361c4d30be201b498b91b907491afe8e4920106be3fa230cc2ad09f2093a2fbc55728aa00b472745f38706164c1bd45e18eaa52122c4c6cd116d08f6278824e826702cc196404ba792066408482bf002a002c02584e7026602f43a694cb133e384c26086b900ce212c417926b04da356a099c04b0332042415f823d002a002c68682ad108221343cc9559133e34a2084c04b099208f4005806710962154926877d021204cc2c4826d1ac5162603388550efa2134928879910961f3c0cc80150016271caa780950b1217dc0fc826f170116267188eaf084207f430e8c712a2e300c50b8b808267002c11e804b0992019c425924d10aa1df4084884d24a21e640cc80151a6234344d8923b0d16025413b823b16ea04e4099842117e61fbc697410988e204242248589246e271c577404b847a002c0258d2b04da35720ccc23d0016012c0cc801b0bc233120ccc19919c5112605e80bb15dd04260848afa875b131cb0442038d72080a11ec23d002a559c9e4423d8992012c00580150892019c42a877d27920eb42f986191ac609dc5d286cf0652223411e4619909a494409d85f7109a494442a877d0c321fbc4ba8c910d9e09dc346c88d1745186696682770d9e28fc5e645f79ac20754601413b841a04ec15e88f0875b1324025800b002a1124033884d0f3248ac42a877d24a2331467496090be60eb49668277140e07b45b145f3802a57949e443d58ea60f522c4cb1b2ce6358a224cdb11aba1ebc58b819919c657946d7832906da3082194c6cf281628b42cd820d01de0b7c38781a2833309cc6ae4015801600546b289230016066400a804b1b660ca46b284c910820ab4426879901ee48ac04a85890bee33aa194cd6508e2139c6df899b109a2154928877d13aa4b3413b8c29192a07b45d3401583320054005804b0c32091c69785f31a19091e23884eb05a61b0422484971c350056346847106521c340cc800b002a03bc16e8247057e08349f9852f03822924264898114f6290a123c00b0992019c425884d248a1e645268273059a506c67340158d7e39b404a84c9048e019c00a8afa8d7f13241238afb04e62b72346c1990016012c30ccdaf1aba17ce26483a2838356e435985d7046e070492d44df89be1accadf4571a6fa10da194c4c90096002c0cc85710be6019c42592451e6221543be884d0f3211c419486191a1a0bc469743299ac6556c915923b059a561c13b8da919d20254613832917491866928879901de18642db81d505e229346388c03041a459c15e803311e118663b28d608be736bc6d882f11ab915c62648199001615c4123806716322c6c425884d248a1e649288f31146a1fbc5778ab50b070af43e045718016012c58b87af1ab9112679880bd089108f6613897519250666264804b001615c42c1870d055a1ebc2f9847100ce213442a87990f961df491d922b128a025430c8b1d19d6162469982bf2b72592c359820d27e6177c614819904791866426879924760254915955b14861ae430c82bf0eb239b40b889a08c33338448286a50eb223422f9cdb309d609cc67187592a42210c17c8da5134226122f2c4710031160e15687af0b06019c42688550f321df4aad922b128a209458e8ceb1a6617946148975192a09dc0fa8ba68bcb08b415e86ad0f8236a22c1cdb31b62160c1368d2a8b0709cc67184eb05d6369435682cd0f5e2c5c1168c2112a24914b2d86b91c2a119c23d880125a515c626485708a17142c3cb45718b06002c033884d0f3215c43ac8a4d2a42210c52445718b06019c42692510f32212c922885508e2179400586190436274c6b28d631e620aecaa78e07283e215c68680970ab21a2c1168c030366179c2f9870705ae593c3f086bb0d7e15c230cc58300ce21343cc800b149917ce0fb8c708bcb160c00584c915f6019c425924d0a7e35922c1c04b001635722a8c797105e385a285c82f24d50e463cb83910f3514269a68a2d13e638e2262c5f505722832234c2bb0bea066c50643eb864a342a1f0c0bd01762baa1eac20d05be1b3ca7d94f31bfe18ac3178831092629021d3c0bd0d8249aa1c8c82b07210c9e994823a85f30afc3538e0b041a18042fc957b053e234213ec68d2c0908b615e80ef05ba0834a2095bd046e540c09e8229053e21ea102c7d708d1019e2738858801708b410280670016012c3a682ad098a09f4ab382f91082213442a87990efa4c5c915955b128a2f6c4218bf485f328ec2a8427d8f5e131413e8841109a1e6498b955b1436210c55b427d8d861862116c20500ce002c025822d2792) (ReplayFast.packedGroup 6 0x4934082807102051eb6165878f89aa5aa2399c38b0762568441347218bbe4b52023c4f702060414039804700fd19960a78b68830707fc0fe8def0cca060c08f84630e423ea2392c3b125aa0c4c435412783fe049a292c35d0a4919ae14593628c634ad4375940a8afb079caa5418d835e0b0c15241838cbe19ac95a41818302060c0c68fbe830346cc0c08ffe8a5f14bc0c381891ffd14be8c3818d1f550d76297835d0d7d14be1ab836306ca3f3a1a8cfe929220d447eb4525ad0e3f9a093c14f024d10fea5c967688230154068424da5e24a9c0cb41c99ec20ef47d141a7986a11ac616414f84ea09dc6654127849a2e1a008c011034d041e0e4814f020e183c0f784e11c0649840fe965f0c7e45dcaf5812701560ac615880e901d63e1a158d10f01ca3fda125d51b0c621eca044c089265107260a781070e9a380a083c14f02220724083852f16f507260fc814e834f001c0534107829e07bc08381a71a2609a466541a7820e32ea0cfc74d05821c3417285051c2623040d3960e820f053c0fe8106833b10443cd4107820e06740cf8d7918ee332c6af8b0109a6026c31082d70e0e5a4c3cb9245254613d41c383d707921ce440f843f0a49067e08385b1039106760cf810701fa067415882d909f21884127946704e6542c13d88ad016602ec3e8878f19ed07261398cfe820f041c0e48d7d2ace2c020e4c1c92ace09cc57141c984e6340a083c14f0582092c6be8c771996357c4cf89732a320b546b48d7109ee1a2c26580bb00f658140e481068497053c160857d133e25cc12596730f4a1e64156955904e633ba2beccad1bba17a46dc4525a9ea35c20cfc19f1af10ac61398c54849713dc6508dd10afa36b20a7c14f04960ac41d3c4e10c0a597a1cbc8650a490ac6158824b029e302417c83968563053c12582f905621f546af42b18e4a053c3ac824b057e05c415883a704da35a21d3c06d056e0ac40a7875904963b44260809d01f61e5c41783a7029e1d641258e0b0c0217e435387332a9a111414885b90df51cce1368d70874f13c41d342b1829e1d641258e0b0bbe0be46898a8d05611c960a7824b0e860be46a2826d1af90a5627087590c0a1c9434c9513051257bc14a837f2ac20742390d2f10761174615b8a0c8a3354141d883450e8d0ac60fb8c6684970ac4665824b04ea2e1a158c24b04ee09361398b68849707fc0a741c185ae51ca0a7c14f038235e2103d49700aa0dea0e0c14f03823022101c61f0c4632b20e0c203038207cc5bd41c18222080c0a781c1057e1c349f981ab0d86357c27087212cbd080e0a781110382093415b8d7d18ee066c16b86211d9a357c270965f0bbe13d41018d1304961f244389457037201a4032851900264cbc94486510412081c45683b90aae1f442e88a048407597c2ef8d7d18ee0b5c0cd82bf01de1c3410682dd0d4e55f410187c8849b0ac423e824c8e3f53740f542b1829e070463b8ecd1c8e357a0e0c14f19960ac40e0455f8d4a128624183ef0f790ac60a78ccb0222157c3618d5f08fa35f438382b129ea35c40f984f5170e0494b0b817707b6354c25086a50cfd1286665809b1ad202acaac84cf07d241943d083b9094119fe24788268abf053c66581c1029e0444ab38d7d18ee187c31f82012ace35f47668d5f29ea1c1c66582b11ae2157c1ba8d5307b60c947f691e901be0a1c89b455f9996026c6b480ab2ab2133c83791070f2e0ee440042038e0e49143e787db04061cca126c14f0d86357a0e0c2691a25067e0cf8d5e829f07040a781f304ee2eea0a7c1c1029e0932125c4f50c521c1c92287cf04961f6a126cddd195214a461e414f838209346a0814f1b6a138413294cb19fd09360e08c3d195209342948ddc849b07041269567165509360e08c3d19520b244a881c129c232a20e0c1c1055a157c0e0824d17f2053c6118e4704ca2f9a126c1c1055a09342afd24318810936139824d17cd070615687ad038209b438f41c183821eb40a7847d0fa907063d682ad029e19fc3ea84e1295a157cac3965f0fca1f9c3f485df0f9e1e6443a955b0382204c9218d450c46195450b83db177e0dd46cf467f90121384088850501de1c343a68953001a384c95a95ef0b2e0dfc9c1838b0e4a19fc6f748098f5a053c3eac26d1a591eb6088814f0f5a13843ea82dd01de202415f820d2cbe4c84390c6090e412026088814f0f5a1f54480855e8fab04440a787ad09c21f5416e80ef055a1c340e082c92b0e1f9c3cc87cb1012556c15f820d2cbe177c40986b32af9204e9218dc890131f542afc2730abd1f56ab381108f5b0ab4ab392431b710f3e1ed83ce8edb0ec41d98315071a007a390c6a7041a0a7c515441389c217ec289872505fa104a23ec2e30e9a57bc390847d05161db421d886503a11db63a6869925cd1c8629d863712051c7e9218d448abf0aac9218d0283830aac9218cac829f157c61e82ab262e1e643f3814f128a35020a7c55f187a0e3c0a7871f1bba0b3407793170f2e491438682dd04e633fc15f86a7041a4fcc73688fb2b7a07046e8930909e24634a04471faace1c7a0a7cc3d262e1e5c9268b2b0596387c6e887211bba053ca9695bb1a8202cc36a93ef28fa33fc1388bba8e4325cc38fc26d1a81157e474855f0b6231022afc1112ace0e5e1368bf887270e641c983972395)))) (q (q (ReplayFast.packedGroup 6 0x1fa46bf406589d2360c1758d6f0d5a04ec0c181fd00c9060e233847b0b7e3562032cc0f057613a4264850d109a1e649288e072a9e1c7443880950bbe06d46ac95b707b2019209dc5070ec218fc6c0862311dd042692887990576553c38e80950bbe1712032c76502ed006603280190276315c084826d189209dc5a3956718b20db40fc8bc68277012c283810900fb256403e4109855a019400c8c5b059a15d2032c01903320064032810912a60b2400681ad117e33b203ec2e51c6210843a9813b0c5e18ac29a85c10c06384c6f7833f0a72146403e410980ca0064084818303b20784264881283c30b2427488b919f1076615684c919f6341427383d083070b2409d81ff03060dc44c3413b8842180c18983b08213006403284c901aa04244ac8813110a33c2084c9590a290356282870f01de0fbc961838b12b21b3408d84830c7a166422d4065802a006403282ad09920b2427481d91cae33f2032c2ad0992006403280d509d2076467a86d112dd0356281870d01de4b0c1c584e10abe257a032c01900ca13a40ec8d0905d633d2032c4c909ba0fbc0ec896b07de342466084830e56035202bc09d1939006602580650212006402b813b0e4e082c125884d0f3248ec1c68329013a326c64e836d179d04ee28286ad027638e451686cf1062166c3a5863d026f04dc2ed8ea5093104ee006844d0bfa13a41368c6918d60f748fe827702762f2202bc1e10033006402b87270496212c42692450f32556c3bc40578a0e1ab431f860f041a08b402b8467049621343cc925124760254736944104761d8414684df075a177cadb940d0626105c97d829f04ae1bea26fc4c919620e8c65740578d5a183c116820d01de1d0c38682bf2b721abc73684df27e608dc2fd8163053e45ec02b86fe8e871d0c307c4c904da31b41d18c6880330e9c30787430e4e092c42687992476027464f801919391d0e226824b109a2154928877d01821ab411684dd05ba1d0c1d685df2a0a1db4063810c8e8732c45178bd68c1f183c1c6c38d0e4f11c423b8c968c1f5a2c1d382ad089a4bdc125444d88ce11c423d8ca50b7e3202051d38f014602449da410980ca0424226438d8bfa1e641c6923a8bfb13245cf444d91f611342648799109a48fc1368c68821323ec03285fd049603a408445fd909a1e64226d23b012a205c1c6c26d013a318a125c4c910a1042627484c9247604243cc83d92cdd042623382ad099248ec3d088a5074e09b46358c5f08ee1134631406582120192105c2bf05ca1a9c3a685fd041504260258109071a4984359860f05ca092a307c60f1bde11d604483b08497183c93080ef04950e3608482998e860afc353874d04171c9c95a958d10ed0426084820b10f60a64194838d098e204c96687eb101a210447343e388ea0f8a1c6c4c7071a204e4ee92cc871b046c077870f0a0a1b3444f83290592261c4c18095013a1a2c69b8e2f04de2eb214cc8c1055a0b244c382e90fd60a6404e880d1082370a14cc2c9130e02541c6848f2b45082e43d810904160a64274881309920b2443284670b7e11c423d8c151b29231e23b88c69027132416482eb1026231e23889172d5230aa14cc2c9130e025414c86ad27620e3627482c9055a0ba43f5880d09924c14420847b1b2d0a6615682e90fce1e64b19881309ce235c61c420b8a0a1c3c07786cd0236227c46082b5008213a446341ad8592082a020c11b091237bc1d8830d05320e3475281ad0766010431e48c7855a132416482eb260a1324078847b2d52304a460c0ef0e1e1414366811b113e14562748515055a13241e88dca913f4b0c45e848312f245c49ce489387b2524243dc10903c3141c0f040c181824e3a432c2c91025078621089590ea614d429885330b821aac3018e13116a14e4392807d89261c0a032c06500fa24ec025407d83b201f402582ad09920b244328975130e21ec3f287eb012a0274922880d108224740f0407d874e012a032c04b03b20194283807d03fa1d8431f89c911261ee444f48bf89d222e62388812913f0ff415684c905924b344c387e50fd60254922880d10820782449c2c910f5221627482ea90f70ab426482e9130e1fac04e880d247e37320d2c1a51d491ee628186ad0906257c1f788bd125a1be406487b908b501f603e8dcf0d5a08b41368d4a80fb556c3cc826d109a01f44208dd883b30ab40ec4871891e1132432c4e907a23112032c2ad0096019427482c903b2311c1758c330d5a13244c39305012a4ec4b3441d9859215d2032c2c9130e025c29489750fd6203442082c9130e027426487e70f325924032802b0fca1f3c92280950336078447d88171b9e34ec382956d107613a43ed85590cee179c0ec92f883c30b240f086ad276213a46cc847b260915d626484eb0ae904ee92889b10d160eb42ef8799027648ec5a4809528c50f461ee83d090b31b24aef482585ca17f240bc6ad2b21204e2648a029013138476847e989ba1fca3eac2d5280d19963f788990f9e224a15ad3830a624a2a0a7c18520f5049e332812703f2053a093c665024e35e46658c09020e572c6bd414f829e2e1a10ec2b50e0a08723e4c48f0e670c2439993028f670e2cad0466584e61ecc0fc86648f6709cc3d981f304ee2da23d9c12704e62f9c62a82c9020e34043c78cfe820b0b2c96687e50fce) (ReplayFast.packedGroup 6 0xc5e97d820f8fda08ea0b0c2e12a9a42043c383170875042e1c0837d0de65472078c21b001a07bc17085070ec20afc270965f0c1207cc10780f10b9a0e9c14d83cc81e3086c00685070ec21384b2f838d041e0b840f781f30216177c07881610792043425783af2876001c19c889287932854143943b06e10c9e35382bf079a1bfc14d82110cba1b8c2cf81ea841f086c00681f30a0e1d84270965f0bf60afc0f7820f126a08441e6420f8a0e086c00682e103de1d84270965f03e60e3408586a707020e0c95384b925f61c7a085c4e10d4e0afc38686f709260f34108820f07f6042c08684af075e4bec193410b81de042cac083ab06f90e36283876109c2597c2fd86092a9a0744222821b001a0b84aba850303e61a9c15f81ef01de0f3414d83a70dfe114c1c643a78b7a48342ca81ea871b177c28387610e1a122437b844f075605841b8c3d90d2505860b0826d0afd058626489391ab103c60b0969101e20b3490c42f785ee42ba14cc2b7099203da12bc29904ad0dae18683b085f31ecc9ac42eb8876502a154cbaf175a0db459e429980aa0c2498183b125560e2c298861284af0c2498183b10716150c30985310aca14e20aed0bd20b248848d8856d00be01242c5879102b9092e85e91f3077a481a032c05500c9090e1f792ac841714d429886e28413138c7ca41fb89261bbc4fb92fb06fa0ec4955800723bd07c69be8f4283c318a43118b3083b3066ca2c41b5aa9a1d4c36681f103f618ac4e281d10b821be20d6c2bf1325067ea6c893482cb130c0b1c4770c1504ee17a8d80823730345048d6c822b17bc15c87e0805f01ec017410987ba0f6458740d98a021f5a03ed52105f101a63a992bf07a901063b1878880330adc2ad400da792002e00c800d0082312c005850718f201a463d807d18fa1d8427582eb18e61ab406c8bcb045a317409d824718e903661b68c7a80fb31e40348c7b06da2f2c19481f918ba09bc5a54069899231e4270893b29962f2c63e82b70c3e0f7491f88d3109a31743cc855b1cd9002e0058c70808301040068019189657940d64041801a00646258015008231d463e84eb048e317403483a718f501a62648c7500ce2134928820d05d6215ca0f8c730d16177c26e80c10eda08b40b1810880830e9c63d8503086a132463e84eb0e0e256c07782bb05d631cc2c6800118de4b0c1ec847b070a143cb59816f27b6212c42685590cea491495187990e62553c04b81fd0e162f2c2f38822801b01a4020801900fa045400684c9199a067c66782bb09d20f74311923f05d60ffc425884d109e331c2ef92a3105e1e64928880709ba03dc38d8151012a1a2c6648165276256dc66182fd064a0dac1e480d9093d00366668bdd022a0aa466789532ace1d34ac6800d199232cc70982a7198e02f435c85512ab101f600c804100fa04560058cc480fb01a4283807c80d3010400c8cd100d233342db88ed115d01a6020801919a2005403482d7099218a4a118471199213ac4ae8ccf245e0bac45587e9198d01a6020801919a2005416b84eb245e18a445588af0f32494440680692d422614663406997ba4d3c66784c70a6e1c7434585df2ab2508caa78cc708ce0254a194065916a4eaca05404180ca006403481fd0096209419481f900821ab408a811b02cb119c238847b104e354208dc1d9022a092c4278807109a49443cc884b105e4a8c356954f283e02542ef93b12b6e0bf46f780b3023634546888b711a160fac1ee805b06d5046e274811b07ba188c1378b8504862dfa08dc26f17110456282870f01de046c366889e8083141c03481fd03f20ca4412804105f6092c4268799132e0f740f08114808301a441281fd009613a40b2969108ee01046b58d6d0bbe1fea0b2c04b00d207f441284e902361874264850d109a213c3cc8875132e0f740da882507ba046c30e832903f201040b281e18446076668b826f171505965c181651a9d06d62ef8ed482cb16ac32b4137934e261208acd0f04de2e0a034c04b0a0a0b94387829900d2579447d8e39145a1b3c418818303b205940f087bf0d5a04da03ac50b2ab101a614c81ad009606d40ec847103c21ab46f7820b1afe345c60684c92c1a21041ee8623059e066c425884d1daa1f3c3cc85eb0bc64d1c0ed80f901ee01d40348097022a1c2410487da8417076423884c700ce5834425884d0f324944aa787ff105e4a8c38284e70166082c3f78c0107ba188c121c325093e0f22105c82f1a2a302c6aa82cf03360c943ed82430895078627384c900ce21343cc9251132e07846b684371819078617581d5180907666b98d750552301a0dac299035a2174025811b056a01040da8def01de1b34282811b0e1e227c23a80ef0d9a141408d870f113e1194b2088e0836b08040d6c04b12b2108435586031bde0ec450a831306164ff4984823a833304e435041838d9e1d2a09dc50301de1ee4389838b2585019600c80650992012c1d3813b05ae18a4a1192e508ee11c423d83dd1ae6355445e8d6a82771384b2f85df074e360431183dd2d49019600c84c90a0e012c032870705ae18a4917942325ca22ac456846708ee11c423d83dd0f3249443e8813b03060bec6b688fb0576381caa7871d0e36343c04c80970ab207f44b88c048307060c6ab88bd1ae9060e26e85bf0fe6354209dcd6b1ae6)) (q (ReplayFast.packedGroup 6 0x531c31585c929860892080d0b520e6110c85140ff85761c1405d83e9013a5564b578797249a20bc40080ff02010c3e187838287d7026c4f043e3916a384a10cd3030612123c1c584b72d95063600d800a814b006c052400f801e08640c643278a0a20c20f0c1e1064e2b421eacd6b2bc633321e8c3dd07b23552118c23119990f3e63e89891b010f361e2807700e6207c3b884410cf20fb21e4c4dd0ed90ed616481da874f13bc1e7433989ee1bb2167d6a1067101a62d6806883b30b3c0ec4397899e555a1aec46706b90e3601988e286535794194427d899a09f2176c2cb05d90dde0068c5486e3086c006436b8946269209ac17902690ce6246875c825f1584097432783c225da092c12522fd0c5e2fa86c6862b17bc6df42f795ca0db457342ed85b20b5463e42eb87ba2fa2154c7970f320aa4b3741518f2e22640a842bf85ae2802154d24d248a226a133c3d91ab1095e97e8c7884973684123c2f51909090e16a807b07b2250a118d2ef19a108be1178427281508be213888a8417525407b41fb8c3e19520f1c2ed0f8102fe6ba80bf1a2d05d64eb8c2882d724d437f40ff81fe0f0c223416790420ba20aec69d02b905161c5893480cb01949e441438d9e223208dc4e9130903c60a282f680cb086c00681ef00c90306247959680cb019410d80a583ee0032032c04b0436003403281f303f61ab417080a502ce03047238def0afa095c078826702361074a0592d30c6e278c392411b8d5a1b2c362873b0e4a07ac71a94dc81e3391c356846701e24bec085c423047503c69ac80950992042a060c21b001a019435680a503e607ec1708507018203c40ba83a7104e099c90694cf072e1d82078c6ad0e061d8419395b88183086c00682e100ca1ab40fd80a502ce07cc24780f102ea4fac1d3823b299e108c1d840a581820c54052935881e3086c00682e100ca1ab40fd816703e6137428380f10ec2078c37d820b028608eca6e842303d6167c3718543076103c610d800d05c2019435681fb02ce123c0f984dd0a0e0afc42195b90d5e17ec1e6959d01e238d414d8211084607440b5811b255e16640f5416b9f5205ac327411b86e2046a0b3c4dd062a029450a95b30861046e08d8b928183083406081670c9d078e1c681e283f7120c121810c83c74a1437d415d8d560bac21d92b480cb012c10d800d03ee01920adc34f23d9046e5b9824717350326252943080cb086c00682e10a0e0194064953508ca531c95a8e130c6e10ec355846f03de37bc50a93092a2e07ec38140c9843600340f9821b001a141c0778065019208340b3854111f60ed440492ab0462056c154850704360034077806501920ed410688fb0a82059c95588090462056c0ae81e3230a170c11883770dea0ec4a6b85df0235078e283821b001a03bc03280c9076a083447d82e10a82059c95588090462056c2e1803325f60ec42ef8543084a046e153815d0992078c2738ed9109a494438e82770235078e13b84e9023605bc6bb415baa86056c3a2824b03c6124c11782668553124c2e686ab04cd092e97d837c8463141c27482a9085615ccb0689a6833b1bd411d415d8a0e0becb19847112360bc448b415b8a56079c0ad8f731fca0f1c807415b82b647e486083c72449056e0c5908b22de0f1c8c840c9843600340f980c8821b0b840d487868193086c00681ef00ca202410d800d05c2056c064810d2aea128c0ae838d07aa05d614d828d0791057610d800d05c201940ad80c9021a1394251880909921c0c37d84670a1a2134118859f0d2e05d497d95c1047503260ae80c9142a4c241e840c990120b8406481a90f0e06741d3817503d6278c1b5920c833b0a6c14695bc82bb1c0c37d84550416285419c415b84360034032880909920b840e6850702b61b9c37a815d033a55d417d963308e22334463419d82b6067410d800d039a01940ad86e70dea057410d800d00ca202418b82e101de404c11792fb0d020ec499095a082bb03f4a9d815d033b014c219415b8d3a086c006806505c2141c0ad9575033a119c21587010dc6167c3a2419d84360034170815b021a128c34580651012067417e869684631d14118415b80ca20240ad805302ea14ecad084630e02119c34583b105fa0676264819d2c1a2e7c3cc92512ab2215c13b8d6c833b0aa4b069559013a0672118c79905525834aac415b8d560194404823104962854984814302b508c6118822f02b714ac0ad82a884971aac10d800d00ca0b8407783e30e02111422c9321045614ac1c0968904950f8e3458065101212243a282a92c1a0274aac94f70f322f045cc884d07c5056e04e8f8d2216445c87290f106ce056a1eac1eb074e05d400395c107a34fac11d43c9ac7a535a1c6c58f13c6483494286390dfa0ddc2894339a612394218bc47705510bae355869d0dca0baa078c7610d4e597c8ef823a80cb086c006850700ca03c42828161945a079c41840f1841a07bc3b082bf09c2597c0f983cc80cb086c00681ef01e2391c032816113c618c20b0c21b001a03c46f781f30afa01940f78e47099237bc10d800d05c2058450a91df261208ec2dd86ab251607aa0b0c1a91c8e0b8436690810f0e058431a9569007a568404a86ff08ce042eb068e2a80cb086c00680f11bde07bc0f983b103524bec0448161142a019418b88db0215) (q (ReplayFast.packedGroup 6 0x82e388871303a1075668c8d0d1a2a2bac68b818d89f2284a02bc10f03aa16b42e585c3031a20cc2e3849110a6130426b820b00ae2d6454b8b5111862d2202bc05715862b4c5688ac9158a0b1c46f4057844631ec6358c9300ae273c05c84f72d5a2372111c27718ba230c639420b9066171c2d681d50922214c26b85a50416088c12184f70bd2099c13b8d15107235aa133cd4704d635fa121c4d725fa1e943cc82432d2a08c413d95591b51090e1378d2e84634bf492687e50f4a1e64b4a857b04f655646ad42238462088c577826b15f508c6582826b15e9088e1118af304d62c0a111c5ed07ae188c40a865315fa59e4439420b9066172c2e385ad03aa124442984d704162aa454e8aa7102a2a82105c4f704162dd45d288391739082e27b85e916fa2f0441c8bac83ab12442a441a98bd22aa20c6c755031a06a2032c4db00c906a617181ce831b23d4a3b416f89de0fa42358325088d05ae005881d07c9059627882cd0e0e13544a8924d248a56eca6f917528ca11041e2881e82c71a9486195e8826f0f14a32411baa0a1d1a089c4f325fa0e1c19283d300f60f2a086c6052a0904263b98aae814b14941ae80a50d7e0d6c8e940a586ce593204fc5310a4d021e36489a280cf35fc60685f11ac501963ad854680975b242f785ed183d006e2789448802b17bc2f68c02801f18a4089400b80ca0054007804b010e006c0058ccd0bca33e4a7a80668017003c02580870016027ca7a82f10992006c65983dd137d027e264801b0211002e007804b0576002c238816f0bde07bc04f404b801e13ac005808705c2012c00d80a5199a341415684e1026e33c4352810d19f21284aba410d803602940078ccd059a13ac45c40a5801e132400d80a50746333a052c00f010e132400d80a529ea0f7430f83a311a632ca052c00f0992006c052847102130e8c66440a5801e13ac005804b03de027c15b81370992006c286884d109e21543cc88070efa0a6404a8a2f198e33241ee86a5276207cc6618b5f064a0dba04fc4c900360e8c5ee400f8036003c668801b001e002c13b81f316dd021e00d80870992027c57283a315b1027e264801b001e1ebc1184087801e33443d78ae88037002c0fb801b0992012c04f8467001611c423d83f901361e64a7b884d0d16021c26e85bf014a0fbc216842900720434274850f02120aa4007923f1b4102961398d50810f006c1fc8799109a09cc1ea401b8036002c0fb83f90f32132442682730839006e139800b0096006c08d84eb013e132415981f708e2021c35280a5123a566404a83d1041502960258d1108f6354413783751709021e26483eb01ee1e5c92284771a1e4f9c6b5401b84e6002c02584c9023613ac04f80a503ee1a9400d83f908f61e64426850f010e56641e840a58a0e029417d411b813e012c238847708f609cc0078d6f1ab221e46bb4117a48a493438382d929be56eca329175022e0f32052d4f50221027e2648de907f1021e33f8d50802b07dc005400d891e05aa005c00d001609cc04f84eb001e0054043800d0016132400d83f9014a1e644268985247e143c2868c7318f20f6423389db18de16fc63d41138c3e31e2052c27318e9021e04f800d010e002a04fc00d0016029404f8113031a09cc263800f002a13a46bb83f90b1a1e64133966e8227003c1398d6e816f02dc08940a5801a002c0528273001e0054006800b1b0613241fc8799109a48fcb508d80814b003c006800b07f21e644268273023635ba006c163014a00341398ac4814b058c1b8804b02ca06a412184c704460294570858d03a902960528471137a2b92121c1a902ca13ac0b183710096088c5738ad9055a093cb508ae484470594043c08707f1075615f8ada8353059416b816306e213240d4828f15bd06a627583f904e61e64426898515f905960d4816382c6003427684c905520fe20b1c163001e1ebc63e416385ea059426383710096003c0ea80a502c60a0c67e858d0445058e14181628447090c66f416385aa003c0b18cf483ab059426383710506003c4c48d0682cb0bd41b8800f044605940ea8d090507219c1fc41d5814a0dc44ed81d482cb1ebc0b242238992003c3d783ce83ab003c67e82731aed059616a800f02ca35ba0d4c371001e2ba41398b0681ab1d4c36783ec801f003c0fb80d4801f0194007406784da32f2007c067001e035414a81f32db9019e1ff829501aa003c2648421269e108c033923f06da21543488bda80cf035414a83ff001e1324210804b08460bdc6f781a929ea12641fd8067109a1e6492883ad136207542ef868b05d6088c91d8be3012a0a0a211c00f04ee07cc5b642f78f5e0bda210c1ef01a90a5606a800f199a0a541ffc0d508fa012a14acccf06da07bc5ee40d5801a003e06a81f70096035414a875304361c3c9e480ef05ca38c44ac95e51c2637bc31581fd001d035613983f90f32213404d801b0992012c10d80d508fa1074a7b868b07aa13741ff8d7309060fbc3de88f687ab13241ea441da47e35fa06ac3f90f32213400d84c900961074210842301aa48fc6b9442387f21e6442684c904360f5691f83d488430fe43cb924d07fe095c581441d87f21e64426801b09924f2491f8d7312a635fa20bc1f71ba90ffe264861507f10fee032836d17c90bde17b8aac87db0b7ca7d8509145a) (ReplayFast.packedGroup 6 0x4ff21dac7e50f9e0ed2242c5ef0b5d0f2e1d783a5138e0f120b2c65f0761027e97e829880330f2c00c810f15c900661e58ccd0596006404f8cf90eb634140b28cf1090313cc05d883482cb0f2c00c875b1a0a1d54683809f19f213cc66682cb133a0ff405d8e1f2a161e943d59251115e507c42b94490b9e19cc2ac88c88033333416583cb0032059467c8e1f0f4a1e64aad848d19e105961e5848700330f2c666801919e2556c3cb924d2ce633e427d81651a0e56eca9680b3197a1b543ec4165999a0064678955b0f2e4934b398cf9257e53c465e4019879600644658cf880330f2c26b8ccd059613cc05d8e1f0f4a1e9c3d5879924a21ddc45784851a0e12045f4931719ce14842568a2319b6059419284731a0a111c352849700324ed2242c3cb09fa1482240c9071a0a1354a2495d92a49002e00594e6834f002c0d3447b801657aa101c00b0405049e0058126820f002c08344778016534223ac00b16f511c600594ac88df002c49f446b80162f4a231c00b159d11560058caa88a7002c6ed444f801636da1f2c00b07c911360058d2c8897002c69044438016350a220c00b1b1910ee0058b1e8867002c6b4443180163262216c00b1b8d10ae0058dc88853002c61a44278016364a212c00b1ae1108e0058dd08843002c6e9441d80162c32200c00b16010ffe0058b2a87f7002c4f243f9801635ea1f6c00b1abd0f760058d5287b3002c6bc43d580162f9a1e8c00b19c90f3e0058cca8797002c67f43c98016340a1e2c00b17f10ebe0058c3e875b002c55d43a5801630221d1c00b18790e460058c2c86e3002c5aa436f80162d021b6c00b15490d760058b8685ff002c5de42fb80162efa17bc00b17550bc60058ba085d7002c5dd42bf80162e52159c00b191d0aa60058ca88533002c63b4295801636d2147c00b1a810a0e0058b2c84f3002c6ce426b801635f2133c00b1bb9090e0058dde836f002c6564199801631020b7c00b1b3505460058d9e8273002c66c41338016320a089c00b182d02fe16c84f9096222ac3d2917502061ae4099409f801633fc27d8ccd0eb61d542438d051a0e23f467884d707de4b2c0a84067801635ec0428067090e35d2033c00b1af6090c0898d1705a210d405f84f3010a019c6ab8e1f0f4e1ddc192809e8227019c6ab8325001635ec27980850b5a360c05d887d013d03ee0db80fa818b1ad41068139033208ec153855a813f002c2338d7b088e0fa42468d6c810b019c6ab80851aea0c941338b05018a35fc1ed809f017647941439132818b002c1338b051af603146b189cd1b060b640428d7509de019c6ab83251c3e027c05d87a70eee05bc223844b1ada125c35c96ab0ebe289c66740c584ce2c140428d7500ce355c089826a813f019c6ab846708e635d4042c0671aae027c13c8d6d08f202146b182ff208601b460680671aae35b46b182ff08f23f3402d87f0810b002c6bd82791ada133c04f810f160a13ec03384d9075e0e1425a84f7018a001c1418797249a068497e92ff1b0631ec68b80850dbe0cec22d42839ada019c6ab8437181a07f40f78d7f18f60f6c3118338818b002c6bd809f09b20ebc1c584b509f60ec413c8d6d013a019c6ab8479021e2c141418437181a07f43068d7f018a0f6c22f930922010a0e3cb800b1af613ec965829484f3002c6bd809f09ae0fbc27d80671aae09e41d783b1071652ac062845f0aa650540524279801635ec26b8683001635fc6b18d7b021e09e4582409f801635ec087809f1ada135c3418d7f07de2c1427d88531b060a6430f88b308bd03160058d7b021e2c142a58d8305060a6204fc00b00ce355c6bd84fb07fa11e404e810f160a0314ae08089265200e41fb809f274103160338d57220241ac1ed807b04d635fa042c6dd25c1019e00582a9016635ec0878b05051e35fc03384a71b05019e0058d7b010a121403382a9051e0acc68b80c5019a1b7c4da8553065e0afc6b183c9270607bc39942bf801635ec0878b05051e09e46bf42b3801635ec042848500ce043c58282a9051e35fc12082b31ac609e636185e904f23032159c3092b4a249c95842a9801635ec042848500ce135c0878b0509f60a3c2408853053335fc6c1861f0daa542c05c8d1680cf35b403382a9001635ec042810f160a0a6405c8d17051e35fc1598d8305ea511436a8c7b11564fbc3cc95d1199d0ace0058d7b010a12143084299801635ec042848509b2043c582828f053235fa154c00b1af60214242806709b2043c582828f1afe02cc14cc4a7052b214c6c140e1a202433c0708f7e80cf002c6bd8d63021e2c146b684cf010a12141478d7f00ce17a413cc1ef18f502160058d7b0922002c6bd8243001635ec6ba808504f235b426b882c84f3002c6bd8d75010a0a3c416800b1aea11b405d8d7f1af6136428e8d6304f20f5c8994279813a133c23683fd09e603f4069841b1e4a4c2435c91011cde1b641c8827901ed02166c18267160a02ec14784a71afd019e6b18d7f07ae3034b0680670c2e01b478783a524062434407840101090a3e0058d7b04860a3c1418d82826f04dca6f428f80160a3c4168d7a851f002c1338b051af60a3c6c189df18f64bf43d28799001635ec26b8d6d2ab207f4b06428f84ce2c14141c2f504d707dc63d42678016043c6bd4243821e2c12111c4db106d))))) (q (q (q (ReplayFast.packedGroup 6 0x2b217dcf611eb217dc7b642a38fea423a0e4c89d20fd008e0118557108e158c3db8003285104ae84a901f210a0cdc0118781256e04a404d821b015641b2079c60d05f501be1c7806f02ee07241e08fad273e4e94347859910d60eca037c557150e3d740379313025600c410d80ab1eb501be2c092b701e500961a0838f036200fc03780250aae0a8a012c341071e06c40bb8303069a40cc818830b061a00941de9034804b06c41c7834d1c4a136418280250782409481d808d0d524e942cc892f03a10c1618294030f0640ec40d868f07ca193481c434d807e017c011878d284101be2d289af03160614818805f004601bc3c58819077a0f941a683c10c9a455c347811c829f053c7b6909502fa42120a7c14f1ec605fc7b0414f8316053a1b1c36506c63db21b4cf6921620da48574043a12242c483990b50aae010a1b6c3db06a30edc553434d869a46640be9168869b062c0c2914c8657060c1a68ff285f70c2c9a542df9d6a166c31e85d9076509667b4834d1ed909460bb91e72146096482441a39ede0eec7b3418382de056c1b1834b1fb5056e1b3836502b5052e0698059048901160fc804508ea052ca58812703fa07e40f78a55064e20c40df950506d901160fc8127008a07bc0a5873f030611d20b7c35129220da41a991e6823704e40b740458296049c15e81fd03de0bec0228f1b0346094410682df14aa540c0df8e53023509460fc84748347011478d81ef03fa052c09382bd03f20db470982e51bde504c1289502808b068c7b990211cb607bc0a5812703f206c41958045211606f452a8474808b42b41a780450046086c1df87b128410efe0be909b0a1250aa0d1c3bd02960cac0888f0102961c3c09381fd03f2384c1728def0b2e068c128c25108e90cae1f1811085f71dd40a5c111020e07f40f7863f08f61d84863842105f60a641de814b23fd0bee0f781fd020e108431f847b0ec2431c1de91ff0296115415495a7036d052e0f781f903fa041c210863f08f61d8486382fb201e3d4483181271caa46f40a5817d030a464427381c5037a087c914832b07620e7c22642fb86ba0dc417f82eb05f60efc202436d820e138c13b836d06e20bac2f482f089c70d741ec83fb07f20a64271840083e3095c0f88d6a8a332d5c3148bc28a2b015cae688b68a274e7c274c05723f513865cb8139015b2dfc5a68b99015a2a7a007c4e1001e3602264cb5709922f0221cca9d16960bd45c6440b887216821a3c4e90d26102c1a3450f89f249ea286cf7b1efe0d647c1450b85aa1202283c44901722c5a0abc15704ee09bc686450385962a5a25dc2cb29fd0e3625d838c89df31cc16a8afc89db0aec34f44eb8bda26ec45d44c9815a4b343cf8b308507132414144e98d2613a41ad83431fb513a67e7834f23850c7e18f9351119d139e23d863f2449138e01783ec89c3003c3118c7c89bf13542a244c992ce1152263ca2928bd115e6aa8d4d13962be4637802f16fd10863b0847b0c7e484214acd6108ae108458c8295090e12346d78da710fe59ca22bc4571b7a0a54263810f1632137c1118dbb017e132429f8dae89bf0a5427d8daf2ce613246dd84c3a3c6130a264c7ab115e49343f284f5138e0bd413994491a5e09dc64880190d721a32263cda708ae36f414a84c7021e2c62263c4f5059a556c3cb924d25fa4bfc081853f192234bc0598daf0daa4fbc261c2730031124e25887e688af0a542d6845688a7135c4294421821e0a52194c23f24c6166445b41a7820e114a0b8c75b02e1042e1ec875b1afd032e09e86cf064e570c17280cb024e4b5c96840cb827a042c065813907b6570c19391710d9e063c172812725a20ca4969949106a23ad40d3835306d217bc8fa410b827a04e41ed95c3064e45c4a7a810a831f04f408383cf2b860c9c8b8818f019610820c7c13907b610d4192847323ca042e24995350dee1bcc36782e50a0a049c96881610e961a4c0c7810a879f041c221826d07f108b61e795cb0749080e1ea8273074904f609e820303e608b224ec3f9075e07a4121422d8c3e0bec13b826a827b04e426186450c7e1914083876107b64842077c20d05ba03bc15e822d2a0604f434e829f093a1532261c4c7027207cc32281070ec2130c02d900e898f19140838761027207bc0f381f3241a130c53692fb0a55130e1ae85b105f5050e1ed95c5114e48d209cc10f098604cc09c81ef022504e61ee84c30266131c22584c904e604e413b8143057d1326083827902a20b343c744c784da0f72261c3dd020e130c136844a898709e425c83dd09aa0b2496696a90fce160c08944b9827209cc1ee44a7859653a224fc0ff093e12848f18c39055a129c0878abe894f12848f184f1049e2f5c166954117fa083416d8f4927fd128608383ae893f569c07f41e3841a1f940f187e681ff03fc2508abc81ff03fc61b83a309e6302c16580bb2ce6127c3d280190f32478caad8c43185e5abc3568095085e26641d185ad041a311411d92fb1e7e0bd45ea40ff986e0e8c233848d185e128455e84f30746133c24f801923c603fc62144a1821e0e8a24fc273181512662989594862b0c5486a80e51f2d0c5606f80db1f09082610480eb01d23dd2022c03f008a42b20bac175093217c418a4499942236f224bc9e9156a17bc58d448f94622c62244c381276a) (ReplayFast.packedGroup 6 0x148401b824b161d00c624889350a42084434e8894804f000c0e283b10aee07e401d8045021e07f40f7834127fa092401380310b4a087c056848d0872132402c83db1ed242bc1a990a280630d0426c81c507660e2c0de8022804f07e400181c507620d0402284d907660e2c0de810f03fa07bc011834127fa15dc507821f015a123402d805d1fee3fb41a58fde80474ff425e857700760144246966310a608a400fc6ff053e0b9a001c045021e07f40fc81ef036214b4001801f0046009c01884fd0eaa16b451c8fa906a100c601884c9171100c631f80310782010c1de83671fbe3eb472a817f03a500c60bb818901e5009e1c78027006216ac03780f380b63fa2037c5ab0c7e010c02ec277001d010e8c4900102fa0d3c0e98e5523ed00c631f804f087201642d3836d02ee2a1c8284027868213641c784fd0eaa16b44298a39090e0c7c013836d04a20f1c19283c316a60ce455140278eaa14aa011c01f00060114296810f03fa07e40f7802309c2009401384fd0eaa16b451c852a804f009c03d8b1115f2569c589402798de16c46444025990a01ec58740238a5a1364416849107020e0c72a83091f5218fc26c838f036210e4264804f004600940374023a0020d3482d401f8006011429681fd03f207bc0118341003d008e01e85a5021e16140118031116e009c02184390992016602c8a9702862aaa02cc04f06da01ec2d98b5a809f078403d861f16b5010e027804280531734a678028809f0f043e24043808605dc7d6834f22d5010e021817b1f81010e0be919b069e4692013c02709c100f6289863e804f22dc2b380268063165476285cd005315a41d84027804e00a40be919b077a4692014c0431fbd009e02c916a803f011426c838f03fa07e40f781b100ae12442de863f0432272449a8671009e02ac00f82fd25420dec01e84af1caa148437586f1042e091402a802700521dbc8c180e3224100a6753866d01ba0822013c0271f123ddc7c085231ef1009e01380eb21bd009e0c38ea6803f16f410c804503de07f402b863f139224d40fc84d90922013c0558003071e043c0d8801f00521b9c3788521095e13ec950821f00ba03cc01881730202438c887911b004e061c3fe4101877a16848679109087a4402079c63f025500c602c8129030e0d348134029803e16f410c804503de07f402b863f139224d40fc849101e6013c055820b021e06c401480310a2e040414d829d042a1a1c8f0813105160eac0e54131a1ce3dec09490d8820307bc022810f00ae124407985bd041607f431f89c903f224d401486eb0432013c0558003071e06c434483f5096a4a8410f805d020204ae7c38f8108163e2a080c0590ac2061c180405da1b63df402e902a809f0af4108869d046d007e0fc81fd008a136424881ef00ae18fc4e4893500060e3c0d8801f00621bc429084af2542087c02780e51fc9013e072804e80b30ef40bb404f8c7e0f1c021c3bd1fd900c60fc81fd008a124407981ef00ae18fc4e489350ce216f41058003071e043c0d880290a2e1bac10b80310482268c25a92a1043e010c0b98059009e41348b6805d830e0d32027c04f077a484a027c04f077a44e202ccfe11f36013c808404380863f841de8fee8087010c0948177077a45b2021d1a7077a4672018c63f139224d40d891e10062087c1869607029500c68cb916302523f4a014c4d90a421bf425995050d0a0a7c0df81c72ce1007e338863f003e03940748fa6803f02542b08131044e00c43da87b71102098434a8409003e00a47ec83c71fed00a601f818700b9007e72a821f080e3f341a690428007011426c810f03fa07e40f781b10006007c72a821f0b26008c1d892a1043217fc1a08057092212d425786710a421bac37894d9015600a402180590ede41f4094908c80b34194094906680874224094909880533d947b8876f1ebd007e0f781f903fa011408780030362007c1d8860d015a0ec49c0810f0086124476280291ed23d9c7b78f650686159a021c3b12702043c1bd8ec5008600a6014814e80873da47b78f651ed60d5c2b3401f83de07e40fe8045021e000c2b480ad0c7e007c0d18f68803f07bc0fe81f9008a043c0018569015a18fc4e4852d034a13640d88043025612442de830d126a19c408086c90dd611148f082e701a6148402c9505003e06fc0e395f6820318fc0a791e102e609049d18101215642a48529071087a1682080c63f020243140279076820316841dd8100829f18fc1518129039205da094c02702fa0cdc3c08439256e09cc094412b8c7e13842e685670b2a2532056c4e90a29010e02190a306ca429437b90ac80870d3c1a990af0dee42da014c341071e0ec47628029069e0d2484f4029a0fe423c85180292139008e10f8e910761000e1c781b1004605dc7b4901b2162009c0c585570ac64c4c00187b704c201741a0836906aa121c128828724c63954021402389b20e3c0d880ad1caa0b7c0a781a3004604ac1dd90be825704ac0c588a8825726e40954023a14e41fc80c818b0045053e0a78367069e429a0a7c2591ecd02b60568363029e3dac28f8f72829f0d9c85c851f218102b60a7838f036204ac0568f63212a008c80b40ad829e06c405682fa825742140b5864b210e422c3aa863e815b0e3c0d880271d4e0cdc3c092b7108e04ac850943f0612)) (q (ReplayFast.packedGroup 6 0x2e12035d1e300b601bc5af806b189501be6ad84ef15fa331c4b28d6680b713ec02d406ba3c6013cae8806b1989013e8f187970f3649344158275072e3324027805a80d7478c2f4896880b7121c111404f89f60bbc57f40278006011408781f9004e013c13b805b2ce61e943cc805d11ba478ca1f84fe80bb478c482404f89b6478c3ad804f1009016e13991e3153100c658b88cb1629009e01280270006011408781f903de09dc01840598eaa1ada018c03300622e940d48b5880631354139862d16c600c4a7f40338592140a012c0250582000c0fe8295008a043c0f78033160631e402c87510275016616a84d309b61ca434580591ad61acc46580192d5635ca02cc2d509a602743fb8d73009f13ec2438520806707f401284c3008900960fe8045021e07e4012805d160500c604a8032804b01bc03381f903fa07bc022810f000601ac14a80250a3e14740188058804b2e2416a80711ae6387c24087a51ad619840278ff1216e122c02d802480e3232c0f8406f83fa07bc0fc896700d500ce15e956d10761a2c312402783fa07e40f78027006601ae63c827716ad00ce00181fd004e070c0e28045021e07e40f78033018601bc28f851700d6152402e8295055a134c13981dd05d200643f287e72b7249343cc90dd2c32556c1c98dc103423732035c04503de07e40fe810f000607140e18027006601bc02e827304ee09b400c8bc116fa1d54035406f82b25b5c139827704da00645538b7d0b5a01ae5e181e32599017613b8aa68067043c581803302b2019c02e806b0f323d0c2468d6a80d71e94b0c84871ae5017614a804f00b31e9412b404f8f323d0c6b584d7006100ce14a810f1606147c28e82570f4a042c018d2510f32134c3828e071e86507c6b5839909621cac6b983e709e61f72013c003008a043c0fc81ef0362009c0188033009e2bec4e9875b00ce01443aa8d6480a31884a33950b249201c4455404f92ce013c3ad8b1a809f0b2415682e90fce1e64aad8b150fca49142588b172a661d5458e403398e209dc5a74031808a009c0e2810f03f207bc01880330eaa1064316804f04ee2d62027c419055a134c0ee827305d201ac3f287e70f32556c46e8097009e013462d95b9193d013e56095b91595013627c8116806700c40228027021e07bc562803318fa00ec3ad80668077134c2f682bb100500ce0228755004d00c602280270a3e070c0de81c50006043c0fe81f903de00c401d803300cd010e021862109d9010e2f68b0705aa22ec2d78899012a027404d924d1ade334470f86ad2aee35da019c5ed09a21d54019804304ea09bc0ea8051009a013c668405195b2013e51085ae809b188416b85ed28ce143ca85833d115a09ec2d585a9009a4b22021ca9d031a2e32019c21300661a2c9b28717062a2264263924500861bc4a3381811539010e5c686f1030100ee2bc854926ca17a458386210c7e0ac2018c75b059218b43aa803104ee2aa2018c2770c322f12013c1c3038a000c022810f03f207bc0d88159004e00c413b803a807b093c599403b80762a5c5ac898d0c5900ee16482ad2ade0b2417487e50fce493492887c315522ebc70f88cb176d00c63d18277169e24245d28aa129fe041404e84e50d6e2e72013c045021e070c0e28159000607e40f78067004e00ec243848d092200f402d804315f631c40188d5a808717b41ef8fea807b353c6378af9013a0b54049403b808a043c0e181c502b2019c00181fd03de00ec26b86b710a61aa400784ed15f60484638403b83de07e40fe8045021e000c0e181c502b2019c86e803b0bda00f4052838308ad00f62b580ad007a003c905905d073a477201dcafb046231c2018c2d509023572013cb81153a17a45a54023a436402407385ae800700c402284d9000607141d9838b03f20ec4a8281bd021e07bc01180430a41008e018804509b2000c0e283b307160ec42bb81f90076069408781ef0a3e01740118755003d008e0f781f903fa01140878003038a0ec426c83b3071600c428f8051004e06f43aa8022806f034c5858208804700ec11985770c7e0ac4011869d03c20744ad580370b42146402784a72496188c1578cb080a3478c01d4027808a147c0fc8003038a0ec401d81fd03de009c9308549046601ba013c1a5000607141d8804509b20ecc0fc803b0062147c02e8027070a043c042805900a21c1457c83092b56135415d8afd15fe20044a0405d871612f425a8577038606f4019838d29360a9411481d10456598c043848880b3011428f80850062009c26c8003038a0ecc25a81f9076254140d28293058a016402e8050810f0ccc4e14051808a136400181c507660e2c25a83b10aee07e401d810f03de0744043805129b1021e39e8345010e0b9a02ec05d012a4d94079845d0b3a117a079c09312f61bfa049cd5109e602ecb57405d8126082496280bb00ba0e0422e8d5080bb0ccc19a8d5080b3011428f8031004e136400181c5076612f41d881f9007606f408781fd03de0164119805100ba01be31f800f0561017652a874101a60ac4ad58d550c4631ba02cc6ff0e7a0952028c003038a0ec42bb804509b20ecc1c581d103f21a7401d40438922008a018c027008a136400181c507660e2c25a83b103f2541408781fd03de00c201bc05d056100c62bb803b015a00c49fe85cd091a) (q (ReplayFast.packedGroup 6 0x14601a875903ee041c0438a33253e01443374035806a041a028c6f50dce0a2c1448a40806b197c0868a330cc61d64af4803500b6242c1c18051087d04363ac84db14661a8c33195e9006a148402d91e326a2043418c81ff0156030c2ae813a806b00d432d86f5146504c6248846723c61914087813d09a603dc3cd87950262433486990c91e9603b2098c13101763544b5d8cd682632a7c56d827115f100d601a865f146500d60ff875923c6016c248848d0d461a6409886e90286136c32f929f0512073c9b9810f09224d441a3814105120a2c374868b091a124423387ed26ea106c01a866b1f52052c0a48b8304ca2dda0a5ca99168e2cd414b8b6e829324841398b848287136c32f929f05120a2c9b9814325e20c641d985d9044a096c7d4819716e6199c5b041438cbe4d440b2855d015607fc09dd3730c8a050409d813d028640b41cd902882870e841cf90f4827b35341398cd2827743fc88990e1220a43e47a586bd1eb504c635182a0825716b4094c26d0195048e6aa8c010d863532090d22d17bd045e2468a4682174ff4b42410585960abc17487ad1266011e16587e50fce493402341018202000c55941018fde497451785ad162503ce15782cb29da59ca065cd0b01e634940808aed020a348c0658b0b11b2000c5f840cb820a348c685810115da0b2c0798d250896121c0658d2710a613643168d1a820b112c0828d1f09f6342c08080cb090e1a0c90f8d27094a22dc4b088e4820b112c685810115da0b2c0798d250902347426b80cb091a214c6934101821e112a079c44b1a16478c1398cb481972bb422582cd04e632d48f18d25055e032c58581008197112c1398cb523c63494157827716e613e416680f322ea1ae406580b3020353b4add40f3889609cc65a91e31a4a22ac45787990f5656ec06d954e8197112c27d848723c6349415782cd065a239468e8521099a1d7c69196a9049e2fc40f68c5e818f041c22a800303fe0a64235801b004e1eb423140c5855e0ae41d2401b80360a3c13683d88037049c00d93dd07fd006e106952f0846006c15483d903e609dc175401b87b2083416480c5018e1ae4367801b04cd031e1ec82c9039a0b740d384d5020e107c96880c7019605cca59956d0b361a2c193884881970b74968814907b20b2400183a312a2066c3e781db0c3a0c9c06540c5834e22ac92280c48197041c3b08267039a0f6423d863f0a523d4407783a2818b3d1c4a882bd0745030e0b7818302b60cac7ec40ad8a0e11246954025954e2a840128a94810f136c083408587ea085c068407180e202149958ba4810b17bc2f68b3a80e30a545a185f5178101be17f836f0f8e0bc2035c75f0b8e0de4380867d2cfd01462e385990701013e2c38784808b0c649e1854e8087010c89580df1fb1010e07180eb1f210106020829905ae09aa020c2cd059206da01dc7070e0a090a017c6090935009e01d802f0532000c1d280270c463b341f683a50bde041c32285af10de025404e83db08660f74184930305f20ec201dc02709aa010c164803b0006041c32292cd107655b4b54862d0fca1f9c23b868b08de10a495187992ab6553c4e083910132025c33f811b0c460e9c02f80790081010e017800308d6009c26a96a9004e00bc001846b0fde228c3bd88a10f9a17bc15781070c8a0a0423881bb00da0accaad8043086100ee01d802f004e01143c788fb08e10116013803b00061354017846b0592041c32292cd10761f9c23b87992a9e3d0c04a8817072100ee0138045005e000c11685ef00750116001820280771354157871d0b5e229404d877d259a0dda017c0450076041c322802f00060664ae288b10efa0f2c0cc94f5093e080a022c03b00060e9201dc0270bde0ae4017803b09aa1fbc2d796a91142025414082cd0f9a06e409182210792027411d86ad085500ee01381b10f8e1fbc1f688a30ef600ec7a18432807700bc08386450f9204f2017c02f007601140f7826d07890116093802f004e17bc15784d50fde16bcb5488a1012a0a043e6815d28de08ea021c7c9019500ee017800303e600ec13b836e8077009c01781070c8a0c9c001803b0bde16bc13b809d03e6032c3e482f680771354083864508ee507c2d788a3013a026c3bd82770076010c0f988e905e1010e1c8836f02be0314201403b87aa00941e8402f804e000c1d2822d0bde16bc04a809d086600bc1178238805f009c01783ed00060e942f785af013a10cc3f788a110ea37bc17081f306ba15f40f5861d0c6e19442d5821907b900be36181ef0749009e013802f03e611d2017c10707f2009c22182c700060ebc15582e900061914100810707f20ebc3f3879911d2556c227842d06ea063a013c107004e090c2828003075e049c1fc83270c3a28b40b0814908aa066c1da8974804f041c39780030939009626a806d09d5000e013804f00ce00940018045021e07e40f781b100d6010c01784fd0eaa1adc6ad85e918e500be021803b18fa27e45c6802f1ac900ee01d89d300a231c2021cafb15fa2b1426b848d10a6010a035c027009e019c15d8025000601140878f430f42229403581ef00060094013804f00ce0aec7a187a1114a219c9dd8c7080d74eec57d404f804e00940018045021e07e40f791e3287e50bc345805b00de01acae88797009e49345a58a9d2c32) (ReplayFast.packedGroup 6 0x41ee80351ab2152400083dd091a00046a7846707ba01cc4aa879b105601dc1f484871aa101de00080731986028426783dd006a35643a8840f0d161f8caf7841305120dfc0e7407380020f7401a8d590ea2380c60081ad0162355417182e518de48b457c4035800200d406582d300ee3544360807d15f201cc36c8d4e80e7000403e8af900ee354401a80cb05a601146ab8073010a355203bc00107ba01dc03fc10f15f101de00083dd01fa01dc26b80451aae01cc3418d5480ef00046a784f9006a032c03b88391aad01de000805b07b900d6000807d15f20f7403b8d570eb6478c02289550f2e4934add80b30a7e354436a848700690116000804507b901de000807d15f20b6427c83dd00e635543af80851aa21b542438035119602cc41a8d4e80e7135415d800115f2272ca22924b0c3e22ac03b80732a1615142f7807e810b10d426a800107ba1d7c04996ab0902025466180851a9d01f6000810f07b901ae9f2853f019616b403e4001813601ac09c80b9000231fc4b38b08800302f400091e30172023c1398c4c811f000404780bd0ea2380c066806b04e60482066c06b027209cc56d409b855a000404780bd0ea201ac09c800311d22acc16582e90fce1e6446e809b013a2f7c4218c12817b01ac09c8645017a0b2406b878f0006033206bc06b0272259c58840bd80d604e405c8ac7190e258c2bd804785961e3c023408f80d602f405c8c8902722c4c3228e4d1502023a068c48d08a501ae06880bd00d502e605c80d18256000205cc0d1017207dc05e8da10d86362a05cc0bd01720b2c06895870fce1e6406b84371b21035e05c82cb017a035c6d1800100fa0344ac387e5249a13ec23f83ef09ee040c13680b30196117c37086db005e1c9206bc0bd00fa02e416580d100021e3c6d080d709b21a0a06bc0bd1b161f1c06840b9817a02e436b80008173034400089df01722c3c06b8b1111d211f458440d780021e3c16380d6819b033460c40d1817a023c171800101a2174c058827317bd035e08080ca81a303440018c1a81a300044ef80d100063062068c0b9000603360828ab2817b0ab492180bd002e033405e80d104ee07fc5cc40d1859a53fc13b80bd01a202740ff8b9081a3135427c80010ebe0b3426b86b7091a12b439588ab0f4a45d408186b90dfa1a2c06d94f6819b000405e810f04ee07fc54f40bd81722c3c13680cb04ee2e5c139801905e6091a05cc10f0003041c13c80d1083a0b2c00084271c3e09dc92682bf0fca07cc05e4001817211041f7800102a204a436f8501136a23dc24180cd13e902e6094800102a2034420e82cb020e09e426680d900365aa405c40d1825200040a895e5023502e60018112800302e408d800104da12e413b80cb057e03bc0fa81130a5204ca05ed2cd026502e620e826d01960bd409984b904ee0bcc15f4065821e353c00b80651aaa353457c85e918dd01968f18cc3099e1d6c26d95d10f2e1e6c926882b017250bc39682c100ca580c08c868b15f2356413496052b76032c6a880b30da605a4243846124ed02e600b8122808b478c00b848d287e15243ef807d008a00645ef81e9198501163ad95e90d4a12342a487df00fa09cc6a8804515f20b64b55826909a61bf40658d4d143e243a022c01704e6011203ec15100fa368c8f18cdf04e6356203ec07d1ab102b6236809d2ad6556203ecd9900fa023e0018c1c810b135c24680371dbd01f60a8807d283e226492696730dad01f62f7806b9b4207fc13b8b9a80a3123421740458272355201bc4a52d7900d627d87d8803b143400e90f506ce43da00ec36106b6440a00bc715002e0f3c9b991e3021e016c069801d03fe24dc01b92f1008a082401a807c808b00dc00e8715002e0f3c49b91e30156379c44b82ce806b1c5400b83cf00b600d44438209056202b41e983c11616171caa24037803a1c5400b83cf126e478c2a4805b021e034c03582cf0156221c104803707a602b200ec715002e0f3c246849100b6043c069937323c6136c3ac808f253e007439480450dea07dc0ff945d017202147d492a5068e04f42ae8b0b00a102e638a8017079e478c05540858e2a0f3c0ff810f01a60212047c715002e0f3c246849100b6043c069937323c600d43ac80ab011e19bc30293c30e4607dc0ff86fb28da51747d48085810a055a047c715002e0f3c37a86691465021627f805100fb01f454d80bd154501f605d80b916f1017613a826f196501464ab90ce802f1d6402886010bf20a7c08384db0276050400b85b90dea0a4439482150512096c12e80530109005e0288107022e18140a08491278601f430381ff28ba04ec2ef80d703ee04c40598017068e39547d4808f00ba2e02047c08f152a2a745468a96811f13fc269810d2b761e943cc966111ba2cda00bc10700fa050424880510c0e07fc3ac81f728ba181430085f9053e177c09e86fb002e39547d48b4d16fe2a3459c4017820e016c09d8131083600d40fb80510c0217e414f86070e1a1a6439182910b4605b4129808f01a24e5400b4131820e045c03e80ab00a2181c03e810703fe07dc30085f9053e050412f8e55022e181424893c328ba016c1a3855d02620adc1568c008283014430085f9053e1d6408384db0a4212b43a782910b721c0200bc2a5002e06ba09dc10f020d04365b782731719)))) (q (q (ReplayFast.packedGroup 6 0x134c1c380f700fa1e74448880b0aa900462e1830e801b00142468003027e02e4006869b002212dc3098935004a0c240509655254e041a012c005091a17ca008c005091a135c29d8219016206ac05c8003000a028430b85dd095e1484378852f0049003600182c3000a123409f80b1017200441888309001a185c38981ab0bba598c053810303ca022a008c005091a01440089496801b001424680030c264efc09f80b101a202e406681d1001a05a4081400d926a028409f800d11d6041a066c0030172001424693bf014214f442c83f101a61d9c00892ab0199041e08e8024819b033403b83bb0085037e00280df0152034424680032506041c3ad86a52bd200dc0609386820f034494180050162079c2468003027e02e494587c9020702848aa8025804a2aa206fc0a901a210d49a8920d000a123403240a981a207cc31f8005091a10d400180a90b964a441269654815307cc0688005091a10d405c80dd03c202e41588ff70152037c8a041018d4a00143ad848d2a1d0346068800481fb000c3e440ef924a59ca070c00509b2541429040c7855a031a06ac0ef01fa3faa066d21701d64012063d4f902cd031605c8003013e028415682cb05d21f943f3924d0f3257f408140b9821e001204fc00300ce005460585ef062e0a52000d2df018a00048e880e11fa9000605c80011fe1021e04f80050a3a4afc28d810f09ae021c25184a5018a029401386d50dfa1a2c06380671ade4b2cad740c78982128c25280cd1b9e0ab49658797018d033626082af2a4a228c3bd80c781d203da062d20723b203d47fe409f800a136426b8768810308340ca81932cb2096a03cc56500b100be3ad95ef019657a40b8848d0d4a1ac442c85fb051600bc14f826280e71d6c00b848d0d4a1bf438196c70b220c24014406f89ba2042034c06500b212349d0405d80ba2dc41348b5e80bf232c01b84fb07564f0a016c02d019a000c6148b1d1aca32540f98ba70f5a36fc065827119d500b6002810f0006017c0168afb156a01bc0348b1a80df0b5c3c7406995f60ab4002805b047a2c5a016c6210c8a073405881790006519445787ab0c32300c0168067000a016c29f8d5c80bf2c744b38d64805b066c3109465115649443e582d70e0e0ae408a821d135a216c3c98719099a00b433b812e808f2f145d884811771011604a8ede8083066c3ea87d3038100ee97d92a0804f009c56f827315f9009e57e80cb164610ec0018ab700762c942d68af1058e009c3c78b20807700ec013c041164a2bf400b802680832bf421d85ad04da2bc201dc003156e07a459040279646000c55b84d5055e0b3438388d504e6561cab6883b12a21f9c2ac85e7248a1e64aa78e07012e06cc27a87db04da1cd439b867b0ed6189c411401b8be20f5c0fd4013859620ea002c013020e019c00183af000a556c13b879905fe1f9c0f9897508a9004e0028415000a000c009801b007622c40ff835d074a049c0fb8027008a0104917826a808b02742668401013e5982020c069023500ee00180050026006c0ff81f7004e0b24062956e804f0dc413b82988027009c0028003002610041d687bb0fdd004e00182bb000a133400982cb2c525aa423780468027001400182bb074a563c3f7400b81f6040432c4005800a07fc00d802703e6041c005828300cd002e00281f3018e000c0ff801b0026009c00586650801002e00281ff0036009c0f9800b00061e3c009c02708de0e9425083ad055a002c02382e8800b0014093811111f611d2002c073024e000c0fb8475000a004c13b82f68027041c15680d500820ba43f2924500261154917824280270ab417487e70f321ab426a883b2a9e177c04a823b25f656dc13b806e800b041c06a803b0082090414c8433084a09ac35684f1074a066c083806709aa03141fd821b245e18a445580130f3249443c9804500be01e4aa788570cee0204015800482371d4c0fb811f10ba0f8c09a8058823349143e795ad0fb5045e32f933a822744cc20891e4820b0d042da400186be0002080c5ab000103f61b0800081f70f6c00040f586b60002077c359000103861b2800081bb11cc00040db869e000206cc3490001035e1b38000809f015c19440498092013a066c10f004d032e8f181068187134410240bd985637146e081e91acd02a620d861a80af02a424387550a0214840548589090e140436684a511ca116c02a917101521d54366805702a902e61ab80008153049c05480b90ea601ce039801a8173119408880a98a021b343aa85ad090e23cc054836b0a4102a63668755090e17840da80a905260a240588701032a08d2058c0030401029623c80008143125c247409fa6fa027a03fc07f041101de03b80eb1355026e4d480e101ba039c7c940939fee3e1c06e8f98811f02941c18000810b02746b7407f81b6038c06f8f80803b000400e888f129501f626987f901e901de7f380e31f2501ce013811080d70c9400040658702030c000405986fa0d1c00040458f961e6407d403589ba1354928872b283e12d43904001800201141ee80351ab201646a8847f08a5011600083dd006a356402c8d510eaa119457c85ad0196353c02288c31aad016600080451aae0aec1ee80351ab213f403287a50f32556402c8d4e80cb000421a83dd00d601fa022c04500e6000403283dc80e7) (q (ReplayFast.packedGroup 6 0x449489980f51f29003e008800d017610d405c8003000a003c24686ad014601bc18480dd00860c8c208969d02263e5406b913c80870c2406e8313091a1ab441f80cb086a01a401e80d310b203c408b858f0e4900f6895913301b63e5200fc49106f5003e002801109b200a4065800d017602e4001803d0922003c02e830b061a007c03285bd0416010c07083b301921bc4375838b033d010e06580bb0c2601fc03b80432b82023473a83ab0a2e0ef483c401f800a000c05c800d01760044014803d019601741b9830b001e124426c8079076612f41c5807d25f607cca5a807f0452051c00f407d886a4a9c05d84f300fe3ea40cb95c101624aac2a0968d0596031a03cc4350196126495595c100fd017624883b12542023c2a18144801f001400180b9001a02ec0088029007a124421a82070022001421a80b908364c24001800d017600a401e849100ba4bec0f982ed0c7e387c158924d122a003a02ec011000a10d405c841b2612034c1068003001a02ec014803d09224f6402e806511b6444202ec28901a60cfc953825a807b032c21a805d27fa00f420d9309041d01761d892a10932150c1c5823f00f2074201ec0dd086a4ff401e963b000e00e44478887033a44ac1de9074807b032c01e913310d244ea01ec0cb007a44f44349144807b035c7ca88691f3900a6008800d017610d405c80050eaa16b4069805d09b220cc01e885303e6218418f802900d644a489680d71f21017621a80b9000a16b40698755001a02ec00180110196185c02e809f2291013e7cb9135009e035c06d891f25be44b202ec0030022032c30b8435017200142d680d301a2003405d807d1f2e03ac89f849100b901f6b3987a50f32556c136804b1a7101763b4804fa24e44d407a8f96807b00f405880d1000a1d5426c883301c20ec41d993fd0716013c16f88630c79013e3aa84fd116e1d243749658807b0344002875509fa032c001861709b220cc429804f056a22dc3a486ef05260a240858058802301740068005000600f400880f3017613cc03e82ed001e542c028c96d00a101f6068807c80e7036c8f7405d83e60014001800d007a004402e807300fb0fac05d84f3000a5abcaa782d905a21e6c028882b04fa35bc2d68d0e80e759cc3d2827704e61e647a18b6480bb0014001800d007a00440f9805d2ce61e9413b827324a200643f78b3480bb034400281f30006003401e801109e6017405d84f300060b6429f87a524a225b400c87ef17b901760288275171900f600680bb086a000c002875b00ba1cbc03e848d02e21a94af48289051a00f4039845125761ac429f81eb0f4a4a9c3cc808b0c3e41dc89b83bd225d022e07f9317052901ce0f98073000900f6002807d091a1d6c352805d0e5e00f400680bb0162003c31f810101ba1ac48a0407d80ba00f4002800d07d6022c2338491014207cc03e83e9017613cc29f87a50f4e20a43ca877701da111c06c84cf0819028623380a107d202ec279853f0f4e1ddc0358446811700f41f5800d00ba0b6439780050eb6022c0f980a1099e1b64aec87f68143331c13a8b8281170fac055807d08da003c31f910e80fb000c6b58c05245a31ca02ec00d09e600f4028800304ea01746c0810d03e631f49168c0e80bb09a400285ad01a2017468781f3099e29d462e4051800600145ee8cd1056e16b40688cb3198e24c497f403d81de0032008c0672ce6493413682730fca32fc5f585ad145e3422006c4350172001400680cb0022022c01e8095013a009c26b86ad1dbe0fcc01280b90476065403f841100c900f613682770172000c01e81f300a100f600180b9000a00f43cc87e700f900f6001960d0172556caa780f7004e2cbc569849501a200f2045c0032c1a02e4002848d004e0274aac826d0f321f9c13b805103e601f603e8abf15ea28bc2d68b3280fb054c2d781090b5a5a02028caa9154e121454a4011819602e4001800516062ac403385ef00222c1c27887ef113222849228875265e2b140f98a9d00a21244005405181722c0c0018ab10196019c2f78011160e1fbc2788899248a4cbc56281f30b5e009605c8003012a027401386ad29d5004605c8b0300062ac403385ef086a00142d680d101a60f84013846d013a004401284911066185c89f4025ab8202e40138b0300062ac403385ef004a02741f4846d09aa000cb0684352a9e02b489a879b093220ac955840d01b244a2012c0b901f62c0a008c00501722c0c868849101f6433a006c0b9000a00340138011004a2c0c56c8051160e16b41348aea80a302e456c802704d22bac278800315620adc002875b08da25a449087970d161f8c144805104ea2a72028c7070172000c55881f3158a0b5c0cd86210231009605c800d004e000c002955b04da1e643f38273155a2b5c51785ad15d1004605c80030022556c3d088a504e6006457387ef1559004605c800316062ac456c925300cd003621a80b90006001424680a9027e037c00680dd00220094028827716062ac456c80670bde0492028ca9d04e62a62012c75b2bd1004621a80a901be0034002848d00060044012807309310096a67823f00c90046002848d09ae000c30b875b006e058a006c0d1000a123405c8003002200343ad81710d4a57a401b96c7054e177c060876705fa02540128295163a2bec0f48ab4804b) (ReplayFast.packedGroup 6 0x45f4011803f0a221dfc3208049208246a48d08e4922a1008e1e08fe68027001428e800f0026486a00ad3b90209004e002851d09ae003c00880b901c603a40758f971f0a25fc05580870b8e0a12008c0050026147400a8013001e000c002802307ce12d41fb83ef004a004406493290bbe15bc30985d700c6015c0148067057602e426a941f0b5e2264042809d012e0264026802680530054014800f0172000c156802b004e490c1658c330f1e373a015c2ad05fa55644368799014a1f9c03f830d127a059a012c003002a185c014800f004a0f5c02b803b0056480a012c0150052000c02b803b006e00b4a28861f00ce21bc6014011811e00441d84023800a00540098029001e000c02b8023004a00dc019805c806f0f5c05c8037007600b42d8806715f60aec26f403b8006027c0ba960d248500de1eb861f0c9200b2019c0050006005402b800f0052004c0118025006613ec39983b3223e0c34185838b088a116c22f8373065e0cc4044893d006e07440c8954d25e23ea40cb82b10c3e0432019c05709f6185c24c92bb00ba15bc1d4830d0416184c25f8e7506624fda012c0050006003c0148013002a008c27d8077004a177c30b84990e660174044856f0752082c25f8f05015e039c7354025800a13ec007801300ee02cc0018029002a008c01985cb0dd6116c1b9934b00d200940154033800a13ec0078013000600a400a8057004656ac01980378c7218fc2ec94a703e60ecc01282128047008c07d8077282a015419d9171093200ce32380eb267d00ae0758fea804b000c04f827700e1008e27d845b0dd6019200ac0050eb6004e014800f000a13ec00f8eef0056130426d80b90006185c0098067002a4024075921a802b0ab424b96290fce1e64aad80f9186201b46d440138006185c05c80150026008c0128496802702e400180270096004a015c00f1222001200ac617002a008a014c057005236040018c0b01722c0c0158067001e001427d80bf09aa35ac21b8797249a491409b81a08057003c489800480530ab405c8057001e001427d802909ae0fbc3ef802b2c521f943f392cb0fe63782015cb31165e124c0a94029855a02e402b800500b600a40138b3111fa2cba014d6290fca1f9c92692450f32556c5258dcd1b961c1c27c94df2b765124a3284d50976381c05a802b0799009604e84ba803f232c002401da20641b41e0911480234a842ea8632801f121c002400d801e003400b81f703fe02e4001800504e609dc008955b003a02ec00f8baf168a2d6406880411789007e007800d03fe005c139826d04ee001405c80112ab60074b39924d0fca02ec27981f7006610d4b578153012a007c5bb85ad008d007e002875f03fe135c35b848d01a212b476f810c803b02e4002802715322aa424680252a9d004613b826d0f2e1e6492687e72ce62a6c55485ad02a62aaa007c00d003a007c008800f001a07dc002800300521d5c4e6854900ce00dc602850b179500de01d8c7308d2356a014c037181d007e008800f001a07dc0ff8003000a007c01e8c0500522f2a01ec03709fa1d5c01e8c731706586403d8a810f5218743e8863b03b2343a01ec757007702ec27982b700ea10dc35c8797039e4934444403781760bb46b7857127a100a6b0c87a70eee119c05d84f307d2111c248806a803f003400ec01700ce003c05d82d9002200340fb8003090230140208c728023001426b800f017613cc00681f70022005c3af80d1091a019c17680372d5e0114028401185b2001426b81f70006005c3af848d00ce00dc4b696af012a3b7c5ee80411895003e05c800d03ee2b140088b0705ae13c438380031562066c0ff8a9d000a0074013846d07d2007c31482b7099e027421b87970f3649143e7881f10561ce40ed81df070a01841dc8389078610342c586bb029a00ec0bb80b7001d007e00180b9156200340fb8ac503360044583870709e20074013846d07d22bec2658ab12c5a02742e887970f36207c41583950819007605c8011160e000c558800d03ee2b140cd8005002e1d7c24680670d6e18a4257801d098a2bea00ec00d01c24c0c32f80dd02590046002800d017207fc54e85ad04de2baa007c3e92ab256d4223400d80de001400f8491091a000c00880cb001e185c00680bb086a02e402780d308364c2418d802900b2015400e80e51fa203547ff40298dde1bd40ce808127d5007e0148005007a003c008800d0172000c03780cb0c2e02ec21a801f01d63e5a00fc41b003e015420893410122010c04793d304761d9c86e404386e6525a00fc0d3041a106c0658617003e01942b485cb29ca0c8405886ad05b608ec9a0805304b61bacad84029800a00f400180110196003c30b8029001a02ec21a80b90086034c20d820d00e6007c03285690b96539419080b10d5a0b6c11d934100a6096c03786eb243501ce21a80b90022003405d80cb0052003c02180030c2e01549a0806f03ae3fd2037c00f00520044065800d086a000c04f81752ce6127c92687e5145d010e0018617205e44cc89f839f02ea01cc14a403d801e10d400680bb002203740218065017200f420d935d0006032c30b8307052a10d4008800d017600a400780dd0086000c065861700d201bc0ba80738c92542a037c0731fe901a600186171fce480c07280c480870c7404785932cda))) (q (ReplayFast.packedGroup 5 0x1c246875f001602e4000800d03ee231448c80e08007001c068800b055a003400082730006032c67e92430031000e00380050016123413b80090002003405c800303e62a8c5da87ad176d000e05c800d0002002c156883d05d21f949228003164e37546ec94671949000e05c800d0002000c00582ad107a0ba43f392510012001c0618035052a1eb458b4009801a00040058007000609dc13980d1167e2f940ff8008801f000400684171949002e0068001000e002c0688d76801700340018001180e02e457f829718ea07dc6b99445115a21d4005801b1ab9002e005800d000202e457f8003180e0a5c63a81f71ae6511445787ab000e0014a96802f1a21002e006800101722bfc0018c07052e31d40fb8d73288a22b443a88ab24a207cc5c2800700ce21142f78d5d01fa002a004c49f1875001e000800d0006001400882ad001e001c004826d1a6a16b405e40098002003400180052ab21e64139826d0fce2f9465c8a2f0b5a33f2003c0110002003405c800703e6004c00381f3001e0044000800d001209dc5da400980220b2c00381f300060ab40068001000a005406580091b85001e00880b900020034462800f0006032c003801d15721e3c5934007800e370200ec0cb002202e4000800d118a000c00a80071b8500563c784bb013a30aa007c017000a0044000800d03fe0ab40078009aab209dc0048799176e16b43f381531771004e13b8aa2802302e4006800100062bfc6038d67086e1e5c9268011001a000c0008c071ace10dc3cb924d01722bfc0098d772a5a344400a81f305b62e1413a8083199100566b98c750336188413f4013800a00340018001180e359c21b8797249a02e457f85ad29e23442008c1f705dd003e13b8ba8801309dc1368b78800f0ab4ab74001800a13ec007801113a2000400485df001e001400881f700ae1a0c3af85c7011e019433795ab0c8614cc99c803902aa116403f4001801e004c00f8001002200242ef80130cde007c007808f0636001c8b88064802700443af8004801300140088683001e001400881f703fe191425484ab09ae1474009865f0cd2023c032805f21ba220c72a8009004200e40118025004e039c00e80150316061486b4015802a1442013c0110cd2197c0138fe907824002013c01103fe07dc007866900ca395404790dd0a56004400786690cbe009c059809b0782024a013c01103fe07dc00780651caa0cc432280b9020a0a1442f80cf0c823e3c0248f98804b00440ff81f7001e019472a8f7301ce41a400e9067202a41bcb139064804700440ff81f7001e019472a812d004642bc80e8f6b2172424cb1390828047) (q (ReplayFast.packedGroup 1 0x2e4006800101a219140048005164e003c14b8dd8800b000c0fb8005001202e40068001000e0ff4068875f00161f1c0188db3052e3232005c0050006) (ReplayFast.packedGroup 0 0xc00b8003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35978 : (runProg 6 (evenMask 217) (s35978,get4 s35978 0) p35978).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 53] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h28 h39 h64 h72 h76 h80 h88 h96 h103 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s35978 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3649,(R Z6870 u68 68),(R u1 Z3 1)⟩,⟨(R (R u88 Z1249 88) u96 96),Z4555,(R Z7797 u104 104),(R (R u88 Z1249 88) u96 96)⟩,⟨Z2140,(R Z5454 u96 96),Z2140,Z2140⟩,⟨Z2771,(R Z5996 u68 68),Z2771,Z2771⟩⟩,⟨⟨(R u1 Z414 1),Z3847,(R (R Z7087 u71 71) u104 104),(R u1 Z414 1)⟩,⟨(R u29 Z1474 29),Z4708,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2270,Z5545,Z2270,Z2270⟩,⟨(R u113 Z2928 113),(R Z6232 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4273,(R Z7265 u104 104),(R (R Z746 u13 13) u16 16)⟩,⟨Z1730,(R Z5263 u96 96),Z1730,Z1730⟩,⟨(R u109 Z2420 109),Z5645,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u124 (R Z3103 u92 92) 124),(R Z6598 u64 64),(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨(R u28 Z997 28),(R Z4427 u96 96),Z7548,(R u28 Z997 28)⟩,⟨(R (R Z1869 u68 68) u104 104),(R Z5364 u96 96),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u49 Z2579 49),(R Z5749 u96 96),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3352,(R Z6757 u68 68),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3703,(R (R (R Z6900 u64 64) u70 70) u71 71),Z35⟩,⟨(R u28 Z1321 28),Z4595,(R Z7832 u64 64),(R u28 Z1321 28)⟩,⟨Z2176,Z5475,Z2176,Z2176⟩,⟨Z2796,(R (R Z6028 u64 64) u68 68),Z2796,Z2796⟩⟩,⟨⟨(R u14 Z478 14),Z3877,(R Z7131 u71 71),(R u14 Z478 14)⟩,⟨(R u93 Z1496 93),Z5199,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5572,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z2982,Z6364,Z2982,Z2982⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4308,Z7317,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1763,Z5294,Z1763,Z1763⟩,⟨(R Z2482 u104 104),Z5667,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3195,Z6630,Z3195,Z3195⟩⟩,⟨⟨Z1065,Z4455,(R Z7605 u104 104),Z1065⟩,⟨Z1943,Z5385,Z1943,Z1943⟩,⟨(R u113 Z2617 113),Z5785,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3458,(R Z6796 u68 68),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3737,(R Z6964 u70 70),(R u1 Z90 1)⟩,⟨Z1360,Z4651,Z1360,Z1360⟩,⟨Z2205,Z5502,Z2205,Z2205⟩,⟨(R Z2838 u103 103),(R Z6120 u71 71),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z550,Z4203,(R (R Z7162 u64 64) u71 71),Z550⟩,⟨(R u93 Z1535 93),Z5222,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2329,Z5597,Z2329,Z2329⟩,⟨Z3018,Z6426,Z3018,Z3018⟩⟩,⟨⟨Z931,Z4350,Z7379,Z931⟩,⟨Z1818,Z5322,Z1818,Z1818⟩,⟨(R u113 Z2514 113),Z5698,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3246,Z6676,Z3246,Z3246⟩⟩,⟨⟨Z1128,Z4500,Z7734,Z1128⟩,⟨(R u39 Z1987 39),Z5413,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u124 Z2665 124),Z5839,(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3503,(R Z6814 u68 68),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3794,(R (R Z7030 u64 64) u70 70),(R u1 Z207 1)⟩,⟨(R Z1411 u92 92),Z4676,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2239,Z5523,Z2239,Z2239⟩,⟨Z2871,Z6172,Z2871,Z2871⟩⟩,⟨⟨(R u12 Z574 12),Z4235,Z7210,(R u12 Z574 12)⟩,⟨(R u93 Z1593 93),Z5241,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2363 109),Z5618,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3045,Z6552,Z3045,Z3045⟩⟩,⟨⟨Z969,(R Z4380 u96 96),Z7525,Z969⟩,⟨Z1834,Z5342,Z1834,Z1834⟩,⟨(R u49 Z2531 49),(R Z5721 u96 96),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3314 u96 96),(R (R Z6734 u68 68) u71 71),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨(R Z1173 u24 24),(R Z4531 u96 96),Z7761,(R Z1173 u24 24)⟩,⟨Z2044,Z5434,Z2044,Z2044⟩,⟨Z2736,Z5871,Z2736,Z2736⟩,⟨Z3596,(R Z6853 u68 68),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3672,(R (R Z6877 u64 64) u68 68),(R u65 Z21 65)⟩,⟨(R u29 Z1267 29),Z4567,(R (R Z7807 u64 64) u104 104),(R u29 Z1267 29)⟩,⟨Z2152,(R Z5459 u96 96),Z2152,Z2152⟩,⟨Z2777,(R Z6004 u68 68),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z434 65),Z3852,(R Z7092 u71 71),(R u65 Z434 65)⟩,⟨(R u93 Z1484 93),Z4718,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u124 Z2276 124),Z5550,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z2942,Z6260,Z2942,Z2942⟩⟩,⟨⟨(R u80 Z756 80),Z4277,(R Z7270 u104 104),(R u80 Z756 80)⟩,⟨Z1749,Z5268,Z1749,Z1749⟩,⟨(R Z2456 u64 64),Z5652,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6606 u104 104),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u28 Z1004 28),Z4434,Z7553,(R u28 Z1004 28)⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z5369 u96 96),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u49 Z2589 49),Z5757,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3372,(R Z6761 u68 68),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3708,(R Z6907 u70 70),(R u1 Z39 1)⟩,⟨Z1341,Z4602,(R Z7845 u64 64),Z1341⟩,⟨Z2183,Z5480,Z2183,Z2183⟩,⟨(R u39 Z2807 39),(R Z6064 u70 70),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z3881,(R Z7141 u71 71),(R (R Z507 u76 76) u78 78)⟩,⟨(R u29 Z1501 29),Z5206,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2316 109),Z5577,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z2986 124),Z6376,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z904,Z4322,(R Z7362 u104 104),Z904⟩,⟨(R u39 Z1783 39),Z5302,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2497 49),Z5673,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3207,Z6640,Z3207,Z3207⟩⟩,⟨⟨(R u93 Z1082 93),Z4466,Z7612,(R u93 Z1082 93)⟩,⟨Z1956,Z5397,Z1956,Z1956⟩,⟨Z2641,Z5800,Z2641,Z2641⟩,⟨Z3464,(R Z6800 u68 68),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,(R (R Z7001 u70 70) u104 104),(R u1 Z100 1)⟩,⟨(R u28 Z1370 28),Z4656,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨Z2212,Z5509,Z2212,Z2212⟩,⟨Z2843,(R (R Z6138 u71 71) u104 104),Z2843,Z2843⟩⟩,⟨⟨Z556,(R Z4211 u96 96),Z7174,Z556⟩,⟨(R u29 Z1555 29),Z5226,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z5602 u96 96),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u124 Z3029 124),Z6436,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z936,Z4354,(R Z7391 u64 64),Z936⟩,⟨Z1822,Z5328,Z1822,Z1822⟩,⟨(R u113 Z2518 113),Z5704,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3261,Z6683,Z3261,Z3261⟩⟩,⟨⟨Z1139,Z4510,(R Z7742 u104 104),Z1139⟩,⟨(R u39 Z1998 39),Z5419,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u124 Z2672 124),Z5846,(R u124 Z2672 124),(R u124 Z2672 124)⟩,⟨Z3527,(R Z6839 u68 68),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u14 Z264 14),Z3806,(R (R Z7045 u71 71) u104 104),(R u14 Z264 14)⟩,⟨(R u28 (R u12 Z1416 12) 28),Z4686,(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨Z2243,Z5528,Z2243,Z2243⟩,⟨(R u88 Z2879 88),Z6200,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z4246,Z7218,(R u28 (R u12 Z581 12) 28)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5246,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z5623,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨(R u124 Z3081 124),(R Z6568 u64 64),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z980,Z4402,Z7533,Z980⟩,⟨Z1838,Z5347,Z1838,Z1838⟩,⟨(R u113 Z2551 113),(R Z5733 u96 96),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3320,(R (R (R Z6740 u68 68) u71 71) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u88 Z1183 88),(R Z4535 u96 96),(R Z7772 u104 104),(R u88 Z1183 88)⟩,⟨(R u45 Z2084 45),Z5439,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2745,(R (R Z5960 u68 68) u71 71),Z2745,Z2745⟩,⟨Z3617,(R (R Z6857 u68 68) u104 104),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3680,(R Z6881 u68 68),(R u65 Z25 65)⟩,⟨(R u93 Z1287 93),Z4574,(R (R Z7814 u64 64) u104 104),(R u93 Z1287 93)⟩,⟨Z2160,Z5464,Z2160,Z2160⟩,⟨Z2781,(R Z6012 u68 68),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z447 65),Z3857,(R (R Z7099 u71 71) u104 104),(R u65 Z447 65)⟩,⟨(R u93 Z1488 93),Z4731,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u124 Z2285 124),Z5555,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R Z2968 u60 60),Z6274,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R (R u80 (R (R Z826 u76 76) u78 78) 80) u96 96),Z4288,(R Z7277 u64 64),(R (R u80 (R (R Z826 u76 76) u78 78) 80) u96 96)⟩,⟨Z1753,Z5275,Z1753,Z1753⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5657 u96 96),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6612 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z1019,Z4445,(R Z7563 u64 64),Z1019⟩,⟨Z1925,Z5375,Z1925,Z1925⟩,⟨(R u113 Z2603 113),Z5773,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3385,(R Z6770 u68 68),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3718,(R Z6946 u70 70),(R u1 Z43 1)⟩,⟨Z1352,Z4607,(R Z7850 u64 64),Z1352⟩,⟨Z2187,Z5492,Z2187,Z2187⟩,⟨Z2820,(R Z6076 u70 70),Z2820,Z2820⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z3886,(R (R Z7146 u71 71) u104 104),(R (R Z511 u76 76) u78 78)⟩,⟨(R u29 Z1505 29),(R Z5211 u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2320 109),Z5586,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2990,Z6392,Z2990,Z2990⟩⟩,⟨⟨Z908,(R Z4328 u96 96),(R Z7369 u64 64),Z908⟩,⟨Z1800,Z5309,Z1800,Z1800⟩,⟨(R u113 Z2506 113),Z5678,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3232 u64 64),Z6654,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1095,(R Z4472 u96 96),(R Z7617 u64 64),Z1095⟩,⟨(R (R Z1973 u70 70) u104 104),Z5402,(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨Z2651,Z5805,Z2651,Z2651⟩,⟨Z3489,(R Z6804 u68 68),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3762,(R (R Z7012 u70 70) u104 104),(R u1 Z104 1)⟩,⟨Z1402,Z4660,Z1402,Z1402⟩,⟨Z2223,Z5514,Z2223,Z2223⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6148 u71 71),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R Z560 u76 76),Z4219,Z7181,(R Z560 u76 76)⟩,⟨(R u29 Z1565 29),Z5231,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2337 45),(R Z5607 u96 96),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3033 124),Z6534,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z953,Z4364,Z7494,Z953⟩,⟨Z1826,Z5333,Z1826,Z1826⟩,⟨(R u49 Z2523 49),(R Z5711 u96 96),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3293,(R Z6700 u64 64),Z3293,Z3293⟩⟩,⟨⟨Z1161,(R Z4516 u96 96),(R (R Z7747 u64 64) u104 104),Z1161⟩,⟨(R u39 Z2003 39),Z5425,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z2705,Z5853,Z2705,Z2705⟩,⟨Z3540,(R Z6843 u68 68),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z314,Z3826,(R Z7059 u71 71),Z314⟩,⟨(R u28 Z1424 28),Z4694,(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u12 Z2249 12),(R Z5533 u96 96),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2893,Z6208,Z2893,Z2893⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4251,(R Z7226 u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5251,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2394 45),Z5634,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u124 Z3089 124),Z6576,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z984,Z4413,(R Z7539 u104 104),Z984⟩,⟨Z1846,(R Z5352 u96 96),Z1846,Z1846⟩,⟨(R u113 Z2555 113),(R Z5738 u96 96),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3327,(R (R Z6745 u68 68) u71 71),Z3327,Z3327⟩⟩,⟨⟨(R u88 Z1231 88),(R Z4540 u96 96),Z7778,(R u88 Z1231 88)⟩,⟨(R u109 Z2115 109),Z5444,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2750,(R Z5968 u68 68),Z2750,Z2750⟩,⟨Z3632,(R (R (R Z6862 u64 64) u68 68) u104 104),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3690,(R (R Z6892 u70 70) u71 71),(R u65 Z30 65)⟩,⟨Z1304,Z4584,Z7825,Z1304⟩,⟨Z2165,Z5469,Z2165,Z2165⟩,⟨Z2785,(R Z6020 u68 68),Z2785,Z2785⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z3873,(R Z7104 u71 71),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u93 Z1492 93),Z5195,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2299 45),Z5567,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z2973 124),Z6288,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4296,Z7285,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1759,Z5281,Z1759,Z1759⟩,⟨Z2473,(R Z5662 u96 96),Z2473,Z2473⟩,⟨(R Z3180 u64 64),(R Z6624 u104 104),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z1042,Z4451,Z7599,Z1042⟩,⟨Z1934,Z5380,Z1934,Z1934⟩,⟨(R u113 Z2613 113),Z5778,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3452,(R Z6775 u68 68),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3724,(R Z6954 u70 70),(R u65 Z70 65)⟩,⟨(R Z1356 u92 92),Z4616,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2197,Z5497,Z2197,Z2197⟩,⟨(R Z2834 u103 103),(R Z6088 u70 70),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u12 Z518 12),Z4196,(R Z7152 u71 71),(R u12 Z518 12)⟩,⟨(R u29 Z1509 29),Z5216,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2324 109),Z5592,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2999,Z6412,Z2999,Z2999⟩⟩,⟨⟨Z924,Z4343,(R Z7374 u104 104),Z924⟩,⟨(R Z1813 u103 103),Z5317,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2510 113),Z5691,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3237,Z6664,Z3237,Z3237⟩⟩,⟨⟨(R Z1117 u24 24),Z4495,Z7625,(R Z1117 u24 24)⟩,⟨(R u39 Z1981 39),Z5407,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u124 Z2659 124),Z5810,(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3496,(R (R Z6810 u68 68) u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3771,(R (R Z7021 u64 64) u70 70),(R (R Z139 u68 68) u71 71)⟩,⟨(R Z1407 u92 92),Z4671,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2235,Z5519,Z2235,Z2235⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6160 u71 71),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u12 Z567 12),Z4228,Z7205,(R u12 Z567 12)⟩,⟨(R u29 Z1569 29),(R Z5236 u96 96),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2357 109),Z5612,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3038,Z6542,Z3038,Z3038⟩⟩,⟨⟨Z959,Z4370,(R Z7500 u64 64),Z959⟩,⟨Z1830,Z5338,Z1830,Z1830⟩,⟨(R u49 Z2527 49),(R Z5716 u96 96),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u124 Z3301 124),(R (R (R Z6713 u68 68) u70 70) u71 71),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R Z1169 u24 24),(R Z4526 u96 96),(R Z7753 u64 64),(R Z1169 u24 24)⟩,⟨(R u39 Z2035 39),Z5430,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u113 Z2719 113),Z5862,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3560,(R Z6849 u68 68),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u39 Z319 39),Z3832,(R (R Z7067 u64 64) u71 71),(R u39 Z319 39)⟩,⟨(R u29 Z1468 29),Z4703,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u12 Z2257 12),(R Z5538 u96 96),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u49 Z2907 49),Z6220,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4258,Z7252,(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5258 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2398 45),Z5639,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u124 Z3099 124),Z6586,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z989,Z4418,(R Z7544 u104 104),Z989⟩,⟨(R Z1865 u104 104),Z5357,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2575,(R Z5743 u96 96),Z2575,Z2575⟩,⟨Z3335,(R Z6751 u68 68),Z3335,Z3335⟩⟩,⟨⟨(R u88 (R u72 Z1239 72) 88),(R Z4549 u96 96),(R Z7786 u64 64),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u109 Z2128 109),Z5449,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2762,(R Z5980 u68 68),Z2762,Z2762⟩,⟨Z3639,(R Z6866 u68 68),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3652,(R (R Z6873 u64 64) u68 68),(R u1 Z8 1)⟩,⟨Z1254,Z4556,(R Z7798 u104 104),Z1254⟩,⟨Z2146,(R Z5455 u96 96),Z2146,Z2146⟩,⟨Z2772,(R (R Z5998 u68 68) u104 104),Z2772,Z2772⟩⟩,⟨⟨(R u1 Z415 1),Z3848,(R Z7088 u71 71),(R u1 Z415 1)⟩,⟨(R u29 Z1476 29),Z4714,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u124 Z2271 124),Z5546,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u113 Z2933 113),Z6240,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4274,(R Z7266 u104 104),(R (R Z747 u13 13) u16 16)⟩,⟨Z1735,(R Z5264 u96 96),Z1735,Z1735⟩,⟨(R u109 Z2421 109),Z5646,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u124 (R Z3104 u92 92) 124),(R Z6600 u64 64),(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨(R u28 Z998 28),(R Z4428 u96 96),Z7549,(R u28 Z998 28)⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z5366 u96 96),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u49 Z2586 49),(R Z5752 u96 96),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3353,(R Z6758 u68 68),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3704,(R Z6901 u70 70),(R u1 Z36 1)⟩,⟨(R u28 Z1322 28),Z4596,Z7835,(R u28 Z1322 28)⟩,⟨Z2177,Z5476,Z2177,Z2177⟩,⟨(R u39 Z2797 39),(R Z6036 u70 70),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z495,Z3878,(R (R Z7137 u71 71) u104 104),Z495⟩,⟨(R u93 Z1498 93),Z5202,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2313 109),Z5573,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z2983 124),Z6366,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z883,Z4310,Z7323,Z883⟩,⟨Z1765,Z5296,Z1765,Z1765⟩,⟨(R u49 Z2490 49),Z5668,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3202,Z6632,Z3202,Z3202⟩⟩,⟨⟨(R u93 Z1070 93),Z4462,(R Z7606 u104 104),(R u93 Z1070 93)⟩,⟨Z1945,Z5386,Z1945,Z1945⟩,⟨Z2626,Z5788,Z2626,Z2626⟩,⟨Z3460,(R Z6797 u68 68),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3738,(R Z6994 u70 70),(R u1 Z91 1)⟩,⟨(R u28 Z1364 28),Z4652,(R u28 Z1364 28),(R u28 Z1364 28)⟩,⟨Z2209,Z5504,Z2209,Z2209⟩,⟨(R Z2839 u103 103),(R Z6132 u71 71),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z551,Z4206,(R Z7165 u71 71),Z551⟩,⟨(R (R Z1552 u78 78) u96 96),Z5223,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u45 Z2330 45),(R Z5598 u96 96),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3023 u60 60),Z6428,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z932,Z4351,(R Z7382 u64 64),Z932⟩,⟨Z1819,Z5323,Z1819,Z1819⟩,⟨(R u113 Z2515 113),Z5700,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3258,Z6678,Z3258,Z3258⟩⟩,⟨⟨(R u88 Z1132 88),Z4506,Z7735,(R u88 Z1132 88)⟩,⟨(R u39 Z1990 39),Z5414,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u124 Z2668 124),Z5841,(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3505,(R Z6815 u68 68),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z3797,(R (R Z7033 u64 64) u70 70),(R (R Z244 u70 70) u71 71)⟩,⟨Z1412,Z4678,Z1412,Z1412⟩,⟨Z2240,Z5525,Z2240,Z2240⟩,⟨(R u88 Z2873 88),Z6180,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z4238,Z7211,(R u28 (R u12 Z575 12) 28)⟩,⟨(R u93 Z1594 93),Z5242,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2381 u78 78),Z5619,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3051,Z6556,Z3051,Z3051⟩⟩,⟨⟨Z970,Z4381,Z7528,Z970⟩,⟨Z1835,Z5343,Z1835,Z1835⟩,⟨(R u49 Z2532 49),(R Z5723 u96 96),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3317,(R (R Z6735 u68 68) u71 71),Z3317,Z3317⟩⟩,⟨⟨(R u88 Z1175 88),(R Z4532 u96 96),(R Z7762 u64 64),(R u88 Z1175 88)⟩,⟨Z2047,Z5436,Z2047,Z2047⟩,⟨Z2738,(R (R Z5954 u68 68) u70 70),Z2738,Z2738⟩,⟨Z3613,(R Z6854 u68 68),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3675,(R Z6878 u68 68),(R u65 Z22 65)⟩,⟨Z1278,Z4568,(R Z7808 u104 104),Z1278⟩,⟨Z2156,(R Z5460 u96 96),Z2156,Z2156⟩,⟨Z2778,(R Z6006 u68 68),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z440 65),Z3854,(R (R Z7094 u64 64) u71 71),(R u65 Z440 65)⟩,⟨(R u93 Z1485 93),Z4719,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2279,Z5552,Z2279,Z2279⟩,⟨Z2946,(R Z6264 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u80 Z757 80),Z4278,(R (R Z7271 u64 64) u104 104),(R u80 Z757 80)⟩,⟨Z1750,Z5271,Z1750,Z1750⟩,⟨(R Z2457 u16 16),(R Z5653 u96 96),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6608 u104 104),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z1005,Z4436,(R Z7556 u64 64),Z1005⟩,⟨(R u109 Z1905 109),(R Z5371 u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2590 49),Z5760,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3373,(R Z6762 u68 68),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3710,(R Z6908 u70 70),(R u1 Z40 1)⟩,⟨Z1342,Z4603,Z7846,Z1342⟩,⟨Z2184,Z5488,Z2184,Z2184⟩,⟨Z2815,(R Z6068 u70 70),Z2815,Z2815⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z3882,(R Z7143 u71 71),(R (R Z508 u76 76) u78 78)⟩,⟨(R u29 Z1502 29),Z5207,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2317 109),Z5579,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z2987 124),Z6378,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z905,(R Z4325 u96 96),Z7363,Z905⟩,⟨(R u39 Z1784 39),Z5303,(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u49 Z2500 49),Z5674,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3208,Z6644,Z3208,Z3208⟩⟩,⟨⟨(R u93 Z1083 93),Z4467,Z7614,(R u93 Z1083 93)⟩,⟨Z1967,Z5398,Z1967,Z1967⟩,⟨Z2647,Z5801,Z2647,Z2647⟩,⟨Z3465,(R Z6801 u68 68),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3758,(R Z7003 u70 70),(R u1 Z101 1)⟩,⟨Z1375,Z4657,Z1375,Z1375⟩,⟨Z2214,(R Z5510 u96 96),Z2214,Z2214⟩,⟨Z2846,(R (R Z6140 u71 71) u104 104),Z2846,Z2846⟩⟩,⟨⟨Z557,(R Z4212 u96 96),Z7178,Z557⟩,⟨(R u29 Z1556 29),Z5228,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2334 45),(R Z5603 u96 96),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3030 124),Z6440,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z941,Z4356,Z7491,Z941⟩,⟨Z1823,(R Z5329 u96 96),Z1823,Z1823⟩,⟨(R u113 Z2519 113),Z5707,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3263,Z6684,Z3263,Z3263⟩⟩,⟨⟨(R Z1146 u70 70),(R Z4513 u96 96),(R Z7743 u104 104),(R Z1146 u70 70)⟩,⟨(R u39 Z1999 39),(R Z5420 u96 96),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u124 Z2674 124),Z5848,(R u124 Z2674 124),(R u124 Z2674 124)⟩,⟨Z3528,(R (R Z6840 u68 68) u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u14 Z265 14),Z3811,(R Z7046 u71 71),(R u14 Z265 14)⟩,⟨(R u28 Z1418 28),Z4687,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2244,Z5530,Z2244,Z2244⟩,⟨(R u88 Z2881 88),(R Z6202 u104 104),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z4247,Z7220,(R u28 (R u12 Z585 12) 28)⟩,⟨Z1659,(R Z5247 u96 96),Z1659,Z1659⟩,⟨(R u45 Z2385 45),Z5624,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u124 Z3083 124),(R Z6570 u104 104),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z981,Z4403,Z7535,Z981⟩,⟨Z1840,Z5348,Z1840,Z1840⟩,⟨(R u113 Z2552 113),(R Z5734 u96 96),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3323,(R (R Z6741 u68 68) u71 71),Z3323,Z3323⟩⟩,⟨⟨(R Z1200 u71 71),(R Z4536 u96 96),(R (R Z7775 u64 64) u104 104),(R Z1200 u71 71)⟩,⟨(R u45 Z2095 45),Z5441,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2747,(R Z5962 u68 68),Z2747,Z2747⟩,⟨Z3618,(R (R Z6858 u68 68) u104 104),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3682,(R (R Z6882 u64 64) u68 68),(R u65 Z26 65)⟩,⟨(R u93 Z1292 93),Z4575,(R Z7815 u104 104),(R u93 Z1292 93)⟩,⟨Z2161,Z5466,Z2161,Z2161⟩,⟨Z2782,(R Z6014 u68 68),Z2782,Z2782⟩⟩,⟨⟨Z455,Z3861,(R Z7100 u71 71),Z455⟩,⟨(R u93 Z1489 93),Z4732,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2290 u76 76),Z5557,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R Z2969 u60 60),Z6276,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4292,Z7278,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1755,Z5276,Z1755,Z1755⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z5658 u96 96),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6614 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u88 Z1022 88),Z4446,Z7588,(R u88 Z1022 88)⟩,⟨Z1928,Z5376,Z1928,Z1928⟩,⟨(R u113 Z2604 113),Z5774,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3405,(R (R Z6771 u68 68) u104 104),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,(R Z6949 u70 70),(R u1 Z44 1)⟩,⟨Z1353,Z4608,(R Z7851 u64 64),Z1353⟩,⟨Z2188,Z5493,Z2188,Z2188⟩,⟨Z2822,(R Z6080 u70 70),Z2822,Z2822⟩⟩,⟨⟨Z512,Z3946,(R (R Z7148 u71 71) u104 104),Z512⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5212,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2321 109),(R Z5587 u96 96),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2991,Z6396,Z2991,Z2991⟩⟩,⟨⟨Z920,Z4329,(R Z7370 u104 104),Z920⟩,⟨Z1801,Z5312,Z1801,Z1801⟩,⟨(R u113 Z2507 113),Z5679,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3233 u64 64),Z6656,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z1105,Z4479,Z7618,Z1105⟩,⟨(R (R Z1974 u70 70) u104 104),Z5403,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨(R Z2652 u60 60),Z5806,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3491,(R (R Z6805 u64 64) u68 68),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3763,(R (R (R Z7015 u64 64) u70 70) u104 104),(R u65 Z128 65)⟩,⟨Z1403,Z4667,Z1403,Z1403⟩,⟨Z2224,Z5515,Z2224,Z2224⟩,⟨(R Z2863 u24 24),(R Z6150 u71 71),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R Z561 u76 76),Z4220,Z7182,(R Z561 u76 76)⟩,⟨(R u29 Z1566 29),Z5233,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5608,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R u124 Z3034 124),Z6536,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z954,Z4366,Z7495,Z954⟩,⟨Z1827,Z5334,Z1827,Z1827⟩,⟨(R u49 Z2524 49),(R Z5712 u96 96),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u124 Z3295 124),Z6704,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z1165,(R Z4517 u96 96),Z7748,Z1165⟩,⟨(R u39 Z2031 39),Z5426,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u113 Z2708 113),Z5855,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3542,(R Z6845 u68 68),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u39 Z315 39),Z3827,(R (R Z7060 u71 71) u104 104),(R u39 Z315 39)⟩,⟨(R u28 (R u12 Z1425 12) 28),Z4695,(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u12 Z2251 12),(R Z5535 u96 96),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u49 Z2895 49),Z6212,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4252,Z7248,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5254,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2395 45),Z5636,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u124 Z3090 124),Z6580,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z985,Z4414,(R Z7540 u104 104),Z985⟩,⟨Z1847,Z5353,Z1847,Z1847⟩,⟨(R u113 Z2556 113),(R Z5739 u96 96),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3328,(R (R (R Z6747 u64 64) u68 68) u71 71),Z3328,Z3328⟩⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),(R Z4546 u96 96),(R Z7781 u64 64),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R u109 Z2116 109),Z5445,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2751,(R Z5974 u68 68),Z2751,Z2751⟩,⟨Z3633,(R Z6863 u68 68),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3691,(R (R (R Z6893 u70 70) u71 71) u104 104),(R u65 Z31 65)⟩,⟨Z1307,Z4586,(R Z7826 u64 64),Z1307⟩,⟨Z2166,Z5471,Z2166,Z2166⟩,⟨Z2786,(R Z6022 u68 68),Z2786,Z2786⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z3874,(R (R Z7106 u64 64) u71 71),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u93 Z1493 93),Z5196,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2302 45),Z5568,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z2975 124),(R Z6292 u64 64),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4298,Z7288,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1760,Z5283,Z1760,Z1760⟩,⟨(R u80 Z2474 80),Z5663,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R Z3181 u64 64),(R (R Z6626 u64 64) u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u29 Z1044 29),Z4452,Z7601,(R u29 Z1044 29)⟩,⟨Z1936,Z5381,Z1936,Z1936⟩,⟨(R u113 Z2614 113),Z5779,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3454,(R Z6776 u68 68),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3729,(R Z6955 u70 70),(R u65 Z71 65)⟩,⟨(R Z1357 u92 92),Z4618,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2198,Z5498,Z2198,Z2198⟩,⟨Z2835,(R Z6092 u70 70),Z2835,Z2835⟩⟩,⟨⟨(R u12 Z519 12),Z4198,(R Z7154 u71 71),(R u12 Z519 12)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5217,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2325 109),Z5593,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3011,Z6416,Z3011,Z3011⟩⟩,⟨⟨Z926,Z4344,(R (R Z7376 u64 64) u104 104),Z926⟩,⟨(R Z1814 u103 103),Z5318,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2511 113),Z5692,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3242,Z6668,Z3242,Z3242⟩⟩,⟨⟨(R Z1119 u24 24),Z4496,(R Z7626 u64 64),(R Z1119 u24 24)⟩,⟨(R u39 Z1983 39),Z5408,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2660,Z5812,Z2660,Z2660⟩,⟨Z3498,(R Z6811 u68 68),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3773,(R Z7023 u70 70),(R u12 Z161 12)⟩,⟨(R Z1408 u92 92),Z4672,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2236,Z5520,Z2236,Z2236⟩,⟨Z2867,(R (R Z6166 u64 64) u71 71),Z2867,Z2867⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z4231,Z7206,(R u28 (R u12 Z568 12) 28)⟩,⟨(R u93 Z1590 93),Z5237,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2358 109),Z5613,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3041,Z6544,Z3041,Z3041⟩⟩,⟨⟨Z960,(R Z4377 u96 96),Z7522,Z960⟩,⟨Z1831,Z5339,Z1831,Z1831⟩,⟨(R u49 Z2528 49),(R Z5718 u96 96),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u124 Z3302 124),(R (R Z6714 u68 68) u70 70),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R Z1170 u24 24),(R Z4527 u96 96),(R Z7758 u64 64),(R Z1170 u24 24)⟩,⟨(R u39 Z2036 39),Z5431,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨(R u113 Z2720 113),Z5864,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3589,(R Z6850 u68 68),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u39 Z320 39),Z3842,(R Z7082 u71 71),(R u39 Z320 39)⟩,⟨(R u29 Z1470 29),Z4704,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u12 Z2260 12),(R Z5540 u96 96),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u49 Z2908 49),Z6224,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4262,(R Z7256 u64 64),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5259 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2409 109),Z5641,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u124 (R Z3100 u92 92) 124),Z6588,(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R u28 Z991 28),Z4419,(R (R Z7545 u64 64) u104 104),(R u28 Z991 28)⟩,⟨(R (R Z1866 u68 68) u104 104),Z5358,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u49 Z2576 49),(R Z5745 u96 96),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3337,(R Z6754 u68 68),Z3337,Z3337⟩⟩,⟨⟨(R u88 Z1240 88),(R Z4550 u96 96),Z7789,(R u88 Z1240 88)⟩,⟨Z2133,Z5450,Z2133,Z2133⟩,⟨Z2768,(R Z5990 u68 68),Z2768,Z2768⟩,⟨Z3641,(R Z6867 u68 68),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3653,(R Z6874 u68 68),(R u1 Z18 1)⟩,⟨(R u29 Z1255 29),Z4563,(R Z7799 u104 104),(R u29 Z1255 29)⟩,⟨Z2150,(R Z5457 u96 96),Z2150,Z2150⟩,⟨Z2774,(R (R Z6000 u68 68) u104 104),Z2774,Z2774⟩⟩,⟨⟨(R u1 Z421 1),Z3849,(R Z7089 u71 71),(R u1 Z421 1)⟩,⟨(R u29 Z1477 29),Z4715,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2273,Z5547,Z2273,Z2273⟩,⟨(R u113 Z2934 113),Z6244,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4275,(R Z7267 u104 104),(R (R Z748 u13 13) u16 16)⟩,⟨Z1736,(R Z5266 u96 96),Z1736,Z1736⟩,⟨(R u109 Z2424 109),Z5648,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6602 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z999,Z4430,(R Z7551 u64 64),Z999⟩,⟨Z1871,(R Z5367 u96 96),Z1871,Z1871⟩,⟨(R u49 Z2587 49),Z5754,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3357,(R Z6759 u68 68),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3706,(R Z6903 u70 70),(R u1 Z37 1)⟩,⟨(R u28 Z1323 28),Z4599,(R Z7839 u64 64),(R u28 Z1323 28)⟩,⟨Z2178,Z5477,Z2178,Z2178⟩,⟨(R u39 Z2801 39),(R Z6046 u70 70),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z505,Z3879,(R Z7138 u71 71),Z505⟩,⟨(R u93 Z1499 93),Z5203,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2314 109),Z5575,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z2984 124),Z6368,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z894,Z4313,Z7355,Z894⟩,⟨(R u39 Z1770 39),Z5297,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2492 49),Z5670,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3205,Z6634,Z3205,Z3205⟩⟩,⟨⟨(R u93 Z1076 93),Z4463,(R Z7608 u104 104),(R u93 Z1076 93)⟩,⟨Z1948,Z5388,Z1948,Z1948⟩,⟨Z2628,Z5796,Z2628,Z2628⟩,⟨Z3462,(R (R Z6798 u68 68) u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3739,(R Z6995 u70 70),(R u1 Z92 1)⟩,⟨(R u28 Z1368 28),Z4654,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨Z2210,Z5505,Z2210,Z2210⟩,⟨Z2840,(R Z6134 u71 71),Z2840,Z2840⟩⟩,⟨⟨Z554,Z4207,(R Z7168 u71 71),Z554⟩,⟨Z1553,(R Z5224 u96 96),Z1553,Z1553⟩,⟨(R u45 Z2331 45),(R Z5599 u96 96),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3026 124),Z6430,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z933,Z4352,(R Z7387 u64 64),Z933⟩,⟨Z1820,Z5325,Z1820,Z1820⟩,⟨(R u113 Z2516 113),Z5701,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3259,Z6680,Z3259,Z3259⟩⟩,⟨⟨(R u88 Z1134 88),Z4507,(R Z7740 u64 64),(R u88 Z1134 88)⟩,⟨(R u39 Z1993 39),Z5417,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u124 Z2669 124),Z5842,(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3506,(R Z6816 u68 68),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u14 Z255 14),Z3799,(R Z7039 u71 71),(R u14 Z255 14)⟩,⟨(R u28 Z1414 28),Z4679,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2241,Z5526,Z2241,Z2241⟩,⟨(R u88 Z2875 88),Z6184,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z4239,(R Z7214 u64 64),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u93 Z1595 93),Z5243,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2382,Z5620,Z2382,Z2382⟩,⟨(R u124 Z3079 124),Z6564,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z971,Z4384,(R Z7530 u64 64),Z971⟩,⟨Z1836,Z5345,Z1836,Z1836⟩,⟨(R u113 Z2549 113),(R Z5724 u96 96),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3318,(R (R Z6738 u68 68) u71 71),Z3318,Z3318⟩⟩,⟨⟨(R u88 Z1179 88),(R Z4533 u96 96),(R Z7769 u104 104),(R u88 Z1179 88)⟩,⟨(R Z2056 u8 8),Z5437,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2742,(R (R Z5956 u68 68) u70 70),Z2742,Z2742⟩,⟨Z3614,(R (R Z6855 u64 64) u68 68),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3677,(R Z6879 u68 68),(R u65 Z23 65)⟩,⟨(R u93 Z1281 93),Z4571,(R Z7810 u104 104),(R u93 Z1281 93)⟩,⟨Z2158,(R Z5462 u96 96),Z2158,Z2158⟩,⟨Z2779,(R Z6008 u68 68),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z441 65),Z3855,(R Z7097 u71 71),(R u65 Z441 65)⟩,⟨(R u93 Z1486 93),Z4720,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u124 Z2280 124),Z5553,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z2965,Z6268,Z2965,Z2965⟩⟩,⟨⟨(R Z776 u71 71),Z4280,Z7273,(R Z776 u71 71)⟩,⟨Z1751,Z5272,Z1751,Z1751⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5654 u96 96),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6610 u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u28 Z1009 28),Z4442,Z7559,(R u28 Z1009 28)⟩,⟨(R u109 Z1906 109),(R Z5372 u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2591 49),Z5769,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3375,(R (R Z6763 u64 64) u68 68),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3715,(R (R Z6909 u70 70) u104 104),(R u1 Z41 1)⟩,⟨Z1350,Z4604,(R Z7847 u64 64),Z1350⟩,⟨Z2185,Z5489,Z2185,Z2185⟩,⟨Z2817,(R (R Z6072 u70 70) u104 104),Z2817,Z2817⟩⟩,⟨⟨(R Z509 u76 76),Z3884,(R (R Z7144 u64 64) u71 71),(R Z509 u76 76)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5209,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2318 109),Z5580,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z2988 124),Z6380,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z906,(R Z4326 u96 96),Z7364,Z906⟩,⟨Z1789,Z5305,Z1789,Z1789⟩,⟨(R u49 Z2502 49),Z5675,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3209,Z6648,Z3209,Z3209⟩⟩,⟨⟨(R u93 Z1088 93),(R Z4470 u96 96),Z7615,(R u93 Z1088 93)⟩,⟨(R Z1971 u104 104),Z5399,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2649 u60 60),Z5802,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3467,(R Z6802 u68 68),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3759,(R Z7006 u70 70),(R u1 Z102 1)⟩,⟨Z1380,Z4658,Z1380,Z1380⟩,⟨Z2215,Z5511,Z2215,Z2215⟩,⟨Z2852,(R Z6144 u71 71),Z2852,Z2852⟩⟩,⟨⟨Z558,Z4215,Z7179,Z558⟩,⟨(R u29 Z1557 29),Z5229,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2335 45),(R Z5604 u96 96),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 Z3031 124),Z6444,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z942,Z4362,Z7492,Z942⟩,⟨Z1824,Z5330,Z1824,Z1824⟩,⟨(R u113 Z2521 113),(R Z5708 u96 96),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u124 Z3291 124),Z6692,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z1148,(R Z4514 u96 96),(R Z7744 u104 104),Z1148⟩,⟨(R u39 Z2001 39),Z5422,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2677,Z5849,Z2677,Z2677⟩,⟨Z3531,(R Z6841 u68 68),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u14 Z267 14),Z3813,(R Z7047 u71 71),(R u14 Z267 14)⟩,⟨(R u28 (R u12 Z1419 12) 28),Z4690,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u12 Z2246 12),Z5531,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u88 Z2884 88),(R Z6204 u104 104),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4248,Z7224,(R (R u12 Z587 12) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5248,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2386 45),Z5632,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u124 Z3084 124),(R Z6572 u104 104),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z982,Z4405,Z7536,Z982⟩,⟨Z1841,Z5350,Z1841,Z1841⟩,⟨(R u113 Z2553 113),(R Z5736 u96 96),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3325,(R (R Z6742 u68 68) u71 71),Z3325,Z3325⟩⟩,⟨⟨(R u88 Z1228 88),(R Z4538 u96 96),Z7776,(R u88 Z1228 88)⟩,⟨Z2107,Z5442,Z2107,Z2107⟩,⟨Z2748,(R Z5964 u68 68),Z2748,Z2748⟩,⟨Z3619,(R (R Z6859 u68 68) u104 104),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3684,(R (R Z6884 u70 70) u71 71),(R u65 Z27 65)⟩,⟨(R u93 Z1293 93),Z4576,Z7819,(R u93 Z1293 93)⟩,⟨Z2162,Z5467,Z2162,Z2162⟩,⟨Z2783,(R Z6016 u68 68),Z2783,Z2783⟩⟩,⟨⟨Z459,Z3866,(R Z7101 u71 71),Z459⟩,⟨(R u93 Z1490 93),Z5193,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2297 45),Z5558,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z2970 u60 60),Z6280,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4294,Z7279,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1756,Z5278,Z1756,Z1756⟩,⟨(R u80 Z2468 80),(R Z5659 u96 96),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3158,(R Z6616 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u88 Z1028 88),Z4447,Z7590,(R u88 Z1028 88)⟩,⟨Z1930,Z5377,Z1930,Z1930⟩,⟨(R u113 Z2605 113),Z5775,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3434,(R Z6772 u68 68),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3721,(R Z6950 u70 70),(R u1 Z45 1)⟩,⟨(R Z1354 u92 92),Z4614,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2189,Z5494,Z2189,Z2189⟩,⟨Z2828,(R Z6082 u70 70),Z2828,Z2828⟩⟩,⟨⟨(R u12 Z513 12),Z4190,(R (R Z7150 u71 71) u104 104),(R u12 Z513 12)⟩,⟨(R u29 Z1507 29),Z5213,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2322 109),Z5588,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2992,(R Z6398 u64 64),Z2992,Z2992⟩⟩,⟨⟨Z922,Z4332,(R Z7372 u104 104),Z922⟩,⟨Z1811,Z5314,Z1811,Z1811⟩,⟨(R u113 Z2508 113),Z5687,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3234 u64 64),Z6658,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1114,Z4487,Z7619,Z1114⟩,⟨(R Z1975 u70 70),Z5404,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R Z2653 u60 60),Z5807,(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3493,(R Z6808 u68 68),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3764,(R Z7017 u70 70),(R u65 Z129 65)⟩,⟨Z1405,Z4668,Z1405,Z1405⟩,⟨Z2225,Z5516,Z2225,Z2225⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6154 u71 71),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z562 u76 76),Z4225,Z7183,(R Z562 u76 76)⟩,⟨(R u29 Z1567 29),Z5234,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5610,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u124 Z3035 124),(R Z6538 u104 104),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z957,Z4367,Z7496,Z957⟩,⟨Z1828,Z5335,Z1828,Z1828⟩,⟨(R u49 Z2525 49),(R Z5713 u96 96),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u124 Z3296 124),(R Z6708 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z1166,(R Z4519 u96 96),Z7749,Z1166⟩,⟨(R u39 Z2032 39),Z5427,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2713 113),Z5858,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3543,(R (R Z6847 u64 64) u68 68),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u39 Z316 39),Z3829,(R Z7061 u71 71),(R u39 Z316 39)⟩,⟨(R u28 (R u12 Z1427 12) 28),Z4696,(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨Z2253,(R Z5536 u96 96),Z2253,Z2253⟩,⟨(R u49 Z2901 49),Z6214,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4254,(R Z7249 u104 104),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5256,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z5637,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨(R u124 Z3092 124),Z6582,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z986,Z4415,(R Z7542 u104 104),Z986⟩,⟨Z1852,Z5354,Z1852,Z1852⟩,⟨(R u113 Z2557 113),(R Z5741 u96 96),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3331,(R Z6748 u68 68),Z3331,Z3331⟩⟩,⟨⟨(R u88 Z1234 88),(R Z4547 u96 96),Z7782,(R u88 Z1234 88)⟩,⟨(R u109 Z2121 109),Z5447,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2754,(R Z5976 u68 68),Z2754,Z2754⟩,⟨Z3635,(R Z6864 u68 68),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3694,(R (R Z6894 u70 70) u71 71),(R u65 Z32 65)⟩,⟨Z1316,Z4587,(R Z7829 u64 64),Z1316⟩,⟨Z2174,Z5472,Z2174,Z2174⟩,⟨Z2787,(R Z6024 u68 68),Z2787,Z2787⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z3875,(R Z7128 u71 71),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u93 Z1494 93),(R Z5197 u96 96),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2303 45),Z5570,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z2976 124),Z6350,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4300,(R Z7291 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1761,Z5284,Z1761,Z1761⟩,⟨(R u80 Z2477 80),Z5665,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R Z3182 u64 64),(R (R Z6627 u64 64) u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u29 Z1056 29),Z4453,Z7602,(R u29 Z1056 29)⟩,⟨Z1937,Z5383,Z1937,Z1937⟩,⟨(R u113 Z2615 113),Z5781,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3455,(R (R Z6778 u64 64) u68 68),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3733,(R Z6961 u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨Z1358,Z4619,Z1358,Z1358⟩,⟨Z2199,Z5499,Z2199,Z2199⟩,⟨(R Z2836 u103 103),(R (R Z6100 u64 64) u70 70),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u12 Z522 12),Z4199,(R (R Z7157 u64 64) u71 71),(R u12 Z522 12)⟩,⟨(R u93 Z1531 93),Z5218,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2326 109),Z5594,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3012,(R Z6420 u104 104),Z3012,Z3012⟩⟩,⟨⟨Z927,Z4347,Z7377,Z927⟩,⟨Z1815,Z5320,Z1815,Z1815⟩,⟨(R u113 Z2512 113),Z5694,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3244,(R Z6672 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u88 Z1122 88),Z4498,(R Z7629 u64 64),(R u88 Z1122 88)⟩,⟨(R u39 Z1984 39),Z5410,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u124 Z2662 124),Z5813,(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3500,(R Z6812 u68 68),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3774,(R Z7027 u70 70),(R Z164 u8 8)⟩,⟨(R Z1409 u92 92),Z4674,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2237,(R Z5521 u96 96),Z2237,Z2237⟩,⟨Z2868,(R (R Z6168 u64 64) u71 71),Z2868,Z2868⟩⟩,⟨⟨(R u12 Z569 12),Z4232,(R Z7207 u104 104),(R u12 Z569 12)⟩,⟨(R u93 Z1591 93),Z5238,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2360 109),Z5615,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3042,Z6548,Z3042,Z3042⟩⟩,⟨⟨Z962,(R Z4378 u96 96),(R Z7523 u104 104),Z962⟩,⟨Z1832,Z5340,Z1832,Z1832⟩,⟨(R u49 Z2529 49),(R Z5719 u96 96),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3304,(R (R Z6718 u68 68) u70 70),Z3304,Z3304⟩⟩,⟨⟨(R Z1171 u24 24),(R Z4528 u96 96),Z7759,(R Z1171 u24 24)⟩,⟨(R u39 Z2038 39),(R Z5432 u96 96),(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2731,Z5865,Z2731,Z2731⟩,⟨Z3591,(R Z6851 u68 68),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),Z3843,(R Z7085 u71 71),(R Z321 u8 8)⟩,⟨(R u29 Z1472 29),Z4706,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2263 u60 60),(R Z5541 u96 96),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u113 Z2921 113),Z6228,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z724,(R Z4270 u96 96),(R Z7257 u104 104),Z724⟩,⟨Z1712,(R Z5261 u96 96),Z1712,Z1712⟩,⟨(R u109 Z2411 109),Z5642,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u124 (R Z3101 u92 92) 124),Z6592,(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨Z992,Z4422,Z7546,Z992⟩,⟨(R (R Z1867 u68 68) u104 104),Z5359,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u49 Z2577 49),(R Z5746 u96 96),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3339,(R Z6755 u68 68),Z3339,Z3339⟩⟩,⟨⟨(R u88 (R u72 Z1243 72) 88),(R Z4551 u96 96),(R Z7790 u64 64),(R u88 (R u72 Z1243 72) 88)⟩,⟨Z2136,Z5452,Z2136,Z2136⟩,⟨Z2769,(R Z5992 u68 68),Z2769,Z2769⟩,⟨Z3642,(R (R Z6868 u64 64) u68 68),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3656,(R Z6876 u68 68),(R u65 Z19 65)⟩,⟨(R u29 Z1266 29),Z4564,(R (R Z7802 u64 64) u104 104),(R u29 Z1266 29)⟩,⟨Z2151,(R Z5458 u96 96),Z2151,Z2151⟩,⟨Z2775,(R Z6002 u68 68),Z2775,Z2775⟩⟩,⟨⟨(R Z429 u13 13),Z3850,(R Z7091 u71 71),(R Z429 u13 13)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z4716,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u124 Z2274 124),Z5549,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u113 Z2939 113),Z6256,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z750 u13 13),Z4276,(R Z7268 u104 104),(R Z750 u13 13)⟩,⟨Z1737,(R Z5267 u96 96),Z1737,Z1737⟩,⟨Z2435,Z5649,Z2435,Z2435⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6604 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u28 Z1003 28),Z4432,Z7552,(R u28 Z1003 28)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5368 u96 96),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2588 49),Z5755,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3359,(R Z6760 u68 68),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3707,(R Z6904 u70 70),(R u1 Z38 1)⟩,⟨Z1327,Z4600,Z7844,Z1327⟩,⟨Z2182,Z5479,Z2182,Z2182⟩,⟨(R u39 Z2804 39),(R Z6048 u70 70),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3880,(R Z7139 u71 71),(R (R Z506 u76 76) u78 78)⟩,⟨Z1500,Z5204,Z1500,Z1500⟩,⟨(R u109 Z2315 109),Z5576,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z2985 124),Z6374,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z895,Z4314,Z7357,Z895⟩,⟨(R u39 Z1782 39),Z5301,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2493 49),Z5671,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3206,Z6636,Z3206,Z3206⟩⟩,⟨⟨(R u93 Z1077 93),Z4464,(R Z7609 u104 104),(R u93 Z1077 93)⟩,⟨Z1949,Z5389,Z1949,Z1949⟩,⟨Z2640,Z5798,Z2640,Z2640⟩,⟨Z3463,(R Z6799 u68 68),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3741,(R (R Z7000 u64 64) u70 70),(R u1 Z99 1)⟩,⟨(R u28 Z1369 28),Z4655,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨Z2211,Z5508,Z2211,Z2211⟩,⟨Z2841,(R Z6136 u71 71),Z2841,Z2841⟩⟩,⟨⟨Z555,(R Z4210 u96 96),(R (R Z7169 u64 64) u71 71),Z555⟩,⟨(R u29 Z1554 29),Z5225,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2332 45),(R Z5601 u96 96),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3028 124),Z6432,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z934,Z4353,Z7390,Z934⟩,⟨Z1821,Z5327,Z1821,Z1821⟩,⟨(R u113 Z2517 113),Z5703,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3260,Z6682,Z3260,Z3260⟩⟩,⟨⟨(R u88 Z1136 88),Z4508,(R Z7741 u104 104),(R u88 Z1136 88)⟩,⟨(R u39 Z1996 39),Z5418,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u124 Z2671 124),Z5845,(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3524,(R (R Z6817 u64 64) u68 68),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u14 Z256 14),Z3800,(R Z7040 u71 71),(R u14 Z256 14)⟩,⟨(R u28 Z1415 28),Z4680,(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨Z2242,Z5527,Z2242,Z2242⟩,⟨Z2877,Z6194,Z2877,Z2877⟩⟩,⟨⟨(R u12 Z580 12),Z4240,Z7217,(R u12 Z580 12)⟩,⟨(R Z1604 u96 96),Z5245,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u45 Z2383 45),Z5621,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u124 Z3080 124),(R Z6566 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z979,Z4399,(R Z7531 u104 104),Z979⟩,⟨Z1837,Z5346,Z1837,Z1837⟩,⟨(R u113 Z2550 113),(R Z5732 u96 96),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3319,(R (R Z6739 u68 68) u71 71),Z3319,Z3319⟩⟩,⟨⟨(R u88 Z1181 88),(R Z4534 u96 96),(R Z7770 u104 104),(R u88 Z1181 88)⟩,⟨Z2083,Z5438,Z2083,Z2083⟩,⟨Z2743,(R (R Z5958 u68 68) u71 71),Z2743,Z2743⟩,⟨Z3615,(R (R Z6856 u68 68) u104 104),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3679,(R (R Z6880 u64 64) u68 68),(R u65 Z24 65)⟩,⟨(R u93 Z1286 93),Z4572,(R (R Z7811 u64 64) u104 104),(R u93 Z1286 93)⟩,⟨Z2159,(R Z5463 u96 96),Z2159,Z2159⟩,⟨Z2780,(R Z6010 u68 68),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z446 65),Z3856,(R Z7098 u71 71),(R u65 Z446 65)⟩,⟨(R u93 Z1487 93),Z4730,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u124 Z2282 124),Z5554,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R Z2967 u60 60),Z6272,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4286,Z7274,(R u80 (R u72 Z812 72) 80)⟩,⟨Z1752,Z5273,Z1752,Z1752⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5656 u96 96),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6611 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u88 Z1016 88),Z4443,(R Z7560 u64 64),(R u88 Z1016 88)⟩,⟨Z1924,Z5373,Z1924,Z1924⟩,⟨(R u113 Z2602 113),Z5770,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3384,(R Z6766 u68 68),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3716,(R Z6925 u70 70),(R u1 Z42 1)⟩,⟨Z1351,Z4606,(R Z7848 u64 64),Z1351⟩,⟨Z2186,Z5490,Z2186,Z2186⟩,⟨Z2818,(R Z6074 u70 70),Z2818,Z2818⟩⟩,⟨⟨(R Z510 u78 78),Z3885,(R (R Z7145 u71 71) u104 104),(R Z510 u78 78)⟩,⟨(R u29 Z1504 29),Z5210,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2319 109),Z5582,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2989,Z6382,Z2989,Z2989⟩⟩,⟨⟨Z907,(R Z4327 u96 96),Z7366,Z907⟩,⟨Z1799,Z5308,Z1799,Z1799⟩,⟨(R u49 Z2505 49),Z5676,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3211,(R Z6652 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z1091,(R Z4471 u96 96),Z7616,Z1091⟩,⟨(R (R Z1972 u70 70) u104 104),Z5401,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R Z2650 u60 60),Z5803,(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3488,(R Z6803 u68 68),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3761,(R (R Z7009 u70 70) u104 104),(R u1 Z103 1)⟩,⟨Z1400,Z4659,Z1400,Z1400⟩,⟨Z2219,Z5512,Z2219,Z2219⟩,⟨(R Z2861 u64 64),(R Z6146 u71 71),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z559 u76 76),Z4216,(R Z7180 u104 104),(R Z559 u76 76)⟩,⟨(R u29 Z1564 29),Z5230,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z5606 u96 96),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u124 Z3032 124),(R Z6448 u64 64),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z943,Z4363,(R Z7493 u104 104),Z943⟩,⟨Z1825,Z5331,Z1825,Z1825⟩,⟨Z2522,(R Z5710 u96 96),Z2522,Z2522⟩,⟨Z3292,Z6696,Z3292,Z3292⟩⟩,⟨⟨Z1160,(R Z4515 u96 96),(R Z7746 u104 104),Z1160⟩,⟨(R u39 Z2002 39),Z5424,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u49 Z2682 49),Z5852,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3536,(R Z6842 u68 68),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),Z3823,(R Z7049 u71 71),(R Z270 u8 8)⟩,⟨(R u28 (R u12 Z1421 12) 28),Z4691,(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨Z2247,(R Z5532 u96 96),Z2247,Z2247⟩,⟨(R Z2887 u104 104),Z6207,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4250,Z7225,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5249,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z5633,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨(R u124 Z3086 124),Z6574,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z983,Z4406,(R Z7538 u64 64),Z983⟩,⟨Z1843,Z5351,Z1843,Z1843⟩,⟨(R u113 Z2554 113),(R Z5737 u96 96),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3326,(R (R Z6744 u68 68) u71 71),Z3326,Z3326⟩⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),(R Z4539 u96 96),Z7777,(R u88 (R u72 Z1230 72) 88)⟩,⟨(R u109 Z2110 109),(R Z5443 u96 96),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2749,(R Z5966 u68 68),Z2749,Z2749⟩,⟨Z3620,(R (R Z6860 u68 68) u104 104),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3688,(R (R Z6888 u70 70) u71 71),(R u65 Z28 65)⟩,⟨(R u93 Z1299 93),Z4583,Z7823,(R u93 Z1299 93)⟩,⟨Z2164,Z5468,Z2164,Z2164⟩,⟨Z2784,(R Z6018 u68 68),Z2784,Z2784⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z3868,(R Z7103 u71 71),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u93 Z1491 93),Z5194,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2298 45),Z5566,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z2972 u60 60),Z6284,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4295,(R Z7282 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1757,Z5279,Z1757,Z1757⟩,⟨(R u80 Z2471 80),(R Z5661 u96 96),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R Z3179 u64 64),(R Z6620 u104 104),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z4450,Z7594,(R (R Z1039 u68 68) u92 92)⟩,⟨Z1931,Z5378,Z1931,Z1931⟩,⟨(R u113 Z2612 113),Z5777,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3451,(R Z6774 u68 68),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3722,(R (R Z6951 u70 70) u104 104),(R u65 Z69 65)⟩,⟨(R Z1355 u92 92),Z4615,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2191,Z5495,Z2191,Z2191⟩,⟨Z2831,(R Z6084 u70 70),Z2831,Z2831⟩⟩,⟨⟨(R u12 Z516 12),Z4194,(R (R (R Z7151 u64 64) u71 71) u104 104),(R u12 Z516 12)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5215,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2323 109),Z5589,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2997,(R Z6400 u64 64),Z2997,Z2997⟩⟩,⟨⟨Z923,Z4336,(R Z7373 u104 104),Z923⟩,⟨(R Z1812 u103 103),(R Z5316 u96 96),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2509 113),Z5689,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3235 u64 64),Z6660,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z1116 u24 24),Z4491,(R Z7622 u64 64),(R Z1116 u24 24)⟩,⟨(R (R Z1976 u70 70) u104 104),Z5406,(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨(R Z2654 u60 60),Z5809,(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3495,(R Z6809 u68 68),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3765,(R Z7018 u70 70),(R u65 Z130 65)⟩,⟨Z1406,Z4670,Z1406,Z1406⟩,⟨Z2230,Z5517,Z2230,Z2230⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6156 u71 71),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R Z563 u76 76),Z4227,Z7202,(R Z563 u76 76)⟩,⟨(R u29 Z1568 29),Z5235,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2356 109),Z5611,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3037,(R Z6540 u104 104),Z3037,Z3037⟩⟩,⟨⟨Z958,Z4368,Z7497,Z958⟩,⟨Z1829,Z5336,Z1829,Z1829⟩,⟨(R u49 Z2526 49),(R Z5715 u96 96),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3298,(R Z6712 u64 64),Z3298,Z3298⟩⟩,⟨⟨Z1167,(R Z4520 u96 96),Z7750,Z1167⟩,⟨(R u39 Z2033 39),Z5429,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨(R u113 Z2714 113),Z5859,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3559,(R (R Z6848 u68 68) u104 104),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u39 Z318 39),Z3830,(R Z7064 u71 71),(R u39 Z318 39)⟩,⟨(R u28 (R u12 Z1430 12) 28),Z4702,(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u12 Z2255 12),(R Z5537 u96 96),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u49 Z2902 49),Z6216,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4256,Z7251,(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5257,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z5638,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨(R u124 Z3095 124),Z6584,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z988,Z4416,(R Z7543 u104 104),Z988⟩,⟨Z1858,Z5356,Z1858,Z1858⟩,⟨(R u113 Z2558 113),(R Z5742 u96 96),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3333,(R Z6750 u68 68),Z3333,Z3333⟩⟩,⟨⟨(R u88 (R u72 Z1237 72) 88),(R Z4548 u96 96),Z7783,(R u88 (R u72 Z1237 72) 88)⟩,⟨(R u109 Z2122 109),Z5448,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2757,(R Z5978 u68 68),Z2757,Z2757⟩,⟨Z3637,(R Z6865 u68 68),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3697,(R (R Z6895 u70 70) u71 71),(R u65 Z34 65)⟩,⟨(R u28 Z1318 28),Z4588,(R Z7831 u64 64),(R u28 Z1318 28)⟩,⟨Z2175,Z5474,Z2175,Z2175⟩,⟨(R u39 Z2795 39),(R (R Z6026 u64 64) u68 68),(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨(R u12 Z475 12),Z3876,(R (R Z7129 u71 71) u104 104),(R u12 Z475 12)⟩,⟨(R u93 Z1495 93),Z5198,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2306 45),Z5571,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2979,Z6352,Z2979,Z2979⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4306,(R Z7312 u104 104),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1762,Z5293,Z1762,Z1762⟩,⟨(R u80 Z2480 80),Z5666,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3183,(R (R Z6628 u64 64) u104 104),Z3183,Z3183⟩⟩,⟨⟨(R u29 Z1057 29),Z4454,Z7603,(R u29 Z1057 29)⟩,⟨Z1940,Z5384,Z1940,Z1940⟩,⟨(R u113 Z2616 113),Z5782,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3456,(R Z6793 u68 68),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3735,(R Z6962 u70 70),(R u1 Z89 1)⟩,⟨(R Z1359 u92 92),Z4620,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2203,Z5501,Z2203,Z2203⟩,⟨(R Z2837 u103 103),(R Z6116 u71 71),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z531,Z4202,(R Z7159 u71 71),Z531⟩,⟨(R u93 Z1533 93),Z5220,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2328 109),Z5596,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3016,Z6424,Z3016,Z3016⟩⟩,⟨⟨Z930,Z4349,Z7378,Z930⟩,⟨(R Z1817 u103 103),Z5321,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2513 113),Z5697,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3245,Z6674,Z3245,Z3245⟩⟩,⟨⟨(R u88 Z1125 88),Z4499,(R Z7733 u104 104),(R u88 Z1125 88)⟩,⟨(R u39 Z1986 39),Z5411,(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨(R u124 Z2663 124),Z5816,(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3501,(R Z6813 u68 68),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3793,(R Z7029 u70 70),(R u1 Z195 1)⟩,⟨(R Z1410 u92 92),Z4675,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2238,Z5522,Z2238,Z2238⟩,⟨(R u88 Z2870 88),Z6170,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z4234,Z7208,(R u28 (R u12 Z573 12) 28)⟩,⟨(R u93 Z1592 93),Z5240,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2361 109),Z5616,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3044,Z6550,Z3044,Z3044⟩⟩,⟨⟨Z967,(R Z4379 u96 96),Z7524,Z967⟩,⟨Z1833,(R Z5341 u96 96),Z1833,Z1833⟩,⟨(R u49 Z2530 49),(R Z5720 u96 96),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u124 Z3307 124),(R (R Z6731 u68 68) u71 71),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R Z1172 u24 24),(R Z4530 u96 96),Z7760,(R Z1172 u24 24)⟩,⟨Z2042,Z5433,Z2042,Z2042⟩,⟨Z2734,Z5868,Z2734,Z2734⟩,⟨Z3593,(R Z6852 u68 68),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z408 1),Z3845,(R Z7086 u71 71),(R u1 Z408 1)⟩,⟨(R u29 Z1473 29),Z4707,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2269,Z5542,Z2269,Z2269⟩,⟨(R u113 Z2927 113),(R Z6230 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z741,(R Z4271 u96 96),Z7260,Z741⟩,⟨Z1723,(R Z5262 u96 96),Z1723,Z1723⟩,⟨(R u109 Z2412 109),Z5643,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u124 (R Z3102 u92 92) 124),Z6596,(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨Z993,(R Z4426 u96 96),Z7547,Z993⟩,⟨(R Z1868 u68 68),(R Z5363 u96 96),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u49 Z2578 49),(R Z5748 u96 96),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3351,(R (R Z6756 u68 68) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u88 (R u72 Z1246 72) 88),(R Z4552 u96 96),(R Z7793 u64 64),(R u88 (R u72 Z1246 72) 88)⟩,⟨Z2138,Z5453,Z2138,Z2138⟩,⟨Z2770,(R Z5994 u68 68),Z2770,Z2770⟩,⟨Z3647,(R Z6869 u68 68),Z3647,Z3647⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35978 ok35978)
