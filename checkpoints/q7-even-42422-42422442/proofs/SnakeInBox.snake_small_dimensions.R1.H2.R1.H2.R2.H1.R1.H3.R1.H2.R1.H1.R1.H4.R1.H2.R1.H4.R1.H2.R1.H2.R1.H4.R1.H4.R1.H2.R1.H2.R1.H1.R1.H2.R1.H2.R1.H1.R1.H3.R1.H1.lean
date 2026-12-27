import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s41325 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249001663) (lf 57349) (lf 57349)) (node (lf 18144022421519) (lf 138548935098396) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953526453) (lf 1044925283906158628) (lf 12953526453) (lf 12953526453)) (node (lf 12618104422856248672278) (lf 9076734929752535203888) (lf 12618104422856248672278) (lf 12618104422856248672278))) (node (node (lf 110510650499207) (lf 3522847) (lf 110510650499207) (lf 110510650499207)) (node (lf 15637733513) (lf 6641539521041959993372) (lf 15637733513) (lf 15637733513)) (node (lf 11806208975238779502624) (lf 1099009161364930670) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 794719)) (node (node (lf 96216999387271) (lf 3375445) (lf 96216999387271) (lf 96216999387271)) (node (lf 26941189316623) (lf 100067235512366) (lf 26941189316623) (lf 26941189316623)) (node (lf 128106595147913) (lf 7674584203072756809742) (lf 128106595147913) (lf 128106595147913)) (lf 7986798663)) (node (node (lf 46731190509573) (lf 112159850332176) (lf 46731190509573) (lf 46731190509573)) (node (lf 64324987297813) (lf 1107970729880502284) (lf 64324987297813) (lf 64324987297813)) (node (lf 12322920488879407054918) (lf 1098979471933243424) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 16309182643))) (node (node (node (lf 4630585349) (lf 3219847) (lf 4630585349) (lf 4630585349)) (node (lf 35736342749201) (lf 109962706092076) (lf 35736342749201) (lf 35736342749201)) (node (lf 1466539) (lf 882802294390292528) (lf 1466539) (lf 1466539)) (lf 14430150857)) (node (node (lf 7453250302387237781643) (lf 3457325) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1044936280432214152) (lf 7527172387765978988572) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 11953868503918762827780) (lf 9076861008551869251592) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 12986944728738600452128)) (node (node (lf 26939175854089) (lf 3440993) (lf 26939175854089) (lf 26939175854089)) (node (lf 131403384971407) (lf 112163608428616) (lf 131403384971407) (lf 131403384971407)) (node (lf 15772262603) (lf 7674674278363839266836) (lf 15772262603) (lf 15772262603)) (lf 15638257865)) (node (node (lf 7822230220957683957892) (lf 7084261372214724771856) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134702859460773) (lf 1071941932995690510) (lf 134702859460773) (lf 134702859460773)) (node (lf 12396644407632368042000) (lf 1107999865461932064) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 139104664461493))) (node (node (node (lf 13221798021) (lf 3293449) (lf 13221798021) (lf 13221798021)) (node (lf 11611185285) (lf 109963242962996) (lf 11611185285) (lf 11611185285)) (node (lf 12953559213) (lf 140749837656120) (lf 12953559213) (lf 12953559213)) (lf 1810643)) (node (node (lf 112709673787531) (lf 3473723) (lf 112709673787531) (lf 112709673787531)) (node (lf 26941055082509) (lf 105563719991326) (lf 26941055082509) (lf 26941055082509)) (node (lf 6912811079) (lf 7305703363693911605260) (lf 6912811079) (lf 6912811079)) (lf 1990887)) (node (node (lf 82209907429036952849055752) (lf 3309933) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1369121227842879504) (lf 698136016694919176) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 130306155323595) (lf 1044917583901622294) (lf 130306155323595) (lf 130306155323595)) (lf 68726792429645)) (node (node (lf 100615985488007) (lf 7527055287578597376016) (lf 100615985488007) (lf 100615985488007)) (node (lf 65424767508503) (lf 792718756635082774) (lf 65424767508503) (lf 65424767508503)) (node (lf 14295916691) (lf 7674638258362913259556) (lf 14295916691) (lf 14295916691)) (lf 16577781943))) (node (node (node (lf 13355786375) (lf 3522833) (lf 13355786375) (lf 13355786375)) (node (lf 15503581351) (lf 1572928) (lf 15503581351) (lf 15503581351)) (node (lf 12953575607) (lf 1044949473161969744) (lf 12953575607) (lf 12953575607)) (lf 6241820701)) (node (node (lf 7527046280383705464964) (lf 3162439) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304007577765) (lf 7527136367765052981292) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729796874311) (lf 675618011578810382) (lf 57729796874311) (lf 57729796874311)) (lf 15638241445)) (node (node (lf 936845489248239752) (lf 3375485) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 7717953587) (lf 140747891343368) (lf 7717953587) (lf 7717953587)) (node (lf 8117504253868195217548) (lf 1107975676205760544) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 9298226494919463764140)) (node (node (lf 1269899) (lf 7822338300747308433424) (lf 1269899) (lf 1269899)) (node (lf 135801968320663) (lf 127553751547936) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832804037) (lf 9076689887159191650340) (lf 14832804037) (lf 14832804037)) (lf 14020088513050675347548)))) (node (node (node (node (lf 1161938600137375748) (lf 140753999085790) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 86441664369572614550798350) (lf 100066161770526) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 516147) (lf 1107975678689460260) (lf 516147) (lf 516147)) (node (lf 16577650899) (lf 1153055657374416952) (lf 16577650899) (lf 16577650899))) (node (node (lf 13490004101) (lf 3195173) (lf 13490004101) (lf 13490004101)) (node (lf 12416491657) (lf 7379472334386467536924) (lf 12416491657) (lf 12416491657)) (node (lf 141300197744817) (lf 140753864188020) (lf 141300197744817) (lf 141300197744817)) (lf 778271)) (node (node (lf 6420178585566483398790) (lf 3424599) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 34637770711055) (lf 138550143057966) (lf 34637770711055) (lf 34637770711055)) (node (lf 15638012101) (lf 9076536752677232869390) (lf 15638012101) (lf 15638012101)) (lf 16577798375)) (node (node (lf 10182981059645553156100) (lf 1179664) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 101716973740197) (lf 85221680873486) (lf 101716973740197) (lf 101716973740197)) (node (lf 12322920488879407022094) (lf 1044942872669356064) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 7852679221))) (node (node (node (lf 2483200005) (lf 3293443) (lf 2483200005) (lf 2483200005)) (node (lf 53328528777233) (lf 1409068) (lf 53328528777233) (lf 53328528777233)) (node (lf 1548349) (lf 1062946279485440048) (lf 1548349) (lf 1548349)) (lf 15034138836)) (node (node (lf 42334217674763) (lf 3211569) (lf 42334217674763) (lf 42334217674763)) (node (lf 11745468587) (lf 116558702215196) (lf 11745468587) (lf 11745468587)) (node (lf 117111747322053) (lf 882782497342226444) (lf 117111747322053) (lf 117111747322053)) (lf 17248821471)) (node (node (lf 44533509398543) (lf 3539297) (lf 44533509398543) (lf 44533509398543)) (node (lf 8781505959783715651750) (lf 138552693194836) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535388921925) (lf 8560172037099036901396) (lf 44535388921925) (lf 44535388921925)) (lf 7449976939)) (node (node (lf 47830836371475) (lf 86871082516496) (lf 47830836371475) (lf 47830836371475)) (node (lf 9002857885867424759972) (lf 738675560972320788) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709085524113) (lf 140753058463776) (lf 123709085524113) (lf 123709085524113)) (lf 1135041812513980596))) (node (node (node (lf 1543577607) (lf 3457291) (lf 1543577607) (lf 1543577607)) (node (lf 99517413499013) (lf 105565330604086) (lf 99517413499013) (lf 99517413499013)) (node (lf 12685058205) (lf 1062957274601717828) (lf 12685058205) (lf 12685058205)) (lf 1827019)) (node (node (lf 86321394720901) (lf 3375425) (lf 86321394720901) (lf 86321394720901)) (node (lf 33538124849165) (lf 123155906297886) (lf 33538124849165) (lf 33538124849165)) (node (lf 12027736550504451858438) (lf 7674674273965792755724) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 7315726437)) (node (node (lf 97316511015049) (lf 3482023) (lf 97316511015049) (lf 97316511015049)) (node (lf 106114751783085) (lf 738675560167014408) (lf 106114751783085) (lf 106114751783085)) (node (lf 130305886871693) (lf 6125057705276382412822) (lf 130305886871693) (lf 130305886871693)) (lf 13429720636300764741676)) (node (node (lf 819742003734659206) (lf 7084360451406527102992) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 93696104730989123407855654) (lf 936833944711200790) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1744981) (lf 8560118002699601379364) (lf 1744981) (lf 1744981)) (lf 7986913337))) (node (node (node (lf 11208417415) (lf 3162391) (lf 11208417415) (lf 11208417415)) (node (lf 100617059360903) (lf 138551887888456) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819292335) (lf 140751448268880) (lf 12819292335) (lf 12819292335)) (lf 15101305045)) (node (node (lf 1171471) (lf 3293511) (lf 1171471) (lf 1171471)) (node (lf 130304812884133) (lf 7822320301741961707564) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535120437257) (lf 828740400520101902) (lf 44535120437257) (lf 44535120437257)) (lf 16443547845)) (node (node (lf 5570207763) (lf 3473789) (lf 5570207763) (lf 5570207763)) (node (lf 12282388627) (lf 85221546655756) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898083468) (lf 936839987327189024) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1648378493627318318)) (node (node (lf 33537319477261) (lf 138548129792016) (lf 33537319477261) (lf 33537319477261)) (node (lf 9076626847213796245654) (lf 135247849324571) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14295802005) (lf 8781587017975575740452) (lf 14295802005) (lf 14295802005)) (lf 114852565098911132447113276)))) (node (node (node (node (lf 1138823) (lf 135255903944894) (lf 1138823) (lf 1138823)) (node (lf 855771350710796430) (lf 116558836432926) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 94905178124558540946620442) (lf 936839992360697894) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14967038103) (lf 9076861042636729712710) (lf 14967038103) (lf 14967038103))) (node (node (lf 1006739467) (lf 3326245) (lf 1006739467) (lf 1006739467)) (node (lf 15637881009) (lf 7084333436405832597532) (lf 15637881009) (lf 15637881009)) (node (lf 9445602264933595545776) (lf 7674476113383164837896) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1827031)) (node (node (lf 783713206245908614) (lf 3391835) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 97318524510351) (lf 112162266251316) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027399305) (lf 9076861011850404134926) (lf 14027399305) (lf 14027399305)) (lf 16040911047)) (node (node (lf 99516339626117) (lf 6420169578360718196752) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702322573477) (lf 747682759824424974) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510223437) (lf 936857579513495584) (lf 6510223437) (lf 6510223437)) (lf 8389566549))) (node (node (node (lf 10000343173) (lf 3482023) (lf 10000343173) (lf 10000343173)) (node (lf 10625756950164884652048) (lf 109962840309806) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8389140541) (lf 140749300785200) (lf 8389140541) (lf 8389140541)) (lf 778333)) (node (node (lf 42333143932933) (lf 3424565) (lf 42333143932933) (lf 42333143932933)) (node (lf 15772016811) (lf 138548935098396) (lf 15772016811) (lf 15772016811)) (node (lf 117111747289221) (lf 1062926485121400844) (lf 117111747289221) (lf 117111747289221)) (lf 1153045214564942032)) (node (node (lf 26940249612301) (lf 3178857) (lf 26940249612301) (lf 26940249612301)) (node (lf 8781505959233624260750) (lf 91269867986982) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162629) (lf 9076861015148939018260) (lf 59928820162629) (lf 59928820162629)) (lf 15906726059)) (node (node (lf 10256632915856606773254) (lf 7379472327789397770256) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9002857885867424645268) (lf 891797948303196180) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123159329702032) (lf 140753461166112) (lf 123159329702032) (lf 123159329702032)) (lf 2023543))) (node (node (node (lf 2617368583) (lf 3244301) (lf 2617368583) (lf 2617368583)) (node (lf 1368103) (lf 117659958689846) (lf 1368103) (lf 1368103)) (node (lf 16980091037) (lf 140750642962500) (lf 16980091037) (lf 16980091037)) (lf 1663131)) (node (node (lf 112710479126669) (lf 3506497) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390292645) (lf 95669054717996) (lf 97318390292645) (lf 97318390292645)) (node (lf 117661167575174) (lf 7674737324360576057356) (lf 117661167575174) (lf 117661167575174)) (lf 7315693637)) (node (node (lf 114908697043081) (lf 3252619) (lf 114908697043081) (lf 114908697043081)) (node (lf 106114751783057) (lf 882790748243132424) (lf 106114751783057) (lf 106114751783057)) (node (lf 130306960662733) (lf 7674584207470803320854) (lf 130306960662733) (lf 130306960662733)) (lf 139104127590605)) (node (node (lf 963870386419851398) (lf 7084369458605781860368) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105015777091751) (lf 1098963531296833558) (lf 105015777091751) (lf 105015777091751)) (node (lf 12544308438262509879364) (lf 7305793448880598712356) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 1693418338862825528))) (node (node (node (lf 1122313) (lf 3440925) (lf 1122313) (lf 1122313)) (node (lf 12416508069) (lf 138552156323916) (lf 12416508069) (lf 12416508069)) (node (lf 1564847) (lf 1108013062084804712) (lf 1564847) (lf 1564847)) (lf 14832804045)) (node (node (lf 25840603750411) (lf 3490125) (lf 25840603750411) (lf 25840603750411)) (node (lf 8707709976289488486564) (lf 112161729380396) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13490512069) (lf 1044913185855111182) (lf 13490512069) (lf 13490512069)) (lf 1892455)) (node (node (lf 14161191059) (lf 85771570872336) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 828747552983023628) (lf 1482805) (lf 1482805)) (node (lf 5436399631) (lf 882802288551657504) (lf 5436399631) (lf 5436399631)) (lf 1990771)) (node (node (lf 85837127663780156267462668) (lf 98966515908636) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35737953558581) (lf 747687708499165220) (lf 35737953558581) (lf 35737953558581)) (node (lf 134704470204565) (lf 9076861023945032040484) (lf 134704470204565) (lf 134704470204565)) (lf 141304224653533)))) (node (node (node (node (lf 1089541) (lf 141304157438144) (lf 1089541) (lf 1089541)) (node (lf 8191210140077751713934) (lf 95669054717996) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548443) (lf 1098969578946330662) (lf 1548443) (lf 1548443)) (node (lf 135804116164759) (lf 9076897092324469669996) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 11476770955) (lf 3260711) (lf 11476770955) (lf 11476770955)) (node (lf 1044936280432230564) (lf 7084369465202851627036) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1153027620096901296) (lf 1107960283042938888) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 53332689952801)) (node (node (lf 18143082831885) (lf 3539291) (lf 18143082831885) (lf 18143082831885)) (node (lf 131404458762415) (lf 138550679928886) (lf 131404458762415) (lf 131404458762415)) (node (lf 1663051) (lf 7674584206371291693076) (lf 1663051) (lf 1663051)) (lf 15503777959)) (node (node (lf 810733704834072708) (lf 85771570872336) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101716973625493) (lf 891797947900542990) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510223377) (lf 1044949469739221024) (lf 6510223377) (lf 6510223377)) (lf 139104664576213))) (node (node (node (lf 11074117765) (lf 3178761) (lf 11074117765) (lf 11074117765)) (node (lf 1315106070263595045) (lf 1425454) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 4094009373) (lf 1044936279022436408) (lf 4094009373) (lf 4094009373)) (lf 778315)) (node (node (lf 81000834017446539126980612) (lf 3178809) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 7084333437505344225310) (lf 26941055131661) (lf 26941055131661)) (node (lf 1026937276696404100) (lf 7674584201973245181964) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 1892581)) (node (node (lf 44532435656713) (lf 3342697) (lf 44532435656713) (lf 44532435656713)) (node (lf 35737416622097) (lf 129752774959212) (lf 35737416622097) (lf 35737416622097)) (node (lf 100344827939109294114947140) (lf 828744798566613014) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1071986469458493610)) (node (node (lf 84023517546408279781031942) (lf 6641611572038928285712) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638441930791) (lf 1071941933398343700) (lf 34638441930791) (lf 34638441930791)) (node (lf 7718215763) (lf 7305658340891777351716) (lf 7718215763) (lf 7718215763)) (lf 13798700558169410289718))) (node (node (node (lf 4765048839) (lf 3244303) (lf 4765048839) (lf 4765048839)) (node (lf 1324114369164140550) (lf 112163071557696) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 4362592287) (lf 1071965573368102982) (lf 4362592287) (lf 4362592287)) (lf 8389402717)) (node (node (lf 112711552835717) (lf 3195205) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739125925) (lf 98967589650476) (lf 130303739125925) (lf 130303739125925)) (node (lf 1646665) (lf 8707800028486463782924) (lf 1646665) (lf 1646665)) (lf 6778560549)) (node (node (lf 936828446616682632) (lf 3424633) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12953460881) (lf 1062934733338279944) (lf 12953460881) (lf 12953460881)) (node (lf 121509793800333) (lf 792723697592205344) (lf 121509793800333) (lf 121509793800333)) (lf 1135037413930598604)) (node (node (lf 253979) (lf 7527136352371890192400) (lf 253979) (lf 253979)) (node (lf 135802102669463) (lf 96767425511456) (lf 135802102669463) (lf 135802102669463)) (node (lf 16443416787) (lf 8560181053094384680996) (lf 16443416787) (lf 16443416787)) (lf 1024123))) (node (node (node (lf 1188989884648439812) (lf 3359007) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 11879637129) (lf 1753174) (lf 11879637129) (lf 11879637129)) (node (lf 35737953509409) (lf 1108015258624950299) (lf 35737953509409) (lf 35737953509409)) (lf 14832738461)) (node (node (lf 81604190059559036492267526) (lf 3457359) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8707709976289488437388) (lf 7822230230848925761582) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107132035271) (lf 6493992582353198022670) (lf 128107132035271) (lf 128107132035271)) (lf 7047274535)) (node (node (lf 1220629) (lf 98965710602256) (lf 1220629) (lf 1220629)) (node (lf 31339638464533) (lf 1044920335097200652) (lf 31339638464533) (lf 31339638464533)) (node (lf 5033746447) (lf 1107982273275625504) (lf 5033746447) (lf 5033746447)) (lf 16443662547)) (node (node (lf 990895282651873428) (lf 112160655638556) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1405158271937331252) (lf 891802896575283236) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 52232641372183) (lf 7674674293757002055728) (lf 52232641372183) (lf 52232641372183)) (lf 1153060608667254972))))) (node (node (node (node (node (lf 155653) (lf 17248936159) (lf 155653) (lf 155653)) (node (lf 34636831121423) (lf 94568603549726) (lf 34636831121423) (lf 34636831121423)) (node (lf 105565532897460) (lf 1062939682415673380) (lf 105565532897460) (lf 105565532897460)) (node (lf 12618104419007622332438) (lf 9003074054247129382960) (lf 12618104419007622332438) (lf 12618104419007622332438))) (node (node (lf 13490004103) (lf 3178785) (lf 13490004103) (lf 13490004103)) (node (lf 12416589989) (lf 86871887822876) (lf 12416589989) (lf 12416589989)) (node (lf 11806208975238511067168) (lf 1108016360619688046) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 6510338079)) (node (node (lf 96217938927759) (lf 3424597) (lf 96217938927759) (lf 96217938927759)) (node (lf 61026184060967) (lf 105564793733166) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027399365) (lf 8560027918612425900046) (lf 14027399365) (lf 14027399365)) (lf 7986798631)) (node (node (lf 46732801187861) (lf 116557896908816) (lf 46732801187861) (lf 46732801187861)) (node (lf 93091568025198314593337380) (lf 140747891376140) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12322848423588385046542) (lf 1107986671322202144) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 1108019665060905138))) (node (node (node (lf 1409392645) (lf 3227907) (lf 1409392645) (lf 1409392645)) (node (lf 53328528793617) (lf 112161729380396) (lf 53328528793617) (lf 53328528793617)) (node (lf 1466523) (lf 891809493645049904) (lf 1466523) (lf 1466523)) (lf 15101255881)) (node (node (lf 1155085) (lf 3359023) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 109961632350236) (lf 1400875) (lf 1400875)) (node (lf 11953940561512800755716) (lf 639588115048153100) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 1585320401457250336)) (node (node (lf 44531361898505) (lf 3473761) (lf 44531361898505) (lf 44531361898505)) (node (lf 105015105872015) (lf 117661166649416) (lf 105015105872015) (lf 105015105872015)) (node (lf 13758980235) (lf 1153022669609173012) (lf 13758980235) (lf 13758980235)) (lf 15638241481)) (node (node (lf 954862087519248516) (lf 7379409277394614468624) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 134702859460757) (lf 1098963530759962638) (lf 134702859460757) (lf 134702859460757)) (node (lf 123709085556937) (lf 140751447654432) (lf 123709085556937) (lf 123709085556937)) (lf 139104664330421))) (node (node (node (lf 7231862348606289805445) (lf 3326217) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15369347237) (lf 112162266251316) (lf 15369347237) (lf 15369347237)) (node (lf 12953559197) (lf 891820488761327684) (lf 12953559197) (lf 12953559197)) (lf 1810635)) (node (node (lf 95118293049483) (lf 3506491) (lf 95118293049483) (lf 95118293049483)) (node (lf 59926672416805) (lf 109961766567966) (lf 59926672416805) (lf 59926672416805)) (node (lf 4899528711) (lf 7674638245168773726220) (lf 4899528711) (lf 4899528711)) (lf 1990891)) (node (node (lf 79724190736521) (lf 3244399) (lf 79724190736521) (lf 79724190736521)) (node (lf 1369129474381430800) (lf 698139315229851656) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 114912724082829) (lf 1098960780235374614) (lf 114912724082829) (lf 114912724082829)) (lf 59930162339885)) (node (node (lf 118208171532423) (lf 95667175669776) (lf 118208171532423) (lf 118208171532423)) (node (lf 30239992635415) (lf 828747553654112278) (lf 30239992635415) (lf 30239992635415)) (node (lf 16309215443) (lf 8560081973902582349860) (lf 16309215443) (lf 16309215443)) (lf 16577650871))) (node (node (node (lf 10134610055) (lf 3195157) (lf 10134610055) (lf 10134610055)) (node (lf 12282290311) (lf 138551351017536) (lf 12282290311) (lf 12282290311)) (node (lf 12953575599) (lf 1062963871671484496) (lf 12953575599) (lf 12953575599)) (lf 8389369933)) (node (node (lf 7527046286980976582794) (lf 3211591) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 103915728511117) (lf 105564659515436) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535120453641) (lf 6051207674188580175886) (lf 44535120453641) (lf 44535120453641)) (lf 16443613413)) (node (node (lf 1204243) (lf 3391869) (lf 1204243) (lf 1204243)) (node (lf 12282405043) (lf 698136016963354636) (lf 12282405043) (lf 12282405043)) (node (lf 8707800064226900869260) (lf 140748494503968) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1135037413527748780)) (node (node (lf 1286173) (lf 112159850332176) (lf 1286173) (lf 1286173)) (node (lf 7010591510958326464662) (lf 129752774836256) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16443482325) (lf 1153030367264423972) (lf 16443482325) (lf 16443482325)) (lf 14020088513050675347516)))) (node (node (node (node (lf 1106053) (lf 140753999085758) (lf 1106053) (lf 1106053)) (node (lf 86441664369572064459407374) (lf 105563719991326) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 516139) (lf 792724804284579878) (lf 516139) (lf 516139)) (node (lf 14430134423) (lf 9002947964452679057476) (lf 14430134423) (lf 14430134423))) (node (node (lf 13490069641) (lf 3227941) (lf 13490069641) (lf 13490069641)) (node (lf 15637880997) (lf 7527046286976412385308) (lf 15637880997) (lf 15637880997)) (node (lf 141300197728441) (lf 140753998405750) (lf 141300197728441) (lf 141300197728441)) (lf 15101321431)) (node (node (lf 711647915559436422) (lf 3473751) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 61026049777679) (lf 7527136372163099492404) (lf 61026049777679) (lf 61026049777679)) (node (lf 13490495625) (lf 1153011674090078222) (lf 13490495625) (lf 13490495625)) (lf 15638257863)) (node (node (lf 99516339626131) (lf 138548129792016) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973740181) (lf 738668406630473742) (lf 101716973740181) (lf 101716973740181)) (node (lf 12322920488879004368910) (lf 1062957271447273504) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 68727329415253))) (node (node (node (lf 4630683653) (lf 3350935) (lf 4630683653) (lf 4630683653)) (node (lf 53330676293661) (lf 138550008840236) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362575925) (lf 1071953478740197424) (lf 4362575925) (lf 4362575925)) (lf 14363033800)) (node (node (lf 24740957921293) (lf 3244337) (lf 24740957921293) (lf 24740957921293)) (node (lf 11611234443) (lf 9298113862040845713436) (lf 11611234443) (lf 11611234443)) (node (lf 125907840344261) (lf 891789696731185164) (lf 125907840344261) (lf 125907840344261)) (lf 15101305041)) (node (node (lf 18143082815497) (lf 3162467) (lf 18143082815497) (lf 18143082815497)) (node (lf 8781442908838841073806) (lf 85221278965768) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 42336231399437) (lf 7674737328758622568468) (lf 42336231399437) (lf 42336231399437)) (lf 109412288176133265261412394)) (node (node (lf 47832446984211) (lf 9297870661063897497616) (lf 47832446984211) (lf 47832446984211)) (node (lf 9002857885867424759956) (lf 747682760227078164) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123159329734856) (lf 1108015258624950304) (lf 123159329734856) (lf 123159329734856)) (lf 1135041812513849524))) (node (node (node (lf 2617319431) (lf 3490059) (lf 2617319431) (lf 2617319431)) (node (lf 125906229502117) (lf 109963377180726) (lf 125906229502117) (lf 125906229502117)) (node (lf 16980091061) (lf 1071964473856475204) (lf 16980091061) (lf 16980091061)) (lf 1826971)) (node (node (lf 95117487743109) (lf 3408193) (lf 95117487743109) (lf 95117487743109)) (node (lf 59927477723173) (lf 138549069316126) (lf 59927477723173) (lf 59927477723173)) (node (lf 118210990497927) (lf 7305793435686459179020) (lf 118210990497927) (lf 118210990497927)) (lf 7852597349)) (node (node (lf 114908697059465) (lf 3359091) (lf 114908697059465) (lf 114908697059465)) (node (lf 97318524526737) (lf 747682759421771784) (lf 97318524526737) (lf 97318524526737)) (node (lf 121510062301381) (lf 6493992586751244533782) (lf 121510062301381) (lf 121510062301381)) (lf 139104127639757)) (node (node (lf 963857191810515078) (lf 7527082309176361648144) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 93696104730989123407855638) (lf 1044920335768289302) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 46734814781461) (lf 8781478931584518651940) (lf 46734814781461) (lf 46734814781461)) (lf 7986815033))) (node (node (node (lf 13355901063) (lf 3277079) (lf 13355901063) (lf 13355901063)) (node (lf 127005875364007) (lf 116561923440716) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819292319) (lf 1062977065811017832) (lf 12819292319) (lf 12819292319)) (lf 15101305037)) (node (node (lf 25840603766799) (lf 3342663) (lf 25840603766799) (lf 25840603766799)) (node (lf 130303739076749) (lf 109962706092076) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259970569) (lf 882783596853854222) (lf 57729259970569) (lf 57729259970569)) (lf 16443547813)) (node (node (lf 3422740499) (lf 3506557) (lf 3422740499) (lf 3422740499)) (node (lf 16308953267) (lf 738675560435449868) (lf 16308953267) (lf 16308953267)) (node (lf 7449747531) (lf 1044926379994693664) (lf 7449747531) (lf 7449747531)) (lf 16040943791)) (node (node (lf 51129505521677) (lf 86871887822876) (lf 51129505521677) (lf 51129505521677)) (node (lf 9076653869361651826838) (lf 135250333057056) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16443416725) (lf 9002947946860493013028) (lf 16443416725) (lf 16443416725)) (lf 141304224719085)))) (node (node (node (node (lf 1204359) (lf 17249050849) (lf 1204359) (lf 1204359)) (node (lf 999886538786652302) (lf 123155906297886) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564861) (lf 1044926383417786406) (lf 1564861) (lf 1564861)) (node (lf 16577650887) (lf 9076861048134287851600) (lf 16577650887) (lf 16577650887))) (node (node (lf 2885804043) (lf 3162407) (lf 2885804043) (lf 2885804043)) (node (lf 15637815433) (lf 95667980976156) (lf 15637815433) (lf 15637815433)) (node (lf 1153027620231151800) (lf 639585916024897544) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 14967038111)) (node (node (lf 783713206178758790) (lf 3440987) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131403519221931) (lf 123157382692916) (lf 131403519221931) (lf 131403519221931)) (node (lf 128107132035209) (lf 1107966880112705556) (lf 128107132035209) (lf 128107132035209)) (lf 16040911015)) (node (node (lf 117108525670533) (lf 6641530507245635469328) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702322573461) (lf 792718756098211854) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436448785) (lf 1044943972181000224) (lf 5436448785) (lf 5436448785)) (lf 8389566517))) (node (node (node (lf 11074084997) (lf 3514795) (lf 11074084997) (lf 11074084997)) (node (lf 10625756967207516225552) (lf 112161863598126) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 4094074925) (lf 882806692436803640) (lf 4094074925) (lf 4094074925)) (lf 761939)) (node (node (lf 42334217805837) (lf 3359031) (lf 42334217805837) (lf 42334217805837)) (node (lf 1053937981860438154) (lf 6420241643651337650206) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1026937276964864197) (lf 1107962482066194444) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 843877)) (node (node (lf 44532435656717) (lf 3211625) (lf 44532435656717) (lf 44532435656717)) (node (lf 1450033) (lf 96767426125872) (lf 1450033) (lf 1450033)) (node (lf 44535388872717) (lf 738672804677025814) (lf 44535388872717) (lf 44535388872717)) (lf 16040943819)) (node (node (lf 10256777031044682629126) (lf 7527046280379342618640) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1499191) (lf 936833944576983060) (lf 1499191) (lf 1499191)) (node (lf 1008921229187940496) (lf 1108019656671526944) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 7986896983))) (node (node (node (lf 4764852231) (lf 3293453) (lf 4764852231) (lf 4764852231)) (node (lf 1324087980348203014) (lf 1490998) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1564735) (lf 936857584546742342) (lf 1564735) (lf 1564735)) (lf 999920077649821850)) (node (node (lf 112711552868493) (lf 3522881) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292621) (lf 7527082324569524437036) (lf 97318390292621) (lf 97318390292621)) (node (lf 126457260597382) (lf 8560181039900245147660) (lf 126457260597382) (lf 126457260597382)) (lf 7315693605)) (node (node (lf 114910844559501) (lf 3277175) (lf 114910844559501) (lf 114910844559501)) (node (lf 12953460909) (lf 891797947497889800) (lf 12953460909) (lf 12953460909)) (node (lf 121510062301325) (lf 8560027923010472411158) (lf 121510062301325) (lf 121510062301325)) (lf 139104127590573)) (node (node (lf 7896026205551422750854) (lf 7379517363785671557136) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802505339063) (lf 1107970730551590934) (lf 135802505339063) (lf 135802505339063)) (node (lf 12544308438262509879316) (lf 7674728330355460833316) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 206716105818168))) (node (node (node (lf 1188959098322862084) (lf 3473693) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11208532105) (lf 1736788) (lf 11208532105) (lf 11208532105)) (node (lf 1564831) (lf 140753058881640) (lf 1564831) (lf 1564831)) (lf 16980353237)) (node (node (lf 2080497675) (lf 3359055) (lf 2080497675) (lf 2080497675)) (node (lf 8707655931444491223180) (lf 9298077842039919706156) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128106595147973) (lf 1107963581577822222) (lf 128106595147973) (lf 128106595147973)) (lf 7449944167)) (node (node (lf 12013723795) (lf 86871082516496) (lf 12013723795) (lf 12013723795)) (node (lf 31339638579237) (lf 882790748511567884) (lf 31339638579237) (lf 31339638579237)) (node (lf 7449862225) (lf 891809487940616224) (lf 7449862225) (lf 7449862225)) (lf 7986913395)) (node (node (lf 121506572181645) (lf 100066027552796) (lf 121506572181645) (lf 121506572181645)) (node (lf 3825655861) (lf 792723704772952100) (lf 3825655861) (lf 3825655861)) (node (lf 9003002017000365523092) (lf 7674737338654227218470) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1153060609204256988)))) (node (node (node (node (lf 872488965) (lf 3162371) (lf 872488965) (lf 872488965)) (node (lf 18144022470673) (lf 98967589650476) (lf 18144022470673) (lf 18144022470673)) (node (lf 1564851) (lf 1107976778201088038) (lf 1564851) (lf 1564851)) (node (lf 135804116066455) (lf 1153055660864077932) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 13624254603) (lf 3309863) (lf 13624254603) (lf 13624254603)) (node (lf 1044931881714614408) (lf 100066027552796) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1613893) (lf 140746615422984) (lf 1613893) (lf 1613893)) (lf 53332555735073)) (node (node (lf 26939175854093) (lf 3318163) (lf 26939175854093) (lf 26939175854093)) (node (lf 131403519221903) (lf 109964048269376) (lf 131403519221903) (lf 131403519221903)) (node (lf 630859) (lf 8560027921910960783380) (lf 630859) (lf 630859)) (lf 9076870068535266164902)) (node (node (lf 954848892909928580) (lf 9297861653864642740240) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 134702591025317) (lf 936833944174329870) (lf 134702591025317) (lf 134702591025317)) (node (lf 53331750395977) (lf 1062963868517138464) (lf 53331750395977) (lf 53331750395977)) (lf 139104664576181))) (node (node (node (lf 13221601413) (lf 3211529) (lf 13221601413) (lf 13221601413)) (node (lf 1315106069726666756) (lf 138550143057966) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 8389107757) (lf 1062950677531951160) (lf 8389107757) (lf 8389107757)) (lf 680011)) (node (node (lf 81000834017453136398098436) (lf 3277113) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 24741897609229) (lf 95668115193886) (lf 24741897609229) (lf 24741897609229)) (node (lf 1026937276964839556) (lf 8560027917512914272268) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1925349)) (node (node (lf 44533509398537) (lf 3359083) (lf 44533509398537) (lf 44533509398537)) (node (lf 35737416605713) (lf 130852286586990) (lf 35737416605713) (lf 35737416605713)) (node (lf 100344237589254090412032012) (lf 882787994900365334) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1941613)) (node (node (lf 100615985488019) (lf 6715398548333900709904) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638441930775) (lf 85222217744406) (lf 34638441930775) (lf 34638441930775)) (node (lf 12470512451469814947858) (lf 7674593222366639472676) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 16577880279))) (node (node (node (lf 9597689991) (lf 3375377) (lf 9597689991) (lf 9597689991)) (node (lf 10847144912193109417990) (lf 116561118134336) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 4228309039) (lf 1098987171132375110) (lf 4228309039) (lf 4228309039)) (lf 6510321693)) (node (node (lf 112711552966797) (lf 3227973) (lf 112711552966797) (lf 112711552966797)) (node (lf 130303739125901) (lf 9297969755648862617644) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535120453701) (lf 9076734909961325903884) (lf 44535120453701) (lf 44535120453701)) (lf 15906709733)) (node (node (lf 7674638247921714299016) (lf 3449251) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 864788446912544912) (lf 1071941932593037320) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 130305886822541) (lf 891802890870751264) (lf 130305886822541) (lf 130305886822541)) (lf 1135037413930598572)) (node (node (lf 1286299) (lf 105562780467216) (lf 1286299) (lf 1286299)) (node (lf 135801968418983) (lf 107762541953056) (lf 135801968418983) (lf 135801968418983)) (node (lf 14295916693) (lf 8707755005684329529380) (lf 14295916693) (lf 14295916693)) (lf 1007731))) (node (node (node (lf 1188989885118226438) (lf 3408159) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 15637815463) (lf 138552827412566) (lf 15637815463) (lf 15637815463)) (node (lf 96716463925156082222497824) (lf 1108015261108060268) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 16980353181)) (node (node (lf 87420906365067) (lf 3539279) (lf 87420906365067) (lf 87420906365067)) (node (lf 1433647) (lf 98967723868206) (lf 1433647) (lf 1433647)) (node (lf 114912455614601) (lf 6789140487533087719438) (lf 114912455614601) (lf 114912455614601)) (lf 7986864231)) (node (node (lf 29139004465171) (lf 100065222246416) (lf 29139004465171) (lf 29139004465171)) (node (lf 64325255864357) (lf 1062934733606715404) (lf 64325255864357) (lf 64325255864357)) (node (lf 7449862215) (lf 140749299908640) (lf 7449862215) (lf 7449862215)) (lf 16443662515)) (node (node (lf 990895282651873420) (lf 117658213859356) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115288719541) (lf 936838887815544859) (lf 106115288719541) (lf 106115288719541)) (node (lf 65426780905495) (lf 8560172052492199690288) (lf 65426780905495) (lf 65426780905495)) (lf 1139544861982818492))))) (node (node (node (node (node (lf 90119) (lf 17248936127) (lf 90119) (lf 90119)) (node (lf 86441664234464075638292494) (lf 95668115193886) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 516157) (lf 1071946881670430756) (lf 516157) (lf 516157)) (node (lf 12618104422856248573974) (lf 9076861030542101807152) (lf 12618104422856248573974) (lf 12618104422856248573974))) (node (node (lf 9731907717) (lf 3244321) (lf 9731907717) (lf 9731907717)) (node (lf 11879620745) (lf 6420241642551826022428) (lf 11879620745) (lf 11879620745)) (node (lf 11806208974138999439392) (lf 140753461534830) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 778327)) (node (node (lf 96217938911371) (lf 3539285) (lf 96217938911371) (lf 96217938911371)) (node (lf 61026184060943) (lf 109962840309806) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107132035269) (lf 8781388847497343172622) (lf 128107132035269) (lf 128107132035269)) (lf 6912794663)) (node (node (lf 10182836931262867980292) (lf 117657408552976) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 93091568025198314593337364) (lf 698139315632504846) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12322920481182422974478) (lf 140749836845088) (lf 12322920481182422974478) (lf 12322920481182422974478)) (lf 2007157))) (node (node (node (lf 2483134469) (lf 3252619) (lf 2483134469) (lf 2483134469)) (node (lf 53330676293663) (lf 116559775957036) (lf 53330676293663) (lf 53330676293663)) (node (lf 1400987) (lf 936845489918836784) (lf 1400987) (lf 1400987)) (lf 15101239497)) (node (node (lf 24740957888523) (lf 3457327) (lf 24740957888523) (lf 24740957888523)) (node (lf 3154485291) (lf 7822338307344378200092) (lf 3154485291) (lf 3154485291)) (node (lf 11953940565910847266820) (lf 738667307118886924) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 1585320401323032608)) (node (node (lf 26940249612303) (lf 3490145) (lf 26940249612303) (lf 26940249612303)) (node (lf 131403384938639) (lf 117661435084876) (lf 131403384938639) (lf 131403384938639)) (node (lf 128656552321162) (lf 7305793440084505690132) (lf 128656552321162) (lf 128656552321162)) (lf 128108541542600)) (node (node (lf 1237015) (lf 7526983229984559317008) (lf 1237015) (lf 1237015)) (node (lf 134702322458773) (lf 1107970730014720014) (lf 134702322458773) (lf 134702322458773)) (node (lf 114912724066449) (lf 1071984262045827104) (lf 114912724066449) (lf 114912724066449)) (lf 134705544077493))) (node (node (node (lf 1105927) (lf 3358987) (lf 1105927) (lf 1105927)) (node (lf 12148056197) (lf 1474612) (lf 12148056197) (lf 12148056197)) (node (lf 16980123837) (lf 936856485035114564) (lf 16980123837) (lf 16980123837)) (lf 1810587)) (node (node (lf 112710479093899) (lf 3522875) (lf 112710479093899) (lf 112710479093899)) (node (lf 33538393350157) (lf 112160789856286) (lf 33538393350157) (lf 33538393350157)) (node (lf 6912925767) (lf 8560081960708442816524) (lf 6912925767) (lf 6912925767)) (lf 133056612319460)) (node (node (lf 97316511015053) (lf 3285391) (lf 97316511015053) (lf 97316511015053)) (node (lf 1369129474381414416) (lf 698140414741495816) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 130305886871749) (lf 1107967979624333334) (lf 130305886871749) (lf 130305886871749)) (lf 68726792233005)) (node (node (lf 118209782210711) (lf 9297942718657935556624) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638307581975) (lf 882790749182656534) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430134419) (lf 7305739405685070168100) (lf 14430134419) (lf 14430134419)) (lf 1112522164304265398))) (node (node (node (lf 11208351879) (lf 3277077) (lf 11208351879) (lf 11208351879)) (node (lf 15503646887) (lf 112163608428616) (lf 15503646887) (lf 15503646887)) (node (lf 12953575583) (lf 1071971070926241872) (lf 12953575583) (lf 12953575583)) (lf 6241755165)) (node (node (lf 7527046286980775231620) (lf 3227975) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130304812916909) (lf 9298023798844391161900) (lf 130304812916909) (lf 130304812916909)) (node (lf 57729259986953) (lf 738668406630514702) (lf 57729259986953) (lf 57729259986953)) (lf 15906676933)) (node (node (lf 1543675923) (lf 3416479) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 698139315498287116) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898132620) (lf 882796790993436704) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1957999)) (node (node (lf 18143888187405) (lf 116557896908816) (lf 18143888187405) (lf 18143888187405)) (node (lf 9076653869361651925158) (lf 130852286480416) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832803989) (lf 8560226089090658467876) (lf 14832803989) (lf 14832803989)) (lf 14020088513050675216444)))) (node (node (node (node (lf 1138821) (lf 140753998954686) (lf 1138821) (lf 1138821)) (node (lf 105014031999119) (lf 109961766567966) (lf 105014031999119) (lf 105014031999119)) (node (lf 1007679) (lf 882796796832153638) (lf 1007679) (lf 1007679)) (node (lf 14967038151) (lf 9003074065242245660740) (lf 14967038151) (lf 14967038151))) (node (node (lf 900799099506311300) (lf 3260709) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 15637717129) (lf 94568469331996) (lf 15637717129) (lf 15637717129)) (node (lf 141300197695665) (lf 630578716770140168) (lf 141300197695665) (lf 141300197695665)) (lf 1843423)) (node (node (lf 783705509597364358) (lf 3490135) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 91276186993368266130636814) (lf 105565196386356) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128106595131529) (lf 1153018271159943182) (lf 128106595131529) (lf 128106595131529)) (lf 15638257831)) (node (node (lf 117108525670547) (lf 5829873768000938803216) (lf 117108525670547) (lf 117108525670547)) (node (lf 134702591025331) (lf 738675560569667598) (lf 134702591025331) (lf 134702591025331)) (node (lf 1712209) (lf 1107993268392067104) (lf 1712209) (lf 1712209)) (lf 68727329415221))) (node (node (node (lf 4630814725) (lf 3416479) (lf 4630814725) (lf 4630814725)) (node (lf 53330676293649) (lf 100067235512366) (lf 53330676293649) (lf 53330676293649)) (node (lf 4362575917) (lf 1098975076504469552) (lf 4362575917) (lf 4362575917)) (lf 15034138824)) (node (node (lf 42333143965709) (lf 3309873) (lf 42333143965709) (lf 42333143965709)) (node (lf 15772000427) (lf 117658213859356) (lf 15772000427) (lf 15772000427)) (node (lf 112713432342661) (lf 936825693675978764) (lf 112713432342661) (lf 112713432342661)) (lf 17248821469)) (node (node (lf 26939175837705) (lf 3195235) (lf 26939175837705) (lf 26939175837705)) (node (lf 8781505959783715651726) (lf 85221547401228) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928551710733) (lf 8560181044298291658772) (lf 59928551710733) (lf 59928551710733)) (lf 16040960235)) (node (node (lf 47830836371463) (lf 6420241635954756255760) (lf 47830836371463) (lf 47830836371463)) (node (lf 9002839869819446395028) (lf 792718756500865044) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 114912656949392) (lf 140753326932000) (lf 114912656949392) (lf 114912656949392)) (lf 1103514964915290292))) (node (node (node (lf 4764803079) (lf 3522827) (lf 4764803079) (lf 4764803079)) (node (lf 125905692565637) (lf 112162400469046) (lf 125905692565637) (lf 125905692565637)) (node (lf 12684992669) (lf 1098986071620747332) (lf 12684992669) (lf 12684992669)) (lf 1728715)) (node (node (lf 112709673787525) (lf 3440961) (lf 112709673787525) (lf 112709673787525)) (node (lf 59926403915789) (lf 6641611587432091074604) (lf 59926403915789) (lf 59926403915789)) (node (lf 127008023044231) (lf 7674728317161321299980) (lf 127008023044231) (lf 127008023044231)) (lf 7047258181)) (node (node (lf 114910844559503) (lf 3424627) (lf 114910844559503) (lf 114910844559503)) (node (lf 12953460911) (lf 792718755695558664) (lf 12953460911) (lf 12953460911)) (node (lf 130306155323589) (lf 6789140491931134230550) (lf 130306155323589) (lf 130306155323589)) (lf 139104127639725)) (node (node (lf 963870386419851410) (lf 7822230214356251344912) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 101717107957911) (lf 1062934734277804054) (lf 101717107957911) (lf 101717107957911)) (node (lf 51132995510293) (lf 9076626836764408348708) (lf 51132995510293) (lf 51132995510293)) (lf 7852597305))) (node (node (node (lf 13356032135) (lf 3375389) (lf 13356032135) (lf 13356032135)) (node (lf 1035927981531652230) (lf 117661435084876) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1564855) (lf 1071984265065775208) (lf 1564855) (lf 1564855)) (lf 16980386013)) (node (node (lf 2080514063) (lf 3391821) (lf 2080514063) (lf 2080514063)) (node (lf 130304812884109) (lf 7822338316140471222316) (lf 130304812884109) (lf 130304812884109)) (node (lf 57729796874249) (lf 891790796242812942) (lf 57729796874249) (lf 57729796874249)) (lf 15369543845)) (node (node (lf 10134659219) (lf 3539325) (lf 10134659219) (lf 10134659219)) (node (lf 16308920467) (lf 747682759690207244) (lf 16308920467) (lf 16308920467)) (node (lf 6376005703) (lf 1107976775717404704) (lf 6376005703) (lf 6376005703)) (lf 16040911023)) (node (node (lf 85837127663781805736280084) (lf 94568469331996) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9076653868811560468630) (lf 135248185573408) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510330671253) (lf 9076734923155465437220) (lf 121510330671253) (lf 121510330671253)) (lf 141304224719069)))) (node (node (node (node (lf 1204363) (lf 17249050817) (lf 1204363) (lf 1204363)) (node (lf 999903581552459926) (lf 1294366) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1548467) (lf 1062940781927301158) (lf 1548467) (lf 1548467)) (node (lf 14430036119) (lf 9076861061328427384936) (lf 14430036119) (lf 14430036119))) (node (node (lf 80396297311661228071944203) (lf 3211559) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 15637880969) (lf 7822230220953321111580) (lf 15637880969) (lf 15637880969)) (node (lf 1153027620231151792) (lf 792708304429383688) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 1826975)) (node (node (lf 1187857) (lf 3473755) (lf 1187857) (lf 1187857)) (node (lf 97318524477583) (lf 138550545711156) (lf 97318524477583) (lf 97318524477583)) (node (lf 15638012041) (lf 140747420729364) (lf 15638012041) (lf 15638012041)) (lf 16577781959)) (node (node (lf 117110136348821) (lf 6715317483540607893520) (lf 117110136348821) (lf 117110136348821)) (node (lf 103916265447589) (lf 828747553117241358) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510223433) (lf 1107994367903711264) (lf 6510223433) (lf 6510223433)) (lf 7852433461))) (node (node (node (lf 13221568645) (lf 3547567) (lf 13221568645) (lf 13221568645)) (node (lf 1351717) (lf 116559910174766) (lf 1351717) (lf 1351717)) (node (lf 4094074909) (lf 891813891691561016) (lf 4094074909) (lf 4094074909)) (lf 761883)) (node (node (lf 80999653353768227677749252) (lf 3424567) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 7527046288075924013086) (lf 1417261) (lf 1417261)) (node (lf 954875284611965060) (lf 140746883858444) (lf 954875284611965060) (lf 954875284611965060)) (lf 876647)) (node (node (lf 44533509398541) (lf 3260777) (lf 44533509398541) (lf 44533509398541)) (node (lf 35737416622125) (lf 107762542403652) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928820162573) (lf 747680004065984534) (lf 59928820162573) (lf 59928820162573)) (lf 16040943787)) (node (node (lf 10256777044238822162438) (lf 7822194185559232315408) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 31339772796967) (lf 1044920335634071572) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728595) (lf 140753863868448) (lf 1728595) (lf 1728595)) (lf 7986667575))) (node (node (node (lf 2617434119) (lf 3326221) (lf 2617434119) (lf 2617434119)) (node (lf 1324114369164197927) (lf 138550679928886) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 4362592311) (lf 1044943975603830854) (lf 4362592311) (lf 4362592311)) (lf 6510321749)) (node (node (lf 95118293049477) (lf 3547567) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577771) (lf 7822230229749414133804) (lf 130304007577771) (lf 130304007577771)) (node (lf 1035945575462789254) (lf 9002902897670079692812) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 7852564549)) (node (node (lf 114910844559497) (lf 3375481) (lf 114910844559497) (lf 114910844559497)) (node (lf 11879686289) (lf 936833943771676680) (lf 11879686289) (lf 11879686289)) (node (lf 130306155323533) (lf 9076536757075279380502) (lf 130306155323533) (lf 130306155323533)) (lf 130307497500845)) (node (node (lf 1269787) (lf 7527091316375616405520) (lf 1269787) (lf 1269787)) (node (lf 101717107859607) (lf 90170355646496) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544308438262509764628) (lf 8560172045895129923620) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 1693418338862825528))) (node (node (node (lf 9740205138888510980100) (lf 3490077) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15637733541) (lf 138552693194836) (lf 15637733541) (lf 15637733541)) (node (lf 1581121) (lf 1071986464089030764) (lf 1581121) (lf 1581121)) (lf 14832803997)) (node (node (lf 3154239499) (lf 3408207) (lf 3154239499) (lf 3154239499)) (node (lf 8707709976289488486540) (lf 116559775957036) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 110514274869385) (lf 140747018076174) (lf 110514274869385) (lf 110514274869385)) (lf 7986815079)) (node (node (lf 14161207443) (lf 94567664025616) (lf 14161207443) (lf 14161207443)) (node (lf 29140480991253) (lf 891797947766325260) (lf 29140480991253) (lf 29140480991253)) (node (lf 7449747471) (lf 936845484885409824) (lf 7449747471) (lf 7449747471)) (lf 111830139851395719213236274)) (node (node (lf 846763051944411276) (lf 105563585773596) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362543159) (lf 828752501791981604) (lf 4362543159) (lf 4362543159)) (node (lf 1761367) (lf 8560181054193896308774) (lf 1761367) (lf 1761367)) (lf 1153060609204256956)))) (node (node (node (node (lf 1409359877) (lf 3187075) (lf 1409359877) (lf 1409359877)) (node (lf 35736342749213) (lf 100067101294636) (lf 35736342749213) (lf 35736342749213)) (node (lf 1564843) (lf 140748629696550) (lf 1564843) (lf 1564843)) (node (lf 9076798001593970114710) (lf 1153056760375722092) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 11476787339) (lf 3326247) (lf 11476787339) (lf 11476787339)) (node (lf 1044936279761125512) (lf 105563585773596) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 46734412161093) (lf 7674584199774221926408) (lf 46734412161093) (lf 46734412161093)) (lf 1585320401457348688)) (node (node (lf 44531361898509) (lf 3375457) (lf 44531361898509) (lf 44531361898509)) (node (lf 96218744414351) (lf 116561118134336) (lf 96218744414351) (lf 96218744414351)) (node (lf 876619) (lf 7674593213570546450452) (lf 876619) (lf 876619)) (lf 1908841)) (node (node (lf 954862087519248530) (lf 6420178585559972954128) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 134702591025301) (lf 1044920335231418382) (lf 134702591025301) (lf 134702591025301)) (node (lf 53331750395921) (lf 1071971067906097184) (lf 53331750395921) (lf 53331750395921)) (lf 134706483601589))) (node (node (node (lf 11074183301) (lf 3227913) (lf 11074183301) (lf 11074183301)) (node (lf 1315106070263537668) (lf 100067638165556) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 8389107741) (lf 1071957876786708536) (lf 8389107741) (lf 8389107741)) (lf 104576584825608356753915930)) (node (node (lf 86321394720907) (lf 3309881) (lf 86321394720907) (lf 86321394720907)) (node (lf 59926403964965) (lf 98966650126366) (lf 59926403964965) (lf 59926403964965)) (node (lf 1630279) (lf 7674593209172499939340) (lf 1630279) (lf 1630279)) (lf 1990885)) (node (node (lf 44533509529617) (lf 3195245) (lf 44533509529617) (lf 44533509529617)) (node (lf 11215908654132681342992) (lf 135250333098102) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 100344827939109294114947084) (lf 891795194289324054) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 68726792478797)) (node (node (lf 118208171532435) (lf 7084333429808762830864) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772698647) (lf 738675561106538518) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430150867) (lf 8560036937906308562980) (lf 14430150867) (lf 14430150867)) (lf 16577880247))) (node (node (node (lf 10134560903) (lf 3408145) (lf 10134560903) (lf 10134560903)) (node (lf 12282355879) (lf 117660629778496) (lf 12282355879) (lf 12282355879)) (node (lf 4228309023) (lf 1107994370387132486) (lf 4228309023) (lf 4228309023)) (lf 6241820749)) (node (node (lf 6346382602072256233604) (lf 3293509) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915728511141) (lf 7527091331768779194412) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729259987013) (lf 9076861010750892507148) (lf 57729259987013) (lf 57729259987013)) (lf 16443580645)) (node (node (lf 936845489248256140) (lf 3187075) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1466419) (lf 1098963530357309448) (lf 1466419) (lf 1466419)) (node (lf 130306960629901) (lf 936838887815544864) (lf 130306960629901) (lf 130306960629901)) (lf 1067481769849749676)) (node (node (lf 1302683) (lf 7527172381168909221904) (lf 1302683) (lf 1302683)) (node (lf 135801968418967) (lf 108862053597216) (lf 135801968418967) (lf 135801968418967)) (node (lf 134704470319301) (lf 8781541981979301953572) (lf 134704470319301) (lf 134704470319301)) (lf 1007723))) (node (node (node (lf 1188989885118226436) (lf 3440927) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 12416508041) (lf 1835104) (lf 12416508041) (lf 12416508041)) (node (lf 11806208975238779568176) (lf 1108015258960576620) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 9298167940976408625308)) (node (node (lf 96216999387275) (lf 3211601) (lf 96216999387275) (lf 96216999387275)) (node (lf 26941189349415) (lf 7379517380278345973806) (lf 26941189349415) (lf 26941189349415)) (node (lf 15638012103) (lf 7231862345302922264590) (lf 15638012103) (lf 15638012103)) (lf 7449927751)) (node (node (lf 46731190509587) (lf 105562780467216) (lf 46731190509587) (lf 46731190509587)) (node (lf 64325255864341) (lf 1071941932861472780) (lf 64325255864341) (lf 64325255864341)) (node (lf 6375923727) (lf 891813885987192864) (lf 6375923727) (lf 6375923727)) (lf 16577880275)) (node (node (lf 8117414155484147122316) (lf 123155772080156) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12416639157) (lf 936838892849070116) (lf 12416639157) (lf 12416639157)) (node (lf 12618104422856248672326) (lf 8560181059691454447664) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 17249001711))))) (node (node (node (node (node (lf 155659) (lf 16040845503) (lf 155659) (lf 155659)) (node (lf 86441664369572614550798358) (lf 98966650126366) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 499763) (lf 1098968479434702884) (lf 499763) (lf 499763)) (node (lf 14430134471) (lf 9076861034940148318264) (lf 14430134471) (lf 14430134471))) (node (node (lf 110510650499205) (lf 3178789) (lf 110510650499205) (lf 110510650499205)) (node (lf 15637815461) (lf 6641602571436743295004) (lf 15637815461) (lf 15637815461)) (node (lf 141300197744825) (lf 1108019659154571380) (lf 141300197744825) (lf 141300197744825)) (lf 6376054815)) (node (node (lf 96217938911367) (lf 3359063) (lf 96217938911367) (lf 96217938911367)) (node (lf 25841409253391) (lf 112161863598126) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912455598217) (lf 9002749776382260445198) (lf 114912455598217) (lf 114912455598217)) (lf 16040927463)) (node (node (lf 10182981059645083369476) (lf 123154966773776) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 93091568025198314593222676) (lf 698140415144149006) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12322920488879407054862) (lf 936856480001851424) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 8389566579))) (node (node (node (lf 4630618117) (lf 3260675) (lf 4630618117) (lf 4630618117)) (node (lf 35736342732817) (lf 117659287601196) (lf 35736342732817) (lf 35736342732817)) (node (lf 855787295240175770) (lf 1044931880975925296) (lf 855787295240175770) (lf 855787295240175770)) (lf 123159665344712)) (node (node (lf 42333143932939) (lf 3178801) (lf 42333143932939) (lf 42333143932939)) (node (lf 3154468875) (lf 112160655638556) (lf 3154468875) (lf 3154468875)) (node (lf 11953940565911115702276) (lf 792710503452639244) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 15101321425)) (node (node (lf 44532435656719) (lf 3514795) (lf 44532435656719) (lf 44532435656719)) (node (lf 7010555477762724118670) (lf 123158993305676) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1679437) (lf 7674728321559367811092) (lf 1679437) (lf 1679437)) (lf 1925227)) (node (node (lf 30238650327059) (lf 7822131135164449013776) (lf 30238650327059) (lf 30238650327059)) (node (lf 6936804533563976614036) (lf 85222083526676) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709085556881) (lf 1108013059601661984) (lf 123709085556881) (lf 123709085556881)) (lf 1135041812513980628))) (node (node (node (lf 1006706695) (lf 3440907) (lf 1006706695) (lf 1006706695)) (node (lf 15369412773) (lf 138550545711156) (lf 15369412773) (lf 15369412773)) (node (lf 12685058221) (lf 1044942876092203076) (lf 12685058221) (lf 12685058221)) (lf 1827027)) (node (node (lf 112711552835723) (lf 3350935) (lf 112711552835723) (lf 112711552835723)) (node (lf 59926672416781) (lf 116558836432926) (lf 59926672416781) (lf 59926672416781)) (node (lf 5839052807) (lf 9076590794773249785868) (lf 5839052807) (lf 5839052807)) (lf 1876069)) (node (node (lf 114908697059469) (lf 3342703) (lf 114908697059469) (lf 114908697059469)) (node (lf 11879702701) (lf 85221278220296) (lf 11879702701) (lf 11879702701)) (node (lf 112713566560397) (lf 140747554947094) (lf 112713566560397) (lf 112713566560397)) (lf 13429788191944845590572)) (node (node (lf 118209782145159) (lf 6715425569931664982032) (lf 118209782145159) (lf 118209782145159)) (node (lf 65424633159703) (lf 891797948437413910) (lf 65424633159703) (lf 65424633159703)) (node (lf 1089988771796639890) (lf 7674674287159932289060) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 7986913385))) (node (node (node (lf 13355835527) (lf 3326229) (lf 13355835527) (lf 13355835527)) (node (lf 15503515783) (lf 1638472) (lf 15503515783) (lf 15503515783)) (node (lf 1581247) (lf 1107999867945271376) (lf 1581247) (lf 1581247)) (lf 8389369885)) (node (node (lf 7527046286980976582788) (lf 3260743) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 130304007577741) (lf 7527172396562072010796) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729796874309) (lf 792711602964267022) (lf 57729796874309) (lf 57729796874309)) (lf 15906676901)) (node (node (lf 3422724115) (lf 3441021) (lf 3422724115) (lf 3422724115)) (node (lf 16308936883) (lf 698140415009931276) (lf 16308936883) (lf 16308936883)) (node (lf 8707854107422429315212) (lf 891803990382395424) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7449960495)) (node (node (lf 51129505521685) (lf 123154966773776) (lf 51129505521685) (lf 51129505521685)) (node (lf 9076653869361651925142) (lf 134150821412896) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443416773) (lf 8707800041680603316260) (lf 16443416773) (lf 16443416773)) (lf 14020088513050138345532)))) (node (node (node (node (lf 1204357) (lf 140753462083774) (lf 1204357) (lf 1204357)) (node (lf 122606218043535) (lf 112160789856286) (lf 122606218043535) (lf 122606218043535)) (node (lf 417835) (lf 891803996086911014) (lf 417835) (lf 417835)) (node (lf 16577716439) (lf 9076861041537218084932) (lf 16577716439) (lf 16577716439))) (node (node (lf 1138699) (lf 3309861) (lf 1138699) (lf 1138699)) (node (lf 12416589961) (lf 9297933718055750565916) (lf 12416589961) (lf 12416589961)) (node (lf 869299194305118384) (lf 6493884492663606050824) (lf 869299194305118384) (lf 869299194305118384)) (lf 15101321375)) (node (node (lf 783713206245908618) (lf 3359067) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 91277957943850287122169870) (lf 7527172400960118521908) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15638077641) (lf 1153035863346249742) (lf 15638077641) (lf 15638077641)) (lf 16577847527)) (node (node (lf 117110136283283) (lf 6346382602065745772560) (lf 117110136283283) (lf 117110136283283)) (node (lf 99517816152213) (lf 738668412469018638) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436448841) (lf 140750642249760) (lf 5436448841) (lf 5436448841)) (lf 64329148440629))) (node (node (node (lf 9463472261) (lf 3449251) (lf 9463472261) (lf 9463472261)) (node (lf 10625612834976808796176) (lf 105564793733166) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4362575901) (lf 1107982275759226928) (lf 4362575901) (lf 4362575901)) (lf 15034122440)) (node (node (lf 42334217707533) (lf 3391797) (lf 42334217707533) (lf 42334217707533)) (node (lf 11745452171) (lf 123155772080156) (lf 11745452171) (lf 11745452171)) (node (lf 117111478853765) (lf 1044912086343483404) (lf 117111478853765) (lf 117111478853765)) (lf 17248821457)) (node (node (lf 44531361882121) (lf 3309923) (lf 44531361882121) (lf 44531361882121)) (node (lf 8781505959783715618958) (lf 85221681618958) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 51132727140421) (lf 8560226080294565445652) (lf 51132727140421) (lf 51132727140421)) (lf 15906726091)) (node (node (lf 47832447049751) (lf 6641602564839673528336) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857884217955877012) (lf 882790749048438804) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123159329734800) (lf 1108016358136594464) (lf 123159329734800) (lf 123159329734800)) (lf 1135041811574325428))) (node (node (node (lf 1543626759) (lf 3195149) (lf 1543626759) (lf 1543626759)) (node (lf 1026919682631049348) (lf 116560447045686) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 16980091053) (lf 1107993270875504708) (lf 16980091053) (lf 16980091053)) (lf 1728667)) (node (node (lf 95118293082253) (lf 3473729) (lf 95118293082253) (lf 95118293082253)) (node (lf 90673421238059478307651596) (lf 7527055302971760164908) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 126458200129735) (lf 8560172032700990390284) (lf 126458200129735) (lf 126458200129735)) (lf 7047258149)) (node (node (lf 97316510998665) (lf 3539315) (lf 97316510998665) (lf 97316510998665)) (node (lf 11879702673) (lf 828747552714588168) (lf 11879702673) (lf 11879702673)) (node (lf 114912724033677) (lf 7305649325995941199894) (lf 114912724033677) (lf 114912724033677)) (lf 130307900154029)) (node (node (lf 963870385950048390) (lf 98965710602256) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135802102669491) (lf 1071941933532561430) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327135043605) (lf 1153022670682914852) (lf 64327135043605) (lf 64327135043605)) (lf 206716105818216))) (node (node (node (lf 7305658333200028598407) (lf 3391773) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11879637157) (lf 1671244) (lf 11879637157) (lf 11879637157)) (node (lf 12819226783) (lf 1099005862830047336) (lf 12819226783) (lf 12819226783)) (lf 15101304989)) (node (node (lf 3154255887) (lf 3457357) (lf 3154255887) (lf 3154255887)) (node (lf 6936768500368374268044) (lf 8265060173910305767468) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912455614661) (lf 936826793187606542) (lf 114912455614661) (lf 114912455614661)) (lf 9003074085041038983332)) (node (node (lf 12013707411) (lf 3383707) (lf 12013707411) (lf 12013707411)) (node (lf 1089971177462849682) (lf 792718755963994124) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 7449747527) (lf 140748628738080) (lf 7449747527) (lf 7449747527)) (lf 131407344877742)) (node (node (lf 85837127663781805736280076) (lf 95667980976156) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1515577) (lf 17181138976) (lf 1515577) (lf 1515577)) (node (lf 134705007206549) (lf 1153035864822644772) (lf 134705007206549) (lf 134705007206549)) (lf 141304224719037)))) (node (node (node (node (lf 80273610948740) (lf 17248821441) (lf 80273610948740) (lf 80273610948740)) (node (lf 999903581552459918) (lf 138549069316126) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1548459) (lf 1071947981182058534) (lf 1548459) (lf 1548459)) (node (lf 16577650839) (lf 9076870070726705397868) (lf 16577650839) (lf 16577650839))) (node (node (lf 9597722763) (lf 3227943) (lf 9597722763) (lf 9597722763)) (node (lf 828759099600830600) (lf 98966515908636) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1153027620231119024) (lf 936823494652723208) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1843297)) (node (node (lf 9346855575561) (lf 3490139) (lf 9346855575561) (lf 9346855575561)) (node (lf 131403519221927) (lf 109963377180726) (lf 131403519221927) (lf 131403519221927)) (node (lf 8560226109437932765320) (lf 7305649324896429572116) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16577781927)) (node (node (lf 117110136283269) (lf 7379400270195359711248) (lf 117110136283269) (lf 117110136283269)) (node (lf 103916265447573) (lf 882790748645785614) (lf 103916265447573) (lf 103916265447573)) (node (lf 5436416017) (lf 140750776483872) (lf 5436416017) (lf 5436416017)) (lf 68727329169461))) (node (node (node (lf 10000375941) (lf 3383707) (lf 10000375941) (lf 10000375941)) (node (lf 1315079681447600132) (lf 117659421818926) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 8389107765) (lf 936849887965347896) (lf 8389107765) (lf 8389107765)) (lf 778323)) (node (node (lf 81000833945388945089052676) (lf 3506487) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131685) (lf 94568603549726) (lf 26941055131685) (lf 26941055131685)) (node (lf 1026932878649892996) (lf 7305649320498383061004) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 1594336947366314084)) (node (node (lf 26940249612297) (lf 3309929) (lf 26940249612297) (lf 26940249612297)) (node (lf 26941189365777) (lf 127553751703656) (lf 26941189365777) (lf 26941189365777)) (node (lf 59928551661581) (lf 792716001010778134) (lf 59928551661581) (lf 59928551661581)) (lf 15772246187)) (node (node (lf 10256777044239291965446) (lf 94567664025616) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 31339772796951) (lf 1062934734143586324) (lf 31339772796951) (lf 31339772796951)) (node (lf 5839167571) (lf 140753998102560) (lf 5839167571) (lf 5839167571)) (lf 65428660084791))) (node (node (node (lf 4764917767) (lf 3162383) (lf 4764917767) (lf 4764917767)) (node (lf 1324114368627269638) (lf 109964048269376) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 4362592303) (lf 1062958374113345606) (lf 4362592303) (lf 4362592303)) (lf 6510321741)) (node (node (lf 112710479093893) (lf 3178821) (lf 112710479093893) (lf 112710479093893)) (node (lf 95119232770189) (lf 8264952087519248678956) (lf 95119232770189) (lf 95119232770189)) (node (lf 126458200121478) (lf 8560226075896518934540) (lf 126458200121478) (lf 126458200121478)) (lf 7852564517)) (node (node (lf 792713258540826760) (lf 3408249) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 106114751766673) (lf 1044920334828765192) (lf 106114751766673) (lf 106114751766673)) (node (lf 130306960629957) (lf 9076861016248450646038) (lf 130306960629957) (lf 130306960629957)) (lf 139104127393965)) (node (node (lf 237595) (lf 7379562399781945344016) (lf 237595) (lf 237595)) (node (lf 135802102669479) (lf 91269867290656) (lf 135802102669479) (lf 135802102669479)) (node (lf 14295916741) (lf 7674737337554715590692) (lf 14295916741) (lf 14295916741)) (lf 206715971502136))) (node (node (node (lf 9740205138888510980100) (lf 3522845) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416589991) (lf 123159664394326) (lf 12416589991) (lf 12416589991)) (node (lf 35738221944865) (lf 1099008061853302892) (lf 35738221944865) (lf 35738221944865)) (lf 16980353229)) (node (node (lf 3154370575) (lf 3440975) (lf 3154370575) (lf 3154370575)) (node (lf 8707709974640019669132) (lf 123156845821996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027399367) (lf 6125057700878335901710) (lf 14027399367) (lf 14027399367)) (lf 7047274567)) (node (node (lf 7748434236364146507923) (lf 95667175669776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538930286629) (lf 936833944040112140) (lf 33538930286629) (lf 33538930286629)) (node (lf 7449698375) (lf 1044931877552914464) (lf 7449698375) (lf 7449698375)) (lf 16577896691)) (node (node (lf 990878240020267148) (lf 109961632350236) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362543157) (lf 882795697320525860) (lf 4362543157) (lf 4362543157)) (node (lf 47834326425623) (lf 9076861025044543668262) (lf 47834326425623) (lf 47834326425623)) (lf 1153060609204125884)))) (node (node (node (node (lf 2483101701) (lf 3195139) (lf 2483101701) (lf 2483101701)) (node (lf 53328528793629) (lf 105564659515436) (lf 53328528793629) (lf 53328528793629)) (node (lf 1564827) (lf 828759098861748272) (lf 1564827) (lf 1564827)) (lf 15101255893)) (node (node (lf 13624270987) (lf 3375405) (lf 13624270987) (lf 13624270987)) (node (lf 1044936280432230536) (lf 9298023790048298139676) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 11953940565911115726917) (lf 7674638242969750470664) (lf 11953940565911115726917) (lf 11953940565911115726917)) (lf 1585320401457348640)) (node (node (lf 18143082831881) (lf 3408225) (lf 18143082831881) (lf 18143082831881)) (node (lf 131403384971431) (lf 138551351017536) (lf 131403384971431) (lf 131403384971431)) (node (lf 614411) (lf 7305703368091958116372) (lf 614411) (lf 614411)) (lf 1621353597059760200)) (node (node (lf 954862087049461892) (lf 6715326490739862650896) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 103915996881045) (lf 1062934733740933134) (lf 103915996881045) (lf 103915996881045)) (node (lf 53331750363153) (lf 1098992666072973344) (lf 53331750363153) (lf 53331750363153)) (lf 139104664461525))) (node (node (node (lf 13221666949) (lf 3260681) (lf 13221666949) (lf 13221666949)) (node (lf 12148121765) (lf 105565196386356) (lf 12148121765) (lf 12148121765)) (node (lf 12953559221) (lf 1107986673805738040) (lf 12953559221) (lf 12953559221)) (lf 1827037)) (node (node (lf 95117487743115) (lf 3359035) (lf 95117487743115) (lf 95117487743115)) (node (lf 33538393350181) (lf 7527136360068471586846) (lf 33538393350181) (lf 33538393350181)) (node (lf 5839069255) (lf 6789194529629104635916) (lf 5839069255) (lf 5839069255)) (lf 1925351)) (node (node (lf 82209907429036952849072140) (lf 3244397) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1369129474381430828) (lf 698134917183275016) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 114912724082885) (lf 936831191234117654) (lf 114912724082885) (lf 114912724082885)) (lf 59930564993069)) (node (node (lf 118209782145171) (lf 7379481334988652527632) (lf 118209782145171) (lf 118209782145171)) (node (lf 65424767508519) (lf 747682760361295894) (lf 65424767508519) (lf 65424767508519)) (node (lf 16309199059) (lf 7305703376888051138596) (lf 16309199059) (lf 16309199059)) (lf 16577781975))) (node (node (node (lf 11208302727) (lf 3457297) (lf 11208302727) (lf 11208302727)) (node (lf 11745419399) (lf 123158187999296) (lf 11745419399) (lf 11745419399)) (node (lf 4228243487) (lf 140750777180230) (lf 4228243487) (lf 4228243487)) (lf 8389369941)) (node (node (lf 7526974222789667537028) (lf 3342661) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318390243469) (lf 100067101294636) (lf 97318390243469) (lf 97318390243469)) (node (lf 40136939708425) (lf 6051198666989325418510) (lf 40136939708425) (lf 40136939708425)) (lf 15638241477)) (node (node (lf 936845489248256136) (lf 3219847) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 3691421747) (lf 1107970729612066824) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132676) (lf 1044925280483049504) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1135037413930401964)) (node (node (lf 1269907) (lf 109960827043856) (lf 1269907) (lf 1269907)) (node (lf 135802505322663) (lf 114359611818016) (lf 135802505322663) (lf 135802505322663)) (node (lf 117112149942421) (lf 9002902910864219226148) (lf 117112149942421) (lf 117112149942421)) (lf 2072701))) (node (node (node (lf 9731907719) (lf 3473695) (lf 9731907719) (lf 9731907719)) (node (lf 15637880999) (lf 2064508) (lf 15637880999) (lf 15637880999)) (node (lf 11806208975238779568160) (lf 140753327317100) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 6510338135)) (node (node (lf 87420906365063) (lf 3342675) (lf 87420906365063) (lf 87420906365063)) (node (lf 34637904994343) (lf 7896026214343152943150) (lf 34637904994343) (lf 34637904994343)) (node (lf 13490512009) (lf 7305649321597894688782) (lf 13490512009) (lf 13490512009)) (lf 7449927719)) (node (node (lf 46732801122323) (lf 109960827043856) (lf 46732801122323) (lf 46732801122323)) (node (lf 33538661720085) (lf 1098963530625744908) (lf 33538661720085) (lf 33538661720085)) (node (lf 7449665551) (lf 936849882931986464) (lf 7449665551) (lf 7449665551)) (lf 16577880243)) (node (node (lf 1302559) (lf 1277980) (lf 1302559) (lf 1302559)) (node (lf 12953526455) (lf 936838890701586468) (lf 12953526455) (lf 12953526455)) (node (lf 12617996332616565440534) (lf 8560226095687728234544) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 17249001695))))))
set_option maxRecDepth 524288 in
private def p41325 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15741768a510ca63d342ec87a694a3077c5618a51002d2c4e193876e94a31b0440287fd10063d74360864f0846077c0ee878516261ebc0cd8e2f074e20641f783fd1eb60a6c38e872509fa1f5c3118957039a294441689631eb23d7c4c1898b12e219843f0c7d90fc13d7e09c8137184926164c2897b035e25ca7accb5516be2d4c5a28f590bf626127adc05d00c2020c30e862a96271e745898299052e14547464b138c9e108c589829b00ba3d6c1f6881708053d7612f876e9eb7017403080830c3a18b2589c3ef03be07743c2871d04fe3a343eb86250c42255c40c882d07fe258c0e68b1314fe2eee3ec84370fc529460ef81dd039a2fac5dd8bd717ba0f1c2fd8a5096272c4c5f58bbb17ae0f1c51e4b1383ba25e47908b129eb304f409c8b4c9587108c3fe87a70f5217242f58371074e10041fe88190c3e18945618f578e0e1c92561c1df03ba07345618f5718e2309c630813d130a1ed44bd4f579eae31145fe8bb30d9a00ac11b8ea7094d3d5e58b8c2109ce2c8e7278a56962f04f44c44ac383ba2f7c5ed8be11776139c5918ac3035e2c5a7aac7130d893d4e36684e709453d4675e888a9e9f1dbc15484268bbb1fac37185450aae200c32987790bba1e9a7a6c7790ca53d2e3e587cd1b421ddc6cf4f4986f21b3c014823c9e8f3d1c09a811b19dd3d1e651812919593d163d187f69e8705b40cd4f4188e63cba073c69508e6203a071c0e3001a039a799cf330d3d3cfe33884a90ac13cf634887c310193cee0ec845f01ee0822785c4571e153ce63cf87990d893cde21d87450fcd3cd63508f3389023cc6492892711a13cbe0ee82149e5b119c3468817101a1c3c222866d1e571fe439681a29e4f1a347934f298caa1a72793c8171e4b119c4074f238c023ac443e4f218452088c4f54f1f93fa089c52f44998cee1fe20d1c7f70ff21ddc37186c4833b067400781a2892f126420984969e3b00fc25a4f1b8012208440f4f038e661492742c09b0a86038269ec06b1a79359e1a48e849a7b186c7614d3788e2204269ac6df09650446024804b009a011c022812b025a04446768d3d1ae6359c18a827b1b2634d438b8d950f9609dc6be4d3584f6364c13b826d1afa0f843e58d9499c31b3c11d4111825a04ac08a80490096011c0228f031776338469a8d37062a1c6408884d71d7e1a4c23582149e0704b4095812f0096011c0228f031aea33bc6b4831504f63afc13b8d9907c235fc3e58da09e3311b44054f178bd618a278ac61309a93c4e04e831d02113c461b584269e1f0d8c1f24f0d807e067a785c43109013c261be8dea9e0f0ad41ad4f0582da073a45dc94511753c0e0228ee89e0313dc2694eff8082005a77ec5bd0ca53bee2798ee49df315342d64ef792be218a77acba10ca53bce77789329de31bb402084b691bb246c46e4eef92be2222776c7770f893bae1b884029dd3185427b84d09dcf13e4772c70b09a53b8e30a84f709a93b860b784269dbf00f41d2819e9dbb184c3e24edb90562242433c82b10cd02860f080a09db3027c0854ed78e320ca2764ce9d172522061208016906b22043508835125121e676488789dab20c443f4ed38dce1d72768c26d0e261c5c4084ecf8e32134a766c17303913b2e0b681c89c4b19bc7124ec992de2472763c193031a005a762c77f0f893b0e38a84d69d831c6426b4ead83b63ab275fc71904d93af64a888509d57076c7554ebb92de23ca432c94510c924fe4a8893e9d7319ac2b04eb792be236275ac0010da21d24251893f12a2236a483c96f120d23e6437891e906320c447c4eb39c6e247a486c92712193ac641789089d5f243449388b69d43076c7504ead8cf23aae22181fa9d5308f4753c8dd1236223a752c4411cfd389e33c8e269d4722c44ad88709d4319ec74d4e9f91b2257c4994e9d83ba07840854e9b88a207ea74cc793086e1f9274bc72d0eb53a56458895b12cd3a4e15483289d231c243924e8f85521d5412182f09d1b1b743d486c10e493a2e419896a9d13028c39d8e7e9d0f38dc73b4e858882123a73bc4351ced3a0e21083309d03035c0fd4e7f85520bd273ec89312ba235a73dc44f0eae1fea724c7d91c9139e6031810a9cef1f6433387930fc9392e22a8e4a9ceb394423f4e7381d239c6418885f027d39be465886f92ca21ba736ce5108f939ae22382a9068e08fc734855505e139a611f844705dd399e08382169ccb05d410a48af92ca22ba731c7770f5539862db85d29cbf16dc3004e5d81b2092417b4e5b8712395a72cc3631caf0aa422384269cab075c33381ec9ca71f641fb879308fa1f8c728ce371195268e07b89a29c9f25fc11389f69c9b07ec0fb8449033d392e1af83ca9c93199c3f24e478e0e391636e87249c871ba425c4e418476096471fc8871c7b2574449410f821e004408848d3906a234a495c81d12561ada452c9491149228e4b788a29c7705b400b4e3983ba085a71bc96512c538d64648e3392de21e2718c0a305e938be2008e2d887e123a715c44705e138a635b893112ba24aa713c1db01b6389622681fa90eb115c21781d7066a120405588d103de20ce41988749c47075c05581ef027e21bc4b2885c890b1a0435041f983b607e2241c485080a120a710c1d70cb610bc11581ec8d4b07643418459040d1a8e35286310d45387e39c84250ca5) (ReplayFast.packedGroup 6 0x3dda7e5c91b11353dde7bb8fc989ba1c7a7e3cfa70ffa37b27e2c00b00221b247e24fc385ce3f0a7e2cde70d9a0b9c6e98fc38ab603827e0c6110c16194a7dfc49f12613ef66ae801d1a3205b47d28019023e34047ddc097002d3ee618182569f6f1fac7dac75b1f671b0c3d34fb186fa061a7d7c3710f593eb60368ece9f571ddc37486c49f0f015c26e85fb1f423e1c0da4fa98dd2179c4b14003809206d400180789f4f0f1c7c64fa5803e006c65c4fa3899206cc7c3cf8711cd3e8638085fb09913e7e49b8f9d80f23e6e48d884087d71c5403084d487d30fa420d83ea9f3300bc0a18f5a9f2f013c10081b290b30c0412b80f9112e254442c4f958c2a13527c9c00f001607227c8c2571f1f333c03c4f8d8df2015412c4f8b82ca0ef412c8f89836a22647c3c94510d53e1603384d2876309140cb83ad876210541d64f838c26133a7c0c5051eff1b7c3924e4d886210ac2168ada83a311b440641cd83a2004c0e647af82da06623d5c7af0d7a1eaa3b1c015018a39323afc7630d761d7a7bec4131026203a7bdc7d90cc602bc79b8745059e25a4450c94911413de62c98a6e9eef24c44ae889301de095a7bac6ed049d3dce1f083d905313dc62ef86529edf025c06e4f6d837605cc1d7840287a70f4c1e784269ed711ac237826c9ed329841108a149ecf11a41f14f6582da072a7b1c8c7127137ce37b86f91be53d8601282cd04753d7e04b810c9eb7025c07042178d2a085a7acc7770f593d2e11489fe9ccb077473286529bf306346fc4f4794fa3c861118a149e3f1c5c1364e8d93fe086c50a4e4f844e27fa720c10d0556025c17b4e018cd219ac25d4dff8882119c24a48c58822235446248b592b622d26fcc67503f137d66fa822d0446282a6faca130442297a0fdc1db03f5364e78f822d045227d26c4c09701bd35f60f081db01bd35c62df87829ad7025c0854d658556005a697c7fd0f0534b604d85249a570efc12c4d2988c6123a693c2fb0edd349625b800d0a49348602c84c89a3b0d8c2134ce9883210941774cdb809601346fa4cd7900a109a669c3c700e6334612c8ccf9c7a20e2666c4e31955332e14482ee999301dc444c889198f257c41d48ab92a222aa662c5d70ca5330e38f8257197f38f44984cbd92ba229a655c5dd195601da657c8e11957257441c4b23802600540854ac985520c9a556c9671207256c48149638a1600d425c482d8d8a1df432945dd9126238412c87b50991095637187eb0eb209542ad875b0bba179c3d787a70d8220b41a3876e91231424392482d884a39a240ecdfb13fd0b9617282ed9e42266410f89a885cb2abc4f3821b1591095637187eb0eb21d6c71387850e762014176842904aa0b9416a84270ef61e9c3d4836306a6206430f89ff14a629841fa882c84ab1b8c3f5875905da10a4402875b1c4e1e1439d8255082e108415482d90ede1b043d387a90bd60e9c448881c92b3189440c495788ae11f2448ce2f07de206430f83fd105b2244416896314fe199c3f0489192ae1f4c428ca790f6a294a41bc42f08fd20761f78e2f07fa206430f8a9b155a2074417c7b5104b259c3e98821905e256240ecab1153a10c43f1449f92ba2382214c6450ca2158212ac2ed100a1ff440186e30fd61d643ad8e27056a149c3c2873b106e0bbc12a8429088e110408a816102ba1ea43d7881900b61b042e485eb0d2e187c31284d51d1a1dbc17d8325104232bc40e8cad1952127c655481d904a0094367881d047635a46b288911ea620ae41588de904b356c5918a66903b1be436780250476221c445881d104a224c4288257000a02e2657ccaf1b2635ac6af8d891b4e1c0c02c80250db22c5e11d8ac39c7e095a410c82107de0a62479c1e513fd208656189ff11e620840f288fd0b423492410c82111fb13845334821999616862738a66893f1384366849f11b2208447e85a091e723cc0f28cc9197a333465c8cd108061be402c86cd00560ecc72048f39a4234ac68e8d2708061bdc02c86cd09ba0ecc479849e95871f5c4ab882d12c61f8c5618cd71a5e07945584ac395622c5c0f28ccf1586334a58bcd291a5a2b0e26d8a68906f1b8c17484270ef60e443d442559c4e149c3c2876505de1054214844708821ea43d788190d821de42e485e30bd6187c31286531d1a1dbc26785191986002c00780190086095414c825d064a073c10c88371586262465f8b170262332265fccbf026637e2561cac30f9626246628cc702663802662cb170262336a561ccc508f23d644be48378d82133c41b8ac31e8e33a44c28d4099d31f2c7a58d9509c2277a41bcce91afe15c46be425585f6100c13e83b3064e03a441b82551b2635ac6af8d891b4e1c0c02c86d9094e23ce73e825884ab26244798b230dee09546ff8ca9026a35c26ffc6cd094e37f646c88211ae724cc38f42558dee361c6b486cd094e39f412a4b2389c213746c348f39b2232ac09a8d72906f26245918a7f0fc6258441b88f31bf62ab425f86850b1537ee1138a60998b33146ff8dfb1bfa04cc26d8e4e8fc71f643f14f59826204f466b4e4f9c9e275a661ccc30806097414d83ed1aef01740464cc385320a8412f808c958735e43e58d76827304ac09c8137198529464b9821d12f90bb640186e30fd61d643ad8e27056a149c39d80d305ce03641758549018e)) (q (ReplayFast.packedGroup 6 0x4ac6ae492da08a375c801892d1bda40cc6dd904b208e3542825c703078e41267c78258a08f1c2c82350038e160084801504789fa3e52822c04d125a37b48198dbb206a35447de892d1bda01348198dbb0e02410e08a8d5d023e04ac6808cb9012e01e4420891b1136410612b903f85f6043281ac3c71f423fa47e5cfcb11d13fde08f8d5c925b40d4818827b1b76012c4968ff9009601e2496c83b108621044af88c7123624b4475889b1fed40f636d803b09e640ee2ad84b68ab315642a38652a0331b7c80c50398c2e073a81bc5cf1bd540d66eb8f158e1213f478a503384f640c66e0902f826e357245ec691101d05ae6f288bd02d50b5618882d5205b0274159501f8daa37aa800ccaf00f922f63db88bc99571dec213495987b60f7c21348bd8d66375c0268cab1bae40bc6f6804d205a3fe403b88411236226c45e8dbb203e3fa46e083bf0522371a45ec6c7206209ec6e0804d1ff201dc13f8dc71082246c45688bd04da0bec7ff48bd84f637040268ff900ee210448d88bd1076257c46c902d04fe371c7fc86c70e4a0ecc36a8deb0d8e37bc3f589590d861d6429384a10b921eac800837107f125663f587a912b20dc423a83f8a05f40bc6eb501f8d66210448d889b04ae0bec80f502f809a40b436386b31ff201dc41d8843108220e44af88c71236257440f88eb113621a426485f5205e36ec7f78777206540be7fc86c7205e40ce6f586d5206322446e9502f8d8e1ddc3e283b304ba0f846a880f302ca34642f5900d1bdd40b66f386d11ba63bec3598dd7009a40b4655c70d0e1236ec6f68ff9195540b66f386d11ba61b1c448502b92be24b435b49598fd625643d350299df6374a813ccc700e940962f8839d0f59408e04b8145021905ae6f287b702d5408617d870b0522370480fc303202637a2695c7031a554076396875ca03711c4213407d80f6000403e501989e61c9280bc0210949404e396876e9fef1c14809825682d737947fb816a9f6f3edc3f582a91cd21eaa80ac2b50eb93fde6eb8ff71b8e09fc6dd8ff90e0a013480a825705f601dc41d88431072257c463895d125a23ac2ee8ded0e123fbc36187710d6e1d9c7fe5015809a224c4ae88391ff201da7fbc04d1ff201dc41d8843108220e44af88c71236257449688eb11363fdc6dd870504ae17746f690138e123fbc3b886b70ece3f3a7fbc04d1ff201dc420891b115a22f442188c711d620ec4af88d90db61c347fb83b307ea09b413d82fb1b820cf415a88911ba6128c293875d0d861cb46f486fd099237bc3da8ff11bd93fde3868ff90db622446e984a5094617242938ff71bda1f246f58def0fd640467d98758a01f185c7824ff79ff21b6c38688911ba612942e4827b1b8237bc8068deb0f2a3fda806c7770fd61e9a0b5cde50f6e05aa805c2590dfe3fca804c86f10f540161588426a007374c27984d2998f331c46c45ef8bde1fb43d347cf8e060f1c12c47b78e161ece27e84d28f1308046ae416b9bce37946eb804d1ff201dc4218841118e246c475889b0f6e0ecc7f48dbb02d6371c1eb83d51bda3e846a8416b9bca01347fc80771086231c47587b31aa23e846f6816b0dfa3f3a0b5c04d1bca3fe403b8843118e23ac3d98d511f42210448d889b0f6e0ecc7f48dbb1072257443488bd1076257c40f892d099217dc6f2870d076609ec12e8dc102d6400c3c48dea82d7379412e83b317fe1e143e7895512de40144a580f302d61dd2803cde90afe34027ffd00106851e263c48ff7a0020fe23c4c7890d6d251e01f8ff68f6701347fc80771082246c44d87b707663fa46dd8843118e251c475883b12be24b47ff8ded0e0213243d990058e1a097435b90038e4e1ca47fec76f1bd13fa638282588f6f01347fc80771086231c4a388eb0f6e35447d08ded1ffa3fa23dbc841123622b442188c7128e20ec4af892d107225748018dc7200a1edc13f8dbaa00b210c46389471ffe3fa67f48dbaa007400c6f687010bba36ec13d8dc120021c3413d8dc104da0bec1a150038e123ffc30b8dbb0f8a1c143b886b70e523f3a800c4791ab903ce0d8800903fe023c07981131a013ff63868ffc9fff1c341f08ffd84da0bec6f787fd1bd21ca437e87689ff30064010801d1ff11ede6f687051076210c420895f118e246c49688eb1136132412c82570f6e0bec35b87270e5237a4383876e9ff711cc34a880c9ff334646e985e90dbe3fde28484b899a30ef4668807a9fd31c247f44ff58602095a7f9c7fd1bd13fc63e287fd0bea37a437e84c89fdf1c1412c84c9076617d43e24fed85f6044a7f4c7051076210c420895f118e246c49688eb1136132412b85f505f63fa27f5c8e91f96095a7f4c7c50d861dc43b786b70e5237a27e7cde91eef1ff46f74df39eee35746f98fcf023e139468080671bad37ce6ae8f771be63f3e64e805b1a0204946e08fa91bd61f347e74df39aba0454022811f1a02019403380631b7637cc7f1cfe31fcf25747f2c9310e3d3f8e449825705f6043c7f0c4731fbf1a547974fdd80163f6e3748fd98bce12e27ebc5e903353dde0228dd31eee327401084eb1aba047c680806500ce37cc6eb8f9f1f913f5603c8fd39086231c171c9390e3d0b4e17182d3084d3f4675b88e29f9f0a3c6e34fcd8bd60e740cf4f779ba601846eb805b1a02017c6dd8df3008a) (q (ReplayFast.packedGroup 6 0x1c3438387091b7637a46f687c91b8e40dc6e083031e12095c6a8889300c625746808839208b0484039488392be24f20b5cdd702d640dc441485792ba215a81bc2911bc9250e4a889429107379414a8882a0430b1c36885372095220e6e08de5193a01347fc88830de21c343838dbb1bd20c0c12b889312ba20e46ae813700e53c2602681651e11220e4418c9c9fff32f41a04ff782260bec1a04f89802a044a784c3c70bf63e247f4416b9bae37940b58f0905263272784cdd720d636ec02c8dc700f613646f284df1ff2374c36f89471e12340439287091bda34ac449895d10723fdc0394fef8bce18aa4a3c6df128d3c266eb906b1b76379403d84df1ba61b7c6e38ff900b2136468c88b90e1237b469588951126257c4ae8863107201cc822803b012e12e400b85c90bce058c78481869173375c441cfef1bc91e2626c872482d741ac6dd870500b2371c03d84d91b8241b464e816b1a020c0481b8257112625744538ffe82d7379445c86db1bce1b7c6e9906b20da32740b58dbb1b8e370403d84d90f1205b401887af2042005c08a8143112a023c65c895f004e0b1c29b884f01711e266f288b90dba37ac36f86b90d7a05ac835906d193a36ec6e38dc100f613648268d1900b2185c315862d0f8a1a5c33483b30be63fa42e08893039625740ff88831aba1e2423c8115046522e603d84d91bca22e483850738e0e416e2bf8de8a06f045408d808d005e32e245cd06b20da32740b5807b09b22ff445c816d00621ebc00b809f01f63d947e085e51bde1ab4317502180b2408245cd06b20da32746dd8dc71b82016403d84d91bca34647488ded1a56224c4ae8883114e1e2408a8d5d0e4a11e43838de906060d0a3c4c08d001a00bc65c810b03fe357423c81e5026208ba0dcc68d0d6105ae835906d193a36ec6e38dc10e0a016403d84d91bca35441de9061112a224c44c895f12ba251446c8863117221ac82d86c70dbe1b7436d8dd31bd6379c0b58d190f5e045481b8d010f12216400384bf037141be1638537017140de0a18d5d197211e4013853707f21e54253416b8dba37ac36f8dd3206e00ac0b5505ba0d636ec02c8dc71b8235448308899128a21ac8368c9d0e0a01ec26c8de520de37b41f485fb1f16346401887af20b641c6680857f1eae37a282dc3bd00f613646f287250e0e37a40da830302c6416c516506f80f613647488de4a0db01c414b506b9bca41ac1408c9ca0d737943868fef9fde01ea82bc6dd20ad251e2f48946a0171c3439248bf92de22fc208500390d6251441f4fef89be374c7d8c6df112105ae0b28fb080f737940b58fef2006019c6808061193a01b46dd804520d613f4385812100f6210448d889b1fea1c0c7c18deca00701ac030806d193a01140338d011b76371c6a883bd20061c0c6f690191ba6008403c88411236226c8058deea0331c2c80c50039fee33427f7c16b1bca400c14a8feea0c7407c4b18dd29fdf37947f7816a842f185c10b81cc9fdf3fbc0318d0120c636ec64e9003008a375c7fc906d1fee01d2836c7051082246c44d8ff520d70a446e0502fa05e01f27fec1ff021d3fbe64e8ff9008a01e44218841118e246c475889b008a35446eb8fa11bda1c248318dbb0e0a400c14882571fde370417d86c306063ff281bc6df0dba40dc6e9506384fe400e831805d20063542831cdd7193a371c022906300d2018c6dd8d011ff21c147c8807905f60c2c42188411bd2231c48d870711d6226c2648d2b1fd217d46f683b30ede1b0c3e250639ff2371c0228d5120c636ec6a88ff9008a01946808d5d023e01d442188c711d63e842bf90699f9e37b2833c6db20394196361876ea0c701e46679061877a3fa23d7c031011905ae3d7816b193a379408a82931b82418428a808ca0c300bc65c81311ab91ebe0b58c9d1bca1ebc82fc70b0a02134a82ec5eb0c5d416e07e8016948334646e38deb075a0df452047af9bca05ac64e82950f5d40e668c8cb917fa35740f289f703ee19d4337862ea0433fa469583b3207237b23d7cdd72042400c3d78d50a0b319d40fb50578f9237aa3d7c281052636ec28a87ae92ff40346f347af997225fc6e08dc7010a415c6808d5d08f2295c3d7841b082608342308a4b1d960fcc1d38a408f5f371c6e08d5d08f2295c2478e2f088627dc3d781e51a31415e38280590602024412b8859112a22740ff895f118e207c47584c90bea3d940e58d1902c6008c0045003834a371c14082931b760ef428a8dc11b8e292c6ae900308f2295a826c7c91bd940861409020a093095c1a18cbd997a224a810c515204140c612b902986063fca810c2931b8e37046ae84791b7625fc52b81431a020c045188463091e105c193500388c20f8c20a848e925b2574434416b9bca05ac8249031125a400c359827f1b76012c03c88411236226c12b90211bce1b4481450499b8e35744969031200604dc6e0904d04f601e46dd88411236226c82a8d2b1aa237b4801870b0d66186c26a84f31ba61b546f587770f8a0ecc1f08dbb0096412282ac6b320a70ef412c503b807640ea80fc5e90bd6407c6e950518c2e0f640e6504f873a410e2f587aca063375c821903087170e5c1c58426a08724b4359827b1b763fe40269042a09b012c13d8dbaa0971ca43a4503382ca06d2496c92d009640cc6dd50459972) (ReplayFast.packedGroup 6 0x3bb2356c06b1d8117b62f68f7081e70f1c7f1400380f6327435685f501e6184c6f686151aa21f2c6e381751b8209dc6dd8fa7078e224c44c895d128a20e443580028d5b05d46e08c9d12fe1ab40258fe28d5b21047e28d5112fe327403d8bfd1fb637b43e38def1bd6415c0b685eb073a18a40cf819d0f561ab401b8e9a9fb7407c420c0f31f8a35440358c9d00f620ec4218841200e257c463891b1b76236449c889b0df209641d98f05039e3464007801d207237b403d87c71bd6413c6e984f11fb5413e2ee807aa07301ac7828d1900f61c5430d8eed09e237ac6e986cb201b173c2524fc5a07237b464e897f201a01ec3e38deb00f23f1400e86c10d72413c68c5039a01a407e07987151f894036079807b10862104463891b1272226c8038dbb0df23e9c7c68ded07661c5481c500792fe05d413b8dc092ff01ec6e3906d02ea370464e897f009601240238dbb1aa2340418a82d292ff03cc38a897f1f8b03cc0ba8dc1193a01ec03e8079022a00847d28dd309e23f1426a497f82ea370464e807b12fe012c02480471b7635446808315203d25fe079807b1082246c44d897f20da1c5403d90851eee0ecc1f08de91b761bcc12c497f81e625fc6a84fbd8df2414a4bfc8411236226c42188c7127201ec3e58ded0e2a42147bb83b31bd23e343798dbb00da13542788dd30bbb1b3438f42d58e620b52079cdd701e6401c6a88fbd1bda3274026807b0dee05d46e082771b7617744ae883912fd401e7de8ded1bae03cc64e804d02ea370481a8fe384ee36ea7decdd71fc63ddc079905107b211cc64e900717fa41cc7de500781e641440ff8843118e24e48034fe382ea37046eb80f304ee36ec6a8900d01e63274026807b0dee01f403c8115004200746e98d19204a37ac3658d5d023e3f8c680500d993a013403d86f710862104463891b11d624e444d84c91f1a06bc7bb900780f61bdc38f86c70d961b243668deb1bce374c2f3900d01ce28524bfcc9d009a3ef403e8079210e3e92473c70f202503ce6e38c9d009a01ec37b871d053a03cc2fa84c911c2257441c88e71aa201a47de48e780f61bdc64e804d0992239c4a2886b11c2257441c88e9123624dc03c8003004200741e08dd31a3237b42f4897e81e701ec38e829d1b8e05d46e0900701e5422608b80769f7b01347de500780f6401c80fd06d05a701a41f08f1e81e701ec38e829d1b8e327402680f300fa01e4010801d1f4a374c68c901f20da05d46e0871705a64212803c315062e401a843c11502ea370403d8fc59f8a37ca842c07b0f9a21a63e287771bd50b4e08a8bfd04ba0f7c1ed82d300f61f346f58def0eee1ba43d3881506b503ce03d871d053a32740268d511086231c4758fa11bda1c5c49c8dc70dee1f346f587770f8a0ecc131825d01e6407c4bf481f8dc64032079cc9d009a20e44ae88691076257c40f8d511a3200740b280f2a0d30c0c8344fbd80fa3ef403c508380d61342489c7cd1bd52426484895b122542063e38deaa0ff1be47fa507d8136194a83dc6cd20f31bcc38f5077825a01da83ac7c71bd941ce0318216a04b1ddc3749024a0733bb481c506d8f9637b24bfc07b0e3e1f3436386c91bd625fc6f750579a3228c600e807882eb0ccc03d871d053628c46a8806902ea40be38c8e018c2a135a0bac33300f61c741508a311aa20a6c64e8dd71c02145c026807b09ca1bdc1ea806917fa40bc26485f5039e073400a800f02da05d40ff8d19003a01e4421883d118e254449c88851aba04dc82b86290d2e1a3c11881e5197237bc35686530a8e149435d84baa0af01ec2f390399bd61b2c38f4e01809a01ec27286f707aa01a45fe902f149613242fa87b520ae18b431581cf039a37b4334800f02ea1a3c38b87c51dda194c2f986bd2072151c25b4a31993a0124199807b0e3a0a6c51884d91c0201b438c84f11ba6008403c8843118e24e48368ded20e3184c26b506d80f613c46e986cd09b21bd438f506b8e5a40063f587589c0328c426c8c9d00920ccc03d871d05420a6c6eb85170dee40bc7d084c91bda17d438b83d70f8a3bb435e877d1bd61b2c835807b0dee40bc26485f517fa407c01f862909761a3470086530a8e3e947ea4a31993a0ccc03d871d05420a6c51883b320da40027b1cf63108541b6024807b0dee13948178fa1099237b42fa87171dda37ac365905720d7346400e8fd4a0af407c315502f80f61394470895d107240ba80fc07b09ca17242f4901f1ba60084252904d998e01e2518ca3120033eb46eb4a31809201ec2728a4b07ae0ffc12e8ded14ae28c47d083392001411e4208341123622b281bc70b1ff313642694fcf80d6411a7c5c89312ba20e403945db8bb6194a30dc06b0c3613526f2c0551f1505ae3858ff880f705ac6f2870b00f613647e78ff980c2134a7e7cfcf1b763274025816b1bca3fe403580671aa2340481b86df1ba600848268ded0e06357408f8cd2a09b01ec6f2816b0e1613647c1503782d63794385878900f53fe60b5807b09b23b946f24fcf9bca05ac385807b09b222e603684d282d7379445c8c9d052a375c0b588b9193a016c6808de520e6371c6f28fcf1bda415c7fc4fcf82d6375c45c8c9d00b634042bf8fce9ff301ec26c87251bc922e60b580451bae01ec26c8de509be374c7fc8fdd128e37ac68c88b90de2)))) (q (q (ReplayFast.packedGroup 6 0x82a103c1d9040d08160ec8204923311bc7334915868e3a3a46ac7d91d311f963ec87e48fcf1f643f3484b91aa212a43bc8d510ed218646a88609093249c42448f1924e2492463c92711e1210e46388429053246c41448e9923623a2429c91b10a5209e4a4882691df2524477485f9292217a47fc95b11fd22c64ad88b0909b259442648ed92ca23b2487c96f121d1cae4b7872a918325bc460484592de2112459c96f116524464a28952910b2544442484f92be213a40dc95d10351dd64a78774921f252c3ba48ff929a1dd2395c93b0e551ade49786b68c7b246431e48c3922a18f2460c90f0c792136488863c8b7723fc2dd441191861042423c8c1082102564238094908b211404a484b909a0252424c84b0129209e42480948013209c00448239046002240dc81b001120a641480089a031fac3718fb49973076c82c4bff8e22133a5fec0591fd129063698f60941b1a347be493d8d123cea49cc4631acd24d60358ee8922f01ac771491383b638920bbc1df02ed1a9611286a483eb076c0fa41f783b607da0fec1db03f9084e0ee82128433077410c421183ba0842470c43d1c91186e38a861a914f11b479e489d80da3afa435c6771cf50856029805919ed03ce2a784b680f721ac6eb821500b236ec079807b04fa2902435c0f300f620ae02e84ff0c2a134217cc0fb002d0bce179841705f101ee43580f300f6017c6a880571056375a435c0f300f6017c10a882b8e3213fc269407b9aa236ec03d889c874718f420883a3122d01ee0798055042a20ac6f683c700f63e3444c894510d6229c0da816302ca34640188fcd2101229e07984ff00c217d4268489d9aa236ec6e3807b00aa0854079882b20d9224e27f886980c2215638884d2905713fc3b3c61307d51a2e42a882b09450f6e372903a879f1a3c31643c188d239621d1c92711850b8e15a80b4842f0dc40cf4215842e375c079807b17fa0f0410a84d909ba374c7d485e912c63c746f5862b0c5e1b94293866b0f9a1f1c3458de71b8e37b46f786090ca635742a38cb904fa36ec1e7807b0dee0b1c0989031112a224c4af895d127a229c3a483410ece3fca10ac217078203cc6eb82151b760e8c6e383db1aa237bc1e7807b0dee37cc6f48fc705c60f7e463889c87b703cc018807b00ba05b47e68deb0f8e37b41ec900e87470f0403d86f7074635445ff8fbc87470f04079807b0dee01740b68fe711c10856079821504fa371a10ac869042e0f0403d8dd70dee24d403d87cb1bda1c5c3e68deb0eee17ac6f780f300be1bdc5fe84c91fe217d41ef83db0c5218ac3fe86a9102637a410a8e630afe0e8c680842701163c4a434c07b10d228346e348e19126238412c84c9076617d40e7486382da3d0c00b80d10cf2148c2b243c181e601ec36386cd20c5085e4898dbb0782375c079807b1272136426e8dd3042e0f3e1478dc0842f01ec0798fa91bd637bc3e38ded006a34645fe82171aa2059443183b3079e3e3444c894510d606d40d885f50c5618b42f085d70d52194c0bb8d5d0402340402d809f002d218e03d86f720622254449895f12ba218c45390291a3205940798f6b022a0d0c23a840306e21ff46f4857f1a02050c6ae8cb900463dce0f281849ed703cc01a808d00b634043fe905a842f03cc5fe805d20a20f640468f77100237a410b8303020628e249cc3c1122636ec49c8dd69d37052408542e380f61bdc171493980f61bdc079828f1b8224e46f586cb0f8e37b47bb8de91be70c0c6614bff997e1c7a49cc0f300f61bdc7d48dd30d9a24e449a84c8927303cc1478dc100f61bdc49c8fe904ae1ed4834493981e63ea46e9807b0dee22744638939209d2fee00a810c922703cc13e83c090d309f407943c19b8e01ec6eb80f3078213746e98fa912250f066e38d1900f6375c37b8bff17f60f044348dd30d9a1f2c38f88d9805624cc498895f12ba236447084a3094a13242e685cb0d0a146c484c63d12121802520ca411b8d3276006810c948301ec506d06d01e609e403d871d0c2e3dcc38b908490d303cc7d4850b14810f066e38dd701e621a46dd805f1a3205940d28dc700f6375c37b80f317fa21a46dd82791b8235741e08d01024a08047d185fb1bda1c5c64e8a0d011625ca64ecf6b04210f060798d191b8e21a46dd816500f61bdc533850b01160f0249acfbf0e3d21a603d86f701e63ef43e6889d1bd6231c7d489391ba61b347e443c19ba61b340158935078237b438b871f126624c44af895d11b2238425284c90b9e17d443443c187823e1a49ac07b0d9a0ecc12e8935128a21ac7fe81b0926b01ec37b89350e3d1d8e33c876281e7327403d800309b213946eb80f3008a012c0248dbb1aa21c647ca40f3993a01ec00184eb1ba613946eb84d901e617a401f84b90d721ba46f584cf0c2641d2079cc9d00f6000c2728dd709b203cc0bac615210503ce64e8d19003a3a6c03d800309ca375c26c81751b8235440b28df30bea184c6f680f3036a21ac4a288991f1a3eb46dd4df380f6327400184e51bae13ac6e984d91ee237b47e28fdd00da37ac6dd86cb1be63e9a7e2c07b193a000c2728dd71f0713642684f718e2a3e0a6f9c89312ba20e46f980729d37371c64e800309b201ec2758dd309ca375c03d87cd0f9637ac6f68fdd0c261c5426a497f9cde11ea420c71707ae) (q (ReplayFast.packedGroup 6 0x1b3c38f89331d6e3bbc251823b0a4e0ad47cc4d559c0a354e18d90229a9f00bc2f28cdc842f00b4252823d0b92085a6a4c6f91aa9342e26c8d0989e2177470745699032121c40845638ac6190c2b44d038e0a016471e849f19fe2ff4264808f0356206a67fc70500b233ee71e904099770c94389826c8bcb375c68345db92663adc2c98f5285b717942ed421582ca06c2093c07b042a049c6a48cff050209f46818cbb19f5026616d8731013134161b58d7099cb0ac4362412799ca049a67ec5f1097533de35f8758824f0854093807b19ee352413e8dc50f9637846f187fd1bb933e639a809981320aca67bc4ff0a2a3762671c70720251a2e3688091004e0b1c34580b899bf1a5c3144b8f8a623d4a0f5c46d084d07a60f481eb07452e2e20b81fa879b0f340e748d980aa3ef22a3c71109ad08560938515024e01ec6a98547024e136410a8d4f19ee33e402a84ff19fe2514684850b19fa1b3468589530ffa341210ac1270106136427f8d4f171e2e2c6718cf719fe1be410a850b19fa1b342ee89311c7a127c5fe84c907661ed478288d919bd353e03d81270a8e13fc6dc84d900f61be42b88dbf1c4a38f4498850b1a9d355665f8e248a8f049c03d85471aa7340c2b884ff1bb135360d48f1a8a8f0a3c093807b1a9a151c093807b1aa613fc6dc4d53851e13642858d5309fe37144a2857f1b9a372c3fe8dce9aa71be402784d91f7a38f4498857109fe353a2a3c28f024e01ec2a38d031a9b33ec27f8cff19771f2c6848cbb0ffa342a2a3c12700f6151c6aa828f01063b0c6a94547824e136403d8d491a9a151c03d8d5b1b7315c46dc4d5b9b7a014403d8d5b04b20ecc0e68dbb88e6357e34a8e389ab738f449885711a9f17746e84d4d8a16049a6a5c72d1f55352627f81269a2f063c0bb4d07804e3752672c57100f532de36a84a487d717a425c4127824e299a1e7c6cd12a5049e03d8127079e33dc02f8d51050237ba1e7c3cf024e338c03d83eb1d1e379c4a38cdf19fe1c1414a8cfb097e37921f5cdef1a0633941f58fa91a121f1c6834127824e0a04093805f079e01ec6a88e4b1abe08043168ebf14290a6601a86df096d049e14c829505263a641e7807b024e32dc02785711b8a36e46ad8dbf077a0c0423c8dea996f049c6a78d4d1a92352c69980531b751aa623c9048824f049c0948d588a8f15c46ec42999d3201ec68b83cf1c960a641478cb700f6371c0ae85711bba151c6f1862d0c561aa433485d71ccd32de6e18dc7006a02340088d5f009e0c046de8257112e22ac4428129040221642ca857101220d0465b82b501ba078c1184dbd8df21c146ec4d179b7213846de429980f63a646e483cf1c960ef414c8d17024e357a68bce4b1abe08044bd8e8112e50a6603d8e990532053c6af807b0ae2345a7b0c20114113cf622181f89e770d940bb4f378cf207da796c6b309453c4e7e884c89dd319342b04ee38d2a084a6aac5711a9d354e6a98d4d0f96355275fc68f04253a7e0b2802301223c6a6eec5750ae23772721c5f11c853a6603084d09d1f018468c4e8188d6084273dc5230141399e72c84e11802194a72ccbf90ca5392e6a984e11a9d3926414889a91e714cc25143cf80ba23cc00781cb039e11ac1e78e389bcf33fc26d8cfc9bb724cc2ee4dd79d3e177265fccbf0bb9371e6e38dd909ce3742479c05d00f623cc2688dd7052a392a6ebc05d00f623cc2688e49011a39640ae8dd704fa392a6ebc4d100f6376c2b88cbb1a061bdc316862b0b92399c6eb8cfd1cc6379a733c62b0cd22e342eb85470ca61aa468545478136151c7814e638bba1b3401589331d6e12926edcdd919fe36e46df86f91c4a38f4498871f0bba1b246e883db1bb5396602e84d1051e392e67d85711b89392602e807b09a237bc2b885751bb237742738dd11fde377c6f187c70ffa3782712c05120fd388e37c82569be71c4426a4b0586162c126e4cdc909c237126f7cd0309c233fa6e1cdbf09c2370a672cd0309ce33f2479c07b11e633926f6cfcb17f937ae1a18cbd04a537a636d872499cb01742688ce49bab14cc7a94ce599ca15c46ad4dc789c2136c6ea4dc18dca12da6afcd5f09c2356a52fc0bd002d23ce1f7805d00f623cc52f8dc70c5a15c467c84791b81379e2b88cde9b8f13441f78dbf08f218b46e0cdc114ad297e479807b00ba371c3168dd709b60fbc2b88cdf19fa3ea41d68a5f1a0d371e1f784d11b7e11e46e3862c9baf05b47b281cf08d6374e3478e389b8f29846e0c817092d23ce4798a669a3719bc0fb4cbb8ae215bc68248f385260174268807b011a053c68b84e109b637543158cbb0bd232e44798d1a9a2f01ec6ec84e71ba218ac65b85e9197223cc68b4dbb8e0a11e418090489acf1a5c3164a5f86fa2912509c3b303990026432800893fb297c509821d13f935764ff822b14c1354638c84d49a331c2c26a40f181e23c6a669c6e31f6d33360b68f6c92df1c0c66649658cb61a7a4afc04919a52166028885892bb012c7c8495b8872388a4a9c6f91be52546364871e929f10ec7bd42558e5a095243ac22710e92536023907e9297012c7fa494980aa41524a2c059206924ee02c9060925f1f6479b49279e5a3c9a0f6c1d703d908260ec8208924b19e474047e98fb21fa20f7c1d703dd07c60eb81f092370fc4725420b83b2) (ReplayFast.packedGroup 6 0x1684650870b1f0a36f46884fc580c6408a7dfcf07046d3ede70789471a613ed637f804b02463e8e1858f9580ee3e4666782569f0f15bc70b4f7d8ade384a7bdc5a119423dde0958daa9d1f13e47c24e679f9e355a725c14d0219379e8068e189bb3168465084e309be384c6e5cf811c1d371627984b69b7b047c6d54d038b42328426c84e309be3762449c5751c25218e2bf8d108b43224c01785a11c22018427f808d02a2050c7098dbd1a2116862d08e0710c61bdc68148638b42381c4318d03852a3852431c893005e168470388631c0a3a3c681801100be016c6fb8d111c4a225471e8eef126233ec709851102a20a246f88dc509ba383c2a784b501c217a415a8d31005233826e2c8631c0a3a3c681805f1bee016c6888e251c7a24c467d8e130a22226c4748045099217d46df862c9a07224c0178d03011a05440a18dc51c25340e74788930a22142c7098e0f19f6399c4988df71c7a01642b882571a220bec0a18f5e9127168470388631c0a33744498d5705120a5413e8df11c2a37dc16080250df2015467088871c7a3fd4688805b1b96136427f808b1a0638426e5c5a11c0e09f46fb88631c0a224c6ab8055052a385437c82891be2337401282c119c2221c71e8ff51a22016c12b83031c2e0bec77789331d1e21547088cfb1c26052c64e808c99f7138438f4bff8ae23842449ccdd0b42381c4318e0505120a5413e8df11c2a37dc36782c10df23dac443888b1dde38f445589331c4a34444498e13026a1c7c1a084d909c20c0c7088e170c2a2ffa449c511029633ec354c9351c2116864318e050b4214546e58e130d52379c66e8135051a224c6f882f31aae0b047e78d771362384401a84db1c1d379e35485a10a2a00bc6bb8d571127168435482811bee372c70983ef10c638140d283bd07d225ec09e8daa8d53372c70985a110c6381414682811be237dc3548d110286337417982c11bce168436f89471c96258a354c1151126218c702805106021aa46d54e4b9b5633746988cb91bc707944f64dcb9bc6385c6df85a10a2a16c40a5807f1a223b9c6e54de39b7e218c7028de31bee168428a88930e0e16c4392828d02a2052c3638df119ba34447b580511c7e3fd26f1c2810b4338543e68e191f52383c2d08e1109ba392a2d0cde31bee017c70a85a11c2614447674e4b9bc637dc70a8e1d0b42384c35785110f9a38647d48e0f1d1e218c7028f7702a2337401385ab0a4e128c46f8edb1ed6392a6fecdfd0945378e70a8f7b0b42384c4318e05022a052c6888dab08f2378a7bdce151c3a168470986af1eef14442d845a18f9a38647d48e0f10c6381444984e70bba17944988cdd0b4213fc7088e671bee35246888f6d80b6050c04b8cfe9ccf139c2f28e6719b92c1602d8143011916863e68e191f5216847074893960a385437986f71c2e224c7084b05960a0a046fb4b058a2a1c145824f6b804a0b0411d4ec380560de411e4cfb80b201744318e05011a003400c8033005e37c466e82c1047633ec4434ebf80aa414a747c6cd0d96383c7d48e189d031abc2d84e678dee15c46888d5b1c9709cc6f84def888e39fa6dec5751b7937ae04882c1004a013c0b281e5104602d26f3c58d1c1e08d47028cdd05e6158c16085331445378e02883010df241226f0cf971b5537762a78e129bb3384c70786df01e5375e7f584c89bab1be46ad4dd18db208ec75384a49b9b292c6704dc7866a25d2411cebd1045218e4318dc69b9715fc7084dc3891a38726b9cdcd1c21223611e8df090c70a3c703888d10c634c414982851c2a37c437c8f491a9f1b3c525ceef1ae522366a78d1100a2218c6988a4b1c260a3c703888d1c1e00ac1428df10db20de411e88871c7a0a4c70a86f91f7a137412b8d571c220c2c48b87111c2d36f642a8e16960b05ac7084a4b85260a3c70a8e0709ce36f470748639a9e34440188a4b1c22018427f87af02aa053c1498279051e0a147098cdd1c2a37dc7038df100a21b3c0128b0509ce383c72185e91c3212d41bd8863047a372c6ab4b059496384403084ff04f237dc3d7834f1a9e34445828e171be618546e18d569497353c6888a4b02aa37362b88e129b933bbc1f9823c949700c413c8df71b921ebc147805d05260a1470383e91aae38546f8893b0d9e22547778a4b09c213747098e0f1c8617a470c84b506f6153c11e802519b937262888e131a9e37162b88d109b87069413c828f011637dc1f48e0714970ef45254d4f8292016c1498279051e38546fb8e071b9222347078dcd1a9e139c26e8e131c221ebc69884d1126a17d46dccde51aad353e6e6888d1c1e0a146f882931c2a36e466e80250d9e37241478e07029237146a780311b86384a6e7c5270b5937364468e0f09b202246e24dcb9c7e3ef2446c28f1c0e0a4c6de8e1490cb21944464dc98df2371e13c8df69b8b052402d808d052609e470a8df71b72371466e801500b6144427f8e131c22341c67f88d69b8b36e466e82851be20094367828f1c0e37147098d0711be3b6c7a4823d1a620dc41bd8e190bd6067a6e2c1491b72337414782851be20094703805b0a221b3c3d78dc39a623d2444788dd0946149c2d98dbf8d5e38726dccdb91c2609e414782851bee37c437c8dbf1c1e139c6ad4dbf9c0e36f67d487cd1c3136e60a4805b005e14440464d5b805a))) (q (ReplayFast.packedGroup 6 0x1da354cd031c2a1aa46ab88651be21b3c44948658b4232843548d57009206cc66e84d91a0638542768e1309ca38442758e0f1ef6006c63d8ef10a7e152c303807309a220e471e88648d53340c70a85a1194213b470984e50d51224e0d98cdd0b4232847bd801b009201cc2d08ca11a0638542758e0f09ca38442768e1309b206cc66e801b18f620ec41c8eef1c7a08f443288931b7e181c29f84d30d721afc6924dbf8a9617842598f1d0dd234c41c08e1890cb340c70a8e1700da019c43248938b4232846818e1509ca3e0c70848659bee3e1c68846078c1a181c32941b39a0638542d08ca10366136427684e509d6384c7088e0f0076153c8208ef1096a1b1c35c86e91be217242f489171c32007c6988d570702059416bc865047906ce70b8d031c2a1bcc2d08ca1036637c436782d7009637dc44982771c0a1c7c49b8f9b205201f2449c5a11a0606cc15085a119420b5c0238d11009637dc022831520450b5e6818e15036637c436782d71c2e1bcc2d08fd51941218e29384a28d5b185435641b385ae168465081b31a22011c03c81b31a22218c7088e171a0638543798f9b126e177438f8e0f0d8e410444941b380720b5c4318e111a0638542d08ca1012e019c00b816320aa35ac0ff8ec100f220e471e892d1b7e17d40de81b31aad3b062d08ca10092012c6ab8df7037a3b0282ac8631c22019c70b8d031c2a1bcc2d08ca1022a0514702807d1f3624dc2ee8e0f20b2012c82a50599c2e340c70a86f30b42328403e8f9b126e177470788391c7a3ee482a4dbf80ce043426b82fb0e3236fa82bcdbd00ed3e1e1858e2285af3e1c4318e110b4232840108e0f003e37c437690411c26385c2ba8d11012e019c08682fb20ae1684650801d1a620084707801f1be2218c70886ed2082384c70b85751a22025c0338eff02de3e1c0868d6b08de340c70a80190de631ec38f86cb1c3217c41d287ab049e113c16b8426a0af168465080211c1e00046818e15126238f471190559bee1c64829c4f109a53e1e70b8d031c2a168465080211c1e007c6f8801d1a62006437981151f0e3864365871f209f24dc824cf9b00f9410627790309f0f1bb42f883a50976034c12748639c2e218c2bf856f1a22051c70948638b4232840268e171a0638543798863003200ec70786cd1fa936fe7118df690c7385c43185a119423e1c70990411c2e1684650804d1a06385437990490af615dc2648f871c26028c63c8c7d1b7e01e441d8eb71dde4144707854f1b123d6c15a844d19c207e46f886750dda12ea6dfce171a06385437985a11942013482484c90bea3e1c709904f0bd636fc31450518d9a407a827ce170b4232840268d031c2a1bcc824857b0aee13247c38d031c2a38643658e13014631e463e904f12663adc80f8e0f0a9e140c2f48f1ca09f340c70a8e190d9641e470b50499f0e384c2d08ca1009a23ac42180790b423284820c01f004237c47078db98dda140c8184d038b4232846dc8e051a0640a609b8daa9f8b1b64251823b0a4e0ad47ad4f7d8dbe14148184d039b72381470b85a119423f14708804d1efa340c26f8cdd1c1e006c4a38d31205220ec41c8eef1c7a3ee46fb82751be20b0411b903b86f240e613f8e06a05316846508cdd003601ca7bece171f8a384437e85a1194201346dc8e052052383c36f8f7d1bee0c0c2b782571c26226c2828f9b206201dc00d8cdc9efb40a47078e171f8a38442d08ca1009a36e413a8f7d0dbe14148188cdd1c0a16846508df1003e01dc41d8eef05823dac11b86d704fe386470383791a6240d601f8e42a06300ec07950299c2e3f1470886fd0b4232840268db91c0a31e463e802100ee15dc2bd856f107620e475b8eef1c7a127c7dc84c91bee09d46f886d91ed6407e25284a30cba16dc807c53d11de230a806c1b50bea135a7dcc6ff1f713f167e280670f6d3f1668885a119423f147dbc021003a3eda7f5c06d1df53f167e28e169fb71bfc4a54fc986f63faa7e2c5750afe3f147e48e129f9716840398ca09f8b16846508db91c0a04840238e170afe3844772806d00e637dc41c86ff1c7a252a6dcce170b4232847e58fc519ba006c143829104f637c47038df70dfe3f6c6dc8d11022e0c2c803cf8b04ad3ff67cd80729fcf01ac7724db989b216846508fe71c22019c68c8e8f0bea384c2748e0f128e3f3c6dc8d309fcf13642d08ca100363f2c27184df1c26383c0a686df128e34c41bc8f7b00e620ec41c8eef1c7a08f412b8ebf0dae0bec6ab8e1900c6179c64e84b89fb7385c13d8df70522381c2d08ca11f8a337400d8fcb1fb6384c7d18d11029a3ddc7f34ff38a4e3fc636c84a29fcf385c37f85a1194201dc66888391aae38f412b82fb021e083c10688109d1f1c2c7474fa38dfe006c08b8fa29fb7385c13d8df7050e37c42d08ca11f8a337400d8fe71f6a15bc7ed4feb8dae08f27f3c4d90b4232847e28cdd00363f2c70b812f00ee20ec75b8fe91fce383a7f4c6d911e53f9e279856f1c213f8e29087389fb738446888fcd8e163e127e5c5a11942012c13d8df69f9313e4708486590ca061a7e3c6ff04ad3f1670b827b1bee1bfc2d08ca100960a1c6f882911c0e3f1c12b8ebf05f60c2c6ab8fc51a213f1e2d08ca1003e226c7cd807900e613646818fc71c21340e2d08ca11a06137c01d8e0e9f8f) (q (ReplayFast.packedGroup 6 0x96415a8de11be20b7c11f8cdd0122045c05a8f1b02f60fd44e44de186f208da395cfe71c0a34c41bf85a1194203d4703801d1a221cac70a9053107620e41438eef1c7a37c46f0837905f63efa395c4d90d8e1b3436786cb1c1e37c47608e1886ff34c42d08ca1003a34440238fcb117237dc3958e150df20dfc70985a1194203d47038d11008e20e47cd8e3d126e3ef46ab908b1c22139438f508ba11606ca395c37f1c263f9c7028d310b42328407a8e07003a3444829883b10723bbc71e872b05f63782829c5a11942011c7e5cdbd1f95378645c8df70b42328468880471bc2095a7f3cd310b42328407a8e07117237dc00e8d11008e0484180909100e6385441c8e3d1fea37861298705077a38446ab84f91fcd0dfe2d08ca11a62007445c8df701ea381c6888047024601cc41c8e3d06fe38548298e05060237847fa4e679cce3842829c37f1c2a16846508d31003a22e46fb80f51c0e3444023812300e620e471e883b1dde1cac17d82571bc3094c1de8d570e0a3782757c5711bc33f3c708472b86b60a1c15a823b1be10dfe2d08ca11a62007445c8df701ea381c6888047024601cc41c8e3d10763bbc37c8f492122388c12c8df11c0a0bec1ad83f307ea08fc4e440f581ea34c20b3d0391a2103d62d08ca11a2236f48298e152122381445c8df70df2168465083ef003a344402381b30eca31f48498077107620e475b8ef71dde38f44968e2304b20c1c18480f51c223784709816702ca0f0c3958e0f09e20dfc367909486ff0fbc1bf8eaf070242561418df09d5f1684650801d047a061c6f885c91b7f1bb46df437f8b42328400e8c7918fa38643e986e90bce255425c88bf008237c41bf823c8e571b3425284a30b9e172c29487d312aa1cac487892a82cf34448298e150b42328400e8047117237dc8498077107238f471183ef0df2096418480f51c2206cc3888d5700d6380207ac01d008e01dc41c849f107613242be80f51e3605940b4816707963abc3004de183661c4427b8917099e355c2fa81651bc1424e2d08ca1003a011c0d984d909da13947098e110e22245c2678d570bea05940398839125a3782848c8b91bee1684650801d1a22423602381211f163892845c711122d414e2d08ca1003a3444023905300e60484841c2911c09414e45c8df70b4232841458df1003a344402388391c7a0a4470281211fea42043828e191c221b740d984fd1ead40e62d08dbd194122e68298e15117240e2840c6d7070201cc444823c9173414c70a85a11942344445c8e05024206cc3898047211a37c400f8fcb107620f477788851f9238648418d5721020dc41bc8d310bd6422c0ce508380d2414c70a85a1194222e4702908d1be2007c688804702423f2c41d8eef1f92386436e8eb703661c4c840837106f234c40b6872509b2420c66e82f31ed60b044ba86d902b614147075083a10600dc70782178db2085a847c6931c71423682982751c29422e0f18dab040211e4117508982be038a843c427210b1dec1b75083806e17c400b84bb018a0682840c5a11942007c090804700e620ec7778fc91c321b7411e82370db20b047078cdd1efa41fe7098bff8e4a13cc5ff50799bce3b0c6f8506d8d5e16ba6f3c6c70dda1bac6f38e0ea0a706cc389906d1c2201b478085a11942414c707802103661c4c8368e1100da3fe43668d11008e22e4702812100ee20ec75b84a31c26135c269862320eb164453e505383661c4c8368e1100da414a839c03b09690fae27883eaa0db41b470785a11a2222e42b88e130a06387435785ab0b62153c0ab506d8dee168465084e5117238146888121008e31e463e80210d9a01dc41d88390ae215e42be8eb7093e384c25184c90a4e41440518e1d20d31abc0ab85aea0c71b3c7b550618dda010425d505b81363c0a82cc8ab0681415e37b84e5003e415636788649f3f0acc2134f4d8e6a0aca45cc8b904f6385245cc1b30e2634442d08ca11e9a3e7c26c84e5117238427cfc5a11942011c1378df1003e415a7c1c02100f13d367a6826f1be13d360d983170b42328438986cf003e20ec777823d06e209dc7038fc91c323d2470bcd031a61342e2f587ab0fda194c3038f4d02e2171a2f7c1b309ae1dbc36186bb0e66229c63d85ef0c0d340e0d9876f0bd61aa636186bb0f5906ce70b8d031c2a1aa46858df1036634963679078836734946ab86a90366337470b8d031c2a1bcc2d08ca1126e3e6c7c38d1100c63e7c2d08ca10366337435489371f363e0a814c6cf0de6292c7b54f878036011c8444f7b82da0e640cf4d0b9f0e3e6c49b86a91c2e340c70a86f30bba1c7c7bd8e0f0d8e1b2c70980411c3215bc2f38e111a1612e27c3cd251aae1aa40d98cdd1c2e340c70a86f30b4232847c380451f3f012c0268df71c223e7c70985e51c1e3f5630a84f11aa13e7e38c89169f0f1aa42d08ca1036633747c1c01b1eef3ddc03b4d258d52168465081b319ba006c02480791a4a37c42d08ca100921aa40d98cdd1c2e340c70a86f310763e6c75b89371f06384c2b788931a0e384436386cb1c1e38640208d0b1fb13e0e7cd89371a4a37c47bdc6a91c2e340c70a86f30e3e177436386cb1c1e38642818ec18bce36fe02084b89a4b168465086a90366337470b8d031c2a1bcc367871f0092006c7cf489380361bcc09788659fa6) (ReplayFast.packedGroup 6 0x19c0d9871109ae2ffc2f74d5599760c940e2811297ff06cc07a88b90b4232840248bff00ed0b2670a81b30e2203d40338ff90b42328400f823505920ccc096906305420a6c4478cbb1f360f5403b80491aad0b260d9871101ea019c7fc85a11942007c1648d27911e3e6c08845ef8c2a355a164c1b301ea381470a871100ce3fe436785a11942007c11e82bb1bee09dc7038fc906f238641648d30822301e4088807c859303d40d9806719760c6c38885ee857738542d08ca1003e338415d82c90d9e08f40d980f501d21d9463c8c7d0096344444d8f9b1eed344637c804b1c4609641af845b061e22944234cd78df232de367871e97ff2ffc27b8e1297ff03d403381b30b423284097813b1aaa3372461c68d101922e60338854911b173c65b437f9f3624dc67d41b79d6e012c01086cd1e361294251851f0cba06262c381679062230a07ac37f036e16846508d11008e0624707802102ce01dc41c8e3d117237dc5ff8ff504b238141d98cd71c2a1b3407a8dc3080503d61bf81b70b42328468880470312383c010816700ee20ec77780f506e20e644464cd7917237dc2d08ca11a22011c0db81891c1e00840b38077107238f45ff8ff51c0a0a441bf4bff86fe06dc2d08ca11a22011c0c48e0f0042059c03b883b1dde3adc07a88b91bee1acc38286f90946384470a8527051637c411d82b5052238147b58cdd006e085c00a801301c23b9c0af437f836e16846508d11008e0624707802102ce01dc41c8e3d117237dc1bf83b307d209645fe8fd886ff2ffc66b837f1c721a541bf4cd79c0e22e46fb8d57077a2ffc6888dab04223d825ffc1b3100a38721bfc0f502da06dc2d08ca11a22011c0c48e0f0042059c03b8839093e22e46fb81c9039a01ac2fa8e110e0a13220dbcd110b4232846de81b30b4232840c48e0f09d6385438384df1c22136426785f51f9e355c45c8df71a22011c1bf883910ae24b46d582011f2e06dc00383bd01f2381c18090829393069c78d437f8312383c2d08ca1004234440238072831303d445c8df70b423284688804718f231f40c48cdd128e17a470a837f1be2007c183903900ee13642768ddd1e390c1e367801f0df2011c41d88391dde38f4670823d129a388c12c835f08660c1c1848489917e227c167437f81ea00fc2f4818919ba3444376906107d6153c6b941898312385407a803f06fe390c70c86cb117237dc37c85a11942344408b8091008e06cc2f484b9096a1ae435d86ed0a4e37c424488950e57349c12b44898b42328400d884f1dde02dc11e81e307230dc40ce437f9a22140c2788d72853b1b048324189928e03d645c8df70b42328468880471a62007407a8e07053a045403980f11aae3f9c68885a11942011c45c8df71a62007407a8e07053a045403980f11aae20e471e883b1dee3fd4702837f1c2a0e4470781891d5e384a0c4c1b30e0e1684650801d02a636ac66e81e50312386436e83a18a1e1c920c4c5cf06fa06221c8cd31117237dc2d08ca1003a344407a8e07053a011c08a8073107238f47fa8e0506fe38541438df10dbe06cc3838dcb20fd0dfe45c8df701ea381c2d08ca11a22011c698801d053a045403988391c7a3fd4702883b1dde3d246f8837f1c1e01043768ec11c2615c47df8e1086ff22e46fb85a1194203d47038d31003a3444023829d022a01cc41c8e3d1fea381412c8257107a22141fa837f1c26054c6d58cdd03ca03dc117437f81ea381c2d08ca11a62007445c8df71a22011c14e811500e613ac3668e1d10763adc25285cf1c3220e471e8eef1e9237c46f3825705f63fd470281b318f6341c4e48cdd007233e412783910742335a14ecd310b42328407a8e07117237dc00e8d11008e0dfc3958fbd1c26048c039883b10723adc71e90531fea38145ff8e15053a3f2c7078d07091233725ffc5a119420074023812300e620ec77781b30e0e0a1c6f88379047a1b1c36c8bff1c1d414e68885a11942011c45c8df71a62007407a8e071f7a384c091807301e2355c7f3c7051fb31be47088fcf1c2903c641c892d1c7a20ec1de816504a603c410a4fcb8b423284698801d01ea381c68880471f7a384c091807310763bbc7a485711be2384437680411f7f1f3470c85e709e212e27dec5a1194234446de8fe71c0a34c42d08ca101ea381c00e8d11008e01cc41d8eb71b9637c47608e0f1f7a0a1c70a4fbd8b42328400e84eb0d9a128c70e852720d93b063768041050e38543e68e190a063f626e5c83b1dde1684650801d03660de47a4823d1c2a1b643838dca891320ec7778eb70b42328400e84890d8e1b8483c84eb1c29122601c883b036631ec127843f069a0a1c67c8e1507223874244842687233bbc75b85a11942007427586cd20f2129412785cf07223862395c37f0e56384c7f383531c091cae15a837f08ea34c42d08ca1117237dc00e8d11008e048c039883d11561cac702830106791cae1a9837f9a62168465080f51c0e22e46fb801d1a22011c1bf86b30e56384c0918073107620e47778e3d1fea095c70282fb06b60ad44e48de11be127262d08ca11a6200746888047024601cc41d884f056a0b7c66e80910172149c2998e0f1de215c42788e108e570dfc3598d310b42328407a8e07117237dc00e8d11008e3f9c702872b00f2257441d883905f6213c7778e3d06b6))))) (q (q (q (ReplayFast.packedGroup 6 0x3a463c8c7d042a3844107806500c637dc6ab870505c620ec41c8eb71dde38f424f893b17fa095c2648e0703560f0c17d82fd0bee0a2c78d876f0a1e37c428f87271c261b648158fe9094a08f43c788ff0129083e70782151c221684650802109b207a407a81b318f231f41078df10db20aec66e8097045e355c171883b10723adc7778e3d093e128c252823b047a197421982b70466051c709852907f237dc3828bfd09920f141af86850b6e0e8a1fcc32505a2044c2368fde846703d411981b285c713640f4808f0b42328403b813b0a1e384a117c0f50b4232840f484d91c1e00841078df10db20aec66e8097042a38440d9822f1aaa17d46fb87050992238c4758eef07be210c11d8257066e01da15dcf6b025a3322117c20f1be208bc707423399fe04341928df6845f028c36c82151c221684650802109b207a4047850f1c2604ec03b883b10723bbc71e823b047a0adc11781cf076608cc5fe80371bee40ec69842338b42328401086d909b207a403b883b1dde08ec15a8eb7094a17242518527107a221407a809701ca078c6d5862903961a5c0ff8230845f023c2878e130b42328401086d909b23adc25185291dde08f40f4871d01ea03a463c816302da3c6c698884506f222344aa87d4841f383c10a8e110b423284010808f09b207a40d9870701ea09d414582c91bee381c41c883d0e0a38f424f88851d7e095c12c84c91aae0bec1d985f50ede340c39981ff041a083c6d5813708f208cc11786970576337401c809719fe005c0a38e651c2618a42c8867114dd0aee2fa808f04ea37dc1458e071c7a07a4382825907663afc6ab81e51e0a34c210ac4fd011d07a604785a1194201240268e66811f06cc2d08ca1011e0114024804b009a355c6fb8e110e263802047c08f1c2238540f48d31042a384c0d9871101ea019c7fc85a1194200742f7883b1d6e135c45c84f10c46383c3669075094508560d980f509ee22e20f4c2bb1be200f407a808f1c22019c0d9871109ae22e470a8c7b03d2381c3e68e1d1c3213c427b860d0c421bac1d28edf2086342c00a86c30a4a06142b141e9857637c470a808f1c2209c41cc8df70df208544988e3d03d1085670a82bb1be209c46fb86f9011e384470a81b30e2203d40338ff91a1222e20f4ce2304b20bec1d9840303661c4463d876f1c3a201436187350916109c0d8c16f06dd023e2d08ca1011e0064010801d0036383c6988cdd057637c437681e90bd20e640d841e9857637c43768e151c0e1f3470c83a50be206c68308185849e036c0ce408f8b42328470a84e50dee0aec6f880f503660b2441d88391c7a127c49684c9030a07a47118df700ca0c9413882d11c0e0ecc3e68e1901ea023c0ff8215036234c40b182a6811f044c502808f1a990b767a6842685a3019465d42a78bd63b7a0f4c2fb057637c42d08ca11c2a13941648839030a20fc45d883d110a24b407a81b31b5607a46fb8065197609bc13883b31c0a381c09b87cd08f238641fc86eb06e2387415381ff0226043c0068097013a058412782f50d5e1fbc2208818854f08540d8822f1a62058c0f1803d0bd606820f4ce150dee168465084e5057637c41648839093e13240c285f71c7a1a147cd8937107a221441d884f01ea03a40d9876518f231f45fe893b08b60f0c0d781ab1c0e206c141851f054e381409b81e703d20b720f3c51f1096212447d863d0822161c34d8477046506166d580f51c2a1bdc2d08ca109ca0aec6f882c91072127c26485f51aae38f41718df717fa0ecc71182fb1a0607fc031883b109e3bdc41e88851f3624dc1688e071e0a34c41418e051aa6073c66e85a1194238f471182fd1aae1bdc272849f099217d45fe83b301ea018c7828d3108b603a463c801502c633fc40d851f109621240a38905116e384c1e58cfb06be17743658185030e079c2db85d09aa7079416e4d0380c63e240e942dd8b42328409b8e1509ca1bdc15d8df1045e0cd438f85dd01761b2c70785271c32179c83042d19c7a37dc5fe83b301ea018c2d08ca11c2a0aec6f881b318f60fbc3e6829f1c32354c3758cdd1a06074c0ff820d1b5604ac6b98d31007a0e9412782d105ba421a6b9c1e507ea08ba681c0f500c60054007816302da33fc6988355049e36ac1b88f7285c703d403182bb1be216846508e1509ca0b2441f88bb107a221441d884f036632ec192826f04e238147038d031a620b8c00a81bb02250b8e15d8df10b42328470a87cd1c321bac1d980f500c636ac23c83f906e204dc1718cdd00723eea171c47903ca08bc0ff8113001a023c171824e9a070aec6f88e1504e2381c3e68e19036603d41928713074a340a164c5a100f2328215dce1501ea03a40d987650b42328463c8c7d046a007c1648e11009a139415d80651bee0a6c199807907a31b3c00f883b10723bbc71e8ce1047a388c21982a51a210aee2d08ca11c2a0b2470884e5009a007c1e88cdd17fe35cc6fb8d27057535ce2d08ca1009a13945ff8e05003e03d40d98713064a09dc70381110b423284367801f10763bbc11e8fc91e920dc470b8e1897ff007c0968cc920c50f462d08ca10592384402682351c2a03d40d980971aa60a6c192810d022a415a164c23501ea06cc2d0871100ce135c1648cdd012e354c150829b19760c946aa83d102261a4c79745ef81ea) (ReplayFast.packedGroup 6 0x194432586450c9e07840ee820f2197044c77a50c596fa194432285671896427629b8a229283429c20c842505ea19440ef81db0c8a078477f803d0ace25046258b7d177214dc1638a8b03ca2f924a0c6450ca207840ef8eff0ace429c20c842505ea00f401981e103be3bfc00c8245213a0b1c4a08b51025a431460690c986061bfc0258cbd868232f412b50c583c2077c77f827104ea311c37990c512a2431e7b18110a18b107c21184d909ca13b46218c45113a354438c89170c260f9a4a0c2c703b614dc3689021159e2a2c56989410606237425184a703062eac5a1827509d62ed284ec03303c2077c77f801916e62cfc36890c516da09d45bc86f3213943160f081dd06061bfc025825711363e6c08990c3841e2d8a860c077217f3d8c2ee50a5a17e42945bd50bf85820b1c60150bda17a0c141808c16a17b194432586450c9e2e441818ef4a17707840ee8112a173044c5c950b7981a0c045cb50b583c207740898e9d05f604547ca50b3999e01da858c45908fd42be85785350a622dca857cb770a6e3112856c14b1d3942ae12b8fed173d42a60a58108a14f077c0f08016a14b0b0c5b550a38066005a850c1e103be1bcc84e8016a13f045474e509d83c2077c77f8b73003200cc59f84eb0e3e24dc7cd81e103ba01f4107811502162d8a7a2c67308963d1284dc25f04c2135a466c0b303dd22d645a88cca1331ccc32950978cea027c32950959d4200dc7d75093845625c2848c1bd0386005a845c61d0b7a18ba698c3a51a61421e32b8e129c531e6c3d086c48e871d0c39f8e28921711ac34981c51e5d1b0636086b90f5920c6418890aa10711ac0e0821091f3196c114903b11f21a7a83fc5990d02196c114903b11f21a8283cc22301da1664104906590f21a8a829c6a3027e218449450458412410e43c869ea07710e405581eea07316c42b143879ca60b041c34e299c521c7a815c07f069e057a7f3c4510fed3f6630486529c3319ec70c4faf8cf63eba7e5c42d066a3f2a698c6eb049d0cbe348880c86570cbc20e832a925f195c698892e9f970a941674fbf8b6e23027dec471101d3eee0688ea09f6f19b434688130d613ebe22881f89c3b11447508555093107de06881f6856f1e4c3a28e1d1ca625844b388bf11620ada7c4c65911a93dde2228467102a12527b9c2a5066e253a0bbc5c502ed20a641489669ec3119c40a84929dbf20543fb4ed58d223c92765c46306a2123a6abc1791aad3b060b8877d0b8d3abe1ea80691d953aae3bf81b09d2b20944704e67892e06e640b81b89c873a541c14e3b81a23ab2716c34d092938763a286630fd1386622887f89c2f198c49742b7881e0adc1c14e1588fa10241c24e138a3614f2708c6e30f5a1b0c3ae4e0f8dc64072414c9030ba51ade41486b69c1b0ffc2474e0788ce123a702c66d089e1a34409846d0ff22034407874d1bb1380e06580bf002d380637284b89bef39b43f2426384c60f8a6f8c83b00e9379e72887e69bbb034c0b045398a3614e26e0c4371b8121f622e8687035e1ed410583cb116a21f26e1c44d1b85376638781a29b9717040bb490590ee24126e1c66f0fdd37061c288b112ce1f926dec43d0cce1cec3f34dab847e0ea245dc441069222ea6b9c0cf1d41355e3c283aa9aab033c0fa4d538a36161a6a6c065002d17be35e85ee954711045514d3192d623c434e4d0b8cbe2352684ced50b0d337622288c6907f11bc41f4497892e32862208357154531f635f872498f33a541c24b199c6e2352551c467102e125224bc817092d2a6e32f87910fc9255631c853c91ff1e4447048fb832a07e224bc497087e119c2008492892f249c24b48c786a222ee2318494916f1764329484b8cde3cf2424c35f117d07c60c181f0892f169c24b8a6e907f040c6e94497909628a424b858d0a3620fc219884916322a6c33187450f2602cc29e88470fd120fe28d8a97162a199441f48498a3628a42d3875f092e16a42c6884914fd212e40b84670cde110c0fd8153092921263a2866308660d7c233868d102e2034793870f07e61e4c3f4896712d222c44778385070614f429c81790582028c0598d1b154612741ac8aa91c06187c776449786b21abc1ff8496908f231c4b548458a4a194a41fc745125e02cc413c96911de14f23f7c0cf03f51f5615687588d3700fc6e0463d8dc61ea42f7c6c30eb1174623083fb1c5916862f587aa89172adc0598a8288ef09741934411816628a21fcc66f1d550f1633781fa85c71b647b542bf92ee03dc4b9422f8dba1b7c706420f808e41120d9cec3111201f207ac0370342076c0f98652812b01e441d88391dde38f424f823b17fa132415f82b7078a0f0c0d588471e36147c413408f836603d404a88b91c22023c13d8291041e37dc70388391c7a24ea107c3f905c6083a0f4c1b301ea025445c8e11011e0fe417181e90e0e16846508079107238f4117876f0d761c921fcc1b301ea025445c8e11011e1c1c6ec42e3811e16847db8ca08593018c71d4095811e142404a4233827601f2117c1e901ea06cc17d83251bee08563828256812b023c39184d903661c1c07a85a11942383c01080951c0a0c6c14882871c0e37c436c876f0d86083c41d8eb71dde12947e4823d0b923ebc70c420f83d20b2204ac5a11942383c010808f09b207a40d9870701ea)) (q (ReplayFast.packedGroup 6 0x1dc41d88391dde38f486a827516da1c147fa50d596d61b4c869d0a504762daa857c04d03c20774089832516da427e38290b4a00f427c026801921760bec1928b6d0e0a401a576c345214e00640968aed215e434c02690d521b22e7485d82fb064a304c3828257216a225426f8eef188e29040208c00a1b3013436484e50dee219286ac04d025a006486a90d9188e01046008a411ffb3ff444750d9825a137c34550d58d92139437b8fd39fa63e1a869c01921a204b41638c5521a620ec454834105f642ec1078b98a1a71b2432881df0c96191432781e11d6e3bbc5208e591dfe310c29b84eb094543463888f00a19f3e6c45650af95da04b416390a70032433c29a90af18c2010403d90631116223c4558f9b06820bec85d820f1735433e32886450aca04b416380710832109417a8af0a18b012c37c90b495e7136427688b918a92bc60b089b295db04b41a290a700322bb43698f6b111e3e6c5788af320df01340394af38da63dac4478f9b11163af409682c700322bcc26c8073000a011c05c853521892bce3698f6b111e3e6c4458ebd025a0b1c15d8f87000a02e429a90af1736314c27988b895e32bb43698f6b111e3e6c1a290a7003207840ee8ee715e20aec7c3804d00962e648378c0e95e32bc438384d915e6137c32287070ca23ec42b38c511c8f1abc2d54af38c8a10643fd86d31ed6223c46e82c70032109417a8c5b0ca219147d88567188614dc253879115e52bc63698f6b11163af409682c700322bc405c8005057613647234af18da6006429a8af1219e136428284f30576013462950cf8a4e179c69a50c5973622e46294bf58e0e3e02578c5370dba1b4c38390af0e4a136427c82bb009a310a576c3450e0e0b1c8538419084a0bd432881df0c8a07845fa8aed1dfe1b842b38a23074242ba576c2c70032106421282f50c8a2fc402590cf0ff6301c862870700e219443228af115da3e042b34aed95e63e043c9879100862b4c0cb8aec95e319443228af0a19f04b41638419084a0bd432886450dba43148678af18aca2bc2867c7071f021c945fb84d90da2432681384a2a18b1c1c29b853517ee3e0403d4bf5868a09d45fa90a183c20774837c32502252fd609682c700e2429c00c8b8d17ea0244850883b109e02e429b8bf70a0a41ba850c019041d41be038852702ae16b2345c5370d152fd620c842505ea1944322856502b601ec29a89b2950b07945f04941a15e2bc237dc5cf07022b521a2c425083e0d1419682fb214e106417a81e103ba1bec542801912822fd459f803500662dcc8528b6b0da20d0411d90219dde22a25fac2c7068222a44418eef2042290456ecadd008200d45a44add96a200cc5fb49418ca219145be8b5b058e00d42b38c4b0a6e02144d946fb884a107c1a28329065a0bec85380191282429437d86d30476222c4558341084a107c84f832c9283109420f834506520cb4853841905ea19440ef864503c2077477f856712822a1608a810a928307840ef8eff05f600644a08a8515ba2fd416383411ffa22b275acbc51866387e1ea8f9297eb2dcc26f8bf495bb07840ef8eff00ee20f44558341058e2dcc36890a104ea2de2542cb7d18960b1c29b824504ba09c45698add07e630f24a0c1e103be3bfc002894100fa20ec41e8eb7109e22ac5428b7d20de312a542c049009a2a141a082c716e62dd436887190946245c8574a858e522d9c5e282c70a6e3ad24a0c04d09b22fd4542894118b12fd626c894116e92a1616383411152220c8108c4312831c647c246fb8032194432586450c9e42945b5812d219e0d044568f9b022201cc26c804d21a10d168538419084a0bd44a090a5218a2a1437d8e1f169204b41a290c917e10d164a08a851c3e1bec5a4812d0832109417a90a7218a429400c90cf04da434c13f8bf521aa20f4455834508f22f5286bc6832089435609690a50032194432586450c9e083c0398b8d009a3964747856500f614d451150d380322d2409690cf054230041ea8bbd009201cc37986c90ca2192c322864f107a3e6c4558937219a1c7c5c684d909ca43467c28e58a19f1bc438c870d17f2300402686c909ca219270fc6fb150a106421282f5214e250486290a503c20774520888b1156433470f81131681387e37d8419084a0bd48538941218a4294520888b127e22ac8669021150a07840ee8e1f02262e5a70fc12d214a429c01f81e103ba044c20c842505ea076c5c28157131e07945c44acfa176055a37dca850832109417a90a71282431485286450c9619443278e1f00322dac59f86d30476221c71e86fb16da2ace0258fb88df71ca45b586d3003208ec7778933110e24b420c842315662de4386827f16e21bec49587710d8a1b745bf83a906f62b6237dc6fb0dfa2e0478a8b7495671bcc38f84d909d613945b98b75007e3f546a8889d16ca2d9c2fa83b3009240ca542c419084a0bd48538941218a42945678b6b0da600d4394801903b6077411d888b127e22ac3a490af21522d8c1828a8515660d0410d8b68a15307840ee90a8959f191432890a7006a159c20c842505ea25048628729214a07840ee8acf0da62904445893f115640843a490af219a42a45cb50cd860a046c1a04acf806a07840ee8bf70a6e2b3c182808502122e32862d0a5180a2df400c8a41111e3e6c862803516b6) (q (ReplayFast.packedGroup 6 0xe4641d8eef1d6e006456a8c2f15e2349c6108391007a2eb44468c2d0eee0e6c3d643918032076c5f983910085349e00c8041007e2fcc5d6823d06e20e047ac8c2c95e33bbc75b80190b921294610804117e63abc11e4ad590763adc00c87c7185a30c456a85c90bce12946104ad58fd6109420c8d010f562a5612482ee8f9720ec7778eb700322a5461086cd094a172456a87cb185d2b563e68c2d103e30c254ac041007e2fcc7a48bac939b077c0ee804d009601246118c0b178218540e983e107aa30bc3e58c1e833b429c00c8ae1184e2dbc1a284250832077436386e50dce1b8c61082ef17e630b44e68b4d008613ac0ce85c9094a237c4218edb1f92307c55a807700960124578419d984e2d34275819c87230e4411e419d969a2fcc0ed819d06e2349c11e49cd985a2fcc610841903b61914211864f00622eb42f983af0b9e0e0454a8ad5010a02ac4e6506f8a22299a81bc7eb1861400e37285031e03153425b4eaf8bd2179c5d6838118592b860ef81e115c2005a69ac3a106892bc65e08eaf18152b865708c2116de109420f8af10e0e1c343858c2b18160ca46118f01169a00cc0189003184a10a42998d34a00700c45d681db21522f645c981e502320c2c04289909e0301640f081dd09be3e8c85c4af195c2308400c834516de109420c8af1006200f45a682ef17e63c046159003200f0e846125003825e13a42b78fe91846237c7e788431782012403b4f1589fa143c784cc230ade3092780c6db0ca219143968de90eba143c2b04af195c20d1436d8af10e5a37a428785150852010c6f1c2410eb92bc65d68019068a2dbc6158de300662d341d08c25025e15bc61184fd15e209d460543a18db60e826f1cae1068a1b6c02185150e4934d65f98bad084a106420f842303c207740428281052a0ca460f83a702120de45c9811d13952b861a286db0a122b843924af180963f3c68c8f15178217d461781650f660f1c80181b495c3109420f81e103ba1c1c386870b18560ca4611857f21711bee0ef81dd03950d16853834518522dbc37d8c2100822fcc1668035169a0064520888b111e3af47cd8ae1184e2bc46128535025e13b405c800500ed2bc66138bf31482223c7cd8b4d0a062bc456e8c2309ca2a2a56ec9171f0a2b72578cc27169a192c20f8af109ca308c868871510212bc65f98a8b16992b860208bf318522dbc520888f1f36221c71e803f175a00d45a6801903ba2bc45708f8118461c343848c0b185e2ff478483b31f262f02578c50916de30a45f982cd175a106421282f50ca219142118565184a34d429a85e7185a0ebc1c08ad295c33f3c7478add97822e4c08b87b29517349c52046fb868a2dbc61490a70da214dc54582cd17e600cc5a680190df6128c46f884300662d3400c81108df7136427584df0df6309a55ac12b17b12a2e32286510936159c1a28b6f1852106421282f521391bee7728c22868b429c20c842505ea0d145bd86fb16b200cc8528a8a936704d429989b2951700c45db81db1bc62f8a37dc345214e1bec6248b7b003204b45458c6b09d62ad456e8c5715de31d483d8ae112621c6471e8ab318292bbe85d8325218a3052570c6f30bca318c27b8f8495bb13ac0f081dd009a1bdc03b8f9b022642d449b8c1520f60c9463a4ab5868a429c37d8c4900322dec32286510ace2a2c63584eb00e22e7c7c3883b1d6e341c631906918fd2a2e6248a8b09b2137c7728c56951731245458c03156a20e471e8add15c2315c577827518292bbe0f081dd0e0a252c8554ae19e2a07a413a828b182a34ac61d4add809a012462b8fcf17992ad609687b300ee2f340268fcf18ad2a2e09682e3111e3e6c55a8c6b1516315c02684df00ed2ad6171888f1f3604b42758f8700ee40a45cf804b18ea42ec1928c1495170b8c44788dd1f3640dc7c38fe9173e3a3c63146fb96f600640208035214a300c5ac812d0df61ecc5e68a8b18d6044403984e50096315c7ea8c14951700643d98bcd1f9e41bc62b47b3809201ca37dcb7b10763bbc11d823720c61b5c1b88c6b18ee179c3608fb08983024408d80b8868b106421282f5214e0d143d986fb058e19443228f01098215945aa8535026a2bc2260c7b30832109417a90a7068a3c0437d82c70ca21914260849b0a6e159c0ee8ab503b62a2c20c841f168e087c10e8aef15c2130e35784948983106421282f5214e0d143d98f010df60b1c0ed8add16a200fc2818b43168e04c40f2898f10aa2d4c533815721760bec19284c309822d2c12b8e3f14813c0637d82c703b600d40188f01175e378c5ed4f018c8a194401a8567058e4272576cbdd09ba2f824a0c1db1516079404289b3026a2f7a37dc0190ca2191459f8035006600c42b38b73214a2dac5768b790df6250438385131c891bee5b28b6b16e6106432284230c9e2dfc1d785f30df52bb63688ce1111e3bbc46e8933171e2ddc288885516ea137437b871e8f670d148538aed200e2dd438887b316f2434c78090c2a1a71c4400c81df03c23bfc8688b7309d61b245bb8b8f1d6e24cc38f86f509ae184c5c047b3868a2bb48038b750e221eca861caed16ee04ec8538019214a2dac36990d31116223c4558f9b06820bec85d90c2a00f2bb41a290a70032401c5b1812121b22de438390d509be3ec45b950d58032048486c8b79009a) (ReplayFast.packedGroup 6 0x2dd400f86e50a9a1a6c259848b16ca179c8008b6316fe011c8404aaf85a61c7487042d3825a006c328864b0c8a193c72c8c4318b20b0483186e50a9a12cc445888f0bce22ac7cd8c5b06821ecc3e382fb06062f1c62e82d3181d275e20c842508220bbc05a84d9033a0d142118b3f16b62d241609063111622ac8668b4109162d4c26e8b510dca400c2a6803f09662d0c2f38b5d075e0e0456c4411816a13640ce842503be107c0f08eff08222d6c5a884dd16a6122c5a0832d060a28e2208c1e103be3bfc26c819d09d613945b98c43002e1044245c425083e07840ee81131dae3e12208c03d175e04b400d8c4b084a076c20f832d172e024402383051526091457d817b1e3620ec03940b5833a077c0f08af708223d6477f906b003604b405a89d71662013403b883b107a3e6c75b88ab126e122c6428157155d321683d8b278afe2e5a557cc4b0d9a128c293906d1909122e0f081dd1d3a044c17d90c714ce16942d481db03ba0d041a18b27056a02cc2458225155d431e5f2907b17b5275e05a8af70822109420f81e103ba13dc4eb84d30e320ca40898156a0e32e845dc8bcf129a059460b81b5076609b280ac0470092245c5c34b31803607840ef8eff18b2310c863907a816b10440f081df1eb23bfc05a816715ee0674835812d00360d143738b3121a240543788713181e012c85a8077173220e4834ce3d12994056366872d00361dbc3fe8c5d202a20ec75b84a30a4e1f1c3ac87eb18b5405600d8f8700ee2e640258325181d2cc68688c5e8a57149c80a4167a1a2310a05acaf7033a3d64835812d003607840ef8eff0dee013403b8839093e322c2fa80b503be077462887fd189e3e840e58bc4816b2bdc0ce84111eb241ac096801b0dee013403b8839093e322c342883d1156215c71e883b109e3adc1a2872d0eca1b9c2c686cd094a128c32e85b70a4e14ac3ae8759056a2cc40b38091129a02d483887130ede0bec19e80f9043a41a45f75071983a1ff43f58c1b0f8e30620b3c1d50b0e2cbc0b34b318eca07540f081dd01d2044c85a8587064a23d4598884ca0d706741a2907121b540a6372906a9eb310440ce8af70e3a0d147ac801b025a437481484f721c33b3c14d50dd8dee013482b80771f3624dc38f85dd0d8e1b2c5fb8c0721ab140c2a690ab8bce12ca7acc19d16d61b3c00f8f59215641c608a8e9d20013d668688b7d13ae1bcc08a871f1ec64372208c19d15ee0d14869841121aa436c5b586cf003e43747cd89370e3e1bc437a90711eb1437e17d90ba8823437c0f081df002e19443228eff0ac2076c53789ff0482104286fc19d15ee434c874902921be067457b90e9205201ec8708c050de617945fb90eb89e2299a870c19d00f62bdc86990e92052438441d8eb71a0e2fdc27889df1172056a874c01b03c2077437b804d17fe01ec2b78571180a2e3485a8113064a2fc2814c71d0ca2192c322864f1cb22ffc814804b008e012462c8c0f17322f1c65d90e787aa0a82872cc4320ae2fda871c0a51035438600d8f8700ee012c02487cb177e42845c350df8582418c5ff888b008e0124455834105f61f2c85d8b86a1bb01dc02490dca1b743540ef81e10dce3bfc00b8b73003200f45b290db0f6643763e58b66a1b720ec7cd8eb7126e223483d85dd16fe2df437a86f90e5a2e045b687771ea943560ef81e116ea42ac37b804d1dfe2dcc01090c0a1a704ec0968b76a18b04dc0968b68a1572dac5ba9057809a415a4ebce9d09ee06742128419083e108c1969001137e42f438c826d1aa2245c30983e704e20ffc17789d7066a26c2800c121025a2d8a57bcaf7033a42ac5a88b3f0ca219148008b550ac214cc09a816113c5400627b8a6695ef2d848008b5b16a615fc5a081db0ade3a745aa86af168e299c2d28b2713fe2d1c59f842503be10640f080b303ca2d0c8628af705de00f400b50c583ba087c50a4b2783b607745538ac5043e2c9a85cc05912a540061a28b6121562d4459f819d20022d5485c85e4a0031cb40f081dd21a22d4c37b87fd16be400486981131682014c86250d3a18a01640298b4b064a2d02862c1df03ba3e842648b45218717d40e55001804e1b344718eb71dde128c83187c70a4e2d245ae86e7200142e637886f50dee2d7c8388b52a1572cfc0ce8345084a077c20c81e11dfe0bbc5a482c120522d6c39690aa9083184c42050ab8dca077c0f0875d15d612b400b509d96c21fac3ad506b8a9a40727accb8118122ffc814804b008e320c60d90a117493abe03e811102762dda693cd270e261c3c60d4d2799061c5c60b4c8b809a1322620c7fd188132261d281a095c31ff45b0481f903e320464387fd1911207e371881f190641ac645481f8dc61ddc40f8c85183a2b763968f54956b317462f881f18b527366108c2507231b94780419d95c2309c8538ad5033a00645b78345084a10641c884d9139a2d3427584ed09ca30846128c23008215341778bf309663abc11e888f1f362b74532c6bf0eb9273601a803118422eb426e84e718462f640f289cd1726076c0ee87cb178208044f549cda15a30923e5c1df03ba18540e54391a14e2dbc3288645072200d48378c21184a1584299808914c90e465708c27214e2b540ce801916de0d145a689cd156a1f2c1c88c1e956b2ad403b4ad58d9a1b3c610804117e5)))) (q (q (ReplayFast.packedGroup 6 0x300416080bb058a13c451042c58a4e07840ef8017007e2ed477f8c010832108c26c859b1aa212cc2f3861f18de0ebc1c08ad681772de40f081df1dfe30041608017007e2ed486980191faa2f2c3d9883b109e2a1405d42b9833a02d408887b718c2208c6368b5721a62cdc5bc81e103be104400b80190e32075462384e90a6626d4600803d176a31cc16282b9205e2f2c0248de300ea20ec75b8271094230e42e685cb0ae615ac1dd83b70745378e024816500ea20e4496900c98e7067405a87b716f22d5c0888c61188e14cc0f081df002e00644da8c010e4e194432285611445208e0ce8111016a1edc5ab8c6116f207840ef801700320d1432886451046158462389b518021cb43738de2936b13a46394823868a1cb405a87b716f207840ef80170222067421284190dca3bfc1778c0105821d7401f8bb516ae434c5bc801903b6149c25684b11172056c5ce89b5131e011c04884c102fa208a7a8c077199e3ee2767c03f1765334e0258f8b1f7110463db8410894f006c2538c11181a2fc4639c2e31d4e3fa2253c01b009601dc41d88391dde38f47dc8c0505c6312a208c111016a06740ef81e116f22d5c6308c130822311c77f829a8823012c096801b0a6613a403b883b10723adc71e84a30d66252c12b90df1739044605a819d0822129c5bc8c6d16ae04446398cd31826012c7dc88951dde429c01f803d188e0b8c6004cd383be078438c8017007e00f46238c0105c6223c7cd8cd3173a13dc2454cd39ff23e1a639c19d016a129c5ab8111082213dc2458b79173a31b45da8c731d9e304a639c091008e006c7dc88951e3624d40b28bca822302d42538b57033a2de42088345084a077c20f81e118aa3d4417d8329065a334c62a8b57009a04b400d81df03c2311c26f8a670f162f8403b883b1d6e3bbc1718c0118e609c461c847902220ad43af87eb18de005c446803d17693e060ef81db007a0e640cc4f599c3e2f2a7a8c0b5094e1044636857f21762e72669c6e51dfe153400b803f19a634d628190aa99a72ed4600804d025a006c8408c6e894f109420c87a9094d31f63848810959f305c6078ac38afe2e423d4c2ef0e4f077c0f0888089870ca485d433d803600845b94111825a0444867833c894f0d140ce8727094e431420883450e4e129c3d48ac30db6109420f84c320160ca2261c411068a1c9c25387a9158631f45678419083e130c2d84c7da17606740ab8af895870674212841f0b4a1e2c196900115862be64e18dc713b52b0e0ce9001084a107c1968419138642f413f848e8f53143c1a286db18fa1d72393c6db0a9a1d7435f8f80894f10445ad8425083e129c19490bb168215fc7738b52894f067420883450db62cfc561875f0eb61c9c0f081df002e129c5a88af903c2077c1a286db0eb6005c361827500862d8466981970f512be62938027217609d45a08b490122046c16086d91ed62b6e7a880b8894f2d445ad8425083e2be42538b41065a0c1469a44a78a4e3a3c5a986fd04fe129a3c5c5a51d39129e13a8b4f16ba1b54013841908462d241d482c106f63dac56d8887111e24ac46e878b094d34d65ae8419084609d413f8b49169e0ea4160837b15992be65a88b5d0daa2d6c2128419083e1914211864f16960ca418190bb1682014469a803d05162d0c2f983ab15f22d3a69acb4b16923dac71f8fb895872d445ad8425083e2b0c13a8329051609d45a5830316c21fac5a78b510c8a193c5ae90a7007a09145a185f315f3173c1be8af895872d6c1d08b490de21c343858b4b16a60c0c02c8ac305c5104669a841099b7007c00d8b6a93af1b6c7ab4411868a275c81480b5033a2de45ab8c47003604b42088c0105c61b644478f9b16620aec7c3804b173a42846094b3189b2137c42a8c5488232d5c373841116621bc4388871319b6304c03b8839216a3b5a598c72d0dce40745988f59008e42845ce4f598dce4074293872d0eb640a4623864b083e01dc41d88391d6e127c25186b30daa31bc3f590d118aa322c2fa876f101a09747764d31807a34c2598cb3114cd3b5e71e894b173934be69787f693af0d1405a819d084a106417786e70822275c69a8b7921a23154096801b1be631c4380804d03be077403b8839093e3e8464590c3179537ce3fe8c729a6b1c1c69a4b31884a107c0f081dd0b4a1dbc085832693af02d41a289d716ad2bee5708b5e93af1c1c1d0441183c2077c77f84d910aa10447ab8b568823136420884df1eae3152208c4d91eae311a05ac345084a077c20c81e1016a10444eb8afb1dfe0bbc8144afb89b2215457b84eb09ca059a57bcb5309ba2d424ebc34508221cb405a84d9033a10940ef84190846193c0f08aaf0dca3bfc17789d7167e2d245aa82c1004a418c270888b16a63af438888b91be62d0430984c10a4e1b1425987610f321e0a4ebc1e103be02d45578eff082213640ce84ed09ca2ddc7d2807b18a6418c45c888f17363e6c1074411816a077c0f0841113ae3bfc557caaf09d613b46224aaf96aa139c5a849d7882202d40ce81e103ba275c59f8b5b16922d541609063026a222c45590cd06822d0417d81610211275e27584ed09ca434c6228b771f4a319403d8c530582418c445888f11563e6c1a0830318223f5434dc7b31791104605a84d9033a0d1420889d709d613945578b6b16e6) (q (ReplayFast.packedGroup 6 0xd1405280b50b9a109420f90ad10aa0c9c510c281115926ce05280b5033a106420f90a916c625dc1808b6d04fa25062478af8915b2dcc5bc84dd16e9208e05290a7016a02142d645cd8dca00d42838f008ae72bb45ed40b5814a02d42e6857316ee19443228561033a10940ef841903c209f413982ef1442005c03d8c370832076c2118031010a2ecc1d3894106f22a1c05689ae8ae7194432280a5016a17342b0819d084a077c20c81db03c222b409a828104e60bbc00b80850112208c4d984e70ae625d24d9cc4718020b044d94ad79d4e128a550cd4f20c52a2627084e7188522b605280b50b9a2dcc14088ad16f1134e00b808909a510462088c4294432ddc160807a8ae715cc5b940b5816a05f474e49dd89ea22e2456c4e7115915ae328864b0c8a193c5ba82c11cb102d6212856b016a02940ce8345083e0c9c51089dd217a338c5118a8520c6223c46e85cd1a0e42da542cb9d0602304a511cbf106022e324eec0b5033a288409a841f084a0c9c4ee80a49443107c2128327016a02940ce8b6d16c604a418089dd83be078400b86510c8a00d42b080851382163c04489be936315c45cb499789b6311a456d0a70112299a411c9dd132e02cc4d845cd83be07842e644c3884a107c26145cd806a005a2b9c2c117ed15ae05281df03c2428a05acb77033a02d40988bde816b02d40bec0a50223077c0f080bb810a005a05ace9d18222ddc052819d084a077c20c841f03c20c9c5cd8301002e00cc177807b058226b2052c425083e07840ee8111017605f4629856b18ca029419481130afe2e6a052c11102fa2d5405d8c53009a22440ce90d316ee02d405281df03c215cc03d82c104fe30dc4118017009a173401f84df1889208e61b8bb30e4f3ff46f045cd858201dc15d883b0db23bbc6228de11d9d15ce0ce8111016a02ec13a80a48ad715ac1a2872d033a02d408880bb014a1c1c3b7817d16aa314c0268891084a107c2b98327213e30422b9c345033a02d408880bb014a109420c857304ea0bba2b9c6db0ae515ae08880bb033a02d4052834509b2275a0bec727112205f40ce80b5022202ec05283450b1e208c456853316ea15ac2e648ad988601342b7857118962e5c39687070ede0c9484f8c0c904705f439388910b1e067408890d30a4e02d405d80a5068a194421281df0832192c322864f03c23bfc17790670b9a288472c8c590582208c4568f9b1d5d2886328864b0c8a193c0f081dd009a15bc2b88c051dea0b04089807705f6411a2e6c5cd16e922460ef81e119b63bfc19e472782fa149c0ce80b5022202ec0528345084a077c20c81e1167e2d4c2998b511dfe0bbc83388a882fb0d140ce80b5022202ec052865103be19140f0817d11222d2477f856114421c9c833489182fa2242510c8a916a5224605d8b53112222a62b78b5a91231064212823505de06741a280b5022202ec05286db0e0e419c448842887772d843f58b5c82fb0d140ce80b5022202ec05286db0ca2077c32586450c9e0784869817d09b2138c2748b7518863bfc72c82c10776208c7ab8c58904707840ee90cd06823fb45cc43bb803622a4456884f000b3e6c05c800500e505f60ce811121a602d405d80a502fa0eec5ba45cd8ade2df21ddc1df03c20eec5b58eff067a15bc5be856b8ae242bc5b143bb809a0d1436d8425083208d400f82ef00ee20ec75b8ff116e615bc5be856b20cd05f60ce80b5022202ec05283450ca2109420c864500360eec11a89b505de05f42b08c4320ce10462b78c4a82fb05f41dd8419084a08d41778a2303be078400b8419084a08d4177819d0036044486980bb03b600fc25684b113622a24574815b08222ec40c1807d111208da208c01b03c20774026856f057601dc359883b1dde08dc08990b503062eac5dc825d19750eee0ce8111016a02ec05283450ca2109420c864b0c8a193c1dd82ef1cb21b6c2b785cc877705f400d819d0222434c1a280b50176029432881df0c8a078477f8561082209d4607804b00ee20ec41c884f1c7a13047dc83ba8823013432881110c8a07840ef8eff0ac205f400d819d21a602d405d80a5068a01dc2b7883b109e13041ddc27503be078415c888120cd0ae632884250c96107c322864f03c2077419490ca82fb05f441c8e3d1076067416082b502220d1405a80bb014a1b6c15c83bb0ade10442e6cc050ae7419c214856b8e0e077c0f08017095a1c92208c56f1d6e0ad400d865103be192c322864f03c23bfc2b090671896128c35985711dea42d413a8c1687770b0415a865103be19140f08bf91dfe15848338c591f720b1613a8c0e8573067408880b501760294026804b181e09d45fc417d833a0444869807c814b19440ef81db0c8a07845bc8b5718c2315400d90d309c6013415c82c50582300477f85610a2e311c55080a5002e00f45da8df11d6e3c6c0be84a0858b2de45ab8c6118aa434c15c804d09c6006c32881df03b619140f082c518023bfc2b08517188e2a845738017007a09245da8b0f03060ede03a8cc709410b1615c804d09c6006c0f081dd0ade01dc15d8c6d10761acc42784c1173a42d4089832518250ae602684e30036077c0f081dd0a66311c77f8c01058201dc41e88ab0ae23fdc5ce40bb822202d40ce8345084a077c20c81e108221edc5bc8b5718c20ae43728eff05de) (ReplayFast.packedGroup 6 0x206e5e68b9f182a109420f842309e60a1c1458c29064e30ec1f18301077a2bf2269c893182a134c02288f316b2138c27684e91036315c6358c49179a019c4a38b9f176e048c00e828b0f6603c461d48f389a6018462b84e1051a31aa449c4d300ca01b442bc22f173d134e0478b7b0072429a047c0a3011e2e7c4da84d311e63052269c85709a62d64097808f173e1634051889318d631cc143834498e7012c128806700c60a2c088489389a62d64097801b009601dc41c849f1c7a20ec77b8eb704a2215c0478b9f0b1a194432280a30aca077c20c81e103ba1be4683825918923bfc830806700c6172462b8bcd022213247c085e7035e06ac5db8c770ff6285c3c9818690af134c5ac801b025e023c59c81d51806215c63584ed0d9e31cc60a804b112601dc5ff83d098e7023c5cf80a311e701941a2831518e5215e6018857189223cc4dac4d303a7074c5ac48f38a12299a42bc4d316b2006c09784e9136a3fa461488df04f6210c60a861b809601da269c08f173e028c0f081dd00b63a6c1a2408f83be07840478b590aea15c463a8c570e220184269408f8146023c30d80a500da08ba30dc61b1876023c00d81df03b6074c137827b1f0e300c635883b0d9e3adc777823d1fd23f247a48371189231dc5db803f0be2068230dc277011d08be2b88c56811f074c7c38ccf011d074e27184ed09d2315c63590191891023e048811d008e30542ba8c7503a62f3400d8f87107620e475b8eef01f215c41808c571852023c7c68c6b1e3605941488bb7187608bc1438c02845f16343288645014615947f48fc9189208bc01f8dc4811f0f1c04787fd18fd074e60a801b008e206c7c3883b10723adc2b88c570c3638f412c83b303a5186e35986f90e0631ac63d861b09e623cc624481b89c613b462b8fcf18d5074e0ef81dd0ae2315c035861503a5069e7c88f8681f3215c71e825301f2069c40d4cbd89da1be482a49c18602270265dc06721752bce2718af298e707840ee8065022530de55790c118892f6e6128c651f7230425b5c667087a1f9a5b4ce3508fd2cfe61384e518452cde2e68061172e13745cc4b0f95a62bfe2ba8afb8ae23162576c8cb08f52ba627686cf11252b9e2ba8b7c95af107c325880e95a7194432586450c9e2e6c77a856f17312a1e0ef81db1fad26768318823a0420d020becf6312a1044660a8bcd18ae30ec631870509c6334205dc0a501762d040328b4b00c62d14088882305162d3c1de8b3f169a05f45ac82c70832109417a8423083e0f8c56f4823814a2d3405d8b4100ca05f402280b516b22cfc163882300ce2d4c5a58063168a2d2452088871c7a2ff41e38afa90472d2c5a685fb16b51ea63fe81a28d171cb4362800b08321914211864f0eb6093c7148d2e82fb044405280bb168201945a58063168a2cfc5a6841f08461a2c1608b4905162d3c1f183bd02fa2d2c5a68425083e2d6c194830316011a2e05280bb168201945a58b4d016a01142fd8b5b02fb04444eb84d90a1e05f22fdc3031ffe3ee20becb550222029405d8b4100c62d140328b4b00ce2d4c59f80b50ca219144a2856f16be2d6c384872d1f622d442b0853313c604043b74111814a02ec5a0806516962d3405a8b3f02220c0c5ad82fb16ae018c5a280670016109420c8b4702fa0bd45ac82c703b62a3414d829f03ca3e045a1417d96a61a2c39689450ede1c3c5af4111968201945a58b4d16ae019c5a9870500c601140058257112a225c71e8eb7115624c40888b59053e05f408085fb0d16208c3d48b5490471c1467d856f1a0e1b2c5ad8b5116ba1cb43878faa8f53400c5a8907b15c22d6a345cb5309c22bdc8018b548bf72d145a58b530c96107c211864f16be0fb430e85fb078e2bfa0becb4100ca2d2c022806716a61c1412b8897115604445ac88951dde418c5a486e70016076c0be82b5049e0e645a18a87168d05f65a08065169601140338b530e0a32f2004c009030d02ee05280bb16a601ac5a28b4d00da2d2c180841f01d21094193817c833b1c448094111858e0d0205dc68b02222d340ce830516b61c4c17d84bd167e024405a80a50016109420c84230f5209c413a8b5701761bb4801850309723f7417a85e90756093a05dc4bd16a22bdc05d47a98e2602940348b45167e2d34022800b0ca2109420c864508460bbc5a482c1004a1ea45a18823169e0a844a3850f16a239144eb8b5d07522d642b3837b0a6e2b4a411c1df03b609fc0cd8b570b9217a457b8dd116a11ea601282c102ca206c44390631bc22d5c13f8b4e833b0294088825f03391a2e2b88b54833b02940888069168a05f607480b503ba055c5a38201133904460748b4d084a107c5a58327060202d40ab89768177404c3458b58816b02d405280bb16de04ac08c8b4d00b62e4a05dc1370262049459f805b16c502d60528bd916d2046c0968b8900b62d1a052c0b5014a144421284190f5202940ef81e1214602940ce81db02fa208c09880bb05820444853803117522a1e0f28970936715fc60240bb83be078405d897490470d1405280b50b9a2f6c0ce80a5016a208c0be8527004e2f5416082e311163af426089b2944300b436c8ad705c526ce8568b8882fb2da405a80a5033a299c51090a916c605f409289b294430d1405280b50b9a109420f8a87065a0ca42458a20950f))) (q (ReplayFast.packedGroup 6 0x24c005808f18c604641f58b59003e006c6018b7b0dda03ca1f5c09300fe024c08c80b71892002c0478c63034e2dec011852e823302dc624808f18c604641f58be30402023c63180b71892069c5bd81db03ba26340f28bb70126002c54343eb89a602dc62480930016023c631807f0a520faa297ca87176d14a67be80f302a61bb414d43eb8126011403f8b5917c601cc41c892d09a60694074806f182a02dc624800b16f6055c048834f01f20c2c63a8711099e1dbc2fa86bb1f2e05941f58bb6823304540d38b7b02322f8a269ca67016e31240498045011e318c032806d00be2e7c62b8b5909ca31ac7be89471fba2dec5db8c770036045c13a90811805122671e8256868b006c7c38091062b03e441c40b794ce024c005841f084602dc5ac84eb09be00846358c570e16080c03583150522391461d83e318ee1f243928c7b0d7a3b7218ac09300ce2e7c6148121012601ac5e6800b040630547b881e90e06257a118c301077a083c6678252816f024c005805b00be018402e8b9f182a315c38284dd18d60a345e6808f18c63054212841903b6078405b8b7b02a2037414982f0816f300c5f1820103be10640ed84230122046405b8bb7033606642f583a90522216461440b7823208040478c6303b607746f581e5185205544c640938832076c211809318d608c45bd8345062a02dc62490a71d3a2e7c53384eb16b200c4019828f176e300c5f18c3b074e079408c8379132504ae74e8b9e816f07840ef801704622dec0f081df1dfe300c0128315006a00fc5ac8bb70256149c74e8b9f0122045c0238be303ca01cc05b8ebd10790dd64448f48825700fc5db803516b21094118841903c2077c77f82f718060c545bd81db08463a745cf811702561ba463b83af0702264c4d780b3139504ae0f081df1dfe300c01a8b59007e2edc1188b7b062a023c631841903b6108c69a8c77075e0e045f1812b03ca264a18ac231068a2dec0498c6b011e318c0ef81e1022a05540a68b5917c62e7c4488a670122011c2758c491dfe300c36790a7007e2edc0f280731076213c77780b7047a149c1c08c77059f1ba469a4231812631ac0478c63084a077c20c81db03c208c40a8815316b2299c2758c491dfe00ec2a788f28463024c635808f18c6069c62490a7005e2d642758a66834f00ec2a78d7c8223109420c81db03c2037c071803905e1024e0478c631dce024c62b8b590222023c631809316b23b9c62b804d03ba2dec1a2827b182a1c141678e9d173e08c408b89a3034d0b3e1a2827b182a023c6318ee718ae05345338231811e318c5cf823101262d62118c059068a2dec0ef81e11122137c08b8c49128e0a4477f86df03a508be0958be283a7300c20c842318760e9c039883b10723bbc71e8fc91a5631dc63d87770bce1eb2088cf7d1892137c5334093884a10640ed81e1051a0a4c05282f102a200bc06e408f862a2e7c1178093011e2dec01d811100c2429a088c08f16f6024c01d8315173e04446018b3903aa2d6400f8123008e08c41018c1503a601dc183901918d508c618a88568407077c0f0806d002d024e0888c0318921b64016858d0c8a19442af8315173e023c5bd8b3903aa076c0f084d3022a2bbc5ac84e9008e01dc449883b107a0ad475b8eef110a03947f884a5047a00dc297852908662edc2e58375030605fc78d809302be2f8c1998489059e080c44f82310d322302577c4250832076c0f0802f029e23ce17880e489a7163432286510abe312418a8b9f0222300c0478b7b09a635f415a802f16b2048c274804711271b64016881b999208ea18ac1111806023c5bd858d0ca219140f081dd103630a40a284d3056a23cc0338893021231242af82fb06360c5401686d91afa31d460a802f0dfe2d640258b1691e7206c614808f16f605140ee88f3136b0c6c08748f398ae15bc63a4893811e2dec01d81df03c2019c00b481b83be078440d8067002e206c03381111806023c5bd858d084a106419982f109a6050c5ac801f022a00ec62484e914ce01f47cd893709fa31ac577907b18e9206e0888c03011e2dec2c6842508320ccc17884d302862d6408a81df03c2315c2718a67103630540328017007600dc6248517176e1b640d9827f1875206e0478b7b0b1a1094088841906660bc4269814316b2138c5338c03003e045432881db0c8a078402c8705216a01dc0058f9b01ca24dc2af850919ae31aa269c65103b619140f080e301ba00ec2af4111811e2dec0ef81e10072005c40d8c57022226d45e641119036315c479808f16f600e40ed81e1022230a40a282df01b9044602d8b591126305440d8c5709a604ec4a28c7b00fa299c4498c151036315c269856f18ea1c3c0888705008a20e47cd8e3d093e24dc12c84c90a120ecc2fa8c6b1dda1c7c3658c768223206c02284d31126023c5bd80390b1a1944322855f1afa045457e807f16b20444533828b0a2d2bf640d8c57136b018c479c571173d206e02284d3112630540478b7b0072163432881db0c8a0784030806700d62d645cf8bcd0246206c624855f0042039416f8c290602352403b8c6b107238f412983bd051630ea40dc06b00ce01845ac8045173e048c5e684d3112630540478b7b0072206c63586f919a230ec1418c290602253444b889b11563e6c1a08077056a00747ba8399176d) (q (ReplayFast.packedGroup 6 0x32122e5c04500d22e1c7d08ba50dee01d437387650e5a207c7aa85cb19f5257e052806900ea15c42bf881f179e240639687131eb9207e0228fa1103e24046328c670ffa31a2480c00b00ea400c6258c4f0ffa314240fc2510d9a128c25285270b92207c1388900903f01d43e6881e920330f46208c3e91e71bdc272807503aa2cb45b1807d107620e475b849f099215e42be857116ee400c19e905116e501be052800b00ea01bc19e801b16c615c48018b7680df01c4052806f0dee139402280b503ba01dc41c8e3d093e13242fa88f312022e42479c4e50dee029402280b500ee20e424f84c90bea38f441d8eb7083e1094193807100de002c0ee857f11e6302c480ca1317f923ce272857100ea192c20f8e25159e3044396876f0126349c40687c718321fac8018759181a149c44fc6cd0945215e0528045001602d403a8c2716f22e7400d878b00ee20e471e8857179601a460988918e0a252a42bc075173a2de4052800b0f1615fc63680b5008a006c03b8839093e3e846f98c70909f0d140528045016a01d4212841f19b60b4c03b883b1dde215c427825f064d215e62a8c230ad633845fc484f814a01c414d8267016a213c42b9057045d215e8098074909f0294038829b04ce01a405a804519b601d41a282d300ee20e424f883b1dde309c6008b79173a2f2c17182bb0afe3e8462386d718da31c440ecd4b18dd0b4e67480a500162cfc16984e50f171a642718c6085a7136462a8b7509da13ac6298c4320520b4a34cc4e509be400c6234345814a01c403683450535157e27783908a5f309c2758c20879f1bfc7dc825706162e4a1a2c41f014a019c212806d064e01ac02280b500ea0d140ce855f079e30ac6108c0b1726309c5b784eb1f450f3e297869917422e745c883cf172d1a6603e88391f3638f449b85f1129a3f6c63645f19826305c83d8c0c8abf13bc294452f80ea1364294833d0a5e157c2758c0d178a253444d8f9b0f65157e297833d16f22f2c6098a850be114be5ce84eb172d0d16052806d00ce01ac02280b50a5e0d142af8b9d09da2e6a2afc69909da2f245bb8c1100360244180855e8d332de45e58c13150a006c2f8c0910abf03e441c87b2868b019c035806d008a157c5bc8bcb173a304c54283448abf0114036806b00ce0c542af85f117222e845b1801b19a517c603e8575107241a460b431597362f245bb8c1100fa006c04883010629157e03a872d0dce1c44362806700d601b4022855f17222e1c5b186f9003601dc41c8f9b1c7a24dc7d3871f174a172e36587771745157e036807d107620e475b8e3d1c4a2db468390eb181914be052806700da01ac6058b93184e2dbc5e08c25003613b47da8f87185620e471e8fa7185e1ff461845298a9a3bc2269c571168112262ba8b5a8397072c61e43eb8e26404a117c9b31719046608c8c60839715fc5ca417f8aaa35f2095c0a5005e429a08cc99718a903ce40e8a5112e102a620c86450ebe1d7437187f681271c3c3b7408f984a2e4c2b88c2280eb024c0478c6307d603cc624811918061b64016809309b2023c6318b3903aa04ac62b804d0396045403a883b10723adc777849f094a128c32e850f18d61bdc2648893047a1a1428d85b70f2a230480f89010152174c0bf8f1a80eb072c08a812b18ae01340798c490232300c01680750125072e0958c57009a03cc6248119180600b404984d900f204646018093011e318c0798c490db200b426c84190c8a20ec75b8eef094a128c11e85c90a4e0dc43ca8c770b5e1eac35787f88257024c04784f718c50466049808f18c608bc08c803d176e00cc5ac801901e6312404984d9011e318c026850f18d61b34244888d094a31dc2e486eb025620e424f81cb1f4231ec3bb82450f59072e08c8093011e318c2878c6b09b200cc5ac86f7025620e424f8c8b0bea002c0ef81dd039504ae049812b023200cc5ac804d003201d626c80748913024c095811900662d64026801909b2409a0e5c1cb179904ae08c803316b2002c01c8b7b022a045c09541198126023c63181190a1e31aa08cc08f18c6024c08c83eb8a222d6208cc093011e318c08c822f89ee315a08cc6f701e63124366809309b204647e980a3012603cc02686f71892008426c808f18c62ce40ea8b9f045e04540a68077014a20ec41c8f9b00c6019471e849f126e2f3460a8c8b20f63e342fb8685035606da117c04d01e63124010809309b20fac41c822f00ed0fae02681dd1c7a3a74087806505f6095c60a4119809a03cc6248021012613640478c6303b607840ee8b7b02322e7c0a380df0f16149c03284a3021e305446b82d785f6122208ccb7b01e6312404984d9011e2ce40ea81db03c2046408a812101ba0b7c6144119809a008403b883b107215f42bc8eb7093e407c64540f38126023c2818c62816f17c46444093811e318c049800b016e312453380f3173e019c02d806318ae2d645e684e518d63df436f89471fba2dec25c8bb718ee046400d85c902ca300c0e9c6d707020b5a079c4d3182a299c05b8c4901260114005808f18c6109420c841f084603a40798bcd00ba01ac5ac8c5709ca31ac7be86df128e3f745bd8bb718ee006c08b811918060bdc1d781d307020a446148327060242945664119928e3df4212841908460a1c14582f507563dd2079c0b71892) (ReplayFast.packedGroup 6 0x77407181150fba20ec03b804d009601246218bb117f2303c5e386cd0366387c61a47dd80ea3bbc3ee8baf17ee1b3c11e875d07021b8c62647dd9d6e01d42e58bb1111a316c371875c8b971b340ea804d0dee01dc41c8f9b093e24dc264884f0fb61f7449541b780ea076c0f08c23009a06dc2e5807710763adc77786990f16039401d803715aa30845d684a5111a17246168d0101511e2e29385550ab630947a98c208d3301d415a82eb19c22fca2e5c1db03c2172a0dbc04d00ea076c0f08115036e006401080df0ab630820dbc11500ea076c0f081b701be05fc06e85270ab6309415a82eb18423d4c5f988df0bb73b6c67041b7822a1bdc59980a303aa076c01d803915aa30845f981b701c60ad46708887111e127c46e84c90946146c342859320a106de01d8c210dee01d42aa8c250bb617720d3c06f00ea06dc08a81a7184630ac026878b00321a623c5cc2b02fe3c2234cc6f71666028c03a81d503b600ec01c8c2117e615bc612855501c60ad46708887111e127c46e84c90af615dc82841a7822a01d4328864b0c8a193c090813b034e1a6477a8c6502fe002c74e46998dee01d40ed86990f8e35f40718019007600e415a8bf70d9e373234cc6f7009a028c0ea81dd004241ec366893312623adc24f84a30992149c2bd85771afa41440058d6b165d069e03a81db18b2314c2aa817f034e038c00c803918860ad45fc907b1de633820dbc06f036e1e2c34c8c590de6207c827907a903f01d40ef81e1188600ec00b8411008a415234cc0a300ea07540ed81e1009a1bdc03b883b10723e6c75b8eef093e24dc264881f167623cc4278c4b0d32156c670895f856a0392427c6850dee1b3467d884f094523ce59d86850dee028c0ea803b0072312c60286cd1fe233ec427c51b203d207e03a857f0ade41ec82b881f007600e4872481f8f8e076c0f0863d01be03940a382eb00f51f1e2aa855b18891e2e03a81df03c20064010801f0d3210442bf8d4d0c79104632881db0c96191432781e11cb21044621469983b607846258411180918f60ed81e1172e10445c645cb8032172a169c1471d3906de0378425083e0ca40db8c23185615fc1698b928b97008400f8c2117e610462ad834585d60392169c1dd1e12051c08742b98096002c00c90b4836f06dc025806f014607541698b3b068a002c00c803900ee301418382b8868b0b4c59d804b014601d40ea81db03c20d142aa817f01ca051c1758ba1180a007c1838076868b0b4c62c807100ea076c0f09057180a0bac07282d794ce156c28b42d3809601d40ed81e11f72254c2fd889b0d9a0ad47cd8077003203942aa855b082231120dbc06f00ea076c0f08c0f182e415c5f882eb007203942aa856f182101be03a80a5016a002c022834500de019416b82d3036e2db46078c17003615bc03b8c111f3624dc80185f0836f0294037806505ae01d41a282d30c7a018c02280b50df206dc19e801b003a2dbc5ba8b670b962df45b290b919a21b2c5b8902516fd06de37c80a5008a002c05a807500ee20e47cd8e3d126e388c0db83031e12400c2ee8c20836f029402286f9016a01dc41c8e3d04b2127c41d8425083e0194194806301d2002c038807503aa077462c8bcf1676132434285f70356043c0b0858d200606dc625463d814a011405a8c2716f2304c636801b1ea10b4e052800b05a618f43c58c548c7b139440f42d7868a02940058075109e0b5c1698699103e315216bc06f00ea1cb4052806300ca0d1402280b505ae18f45ba8c0f178e006c03b88391c7a388c7d382fb0126317231ec0b5014a01141a2806f00ca018c03a872d109e0b5c005863d0b961ff45c1463d80ea1cb4074864b083e077400d8077107620e471e849f11e62f045df8bff1c462ef417d810f01262f4c40687c71a56299c5e88bc30b4a1fac1cd863c91e71bdc26486850b1a01d4396876503aa3e842fb88571c462ff417d81ab01262cf40db9003189d215e60d87fd18390b5e62a8b7918262f2c00d8705128a01dc638883905ae024a427c0750e5a0294037806300ca0d1442b88f3109e31546098bcb128a024c638484f868a01bc42b80a5008a002c05a884f11363e6c03b833d003600745438b64909f0d14037885711e601d439680a500c601948098093109e303c5e38fa718b9213e052806f00c60194022800b016a213a480cbc11f4230ba479c0a500c6019402282fb0202240462a8c0f11e6388a480c0a5008a02d44808b791826006c3828f949203029402280b500e2076c4798e2318162db45df8bff00362fc44cc8077053e20e441e8f8111562eac1a0816521c523ce05a90491135215e5798c6109ca314a427c0750b96006c427878b18262f2c4a28c70909f1bc4272905700ee20e47cd849f126e1c7c2ee86cb109e2efc5e4896f17a5213e3788fa11812306c6278c8719a2179c61f839b0d81172e5bc8b6716da2e04272894480df0d14427806f0b9631523d4c7a90c96107c211864f0f061fac40645cb9732308c5ba8075103e3e1c41c8e3d1c4a303c052800b1202172a40fc4ed103e314a2e5cb75173201d462c8aff18a6172c40fc4d909d614a462145cb80ea3e1c7cd893720f6400c621406f80ea213c3738345014a011400580b510ae139403788f3003601dc41d88391f363adc24f893712be172c5698ba12006)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d403b889310760ad475b8eef09461294446823d0a4e172463783711c210b4e850815e836f047c038807503b6078462a81b718020bac01c80e50aaa207a0dbc04d023e311c0d38037176a06dc09bc13717c106de36c804d004201d40ee8077036620ec41c8c391d6e3bbc24f84a5111a08f42e48c6f06e21b8c3d6877718e23e847ac41a7823e311c36c802100ea076c0f0816700ee224c41d82b51d6e218c0724167822a04ec0bf8c60823f01d40ef81db03c21b9401d855b097603946be82b505d60454600801f023e304c101801718aa0114032806900ee2e745e5883b10723bbc24f823b0afe3e8436b8c6d18e2349c40e411f803e0454025807710763bbc11d86d70bce31ba03ec06f00e201d40ed81e1034e01f408f80190042007c00e82030f8e06dc07285f105d6000a08fc07d034e01bc03a811f060e0b5c1698307097a080c01d816718890b5e03781a700fa047c18382d7040600ec01b803918420f8408a81211d3a2e5a16bc06f034e01f408f830700ea077c0f082d71dfe17c403d8c65184a3044367834285af303416b804b18422e5c090837f00ed17c6372904086ff308485e837e860f01d43e380a303aa076c0f0800b008a01b403380e51afa18f417581150abe2fdc03b8b35181a0c1c5cb411f80fa069c0378075084a076c20f81e10936047c2f8800b008a019c193863d0aaa06740bf80e5022a0ad4175807711262fcc511837e8c7b309434c8c1085a70b4c608804b0c790b4e212841f033a0b4c193463d8df218f234ccb9b024242cc4a6463d80ea109420f819d216a0c9a2f8c11f00de01c4853803905350f5e090807686ff20e47cd8e3d126e388c2f843438096254a16bc07101d23a7416b8115028e1bcc608804b186d047e03e81a700de0f5c1a1811500da3a745c9811f17b10d0e31e81150e3201b4090837f126e3e6c03c8e9d068518f603690a121a230942edc12117350f5e03781a7040600dc036807d209e0f5c5d9907b21a22ee21ebc1a7040601bc01c86cd209e01b403e807100ea076c1eb883b10723adc7778e3d125a263425285db2142434403d8ce1056a42222edc06d040600e4366803700e210940ed841f0bb60cb444e82a107aa18f45f98c25047a13dc0c189f68c7b1c641a1806d20f6319483884f70bea35422edc0e906fd0f5e827871900da01dc023834321420dfe83d82d68687011c80a8b9a85af194432586450c9e3bd41698c6480fb069c037837f05ae002c01d80370072176c31e869900fa42841f086cd209e41ec2ee8c0517721bd40d98c83187a0f5c78f82fb0f16236c46f88ab1db60d0c11e84751dd51e2e83d888d108232021f0c1dd17ee2ebc3678c4b0de61c7c49989371dde3e6c7a487b31d6901f6005803b0c7a00e401b807500fa2fdc5d78b970d9e011c03b883b1f363bbc49b823d0e3e0e0437a86f3189a313c3c58c4a80fb002c31e8039006e1634038807503b60f847a9852702be038c15a807d10763e6c777893719c241ec2ee8ba90dea22343e543e183ba237c75b8843126601dc2ee804700921bd45c38ba507c23e4a3e5cc051812301c3c5c72d0eee1b8c7aa469985ae2b54037803917e600ec610837f001618f401b8bad00ea01f441d8eb71dde2bc4446823d185a0dc481b87aa8c7b077408a813b024635ac5c945db85ae002c2ed81150276048c76445db85ae002c1bf81a70bb601dc02580490f962efa2edc06f05ae00e401b803b06fe069c7cd89370bb618f40258cbc8c7b3e6c49b883b1d6e01d460685f117561cb4388888d0bba306437a86e318361ddc36245db97ee2fc436686f90e3d0b5e1bf81a700de01d40ef81e104060b5c293855b0d321f742ed8077107620e475b8e3d0f163d4c606894d002e019c31e47dd80de0dfc16b8699034e080c3ee88888d3301d40ed81e1022a04ec06e86991d4e1e2a444c5db00ed1f7603a855b0a4e20ec7cd8eb7126e3d4c66b8c0c8bb7077c0f085ca85af069c1bf806f03be076c0f080e51afa0ad408a82d719c2223c7cd80770b97011400b42d79afa045403a81e103b60394175820317e62fc402586f900ee20e47cd8e3d126e253471185dd05ad0dfe0d3806f00e201d400c8021003e007410181b709e20f6a16bc63d05f632ea0dbcbf7175e1b9c175824f07320a7a0d3c06f00e201d40d3872d036e0dfc00c8021003e00742e5858d05ae076c0f080e505d62fdc5d486e50bd212ea2e5c07100ea076c0f087c701ca0bac479800286ff01c403a81db03c21f741bf85cb022a037c0bf80dd131a0ad417588df0bb6000a2e5c37f0fba01d4444804d00ee20ec75b85cb131b149c44f87c68b97013403b883b1dde3adc03a80a303b6078407282b505d633842e5807b11e7400c5fb488980ea076c0f08c530aaa05fc0a380e517320ad4175804717f201dc4448ce086ff1f7409d837f107601f21bfceef11e604ec03a865103b6192c322864f03c21b942ad84bb01ca179c15a82eb19c23964603804d0dee1b2c1bf807691e71634038881f8a2e299a3eec0750e5a002c01d803911e61f7429380cd103e3adc44f8c430f8e2fdc4b7c13b20ad23ce01c803b0016028c328864b0c8a193c15a80cb103e3adc7778ce11cb22fdc2e5813717a9207e40f883b00f1207e0f081dd009a012c0238c0f17320c9408447dd807200dc01d80a303b6) (ReplayFast.packedGroup 6 0x20e471e81e685fb10a40528045016a000c15c806f00ea13cc5ba801b00ee20e471e81e70df601940318c0f178e317c3fe87cf18b9079e0228c591f72303c0328b0e800701bc001801b003a079c19e894716c9079e03a806f0006007c01081e717ee14241ed422f8eb214bc36241e780ea01bc0d38003004201340ef81db03c20bac13a828b01ca03742ad87c7022a303461987050ae233445cb8bc500c6005a0d5c01f0042076c0f08391067a2fdc2aa8344800701340d3806f00ea076c0f085f1000606ac1c8855502fe051c0728115056a0bac11788930f9506ae00185f1097a0ae40d381ab03ce2b4c587857f18c9079e0ef81e11a9906ae051804d084a075420f81dd065213e41f080e90986043c031811500ee20ec41c883d1c7a127c44283a117b613242b7856d1676305c5e7821517fa17dc17f82fd078606ac0d781e71e350f8625e8ad3161e0f8460840038be20ae403a806f0db61cb438387890eb21d6c2aa82b505d6000c03a855b0aaa1c1c396804d0ede0bec3db83250bb6224c3eec9b11889176e09d85da8f6f01d42ad85550a4e01343db813b18221f1c10a8e7d1fe11ede0268077112620e46068e3d0429000e0268071000604ec03b88391c7a15c43b78b8d05f60c9410a8bf08f1301d403786db0e5a1c1c36287098e0e14ba2f8c0a500ea01bc2f886fb00c60194383872d009a02d403b8839093e38f43b782fb042a2efc7d088568df71c1c3968425083e2c4c383872d1eba02922f8ca6700de17c4328864b0c8a193c37d8ef50ae2143c63246fb8ade15fc2878b9a8be3029403281dd084a107c194810f00e2143c0b044f98dfa1c1460b43a197ca3ee45eb42b980ea13e42f88c2500ea069c15c8c23074201bc2848c2100421bec38487b7214d1bee3c4806f0a12308401085f100ea069c15c8c2307421bec3ee80750db61064322872d0ffa1b140d187770eb21d6c6168527056a0bac36a8bf3103b128c753823a8df717c415c86fb0fbb3c2461546fb8572308c0268075034e0e842f88c2500de142461080210f6e1bec39685710ede0c945c946fb985e1c040ef81dd181625145e086fb0bea13240e488eb07660f7c5fe47b7985e1edc0918b9300ca018c605894517811ede0268077107215c424f8b9300c624023c4c06f0a12308401085f1184a01d40d382b918460e8402686db0ca2109420c8645016a2dbc2b080771e2a14cc41d883918563adc71e872d0e0e419c25186c505de1b541458275185a307c60587771a5630ba2f8c06f0a1e01d427cc1a70572308c1d08a66872314141c843a189b2137c27189cc85730ae426c83a100ce2e4c037870b00ea275c6158575200d0e860d390a686ff149c4af41cb8db61e220d3c06f00ea002c052803b034e30840e584df09d2308c09b8c248397069c0e58c23057301bc27e8a668397002c0528037034e2eb401c8bf30076308400c807500de1b6c02687a9183e09fc2f88c2b098606ce2bf8b92834f002c0528039006e00ec00c806f00ea069c1bf82b909f20e8413f81b3009a072c3db87cb0f5208ba3e5cb2718951ede00580a5006e2ee42bf8b848f5306d47ce888e8367310c5d88bf9173230d436c812103650e8603a806f034e0dfc15c800b014a00e401b801903c207741d08e9d0226032c06680750ebe09fc08a807508323b2c56b87eb0f522f745d38bd517ce013484047a983b607747db89fd0c7a1e2e0ed81dd0d3308ac11289ea8c7b282c10f89f487431c341d044f98e1a002c052803b07420c1a15cc06f06fe1c3400580a500ea1b6c39682b91ea90dfe1bf81a70016029403a806f0db617c40058c0f182e130c561437f834e002c052807500de1b6c1bf82d709f217c639687070d8a0ae615c852f8e5a106432287a889f3094400c800b09862b4c1f0c04b04a2048403b88391c7a3ee457d8bda85af002c05286db0aaa143c16b437f8016029401d86db09b20c1c2aa82d787421afc3ae80cb05ad0c1e18384df09d2314a183cc4309c6311216bc5550b590ae63ac80d90eb5069e0d3806e836f1b640d941b58db23b0a0d3c00b0f6d04de38586db023f13e4392407d910e24b40da406f80e201d4037807d09b20f6c297811f09ca13b42758aaf0f8e310c09b8167801600e4870413780ea076c0f0820302fe03946068147056a0bac37c8b9717ee252c00f8e3f19c1047e03e806f00ea13641ed852f084a107c623802109be13a462a8c61023e080c0b3817f1826051c193819d19a631b208fc4e918c2137c62a802109b2109420f800b006e0c1c5988bb518da122c5ce832d008e01cc6698839182624b438c8d51113a245c2fa83b320662f2a03ec06f00fa309c08f8c47004206dc60982d718aa069c09b8705009601dc15c8ed71071069e03e81b71826012c0378c27023e311c010807100ea059c0d38077180220ec37382eb049e3adc14f839907362ed44468c6e85af01f40db8c13009601bc613811f188e008403a81db03c20b5c005806702ce069c5ce8077180220ec41c82eb1d6e38f40728ff50687149c79642d780fa01bc0ef81e105ae300401c801685af06dc0388235053506de03e806f184e047c62381dd036e080c036803700722ed460086d9060e06cc16b8c3900923d62183c11502423a745ce42d780fa01bc613811f188e06dc101803918021b6401b8bb50042)) (q (ReplayFast.packedGroup 6 0x462100c05b166e299a0eac05d00be07542b98bd7060201fc4df41d58dee299c26e88ad181a04645e240f580de000c03a8c2716ae315409380f503ce0bfc5f080a516f2017c02d805d18262e745e5870502330244100885881eb01bc62a800316ae014c03a8c6103aa02941ed811914cd014e03781df03c2014c2858511024e03d462a8c61002e075602d85711739049e005802f014903d609380f503a90ae60ed81e10571075603a81db03c2075415cc2eb01b9049e09381d581060292093c4d900ea10940ed864b083e193c0f080f501ba037c15a85270e9e429c02f805b00ba0ae419380930c3a049c36781a70fba310a0d3c02d103903d604090a680a701bc001807503b6078405d8b5316ae014c28b80f50076156c07282eb0535014e37b80030176028c59584d900ea07540ed81e10a0615545a881a7028e2d0402982d701ca0ad41758b49005a06cc443888f1dde127c46e8933109e132216bc00301761b3403a855509b2006401b803901962d0c5a4875f077606ae44683811d51069e03a855503b605fc0718019006e00e415a8b43169206cc6e8888f0b9e23745ae86e316c21fac0e540f596a6077c0f0851716aa00ec00b806509a501be00181a70a2a14245a88b530a1e136403a86db03562d2c037872d0e0e03d41458b49005a0b1444388d7036614ac7f842c58e0a016471e872a81eb1c1c03a872d000614542848b510176136436d81df03c20b1407a82eb00721a2c00b42c581761b6c14b82eb213906ae00181a70a2a143c5aa8b5303562b8445440f5969e2d2401686d90ca2077c20c864b0846193c1d48b5d1f92223c46e84a5111a172407a8b42835709fc28a80030a122d4403a82751692136436d8b4f03562d843f581cb11be3b6c0d981b5056a2d0c2f58d00839700b436c8ff1094a149c2e4901083572d3c5af87c916b9069e03a86db201601d436d8f570006109420f8329034e06ac00580450396016c85e82c505ae01fc05a8425083226b414682ee85af02d420c841f056a01fc14a8940858b01d40d5800b0006069c02281cb03ce016c03f82b98572194432586450c9e319462c85711de90ae6212841f06520bf20f3c15102fd072e001807503b6078405d8b5b16960f6c7dc8b5100de22542aa8eef01ca0ad41758b49036700b436c823a8357000c03a80a5214e00bc16b806e834f2d340958c231856016c0d9406f96a622a45aa400380ea000c03781a70e1a072a0d3c07500de000c26c89d700ea069c00181e7058a109420f832909b20ae4037807103560c1c1ed8947014a02d402282fd02b6018c19e889b1f360c5400d801d16c90cf67dc8bdb09c6303a18ac69b09c61ecc5e342fd83ba043c5878ad30afe314a0d5c075034e000c0f382c5057201bc1c881ab05fe0bf426f8cd3181d0bfe08a817f01690bf66698c0c858b316426f84e31896400c632422f80ce3a720f3c00309b201d4037811f8e1637a2001c07500de1b6c0f380030e16047a001c07500de069c0f381ab0722000c15c86db188608bc05280b5008a01dc41d88391d6e38f41628065181e3ee462c872d0e0e1b143b7852f05f61d641a18256858b192c00186450ca2193c03a806f034e079c1c88c43045e2dd415c81ab016a0294022807710763bbc1718e59107238f437d8c59079e0b12117c07503b607842aa817f028e039408a8b9905d6011c17f8bf883cf000c15c81a700de077c0f081e7045e314c09d82fd04ea2fe400f833d18b20d1418a8c42868b01d40ef81db03c2156c00b80e5008a019415a8077173220f41829058867b08bc001807500de079c17e827517f21c3415c81a70db61cb419e8c430ab61b143848758867b314c09d81df03c20c562e582fe85fb0ae4001822f18a604ec0f381a700ea01bc0ed81e1181e012c17e823505d6104414580e5004230d42938077107620e475b8e3d0942128c69585c90daa2ad217ec22f0006303c02582b918a604ec0f381a700ea2fe417f8c4305fa0f6a17fc01f00ee20ec75b81db03c2224c1bf8ff085fb1424037422f834e07840ef801703ce01bc03a903d034e080c15c842503b6107c0f0804500d6019c2ed832705fa42f411782eb051603942938315004201dc41d88391d6e38f425084a305fe17243598d0104ae307218acbc5181a312c61986ff19a10bfe01084a30d661b5412b8c1885fb1c2c809422f8bb60bf41178c4517b6008485942fd83b607846028c4b003e224c03b82b51076039475b8ff2845f076c0f0822f056a039429382fd1f72226c7cd80770aea00845cb42fd97e2303400f90271fe108be2fd8bf1112630320f3c0030572069c03a806f0db6029405a82fd03ce08bc10180671b8a0bfc6749067094e2b9c5b1422f834e0ae400180a5016a0bf40f3804500ea01bc36d8b75003601dc41c8e3d062a01946078fb918b21cb4383822e862b1bec58742ff834e0ae400180a5016a0bf40f3804500ea01bc36d8071084a107c101806b00ce3714193815b067a01dc41d828b05fe2db45b38b6304622dc217fc423083e0f8c0ee82ff181a2efc5c88533012226944e489d485ff0d1417f8bc5062a2e1a1a2cc33172a0c5629989c085ff107c21183ef077a08c41f18b970a66275217ec04518a6080c03580670629079e214806f05fa40640528045016a000c15c806f00ea2dd44eb801b00ee) (q (ReplayFast.packedGroup 6 0x8fc17b4aff93aa069a1e5c35d07952bf612283a695f711c43b683290e2e221257bc74d0ea61b12579c2f70fd60eb2578c7650f622212577c481119238cc4564ae78c8219342b34ae190de0cec5674ad58fce3a2c10b4ad3855a109a4a2c431128a12024b1c0db12c52b3e465848093971a1c4e54acd9ce221fa561c45f04112ad60ef83651cad2abe333843d150e07b24d1c10713452a2e40c8ffa903b385c423881c951303ac22f87ca950f3a2c4704a859f9622844394a5184923622511ce39012e243a509c67d0ca527de71c809d121d1e9e3d383aa93af062c0c8801693ab39bc24049cd9c6a12024e5c481139338d4104481d8cc61d1440e49c1a1223cba4dfc44708420e3c17749b381463f2a4d8c523121d26be76880651abd26b6719893c934b109c156876e9347041400b49979e5e39940e7478386ce1e0a4c6c5670a0615924bfc365002d259672b83670d89258e33c81fc92bf1e141d7481f8f82207a4a8c25f020e0caa253c6790892129c20881f9081e17b44a7c18b002d253629085230565252e01c8f6e928b232c71b82b8928339bc241440b8676102a496c12f194d0e26213838905dd24961b384268e571cac1d7488d888e223248cc2ab0219243e7978e3900c60432480c03b097523ee00a81ce91e716bc6d148db8aaa16ba466c2a9088e000c72d82ee879706941e548ad81da1a2410448a99ff6024c07348a397de0f02446c2f111130e2421348858d2a11cc4084863832a07f242bc39905e5213e3b686c490830e2417b483d86723c2a40fc7bd0d890e0633a8380903b02bc3f7c5931c251f761568fe28fb7115473a47cf91a611fa3e5c68704111f2622c82088f8f1dac7f1440b8862385c4a7896d0816234c24047b788d6109a3c4c449094d1dd60d787698d0e081a3b1c66720751bbe25586ee8e57108417b430f861e228c4644709889207e2078c05501e1061601b81848463012c11846fb8df2254237ac1db212d1b5e34090788d370094545468b8dee33ea2f2c4e70bc919462738d488be3012c66845ed801a1d8a2edc67f1cbd01d636b80748b9f0ce46e345cb820240aa2bac591210d15ce11690928adb00743d9456b888e36aa2abc0251fd10f360b983cc8a8b00ec7e1452f80a23fd2295c7db121d14563ed877487770d1c1dd43b588720ed210bc43d042d13e60168ff0842b016410a44d3888a3d82261c44d0fdd129e33a88fa891701ac7ea448980ae3e8223bc4651ba510a62188e528823076c492440f83ba2462095c6e7025504661c9811881771ba405d43e18cf63f9a14cc50d05310f3e0368d50878701047ba43bb88e21db41308e92876b199446643a18cca25fc466439183f64254070438183f207ec04b8ec686ff064c0fe4345887a199c4378e3703da355c470434384ba3d9a0e8c68d03a10cf6216833b08f50c56330903a834f19940d3430d9032039a183c67f12c90bfe791820680130244011800885fb11a423b42d78842105411f82f085a70ca419680971a990ae62188a9a842f199c0f7420180ca3c7a0f3c03f0bda38020eac67903f506ae3ab8498834f02b40f7417f8d12203440484530eca34241044167881e115423d83b5061904ae01c82eb049d049e2a285570ca504963718adc823f1ca43b4411982de421207ac04b1c45039675b8eef042d02ee01f8cfc815314340b540a5805a1b64252408f80ba3c1203ac381047901be37290d480a71b640d340198db200b40d540038006014c030812a8007014c001807503b602ec03784d909ee13f42788b5516ae2d44366808f0406006401b803916862d240d58b5d0dc60294054893320f61c7c5ad86f50e5a3d543bb8b5e81533adc7778f530366149c15a80e2814b01d4001806f09b2014c2788b5109fa2d5c366808f0406006405d8037168600e45a481ab16ba1b8c03681df1c0603340528b5b0de641ec73189330b923bbc11e83710f561eb43f586c301510296001805300de023c03684f705a5023e2788b5109fa2d5c5a684d916961be46a485dd168224c40338e3d011e1c4465d84d705f6185412b80551689023e03384c280df014c001806f16ae3f34001807500a601bc5ab813716aa2d044eb848880df01bc5338003017601d41ed8b51169a014c0ed81e1155e15540a38b41011e080c0728b4b056a0bac7128b49112a00b47778ce0811f000c05d871d02ce014a037ca67000602ec03a83db169a014c0ed811f16ae2abc2aa817f01c62d1c005801900720ad4868848b169233845ad8b4111160c14092905880a7000c03a805301ea01bc05d83db15ee299a037c0f500a601d4037808f014a0f6c5338a8918a61374622408f80de049c07a805300ea109420c841f0846077402f805b064e023c0ea8c0f18a62e6471283010252225c08c88ab15120d043728fa912c60f6c15a856b0bd2093c14483aa83ab014c07a806f00b6075447e8b9a83ab014c07a806f011e107c02f842500b60c9c02e8045024e01d40ed81e103ba075408c807f016a04a41ed80dd01be0ae462282b50a4e01ec36681a683ab01d426e84e1188a30445e486e512c60f6c71285e916ee225474f8bb2823301fc4d189be811f016c047406f824e03d4029806f00ea109420f85cd03ce0bfc052805f00b60c9c10081191846308426e906e8233017402f81d5181e2dd45ee8bc70df2) (ReplayFast.packedGroup 6 0x196c4cc4c3f8e963f8a61ec7510f3e1fea5d5c42b175520a66858797105130ee21a81ec969b113c5a645ed83b617b2555c42f15551f1e15887c680eb00a403a4425884a000c39d841905e90ade21d82b6987300b47e240f9809e03e20e5c6e303950e8621c83a096a710bc5a94c37887207ba555c43915552d4e5a981ee980f03ac6034c359d16385a1a2c345042e1084718483788b220da561c0eb1585308e61186a0984b1a0c436886f1c66247c10481290d412f9e5f38c25192604b46514b998cf63ebc1d28c329203156c48048b7973222dc649813b19dd12d609c84b49867112c3fd4c318e8a3362617c41b08260ea2616c6a31e62120a615c015001e0382614c3671ae1306629b8cac94a3111c1788a5105e9305e33d87fa95cb10fc694409d813a109a555c43d15c9218e22488628b831704555479d86ce1e723dbc1dd0f6d2a964eb81f893c310bc0f7492d8cae19544f043918cf63a8404b8390906b1b8c7d98760827b196c32b8655154904e60208c188267112c71487fa826320d40988139026604f46474835982e24b2122c683106a0812021c24500850336066801695570d9468b48b7973204840948c968f3b1e746b845e38bc622da34cc6590cb61954555463d8d3218f2613c6e509652406372890086d711b43de836a984b048408d8c8c951f10bc2168431151d30866108c25195a045c64b4c25823a048c6464c2390f2081a610ccef194604bc6494b9999ce2e646ba4c1f8d06410c1034889903e20421cac395111107ae1b181ea983b19fc34f45738d2e15cc6c9897c9837185c7974c19888e00ec01f872a982f305c656812d192d305e09a813b191930562108417075d24b66ba892d1929304e031806507c530464bf842696bb10c45ae8b2a83ab03440ea4c0f857210c473a4c0d8d061164605c6a110f20822604c097005e0382361c44903b61b0c8168924879311541e44c0788be435a602c6ff1bc9300e34b8df512e608944be47a78d06116482246eb8dd61e9a600c8f10d4523ee00888fa97f3004c00581a097ef0f847078e1897e719cc79c87f697371e545cd47a980421ea25f8c67503f52f8e1ff840106dd093e373824e83930f7421341098212072216ec01506d20b725b3c45116cd0f761ee8be2974b11545d24131827232440988c9e97cf329c64a811719cd2dbe0068b6e82170034005810a82130054009810897cb1a447de4be382e62f863bf836e83e310d433081f097bb39444ab49c18d2627024b1c44d12c50dfe33a844d01aa0dfa1c2c42b07092f6e21887e6936319244d847e9886e1fa25ebc87b115e0e125eacfaf212a067a0d5c44f03552f4e3bd884e978f09045e3491b889e109a45ac91b07e222d45d04bad886a2eb25e8ce8711960fdc2414bcf84860bca5e6c52101252e961f88ba4973710d45cd8ba297974024544484990921fe25e4c015002604325a5c7951cc121263a68b4a88b7116c4244bc781b20bba5e2cb9d11951e063c085c506dd0dae1b583e497870d7c1c14bc1868e09742348e92977f16c46d14bbd88c238325dcc33915ff10bc57f4bb797463a2c685437d86fa1f3a5cdc18317352ed62318e2c964f11b45934b5788d62d5a5bac25d05fa0cac2108b74976701647248214976303a40d28baf85fa10841a14bad9d0e232c5d5c3f708fd0df621e837c96db0c845b64ba986d2109a43bc87712da39da5d3ce8710f50df64378e371caa0df44704ba5923622d423d4ba3886a19840c181ec9743115423f4b9d887a199c4378e3717391dd622e8774973f1e4c5434b9d842e3a243f3449188c60d242484b9b9d460e121cec44b073a124a5ccc1231929213e3b5884e96672e4459980e0972f002c0cd4b95875600f41d44b93865a0ca40328d6a9723004400580e0971b112c3d186730ff52e166dd846f170a12525c3c6710ace19342f94b858636039a5c1c7890c512e06436876296ff115423d47e3857a1f8a5bec6e10dba0eb235fc6c30d7e1f125bdcfbd10161a4438bc7170f892dd63fe8b7496f31a444084b7784c20caa5bac31f07c92dce35f875a838307040dd8016915b11744564b2f86b62cba5b8c6711df92dbe005810c873b0e741f04b6d813a3d325b3c67b1c322d2c39680e696cb17143294afd8892064457e4b63885a12024a7c789082311240ed8679082217b44a787088dd70e9c37583aa84c711ac13147b786c61eda5b0c43b15352d7e3a28dac8393018c0e4463b8d0a3aec48385870c7618025aece5109012d6e72888e087cf0d8c1f34b598a6213e25abc693038a0862543ca870ec52d563838c7c873b0e747d7426586c61e84714881f04c92d4e737847e96a31ed42db82ff8d0e0bfa5a7c2a9068e0bc25a6c67b1d420b9c3fd405f80b6017c1934b4b9ff637640734b4995ba0c9a5a2c447111a0bc4322839b0ff52d0e21e8e54968303ac68643e386c60f8a4afc43d12bd2b5621e866715a92cfe79780631c712cf6223819101aa07d2417c82f11c12cee4378216967310841774b37805e023259ac38f084d017602e81ce9667003c0e7426584ca0f92131c1c104c525962388964966311bc72b43e7838a0f9a431c67510c5257e72a88e102f2257a597c8191af526be34a8473135d2cb621083ae965710c43f24b278f86204258bc76d1a6d2c4e2d88cee92cb1db43b58964961f)))) (q (q (ReplayFast.packedGroup 6 0x2cfc4cb42b78fb20ada1e8c04b07a1059e203816685bb077c16e4b7b88e22dea599c8fb166512d661384b4954b11245524c0d844a30323d3c2250f4d2e962158ba48577009415d4849889e2122783c6911a6e0ac46f84f018d2237c44064eff8d223bf622284671def20547368d929bd711646f54ef59032229a731cfdf1cc636ea69acd350d3d32be4098cae9b8b11346e24adb804a2b6c11d4da580aa3ee46d78fa71b492d4e3328b5293930fc41af8384823b10bc22c86831a92120408e89c892b70cdc077895a9de710d40d34eeb8d1a203a753c3fd1d4d2abe1d483a7955e0e9a774c68f1e5d311632f87911889356632c82251a5310c41fb8d2911a9329e7598c1c994b356465282c3194d11ee19a847a96b72d6c23f4b51835e2d4276ec6810d3d3b5e32c869e9d9f204c1f041fd8cf607f2765c68304462b0a764c4e71bf93b0e32e851b201d356616682c71ab13ad640f8f189d5f16544ef4ea784ba3c3a752c59913112d2634b907514dd0cb65a4832c93cf16444f340df8022002c06f4b6996d2081a751c2270cca02b45a94e9f8d1e383a4e6c459067227345614e9d88de374a61fc6850b2e12fc2c442b1856230fa74dc4571a9a2c02745c16d03f1345e34a8d169d131d1461b4e8788de396273ec33512ad39d66858e719d663ca2737c463069a38ba736c7611019398e07d82c89cc338e459f83809cbf19fc70f4df18f7e1eec3624de780ba003c6bb4c378862379c2404ae1885e02ac5708c369bb30aa46ec834b064e39fc6f882ee9cb71a3440b8467101939663478dd305923cba657c68d0cda20343b0880e920b1e4c1fb8c44873719840c1890485d30f0c1cd829e85b30b6417484268c371c146458caf0c35395601384a49ca70084274804b2191392616380b89c7f025c01b82c89c6338e4716c41303f5250619d894120751d863878f2a824b049439687990ec10f5e02383d689a3019c2684e239b4233cc0918c989c3f195434f40099686002410b4e1388e63992707c66b0b4e1ac2611c68318451e3e36a81b3047a1e3c3a14e0d828e3d6a704c1eb0f8937de01d890109761ba43fd4d2d8e5e34b26e4c4e304652d662748b58998f1be4025801f198e096403c86cf1b9220ea663c04b003e3e3a638c2e718e12c5602583d118990b3e28182cf1fde152c29f8fc0962317a47864829805e2c12072c5b70cbe20a2018c16d0062039256ccb1515b21d1458845578aae331c6364c4d809631326fac04b003e03d46268ce105f604547834df38dee32da40dc4e310353736368802d0586373259bc151166d309608d899c890b16642424acf88b210bc113865b03de21bc6128ace91030bd4178809711012de62338b78933b0b044ce40cd8182033252fc0c914bd37c63738adc876f00841db4ded86d6213a6f5c33b16c537a62178ba09bc7116436b4d4b8cb2352a6f0c10308de3766154834b0659202634688089baf16347db4dd18d2a364a6e3c46306923a4a185cd6d1b5e0c2c6794dc5819e0bba6d5c3fb09a5364e40a8f249b170f34213480b88ce202a610c08d1841330e0818cc2996314cc2988cb082b703a4051815a9afb115c2404d7b902a06aa60ccd871832366a564cac904fa24e221cc439058e07ba6afce370fc12b3656682089aaf0d245644d518886123a6a7c70500b2375a6a6c1031b75352e2188f329a93196c2178c589a6b3cc423f4d2f8b221a82695c69d16332c6448f495b8cb608a44ad4b4b8cc22d2a482cba3120a174a3e7c3f70f2610c446a8dc112da10243e74d299ca242c20fec45103f9349e40c8e0883ef19e40fb4d218f22343268bc473121d34362188df69a1310dc7368d0a99fb16444974cfb86923a92674c465211d339e2aa875c9593118c5644cdb858606ca66cc63f03f12dd62368b7499af1a443294cd18d0611746114cc99e26227a661c46f1c712cb6223823f165a39a261acc35076932f61a885d099770d5411f82f2980330044b54495887e125229ac5351b152abe3c28179155d321636684eb190a405a651c21f13fd327e39687310659299635c8a64822f045c0394c95808e048c276807699230124648481b809a007c40d4c91803e01e2510c533144131a63688c6898cb1b4c6324c8f8d9e1a2a2f8c70509c604ec2f84c8d887a39d45b54c778df204ec63b4c8980963172643c30301e93216663861a990704b40258f9498d3009c634408f876617d40474c818a3619744844a31809a28c24c3cd930ae6261a63fc021171d31f601e8f7a98f71b34275901698ef1c7c7b1861a98eb37b46254c7380720b7c638c1451eb502de02080b698df179c2788dbe98db006c097807698d7012c49b8f9b13f931a629b84a293fb13ac7c1463d8c7a27f2633c7050a5e38fc0d94c65858608ea631c05106023172355c6ab0c0d318622181f498bf19c477485f298bb1be46614c5b844e069a62cc4590d063cd2444c4691111315e076859918192e861fa8ba098ab1a3c2328f2e98a7008436884a4934b111c72b89a4898314bc2608ebd112d31460688562989f006c83b4c4d803e01da625c7051a412c862218bf08b372c844ef859b13c52c862cf859d164131265378a29016627fa5cbc013172d1fd622287f4988f11944e0472b888e08fc3954841888e10844204c45904a2caa621cf310d453106238880a9333) (q (ReplayFast.packedGroup 6 0x1c6bc812901f232620b5c08d1b0504a60948cb3000e35e40a280970a8a07a436780e917d22fb400f84ed0df63224499893105f63bbc71e8ce1047a0b2c15e8d110ade36540338f5e825303a40038be917da04a464c804b09da04bc5748b148253001c6bc80f9851e02e66c1808f9f5202363e68db2800f001c6ca808f193202e46c680a91b4e03e467989dd1b5e0c0c046811502862674659408d817236340478c99000e365401a84f500c2023207cc08f1932001c6ca80b91b1a02a46d380f91b4213d41808e25184a04a444b8cb311560f6c1a082c303d103e60478c99000e365405c8d8d0152369c36788690b9a36bc0f4830305861ca407c8cf31c4a225444b88831dde22ac825874718ca08e419f866300521f3a07cc08f1932001c6ca80b91b1a00d427a80610296023205cc08f193202e4679816b1b42052c07c416b817233cc0478c99000e36540b58daf117213642808a211b4e3754659416b817233cc0478c99000e365437f819d144232cc01781431ab6369c280816a833b001c6ca808f1932018426c84e71dca369a07cc0b919e600b40478c99000e365474788691b4e03e467088871c7a369409bc82b1a8903e615a82c3058207a46598555181102e60478c99000e365403080b91b42194482f8da68173023c64c80b91966001c6ca806109f62cda05cc0510db2023c64c80071b2a0b04171811b0122221c56d8e3d0a663ee46d0809590d236ba047c0071b2a007c05c8d8d01f2369c385813709d2368448b8e8f1a8a33cc04a8121011e32ca09bc0f91b4e02e46c686d9003e012c0038d95057632cc04a8cf31d1e368409d8ccf1ca6224c6d785270a620ad483381e8812b048404a40f98172363436c804b000e365437c84eb1b9a04dc4a981e905f606746d740b9803e012c0038d950172369c36786f901f23ee47128daf19e622e426c84ef18ee368207cc01f112a38f477785f720c6319426c8cb307b607a205cc0072032365204ac301000e365436c809518ca06cc0f482b5017204dc6d3906701f236bc6d084e9156504de37c84eb01ea38f42fb40f9800e04dc6ca40b98a4e15547298da0812b0c040258beb110e223c71e8f9b1f72095c1eb8daf0de213642748da11e2a133c30386ab0aa616aa047c02d06020b8c04880f9110d00965fa8dae800f016404a808f000e326427184df1b4236347be8cb3058204b45fa85fb1b5d001e04784d9012a1c1402c80071b1a00b436c84db1b42009414a8d83017222547778f6b18ca06cc7e48cb303d20ad46d9855514ca391205cc2570a5e3afc17d8cf31a8a016c64e8d76800f023c26c80950e0a00d414c86df0972149c2e48259022a3ea44a38db31a2600a403a8887111638f475e852f19e6050c65982c10172001c0e94259812a1b7c04784d9006a12e42e48d771f52251c6a28db31a2600a411dc16503a5037e7ab8dae811f0254199823501be326412c8da10a26023c6c685cd1efa07a41798ca515d5023e04a80df193209646d08513004a12f41f4808f052a360a06fc0950e0a016400f823b1b42037c65982bb025a320c3698ab305f607a4270cce31b5d08ee00f80950e0a01642b7813b1b5e3134383883b10723bbc71e8c6504ae07a417d901281bf007c04a8f7d1b1a1b6406f8839110e235c1eb8c65047613e467981e9056a149c78f40df8e0a016471e82570a5e0bec6798147012e043c67f80631fc1025602c8da70d9e138406f8c99003e31dc15d80951b41037e6d384e10e0a09646d08aa101bd13866d3870509b2139427084dd193236846c6802501be00d4046906300b6221c6798e3d0a5d037e6d38cb3012a136427284dd19323634012802f0a9e023406f8b9120e619d422685e903f1025665986cf0e0a01645f48bed0a1a326400f85f71c7a224407a8cf305f6051c04b810d00c602546a245f78d9e3f92286c6cf0e0a3f941bdce3d1eda389467942598e0a15c467982591b4e1b3c3458aa112623db465942598ae233cc12c8cb3005e3db40a1888711ae30e46c6850d07b607a414a86d318ca0b0c6c180290472344c1bd90351b6509662b78daf1442363428682588b2739146d942598e0a2a846d3870714423dfc6c640258e0a05440a58cb319e60b04012852f0982319c44a85271b1a3bbc14c8ce11b4d023e0188d13036a221c447849f11ba312c05285f50b9218aa018c70500b200c444a88e304b2023c625416b82d635dc1f4cd95052a351436c825117d22fb46c183e912760ef444a8c7513a63adc77785f70bf2029427c8cdb1ed6164c7614ccf82762ace6268ccf15653c7e70681470ebe425407146ad8de604ec276856f10ca365402486ad1a893c6e3e68d829e33155c3d48cb31c7e344a78ac09b0a863c0a789cfaf0bd63b3a412c6590f26209446a4c1788a2305a716c213042218fc7164cc5896e12e42a5853f1989189e32986070d4e189a786c5e91201003e007800b039d3c26357850f0c5937761aa8ddc9bb3077c701842497531e145c3426988d20aa41938269089e376470181df175137662278469055210947888dd89c2710bc7994d2d88e2203262dc3f71a69256e2cc895a96a31a547094b4b88ba2d420c1c18316952cc60ee8b30989f1b248254c3d8096313a248c4410921309e33b8c3c932f10bc62d45498a9234b23eec74f0fb921a627d8868880f) (ReplayFast.packedGroup 6 0x153c2788da11b2a08ce07c8072841b00d41478d7882d7074c6b080351af201bc1478c9880df13640028da704a200d46bc804b09ca13b46ca8da102d60034005803b21a232cc03788871c7a095c17d8e4b061501be6898075148236cc03781e882d700d46bc8beb0abe07a40b582b5059a32cc818854f02a61ae48398b911d0a178430384d482d7157c0f480051b4e344c014825117d63384443888b1c7a24fc12b82fb041a36bc1858c4f02d6149c35c84b6841b1c443b784cf0d76183466241d3806a0a0c6bc41259c46219208bc6f9017309dc6b640a9829201cc6d0409d9f5a35b201ac0051b4e00d47d48db3017235841448f1a80830434106809c806b02e46b0803519e600146d38d1317d6326400e80a9022e365402084d909da36fc7788da10bc214fc30384d0808335b464c8da7024a05ac02087111b5d04960338c991ada012c6d386ed0666368463b813b0d961b2403b8db303d220e41748e3d05d6321c07a81611b5e0bec12a87110e5a135c08784731e01045e64c80a91ada00146d38d13003a139408b8da10ade31dc6d786cb0d9236cc0f482551b6d045e0028da71a26007405c8d61024a07a486c812d03a5010637c804b00820c0c4a98c830d9232cc0f4855b05d63832054c0051b4e344c00e80b91ac202a40f481171b2a436409d812d1b42074e6dc8cb2822f00146d381d31b5e1bcc05481e90d9200d46798719022e05ac38f8da1126e3e6c07841d3815207a40028da7006a33cc68981d31b2a13c445c41d389ca1bdc0be8a3082d713bc7c240a9806a33cc0548daf02530c941f540a9800a369c05c8d610de602a47cd8937024a3684276856f0e3e36543658c6f1b6504960209002815300146d380b91ac2010405480f189da08ca05cc03519e600146d38d130052001c3678d6d017232640b581e90dca03c44998eef20c6338403a8cb3056a36cc01d855b120238340928da10d5a36ba078cc991b4e04a40788d948253001c6b68da70e32045c0948719064a404a0b5cc99000e35b46d38029046a0ccc632888f1dde3e6c49980f11b2a1c6408b8cb719221bcc6a28daf21ce0b4208bc4d91f0903c62728df28173001c05c8d6c806b00d40788c9909ea141c6ca85711b4103c601a84d901e235840038d6d000a369c6898029008e04841eb8bff022e20ec7cd8cb303d23bbc49b86e50ab624046708075056a36cc09281299a4a36ba01ac0f11ac2001c6b6803503d204a464c8121022d04a600280b99b4e09f405c4117800a369c0788d611a2600a4632888f1f36001c6b6856d20ae35142458d94806b03c46b080071ada00146d38d130052045c1828daf0e260bec36783330dca0f6c659811b0122418c1608adb111e149c7cd84b7001600d41368c99054215b41ea8d44822f045c64c8121025207a41ed8c25196504a663282c31045045e0038d6d184a32cc08b81239f5a365208bc0071ada15c46d0903104fa1ba40b540f19a2603c400e811681e303c408bcc990512360c002808f1b4d03c60028da7004b009407884f11b2903c6090804121b215c40f480a9a0063682012d08d1ada04847788fad1b2a43642b881e90a9a3682002cd13000a33cc0128d7901e236540548c99003a3fac6b680071ac23bec0358d45046201e2078c0251af200146798d1301e236847be85051966008c08b8d6d02463bc40e98d608247045c6b68f7d1966024408d85270a9a07a47248853111e09d45208d60822f3df465985050e0a001c6b085291de207a429382c7098103c600280738ae233ca012c02505263262012cd13000a00946d08cf302460074023829104f6360c6b6807301e235147e785711b2900967be82911966360c011829319320a1c13d8d6106f235b467980471efa32cc08b883b10723bbc71e8237047a290415a86b303d2095c814830a800b344c002806300b6019c0328d45193236546b681291ac2009406fc2871af1009601280798516360a012c01d0be200946d040058dbe344c0028d6104ea35b428482871af20a3464c801d004a368409d8cd301bd00967be8cb3025a334c01240059a2601e46b6827b1af200146d08f7d1d1e32cc6ca81d3858200a41408c99025a013413f87271b05001668980791ada09ec6bc80290dbe074c2848281193204ec13f8d8306f208ec2f384b30972149c01d8cb3058208dc445888f1d7a001211dcd131b060de411a83ad12f1074e13d81150b1a35e42848281193205841ed8feb03d2365436982c3103501e60038d7900f236542798d19117217d46d786ff0522360c6f2819d8c2a351203cc0071af21b7c5f580791b4205347be8505196606740f48a41110e38f410a82fb0b620434353800d19890676282814d1df101e60038d790526326403c84e3022a0514626856f196620ec6d78eef0636338c52081e88253001c6bc82931932007c36f800b00c6351428489471fba12e46898db30b9208ea03cc0071af203e46d3829319320a446c1807909b2138c6ca8d191172251c30a85f51b5e344c6028d4480f303e46d380071af20a4c64c82911b06007c0258079107620e47778e3d1f9236cc0ce8d13206a13cc6ca8cff042a025c094419d81f2369c0038d790522360c1498c99003e012c03c883b1dde0de411e86b30da625740f482fb203236542b784e082530bec2b78cb31b5e1a6c67181e881f3))) (q (ReplayFast.packedGroup 6 0x338c0f485311b420a1c74780359af208c4679401f805235840058d6d009600146c6802117d624ec10a8bfd1a8a0bec1d9803511d6210c00f80771a26045401e816d054e36cc36a90170b92067c1c7839f007600a46b08cf30242037a01dc0630082042201ac00b1ada2ff41d9821505f624ec6a28c4b0bea00d40f48ce30616221468140358d0a00146c6802117d22fb43688c53094616dc6404029801635b402580051b1a00845f48bed0db200a43d48d13006a20ec41c8eb71dde38f424f84f9014a06cc11e8fc90cba0ad41b98377007636840398e8f1b2a08545fe8c4b054a0ee42db86850a360e8a039cdb30dba0ad40028d8d09f2149c052849f1c7a002c6b680071af21b645f48bed19e601bc80e81e918d20af439f8cb302a62e447738d950e0a0854625892b061216dc462851480df35b46d7830b1f8d00ee0028d8d09f2149c0058d6d000e35e402580210aae2d6465981e9006e419c6388daf1f6a33ca01ac00b1ada012c0028d8d00521ea4689802100e2324403b8d45022a00d46d08f191c4500d60028d8d0db2143c01a823d1f920dc46d98e450bd61b0201ac88f11ba373c27c4029800a363401084d909be13a46ca8da10e163f3c6a28e451b663f244478f9b1b6e1ecc012c6af022a16c2005c0051b1a1c34140827504f609fc64c8d611af2360c010800b09b2137c2748d951b423a3c679820f10763bbc7e485928017002c68980051b1a09d46b086d905023264010827b1af200946ca804d057632cc01a883b1d6e3bbc27c8c65036600a429381e9056a3684833856f1b5d00d60028d8d00420f5c648807c805300146c682751ac21b6413d8d79050232640128d95009a0aec659802118ca06cc0f482b50aaa419c78f8daf0afe33ca012c0051b1a0a0464c802104fe360c13d8d7904ea3584012883b1d6e3bbc0528c6503663f242e481e9056a09646d940258016344c0028d8d05023264010827b1af209d46b083d7192233cc6a28e8f1c7e36845108cb2801700146c682811932008413f8d8304f635e413a8d61036a223c7cd820f19e6007c6ca8e8f1b42002c27481b6803f137c518400b9b42326409d827b1af10016002800b003d006e149828d1af2001c6b0400b8016006c2858c988037001400d801f928e369a00dc01b1ada007c6ca80251b4200d46b0802900ca01ca01ac01b1ada007c6ca857119e6019401a896f1af10096281800a8037002c281800b007612a401288391c7a03d417d801b00e2001401f806f1ac20e6414183c31af2389c6ee8e2503422fe45fd8cf280df00947cd89370df2002c26c8cb68077002c00285e909e2140c8308d951b4208cc6b040258016136403880251ac231342818da101f2388a012c01b0016136400286ed07320a0c6bc8c3d196600942548184804b00142f490608037002c26c80051b06006c6638d791ac200ec0128cb305be34c4046403b800a20e471e88d90f9a35146d9816d017634c471380b6804b012c26c8c6d00dd006e38e8071066600ec659829f0036002c26c801f1b2a01345ff8d61005201940128cf28077007c01d407d9a8a38fc679406f8a063682014c0351af2007c6ca800517d61bb41388d83005236bc01d8cb3003604b486c81e915ba1f346d980bb1a621dec3bc8127100e0b6201dcd950dee002c26c80050a063c346d081e902fa372201ac01f1b2a002c01a8daf062e09bc6b085031b4215c46799057022a04bc7af8cb2806b007c6ca80298016140c014401f89e2002e00290351b661f34002800b1ac217a46df400b9b06001481a8db30d9600fc00580351ada09dc13e8d791932007c2f48f1d1c02149c0f48c650586222c777893f12661d2435a871e806b360c0038d79051e32640058005007e17a478e8e0103d200d42a7869b1965002e0028beb007635b40038d79051e326427284ed1b2a36842f4800b1e3a05c429f854b0c4d00ee13e8c9909ca048a01acc9900961be400f8005206a36cc3658da101f20492005c03f0bd22c4478e819b072e153c2a581fa800b002c6c180051b4e023401a806f1b2a002c6c180051b4e344c7d485e7193236fc2728a3106ea358201ac06f1b2a00ec0058d83006a35e40028da71a2613642858c99146220ec7cd8eef126e3d243e68d611b6636dc2f3871f0d9207a41708d0080df002c6c180051b4e13c40378d611b7e179c046407582ea3512037c00b1b0600146d3806f011e3262037c03b0016360c0028da700ea35b40378cc680eb13c47d6403b8016360c01a8d79000a369c68986f70df21bcc6ca8d6d1b5e13c4137848b079e09e418b8d611a8a17d464c889d1e9201240b283b300f9002e01a8d79000a369c08b80351af2002c05c40298ade3682005cd1303a635840b5820d1932012c11b800d001600ec65980291b6601d4443888f1c7a3e6c12b8c4d1f0e0bec08a810d19e500a611b803b1966074c6b0816b041a32640258beb005231b46488da1059e3512014c5e7000a369c689802910763bbc6708a41056a07a412ccd011b6d08de0e98d61000a369c0b5820d1932012c01a8be917da08dc65982591b661ba42f384b909e2140c6ca8da10ade15c41e88c6c84b3012c6898075111e3e6c6268c6d022a3684281823b9d0236da11bc1d31ac200146d3816b0d9e344c11b8db3149601d211bc0051b4e1ba42f384bb0972) (q (ReplayFast.packedGroup 6 0x2c6d38001193200146c68021113e149c019c001193200a46ca804d000a3634010803100ee045402085ae8063002c6d380291b2a1bdc00290bf1b1900a627b801a803300646b68001193200146c68021006624dc7cd83d719e6019400d800b0052368428b813b0e3200c2014c0191ada000464c80051b1a008401989371f360f5c67980650016369c4998eb7113e149c7778beb005231a466d8cb31ac2025c0a38d6b0072043423789a31b12038418e844d084e05cc0b78cd91e5d00a60f4858d003235b40008c99000a36340108033126e3e6c1eb8cf30016369c4998eb7113e31ec498849f00362fa45f681291b5e1bcc014865d0042013464580770af615dc2db812d201d00ce00c8d6d0016369c0028d8d20f636bc389833300023264010801b0d9a1c7c37b8d9509ee01b46d0813b005e01dc41d8eb71a0e32cc019815f0016369c0028d8d003613dc6d0800119320084017807710763adc7a984d70c46279a019c06d0e260c94168809709ae242c089403180ee00be024819d09ad00660028d8d00023264010801b0016369c3668c771b420064014c4f71b2900660008c990016369c0028d8d18d6001c6b08001193200146c680210016369c3668c771b421bec0f48019025a04846598cf300720bac2aa8e0c8033002c6d38001193200146c680210d9a31dc6d08db70d5e321430d85c90bea18a2000c01b005200040f480191af200bc6b680071ac200cc0058da70df200146c685e5006a19446598d9519e6050c04b812b05d601847cc8f6f0aba2a92000c00b1b4e00bc6b686f9003235e400d80051b1a1b3438f8c63126624c46798eb700b631a46598f6d0286025c6ca84fb1b422e3c000903f18b900be00d800b1b4e00bc37b8046805f00bc00d80051b1a002c6d386cd1bfa149c0388da10a6217940f48cb309fe36542b88cf31ab63e641758d60805f00146c6802d04e6358200cc0051b1a002c6d386cd003207a40388da10a6200bc764802d050a3582017c00b1b4e1be40174019803600a41428d6100e636bc13c8d6d000a363400d80531b66006468984ff1b2a15c40188cf302923f844da40538e5a00146c686e31b6e1fac74b8759056a149c0294073800a36341428d610036002c6d386f300e236842f28cb31ab633cc2bf804680e3144400d404789fe3652014c5111b41007e0028d8d0016369c01489fc8037011c0058da7003632640028d8d003e3adc63d85c91b6e1abc317406f801601bc6d34047808e36da037c6f90139011e00d8c99000a36340058da70042007c75b889f1b4214cc6598b8f03d2149c63d86cd008e36bc379871f126e3e6c64a8cf300de358463980f11af101be77780051b1a002c6d386cd047a1e546d987eb00dd011e0028d8d00363264010801f1d6e002c6d38da1171e07a40388d950d9a22e412a8cf31c4636cc02389df0f9a057c6c1802510c901c60058da7000a363400d8c990042007c75b889f0a4e31ec2e486cd00e21a2c6d08e471b6d01c637b8931093e322c02cc5f50c5500a602580b8803f007c6db40258016045c6d3401f926620ec0028d8d0016369c366871f0dee1bcc6ca8daf000a363400d8c990042002c6d388b919e6011c64a8077004a368200dc01b1ada00a46ca80591af2002c6d386f7000a36341398d611b9a07a413e8d830f9a36cc6db87eb00de24cc6478da10d5e007c82e8d1280df3adc77784f9014a06cc29385c9056a20d202cc01b005f09e46b64029813a006e00d8d61000a36340058da70d9a2fa45f6802903d20a143738d79005e365485c8daf0e5a00d46d0806f19e6016465982eb19cd01663668e2500b21be444d88e90992225475b85790afa0c0401380910236395444f8bb310b219742db81a9121101be00d8d61050a35e40178d95006a36840a5823a80831abc6db40358016369c37c80051b1a1b3434589310bca0dec659402f803635841428d79006a00bc6794035800a36340058da70d9a19440288da112a60252017c01b1ac20a146bc800b1b4e00146c686cd117236bc4a98055026d00a600d8d610066002c6d386f9000a3634366871f126624c475b8e3d18d232cc1428d791c4a2c14679401b8016369c37c80051b1a006c6ed401f8016369c0028d8d1e9236dc44787eb11ba072a00dc01b1b2a01840038d79000a3634016800b1b4e2fac75b8eef113e338429382b5003e24c471e802903d21d7c53284d5006a36846838cb3005e053c07080e301363ebc0f98606806b09444348f8519e6014403740298016369c0028d8d0d9a00b4777823d19c23adc052889f000e35e437c8071171e1d0c29b878f1b4216e41b0851502aa21840a089de803f002c6d386f9000a17746c6401b800e35e40028d8d005a002c6d386cd051e360c00d88e311d63bbc1ef823d07e62ff200dc0071af2006c0aa80a88037312c2fa800b1b4e001c6bc80051b1a0a3c6c186f9197e002c6d38bfd11b20ecc6f38d448017007c64c800b003635b200fc01f1b06002c6b680291ac2001c1488d78805301e400fc00b1ada012c0028d8d004200a47c7801e805300a46b080051b1a00840058d6d09be13a46ca8da11f9e3a3c14380351a89007e0058d6d009600146c68021209a007c6ca80411f9e3512020c01f1b2a00a46b0800b1ada012c0028d8d00420ef475f894904a61bfc25182fb1b5e) (ReplayFast.packedGroup 6 0x11cc0b58fe1167e39844c58983052625e401d8a230d0216440fa838f1c821cec7388bda852711cc730898302d60a4c4c541c3921625ec22686931c72084c1ba841d037a070c4c18379002e425406a8b3d131607d44bc879702f20d7c1f88dc086f3030c050864300e10dde1b9822d1b76389c52c86570b3a242c226869303ba11cc0b58fe1167e39845318a5b0f220ddc511803b03ea0e3c3408e411e521cec6af891e86ef298c1758a3e86eb0dfc11e43739e9626221b0c3d31d890d164278b92868315042d7433d8cf6205423181db088a0aa4248891b00a605bc19e433f802a05bc7cf433d83b62f8c48d4315902606aa187c3f7062a2e6c437840915d905ce0b9832686171664351407d885e01f2184ca77045a297217cc35f07e62e6a175c6811ce90ba64ac877f0e2d0b9e21a81ee85c7127429d42e1895a158a16fcc1312310b6e58c848485af19643508eb31c2d0b464378344859f2cec43d41438cde050a166c841134900de2268036859702b410d82ca806700cc60c42cb81d604fc42d885d1c6623b44aa8ac2858f0ce422b82a5061e0cf2161cab50782073a15ec00f18210aee0ba8628854f12a431641f9924a382208ecacf023a046c09a8c0c80371e4c00d415590960fe433781db0d1a3c9c72d81b91e2a05547608652806f19bc1e281f9006e11ac04780971ba50a667d78e3f1d410a4e3cb835f07e237040bc8a2303e90a464238574851f11841ff8d508503113c657427f888e08fc1b18aae82e705cc03481ce84f7043c67a42798cce21b44b0843916d509ce38a827284eb19cc79c87f284e7135c69e80671dc509be33987f70fe610543a8874b103e3ad46b8884e84db111476f4269885e08740d7868716d1098e23687bd102109662e187828347203c56b84130346194c39787f8846722142de869504663b8a12bc457177108562328693042a33a206bc42b1741031606280d7002d09563fe876084a711cc731424987e2025211ec6930b7a19d40ed82131c6241f4848423b9d5a38fc79e4237889a35520cac5bd0cea18843d18b8d032a218c1ed85f284331a442de84732122221410c82338c3a188445c42318d2633a42328ea11f5e085671f8f2e841f1a0467e41d383a63f82106c4730f860f9a0f9ce17066a2f720f4c5c5037a062c79d41d38c2e3fea0e5ce2d036f03fc17c4039836a11ac33a82111c7206ec3248a5f007205f20dac0ff210506ce32c8ca711a9068634a8174833b05246dd41998ce63bf20c2c69500e905f67638cb8829303fc0a441758886119473040bb88a219ec6fb81fd007e02ec25d86e5182d05c60bc81f682d73f847508faf1c7e36ea0aac6a70cde3cf41fc81db1e4e3c5416d415398aa185c72d414f9f6e204c70e414981f63b1c0fb41478f4621aa0a1c44d1226030c0fc80d51d0d050610e8b4a8277076c0fc81fb20b60b6a09bc41f083232ba097c44f025b11c4657412b921a2342094cf2f024b19bc22689131c7e07e2091c7950735045e16b8b308213114465740f9869609a207ac431216103c63c88b5c81bf11b465740b9887e347205bc0ef01da2aea054c9a3043102961b183fd15fa098c00b409d87ea0fcc51f409588621f6c595403994be2e2c0504033806600e2047c68f03823cba02dc02d00b502363ef83710f261eac6c0407d93aa07ba03cc8191b4501de228839080eb119c22286771ded01ce00b8199033e030c5f84071889a07ea037c41b1d0501b6238834b1d2501966b98fbb14ca3862030c6e30e5e1b1202dc0a50db23aa2029ccab0fed012e5248a1d066a28b2024c6590d02165469540478cd218aa020c44903a900e66588ca8806b02cc54283b480673064658853480631964242402f888e07aa014c4711dd500964b3896d1162234c70a401f87ee10c42148bbb081231e200dc3f71a1900661218b4e801719dc3fd4007849225fa002cfd1091100060058da7000a363400084eb1932139c6d084dd1b2a21a46d784d900de00646c180071ac20a146bc801b112e250c3e68db71b66007c0f482731ada0c0c08f401f8d5e21a43f5881916f23a6200dc00b1b4e00146c6800109d632642738da109ba36540038d61050a35e4434801b0c2a35146d282731ad9006e0058da7000a363400084eb193213746ca84d91d31001e00c8d83000213640028d8d0016369c2738da109ba365403784eb1932018459b8cb3000e35e47d681551ada1ebc6898f49110e38f475f8074800f002c6d380051b1a00042758c9909ce368426e8d9510d236bc26c86cd000d00660058da7000a363400084eb1932139c6d084dd1b2a21a46d7806109b21b341478b371af232cc1448d61000f3dac00382c1111635b44558719219a3e146794001800a36340058da70002326401080191af200a46d0801f1b06006c41d8eb7113e31fc683852703d232cc6db82e70ebe1fac046401b80160014000801b0052145c6d08d8d193200846d38c9519e6019c012804b1ada1c640174025800a000464c8f831b19007e00080191af2326401289371f36007a012c00b000a00646bc80251b1a17746d34029803235e40008c990016369c018803511ae237c71e8edb1b6e00a46c18277091a35b46fa82831ac100a60008c9900523654018800b1b4e1bdc01a88d7093e322c2fa801b0066168c3148a310f9a344c2f58db2806b))))) (q (q (q (ReplayFast.packedGroup 6 0xecc2cc86a3123e38dc1d182de876704fc01d813d0cb604741d9891f10de265c50743b38cb60474562859d0d450e5e01d813d0cb6047409f842f07660e5c50243b380760c2e46888f106150b7e56382b9159504fe09e85990cb600ec242891f10de38844f080a305be01e40bc8697055207742238dbb04ce03a40838105000e0bbc199831b01ce04fc40c42df807604f4217865b090a24a4469839712162e8458041a7a1223f8209ec071007604f4554865518ae2a0a09ec13d00f21a5c0d3846f055207742238dbb04ce2ad408381051346001c06c82ef05ee0c6c3ab830c834f1a0403c80710076069c5548e1f1252234c24183ef07ea0834529413d80e200ec09e8c57150600ec038813d090a01e422381dd1252234c16f846f0552249434b85990b5e01c401d8dbb0766122c1a38d7489170ccc57d8af714a104fe49488d31246217c2238483027e0fbc0518af285bf01e422380710076069c24183ef083e1edc23582df16ad107e1fa8a52874721ac3d0879b0809069e19c8a92826719dc09941958fba37c203cc1a7007601c403c819512e20e8c48f886f174627921d1c6810076387c4f24195939e01e603c86210746065401d841f0cb6121448f886f1746296a20fc071032a2a721cdc655174621bc48f869f0f2a18dc1cd43a3961a06562cc8194872f0ce46be419580f201c401d8195072e0e8c310865b023a121448f886f174628421d1c65b023a281a1cbc39708560fdc62183a2880b213c78343a3a1622a0a1cbcde3150106560ca81a78c4201e20cac03b034e196c242891f10de24a446983971746035c0ca4397834e196c01d84851252234c6f4890b1479091660088fe834f01e431081a700e200ec5548655090a24a446980d71216294a0d3c071152d06564858a4e80f301e44be80791d5e01c403c89990076069c34184590d4224a44698bab13321a0c350892911a63034074845903fe264c1cb8d4901ee065419989b905520bf20d3c07912e600ec34b85b1083d01e62cc83930b7a1a5c038848b007612e425b868300f212ec32d86a1123e21bc0d384351de607bc05180ed048a069433985bd0d2216c45ef8cef0ca63b6421c8a5900ce1f0c3ab83a2834f12dc341803b00e21a5c1c985bd097201e425d865b0d42247c43786d7080a069c0f78b0b01461d5c43585e7207112ee341869701da1b5c351845f08ba24745488a991c661a4459387c3040a16c43b681a519de3e1430e44b99bc612de2458a14893f196c08e448b80761a5c2d88599083d12263708724883f242c21c43e98b3201e634b85b100f10e5e5d58de913250e4e34b862e8723077c5b2427784ee031c00b437f8d02046434f891d123e24a47198e3711a60e441bf83f501ea24f44e2437f927a26f214cc2ad05e9099e154901a832b27444e3899f017711645d540718176076c34885bd0cea194c01d8e270f1201c482d8b27091504664e889bb133e030e07b87a681770e5c0ca8691089a076c01d86970912389c2d7862f083e127c33d8faf0176030c12a87c30f761efc30481a315ee04cc4008119182d030e33d8ea101862a9426583e9021e099c6d18cf50ae2365a133c6910cf63a840618aa5099618742e1839304ce2bdc390829884cf1a44408841d0cf63a840618aa509961874326844d182e2e6439c82f10f4204cc133837e872719ec75080c3154a0fa47d781db100a12dc80989a50726305a25bcb550106145a24fc69703620eca20fce270d22076c1ea83b9103219ec20f411982322b4a244c3971fc1114e3dd848906de2b4c6f8441f883e005201ec2f505e600f46b24397834a065434881db0076127c713892d072e19ec75086171f82416c4088453183e26a21cbc92d0d2e20644d488a7183e11641cb449f8d2e185c7fd848d82d62062244c6b90d7a1aec1b78f4e87ab2f5440c83b8879f1a0c6054195879e19ec34881db00760f542de81950ca6389c2448ea089171a5c04e84030c4216cc2cd8d7e89131a4434b85af0b32416c5938439813a100c6bf43d5879e19ec34881db07aa107c713801517a9107e3a6841b8d52305a1f5c33914710f561e783e90b320f521f4cfaf0316425475081db055211c472b8393182e2d343a983e792ca0b4a1eac03b07aa1a5c71385af07b7043c1ebc0b719dd0f560b583ce87a31ccc04f85248773229c1e8809d8772027452443b9813a0ee21e8c8a7080636121e7ce27078700ec34b859907650ee61fb8a3c8767206447943a38c3a422c326898c872f26844ec89d10b2233421c8c9a713420ae44d5438f86c60fb21bcc7550e9e1b1213bc379002d099e13382770d8a30bc2e187770c390dfe390871a83cf15840f3856486f71e442e940a988de02a20cfc00d033d0de66b28e7a86ef190c05043759f5a22e47494299899a099c38d4015802a1714422429386d2246a0e1c69308de38e479781bd134500ee01d8988836316444f1403b80763c8206ac6810b223ca201dc1dd0d26242c1b9844d1c4e00ec23782a91c723cbc08282992122035459e81f5007a0bdc21385ef0361043614d82ef05e61b6c3ea403b86e600ec34984651e5e06f4674810d03860d4c6a8410d88ca2cfc226810d144600340398c6083871a4c2328f2f037a2cfc0ee8b3d1aca288c1c58c6080770ddc1b98e27089a242c34981dd12fa26044bd86570386) (q (ReplayFast.packedGroup 6 0x6f43498473167e36ec5308d5d02d6242c3c58697017a03ec52f809d080605f410981c301aa29ac1758a4281ab08e470b81f312d628d447880d483873f840de869308e602f4485844d1032070a11cc1e91449084e3d58697148e29d43ca8d2683e710c40f941e985723acc06a41cb8cea1a4c11e80c91c6102f634981e90396032405e81b72122084a0e5c69303d206440e59091036e08e214cc0e902410646224819103e90a5e581833715c509de34082d6847338e420e83771c6108ce2e7833b15a108be4eb81fc83c32aac0f741c5838a1f0c119403b8076262202ace371b7a0b4201dc00d00aa22ec01d413d9c3219ec09e41c3901a114c407419b895a145a01dc00d00aa00ec76a413d80a62bda090c6811aa500ee01d800d021e119434981dd1792015422080c7114e20343df872d08a611940ee84410926288c16640d98d2e422c0d28c228077003402a803b19d208e2063c093065d02d617c8a7280cf1a443fe861c80ab00340cd829700aa1a44006819b08c60d2415484410076070c03381e10c9e077c5ec80b5172603643fe801700be2d1c0908b89045e018c30e406788820d24231893903860aa4033888d072a24943aa834505dd019e22082670692118c0e186910552031c48a8bc7027a2de4427836d04ee0b7c30e837500ce13dc27f8d6b026109de6ab825f04ed070e1548bc703850156006819b00aa0a5e1ff893880ab0034220819b0692044413385990d2e16bc17d803b0bea24e414b829916460b7c69f82f700022de41928d6900aa0f1c381825b113224443dc87710ee60dbc1c68d9e85ef1eec5f142df80c63b3214cc349159222da14bc44104ce205434884630692103c79781bd1c5e33a41a482a908820dbc2f788808223000c05a873b0221090e809824285131a44593419b801a11041a9819b1c0d090e14c876e84333eb410c870b053d086614f8489052d066e0cd86210d2e16c401d82190b320f6a10cc19b0c42003424383530d2633a47978a2316de35dc098419b80760a2400686970c5e144424383530b5e08640878be711b61a4434b862f0a4e143c200819b102a1eac2b4813d04861bba0cdc5f50ffa000405b819a843311043498ce9167e3cbc0de8a2316de359410c855105e90a26006848706a611041448b6f021e2f243498b3f1446359466581308513003434b862f06a600ec15a88b704fa0a2427f850b0b3235d46778d6900f636446338d86847302dc67a421988ca1a4c0ee8f2f188e027c7e041ab8d7233da0bfc4630552110467d811d193e1d6209fc1df1dc1047e32c865714e1047617a86e705dd04667888378818f1e042134079886e10d454f40579c861fa2008c51b01ee05fa006c11913b6015c0068079007600440d583e917de1a440638fbc80af04644ed800d023200ec0e9805680e303dc1e74057821e047467a40118076003434b859911e5003608c89db0022003403c803b0d2e20641d18b8d0b32065431085b317bd004608c89db0d22003417d8079007617d434b8819074616642d7807109b22f7c0ca8d9b0022259402b40718d2e00ec08c811f0b622064348800d00f204fc5ef8d87032a00444b28d371d22184c6cc8d9109ba2c6a008c4470031003608c89db0d2e1a4440c803b00f201c42de87a3171a19cc435874d0b3218842d98bdf0ca614942a4800d0022027c610419b89b2144427b85030a1e324c6768ceb19e201343808021199101c608c8697007601e403885990d462474719819b14163b2c517411f8b3e2c6a08ec0ed01de2ae208cc11f02322f9401d811d0232047c03c8bef04320b7c063c9650552111c15a86c704961d54178837f05ee031c6b184d917de0dc42fa8319062e30446b784cb1b2e312c4718eef04710dfe2238e5c8433047c10c420387562e547a1411f823201e434b881907461a5c03c81191032047401d85af03622f7c08f81958d221d343a989651be234da08fc11d0d0201c44cc803b00f204640d886a11252234c48f886f0d2e16bc40c869105f617d45c68d9b0c5e13640ca80579a6e367430b86131a7e364402b86fd099223944a1811e832b111c23882a917be24940f5884f0ffa092c00082a9088e0bdc71580a306660c5c4f084831ad20efc4ca411980e204744cc803b032a04640d582df0c42229c0e9837e823301c408e803b0d2e01e440c81950eae2e340cd810f10d61e8409e879b0d2219dc223862f02320d8c593846d072e3d542908ad30722263432780d904ee080c034861c872f0d8c1fe83e482332664340869f1252234c08c8de912e1066e0ee819a85bf1a5c7578bbe832b047401d81950d2e00ec03c811d10321a441cb85bd171a19cc310874d0b66166c5ef86530a4a027c6dd82de872f01c403c811d0d2e00ec2d781b117be066c08782df857e33ba0cdc691103211cc6dd8fe11446243c5e48b6f0c16027c0cd86530fe21fb43954219807604740cac6970b5e06c46d1413f89661ba425a413d8ffa065208ec11d00f204f40a3803b0c420fa209ec11d00f204f41e187a3171a1d343a986911be234dc12c884e827b00ec34b813d021e16642d783d6827b1a4c0ee811d0b7a01e46dd813d171a19cc3a6875316de194c6f8809f043104f634b80711b7601e422388191ff6039c3df8b6f20261dbc6c482ad161d04761cb813f007604f432d811d00f2) (ReplayFast.packedGroup 6 0x161c173817f81d2028c0bf4213973a27fa100ca29076a27fa0deca7f17b629820ccc92911a6247c4378199076a25c46f589f4833325d44f683ab143d06562348d1c803311c43488fbd0ed63c0440687bb0eda113c57b801880bf113c238834b05522ad402f86450006109439d80cb1c561fec169824b0f36213a02fc47106960aa40ca8def1c56032c12583e6808b11c4348834b05520ad408a8bef07723ef42238ab512ca04741258e0305e2358c022805f0db61b9464d8da91b1e13ac449416f88d20d2c15488a7051220643b6844f01f204046ec82671e220da412641139ae601ce22181db06a20aa4067810d04ce37140bf8c6102de09040808072821b033c1bb40b3956a2d1439d8753000623344928e0302020cb2019c3fb06fd00365378a39001a00cc08680b3012e00ec0cc40b380761a5c172819f016625dc11489ee816700ec08980b301b1067e23386911e5e06f467481dd088a20542698d93101a2db43dd8be3084d02ce32b843b0e8a1f9c7b9896912e223bc0598574821b00340cf890b19d2084c23386911e5e06f40db8b3f1da208042218a5f021a29fc1078a28821b0d5c086421386b23dda100c00d033e080453f8a2907b631243a28290840333a423386911e5e06f40db890b167e3b442208357017e043604282410219067e51c800d0066067c77f867b0361067e50a800d08ce0f5c00680330362067c22f81d914fe195c3ec8a53148a10dc1af83f311aa1e4c6e0896102f222fc63082a5019e28a20cfc46705120f5c53f86570fb2117c0ec844303b6291421b88d512c2080416e8a29054a22fc1ae842719f21cd41598c611642067a100c357051d06c66518a14833329fc4c48f731451061e34b8f47131104ee4ba82231405048610f8a00822725d411489ec81b32804114898a818f16740d840978cf63bfa019ca6f0b2200ca01fcc1b101900ce063803f012e00cc0578b090cae084a019c097007e00cc06382771389025e01f803300762b4201fc0c7006600fc03380af066e03bc8294067807628a201fc03f04ee27a201fc03b136d00ce04b80c7001a03641ab875f00ce044c232869319d22cfc07d8f2f029a408c8488033007e3182089c3570d46247c71b8acb1c2e2ada033c0c7001a0d5c3af809700ce1a5c1e181dd08ca1a4c6748b3f01f63cbc0a69023212200cc257812081b3019c00680d90226110c09d84650d2633a407d8f2f1cc235448488087019226bc630816118fa143c14d413b801a044c04b8067018e119c3108acb1aa21a8c48f8e370cae385c5638ab71f121e440678abd0fc2318439d88568227025c03380c7001a1a5c34884670226077467480fb1e5e1884090c67d0c2e3f047818b78822717d40c340d99216285404bca390d06195c35089ad1239019e1e3800d0d2e1a44033844301b2110c2338691051220443178789012d036631786750275025e0ed862f0c1219d46fc8cd703f62f8404d81990a49019e1c986a3123a3aec006869706b2019c0e285ab19d226bc0748a3906061d940904067801a0d641c985bd0d46247475d8697018e16ac51c82010eca03646ba806704fa35a4180812080cf05840af80971172044c031806681b31ff434886570bea086406c8187942e061c4f5420194721a5c2d5800d06b2119c3488289102235d46ce8303060a0804677421986b2086403f876710aa2de2181cd751b3a0c0c6b443c38d46247c43783c287b728a470b8a7e87af0d6471743c78d2e16ac6d142ad876a2b7a126ce0315ee0bd417982ad1aca093436240d988be03621e1cab7076a2a0a1c6ce290f05066639b8426818f0034348881508ce20343dd8eff0c8a3c943878199088a031c80986bb0e6a1fd43d68427071a134a1dfc59d13110cf619e81fc84d3117413442978cae34ba119c297022a08ca090c59102410ece2cc8eae875708a424f43a38b3206c21cfc39f1669095e11382568173118405c408f88d6023a03cc42b00f10e4601d8a78871311a4753437f86922b92088c11502210dde49c82a908c60d24212844107110ade1fb82b686eb10bc5ad436f88b22da21b6c22518b10d161138afe865f089c4a043198442273217bc22715c10bae0ed84a685bf115c22c8aba85af115474d42d19bd227aa166c659086234d206ac65b085e34d2006cb49001902c607b90d6814f085c5b580b1014e1cf43a086b6801b29bc51c80d5001a195c07b8c0c801b003450a429985560ab429240d5960603540068299157e419449e429981aa003432b86810d422474719893d158101c622f807084270b5c70b87450c72209a0d3c6570caa29aa05ec33514510036537800d01aa084c05e8a1904ee28ea05ec00d01aa298410981a70cae1a04697891d12523aec46981c3047a287451580d7107a286c05e8974801b03545308213001a069a11ec457066a2d8a109c21314dd08e62168ba0834f195c3408d2f123a3aec0e1892911a6069a109c65701aa1a04697891d1d76070c49488d302d629840d3ca531bd227fa006c1dd0d2e003205fc0cb017e069a0e1c693164e2d5c3b28298801b070c00641878fb2075c28d86810cae0914697891d123e23044378e37042e2d0c46a88e1016205a40c3878710ce16ea0f9c42d1cf903565308225142a29841168d5d121605ac06a803b12ee25ec4ba898113160fd40f940d59fc2))) (q (ReplayFast.packedGroup 6 0x37e2e5803788921c240c58a5f03f500d60b9891a802329f401b8927006e00445308813145229bc336812f14720cd422b80df13fe00d41d0873b07ee1fe42258a44825f204c514842d14de04b40148471082e112c228876b0eda230c52289ff040231243d883f70cca21b44398e33116623bc0978a15107e262419d87ef061e1cec13a8a72825f116434483a104120ccc07482fd064e294c128835f0791037e33681db08a21a3406f88131d9e3864371875d0e5a1cbc40486530c121afa075c1a5119e39cc7714011825e00dc51c8a6114de05546e18989089e19b43468e0510263b3c5b38a530ff21b8c50a874d01d60fd419c8a6f1ef224f4008887f1c6637c445288c914f2059c43e4155947227fc3328a61089e19b440988490ff2285439d815513120ce46eb82ca82ab113c33688130fee1e147028a5307ea212450a8caf083a27fc1aa815510f624f20aac42f10de22bc4f080a31cd20bbc5228235178504be097803682870aa4234829282530fac4bb403794fa29bc01b81290ebe29fc40b8b5f145104a61a98aa2822f24f451c40f19cb61a3479381db0cde0fe40aa81b91e2a3f6201bca7f14fa00dc537400982ca002201bca61006e198c0788129022e050c51c8a29066a115c74441179b86050c51c89ff08ae045c5d68a44822f115c1b181991196045a0a1c83f142904a6331803708b204a43af8143147228a419a8e8882871164331843114520f6c6948745186a25b45228c3713fe234c1b183330cde1124384847f1b5a0f141f78b751c7e0d0a094c45903b2198c21887d91b8627fc6948a4506c6045c46488cb1c6621bc71b81ed03de06f454d852d14e6187c53c86871182081c1048169035a002208bc447086211fc1f7856b047e0e9a078ca61006e294c22a80f11b8627fc1fa8b5306ea323405187930e7632ec52241118c3e29ca078c3db038e25b201bc03714dd02b60ed844d04cd00de4c4840b145202b4529846d01e228540888a3904ae00dc4ff411183ba050c1e089ff148a21dc4cb40f1881628a4331843108b234a452283630222395c51c83eb063203c4343829914e504460ed811113fe0ccc1a240ad881628a434682ab142a11cc0568a3904ae04a44ff40ad88aa102c514814313fe0d140568ea306662b541f8873b022e2912155c45508620fd45d08c0f119229cc71987750533187c53c40e181c22962094c1291ba5036606c82b283871ed441241b5880e0f440e1852483233f840da8dbb0376297c0c881b6852f00345924291898a131c35b419986c608fc2238198851f2e343d1873107520b64769428988ba1ed417f427d9c6a10b422b847a819307e421089a480cb119c1ce8064807306d401c80fb070205f476384150192297c0e08dca84f30ce44f4423384662be213bc3fd07c50656227819484cb11cc0b98ee2843316d4329829905ea1cec3f582190a71092e2d78bde832b0d8c56981948483111c3db42398d2a11cc4fb4231921e00be155802f11f508be0068a788433126c2f940a7898e131405340d996da070a04cc69701b10196221846703b6205470c8faf1d423374269806520260264405842707a63aaa109c69508e62cfc7f08dbb03ba11146e884d316da362a0fec6971705070e35f888481b3205406c40718b2201c2019c3c100660d2c6ec810101f220620cac36308da0ff40ca41999c6e21bc4af419584ca15aa0bfc76d172505be78b81fc82770d5c6a840d99e8a18a2063c26b1b8d02be23280cf0986318431f8b3f1e0a3cba039c359051d019e464827916c5005616b847e801b29bc03980c700e60054349800d08de02bc71c80670276207406c816b14fd036634b89870136036209dc073131102be0398015027602bc3408297123a24a475d88d30386262419d8b6308aa294a057c13b00e61a5c2d7803b002a1a0414b891f1c6e02bc0b78a60815f1a0414b891f10de0ed40718971015e32b20b7c23107b504ee0398066822725d41168a1e81c325f440e8a628137374418d8f7680e700543498cc300190066397875c802b285400a8225001a1a5c00c8a61012e111440a88c705c9006600a801900bf08945304019802a088c3418019007604ec1df8045925e262a00cc0190d0600340398b4914fe24bc51440199946005600a83bf0076003434186570d2e1a8449488d30032017c0cc90951d42076c228867b01c230ac157809b19ae16f41ea819502fd006600a83bf0d2e006440a88f28033195c1df86830d42247c71b803b07b5005600c8b49001a011402f811302de005432b86830d4224a40e3c8d302ff2984514823914a5005633d845103b611c434887c3051207ac3b582af063e00541c781c714be08ba0b7cb490032195c34186a11252234c530845917562912089c6570d061a84109891e80bf195c3418112808b195c5a486830d4224a44698019001a1a5c022805f02de35cc21c85ab0c4205fc4fa89f301ae27c20bfc09d106e292451f82f914b5011600680190d2e2064022401996921a0c32b80190d4205fc48f8097042721bc100417f8cae044e350891f1c6e0f6a00cc00d0226205400c41138d0600345a4811306a208640bf840106fd05fe32b86830d42247c4378441042629545008a4708ba0b9c0bf83ce8433195c5a486a1123e21bc48e8ebb0882003414480330eca084c5008a470a36) (q (ReplayFast.packedGroup 6 0x171c5c68c270e96054c36288850e260e5a0e5c19108ae07441108230832311cc23a81dd0d2e20640738ffb0e1e064422381d30191064623a84570d0202f40e540d99b7603ec34a8473167e09540c889d701b109564fc8a01041e27b206cc69508e62cfc7f0800f12fe36ec22487890d8603643754251810a0582126c45704631a04115865b085e11d47998d3507ea012a0e5c22b0395088606987571975083603e89fe836f169407f81b7019a0b820f8c1bb0b8107461fe820c80fb08ac0f1845708ea312405e807d14dd015651c8055139e07c402a81d102d62a5a105c7b5188907c602a897900aa08b419c81f11252234c7858a4683e301545238659045a121202ac05508960774239869504723f846dd890f0f6e027c47d81e99f8219dc00640a59332072c799842d131d01560f88055014a262c3c48e27130607a44c040a588ae262c32c87890b9e260c3c881e91a1a26041fa894f0bda25ec00980a480ab11d40f885730442115c118839104160ccc33f84471dae0b3448f83ef00a908c62e782210862115c24088d111e21a0476b42219332115c4cd822b085e1a0413c8f32841719fc21889991e65015602a897083e307c4116820b072219fc19c84571a9629fa105c339045a115c1108a790cfe352c33f8339045a115c3c48a2b14ea16641054221801a1e24110420b885a082a110c5ed1a2d082e32a8f3483e30ce422b81dd041600ec0f8420b951e08b4185848083e311cc34a81d984623f820e8c42f0cb60ce411684570902234447884848397196c70941c9845a25e206cc1dd079a0364213408783ba11cc0738ffb1b76021c7f041bd86be10cc46581bd115e2f0a0e3cce5065106f63ec88c9119622fc71b87e2835b18f46b141a38292072a0a6c14d1b75021e5b681c88103021c0408016833f065c1294145828a36ea0c5c6450c9639b456b4165819a05920c4c7fd1852213a093c67707120ff40a981271865060e0c1826f0e961d443cc884f1d69049e22584710f42049a0c1c7c704de09d43cf876d1d6905ce34a874b0ea2054c4448ffb109e1fac6824167853a098a0b2c5630aca12c42918016826704cc3a58751080a37c43cd8258826719dc61987c702661e843b68f06824f1e6c0b2884f1e1e0ac41358e288017309c33b876b0eda09544278bf31e7216fc6b88803001617cc211812682cb19dc12a82b1103d054e3a58751103d04b621083670659048e13e893c80fb199403e40bf88e20d2c154844f01f204046ec81431e220934135876d00d900662db81228023004453e8019017e04b40a980f1024904b60b2812d14d6249c5388a7908ce396c40b80f10f6227e421e8a9b0f22259c74a890307de060c249843f148504b609681658cd206e431285ac826f27ac0d789f2825b249c53c80f11312049423b80e914fe1f644ff81d714e616dc32e8f270eca3de428d868503110496746898881bf10dc21e89f0817f006453e8ca1003229f407880df1892125c3ef81b90cd202fa06fc92714fd02fe5398e5b0f62205c23389ff0f221d7c74a88ff07de25ac2498833087e07c43d58ad91c3500de2db837a803329bc530801114fa006401b8dbb1fc2049406f801114fa006401b8473050236ec7f08125034a1a3c4ff8a7f03ae19943ec851b017e299c2c7812d14e619a414c80e903ba1a1425f858311ea23dc4268eb10b6a181432987b107a22212096c6650f220ae424e896712d2240c47785d503ca059a05fc473050229fc3ec883f1472115c6dd8fe1024a27fc0eb80fb0b5218945398791057225840978a79121602fc8488a53010e0fd4096412f8d0a3efa096cd0d0666058206fce4f131100de0c58dc3026e285200cca7d002200dc00c80df14de262440e8a2881bf004453e8037003220fc5308a39017a20fc51c8a6f0fbe0f6c22b8a6f14521d14331896911423f2c0968c488033298453f80191312089c03bc16b13fd006641f8018806f00440c58a6f00ee29f400881651452285409b8a390cde298422c87450862198c70b896712d222c4477851b006e163429e80a303f6346c2248179148a1e4c1fb8386806f298421884591c2e25b4469868912c238cc33781d90cc6037c23e83330b9600dc522812f120a0adc52987b106ba11a412e83ed034a082c074815d064e297c20b8e8a82cb02f417d866314c228a450a813705be1d14096c01b17b629144b48449114226cc1e24077802229f403b8165025a05ca0c5cf69131104b60798451031604b4517418b825a25dc1108a0482cb00440b28a7c82cf197428d858f05c5037e1fb80df1489059653f8a15026e1144096801982ca006203bc16700ee05ce5318a170442262a03bc0f3142a01dc17d835b017a05cc110898882e725f44098b40817b02f4530413794c208744ff40198d1a19b4409813703160064049c80f101a0a74387809302e61f120b3c16714fe062e346866d1f6e204c2258f450b521fdc3fc862b0f42299480e88090c12068a0b3c2fb14fe1a343368813026e059c00cc4130fee1fe470885e30f3e00620b3c137102619b4346880f101a059c04981738c1242620b2c46d0d1a19b46578fb7102604dc50685a903a2229c0b24169889632ba0b3c68d0cda3edc09b85a902cb024c473862b213217643f94155833e084a097c45903b20d7c15b4065902a019207acbc501e9) (ReplayFast.packedGroup 6 0x249415780dd02622622041c0830a22005c157852317263cfa0d6c29f03fa097c3628017055e249202ec20b123a38cc50a877500b901461b8804f0d2e04cc7378818805b188405c402b8a4e00fc1b8804f05f611c4103802d19be02e445e869109b226d418983170ed6203467a8d6f1e02014436384ab1b1e17d45f786130c2e365c6a38c4b0e0a238c4758eb707be13e4251825b1ac600ac1de8395073e348a016c371009e081c2388cdf117a1a443b5880d1e02125405c84ab1b1e337c2fa8527007e0dc402786970c26365c1018723048e10446d481ad1d4a1bdc01681af1b45088633f80c3026e0eac47c8a02840f0dc402786971cde081a0cac67f0329081e40c81330c51080e26c85f505f6097c2658d6f1a9e365a0fcc65b0cae27e20e7c989145241fc4ff40b98d2e16c41d98da280bb25ec4f9907f143901566a187cd1a81009e1b8805b1ac6252c1428cb51936009c4ae403f80ba0dc402786971b76040c01f83a311e500fe1b8804f00ba36ec0838103007e17d429380e700aa02e43b5876d064a11242238d6719be365c6b784d9095217241628d8f11ae016c2508d63004e252c65a40e38e421c8c36240b988de07740738ffb06421db40fc405d807e17d41b8804f0d2e01741a68819089601a634a846f03ba38e42078fe1020a0c443db82bc80bb1a5c1b8804f08de0174717848c80bb02e434b803f0bea0dc4027846f03ba07a440c805d0206041c1d185af1fc20b0c0718c4919590176225846f03ba3b8c1108b31200a109c103820307fa08c466683af039e01745cb806912a20a6c8338b8c8463081c12382710eba0cac61987fd0eda213c320838c8407112c1478202844310841b18264842b247c437819881733f841b8804f0d2e07a440c81270d2a00fc2fa846f001e23ec6dd89a3059202e431442078f421e6c714884f16ed08060af855502ad02e633887a3017239920fec2610e420a7a03dcc971b0e364403d84df00b500fe01f81e986e239bc02740c986960aa42238a9480d701ac02a403f86e2013c53c86970192206401f41af8b62143c28184d90a2236a46c78c9b113e3f44645403f8d2611bc01f40c986e2013c099800c814b0294017804f142a087c0f489fe816f2e0c17640b19d4a1a8204cc0b7057d013e01780a50162013c6d58a39013204ec0648879183904ee32c8200819328e4017893d1429026604c83fb08c238ec3c4813b040e247c71b83db14dd02661058a15123a38cc5448988809f07f405880a5147200bc04c804f142a117c08f8c1f035e294a027c0b1014a28e40178e3b142a117c06485c9009e08463ba81af1c66247460e86330511013e52a89f30cb2013a064c2070d32307c48f8137035e38dc0648a54813317d404c420d8b32262a0fec0a5147200bc50a81fd1c662474105cea50d45081e72f867f0d3e196453a41fd8eea3b2c4bd40c394161dd452440b1805e28e40588a6101862852058c789142a117c5398655016107ee02683b683d317d40fe40a5814a29e207bc009040d02960e980a501ee07a40068e3b194507a605281d3147207a40fd42018cb62ac20fdc00d0d2201d453f40f7814a28e401780f70446262207bc1fb0d2e043c07b862107662c4a0fdc1e9001a1a4403a845f0d0603dc1048e33123a387c594404f887a1a0c86b804f183d074632c86551651051e0208c02814b00bc0528a61044a2852052ca3903a602940e8814703f6030e06189fe83f728e458f81e98cb207620a3c1d3147202940e881e90186051c07b8aa70cae1e9a061c65b0185051e49e80f71c661e9c4648655047a2aa40a38a8c83d3074c51c80a503a22a7432d81d988be02c20e9c02f1429074653c80410019029651c802f14f200ec119835b0d2e300c1178b2f0d2207440e98a15014a2aa44f283ab1639029650a845f0d0629e401d82331806076405289da83b3195460341d397b21a5c5c68b710c420d041d98d7483a329e401d8c030f12285434181d10caa279458e8af5085a0c620e8cc071311013e004886f123e3b5a004c04f001207b20c6c0410c7900be0178a3882b31a542398b3f019a16941ac8160829300e40a4818d042201740ac402f805e29120aac4651aa101561398547110900be02a8155005d072e43587a30c51055623983d714c102e632680b8813f2a1c514402f805e1a5423981dd013e00ec0ec40b98ce20a9c2f9409f83a21a5423981dd02aa36ec7f08239121e02e404f88fb001a2dc44c48ea51e96072c4ff824512b628920e8c43f0d2a11cc0ee8dbb03223f8459f8239179202e40e741cb9456256c5004199840229ba0cac9ff11f228a2017c69508e6077401785731b763f8459f82390892253c5e481eb001a073a017c69508e6077434b8dbb1fc22cfc11c890f179200bc04f8233165e112c0f581e9039d00be01d802e8323003433c8f3d042a07ea06cc6810b2a1a72064c8ff149d015602a8a4480fb0fd4105405580aa28e203bc65b1db9015602a807d00ee0644006847308ea077434b881901ce3fec38780c90322003403e80d88323010403e89fe8193111c064407d88e607740c881990396065403e41cb8d0207420ccc22b03c6083453f822f0cfe0c1c0e88199123d06460c88221039507461158457083e03520e5c1cb0322112c33b869508e6077412681eb02ce3f844a681bb0ca6)))) (q (q (ReplayFast.packedGroup 6 0x44e3408091023a044c01f411f82d608dc0b6803d061904765358e7514e100f652f8237089a090c0d5803c805b115c016403f807e29d2089ce75125e289201cc0390203353450a4039942a074c01c81a1007203f67bb81f90d02028407ccd2b14fd00e600686971b761a5423980fb01fe357433a816b007205f4203905b061900d615480f9006901b64f7822b145d014e05f8471089e0aa404487f90fee099c029875317a62dec03640e1886a247c1be892881bb115c02840cf886a196c11580508013002446540c98cfe34aa061c457175639447c4404f8cbe013a060c67102c900de32f803680f7113403d401f8f26007a05cc4430321026e04d8dba8167087441b40a587460042050cb49002102460d38010811310640c5408583be050a041c11f002101fe1b880a480f7076c09e407188420ba2034c1df067d0096215802480bb0fcc1af8bd71159016e1118c0680ab087c1cd40518cfe316a027c7971a162ab42ea404d8cae01c2022c42f06760c3a01fc5910a361a7448e8ebb120e161c57885da80670fcc0e1402d866a006a010c001004600846018573005a044c1d1868102d603841168045130100b62b98371014a300c34a82ea8043008450a83711a9a0292015cd4d005d009e2928a1280470dc405280231a9a00041b880a5004610fc34a8dbb1fc2103c082837303220bac4eb806903ea17445994023942a008600081ff043e08940108023143e27d45318147041e2962011c02100021a0c111869719461e240118e3b001a18a2011c98b12ea1e244c1843b153625ac4788ea51e510086000822503fe29841b88467102a0e740528cdd05d900264378e3300120822000c00106e2013c00e8697004200cc451402180020dc4027801d06960aa400b8b490d0200840678e68804308bc011803f03f200843504023800200741b8804f021a009c09d834b088e00fc00b800d16921a04350891d123e38cc0158023142900ae53d8b9d13f5009e1bf84630696111c15480b2803b0dc402780010d2e007401383c10746092a013c00107221a5c01f81e9003a00ec5c181f9183a008648e89291c66234c061802100471dd4529402185a2282200ec00106e2013c00e8ea51cd6368a00ec00103d21a5c01d81cb1031005e2388ab5088e0d2c0698017084a099a00bc44705520d2c069804301920bd408e802b002d004e5368a7b1c2e289a002ca4d055a27ca000c001001a1a5c5c18001000707e4117867f042a1a7a000c00306e2013c1a78371009e01440098d6717de000c02186970c5e19c47a28001000a368c2e580270b82063c30a8fc11b2e148400e882911fa36a414a828d16fa0eb43ad85e70ac5007600e8da2800b000402880131ace1a5c0018371009e18bc2de867117de010c17d814b02a233d465a809100fe009c0b185c1031e24d430b8fc11a2a365c3ce85210a7e008c5d985f31ade1e9413086c4800301440098d670d2e000c1b8804f0c5e16f42e48bef022a149c64d8001020200146d18161019a170430886150ab2365c6c784e303f500161b8804f000601440098d670d2e18bc0008101193619c42e48bef0086045429380270b8224d47e08d970a7e01346c784df076d000664d86710b922fbc100815f02ae36b42a1854f16e23f043038d8f0c1e351c6cb80210da2000426f80050949004e0018371009e0d3c001808b002500762b88cf480270dc40278003008600b400980510b4a368c26c8115007e0bec64d815f00aa11a412e838904ee35bc69e81bf1eca365c68a8705003a257202ac03f0d2e015431481cd0b81015664d84d906e2013c2fa805b00aa142427e8d8f1b2e00842b7861b1b620c946b7405b9a8e185c3088d2c80ab36a41b28bef034a05dc02a829b05420c8c18e838a80ab0e641d28d850f9a36d2028c00306e2013c34b8051197a049c40c4051840e0dc402780030d2e014440c8133069e00fc0e685c106e2013c021869700a901461038371009e000c021803f0d2e0d4402881cd0b820156016862c80870abc07e852301820282016c5a50102057c0b08101019900ae080812c804f033400b84b1032e02140214003800600ac1b8804f017212a46c784d908e21e242e4803f05f600b402e805504ba0e2413b83fd1ade0dac3e08d3d00b6365c6b18705048e37b46728027066101761b8804f0172136423887890b9200fc02d8d63048e015412e838907fa0dac6f687c1038d015602e8a78800700fc0288371009e1a5c0f488190006049c0e6802b0f4629e43c4807b0c5a172426c84a91a76016c6998283050e015203dc0830442261202ac0551a71000e34b81e9103200ac5c6874b0e76112c61387a306e2013c238803f000601ec0a981eb0f3a062415786c504d60e3c73c832a810738cc48e8307026d01ee1b8804f0d2e07a440c844b0056309c3d1818900a200fc0e685c108e2172431684a901ba020c098828b1e1213f4752807a81070224041413181ba00ac02886970c5a12a41b8804f03d220642258c270f462e340c48a790e76000c3a5867f0f1219c401f813105360e6475285f30d4616d4323891d1a6e241c3d88601032a2612098c4a90ce2098484d86c50a2e1e742a087ff1059037602886970c5a0dc402781e91032112c0158c270f462e340c4803f039a170439d80030e9611c43c483b1010607f40d686c51e12) (q (ReplayFast.packedGroup 6 0xdcc029406f830e014e0028053013601ba03dcdbb0cf208ec7f040758c4216c2037c07f1312014c0328a79017202fc0378793013d01be83f8a2a80a70014233805300ea20540378349055201ec19e406f80ea205402983e11c321b8c04b80050886076c233869701061d745fb9005188201bc0858f5b02dd020e03a8053000a025c53c88150d2e285410880a714a501fe032839080eb29fc50a86590d063e244b588f1016101960d98a7e80a7014c40a8445176a0012029c0050276073c2208391069219fc05f80cf0d42247c5ce8053177a2952009c2a90692110467d842502310016002807f14890016009881508ce02242228371000a021c03a801300ca27fa03ac083045e004c03a869114f1020e00988150d2e020c05285af021e026468740838bea004c40a84450d2e19dc24c808304da043c75280991a1e15540b7408786e2004c40a84670112111406480059ba206147fd80050e1e134c7bb8fe11b76021c1ec83dd00763bb448d82d50fe903260f181b10cb628e40ec8a148107004c40a869705ca038202dc6590191004e009805b01063f846dd80fb00660d5c0018e27005e0dc42208a3914fe27fc53c87d901be075c7c4890b212225845298bc70546116a041c05b005e004c01d8a7901fa389c05280830cfe03e207ec013007629e402d802f14fe27fc4c482290365016e51c80fd021a29fc32c805b131103f607e8a3880b7016c50a40fd94fe01fc5228a1503623e244d689608027004c34a802f01fa043405c817514f2074433f8a7f086e1e4c3f2896b11e23a9434e40fd9472004c08e8a7f005e008406f87d9145227fc15281d7045226240198a791216294c07e8e76823b004c34a8697023a02e415d411d94fe004c0178a2913fe2edc5398b9f131200cc53c86210092299a009c013036204340c34013942a28e422f8a7f0cb2045c00980ff001a27fc71d8ea501320f3a08bc021148903fe50a80ff1471043671d8002820328041cd8a7481ff24f45d38a7e81fb116c4b04013807229e40ec801281c3026413d40cf8366083205fc13b12e20b6c500407183662802037c07100dd02861f880a0815f0a9422d407b82fe01ea053c8a7030618a2050c42b16fd02463a8874b1be101ce00c8a7280d3087c504404d8242285a019c02b000601a4019819d009a07da019c07300d2000c53080910066294a048cdbb01f63f840dd804914ce02040ac40739a9a01a423a867f13fe357451c845701c23b5a034c00300d23eec53f406994fe010e001818514c201a44ff865b060e247c494886f115e234c1738c3b174605e405180d70cb610ac0018a5314e60fdc06780dd0906102451c8043020602fc0b98ee31452070416084b117520e0a034c003030a357202fc1d5082607dc068814880ab3eec00140538422285a01fc9eb1ab22802016ca05005a282a01eca63044a285a011ca03044a287a001c00d14f2000c0008a45000606cc01f400380a600f40018a45004600d2029c07f148a000e0018ca3007e00d4019807314a501360bc8068807f001453f4023821a008a002c00d14f2017c01f8001006a01940fc88150006307448e891f1c6621bc3ba8005147a29344f98055149e19cc029804d1459017e0068a79007e00d403281f90006307402f803f006a01940fc8c1d123e21bc05f819880bf24747198116807f00d4032803d9946000a01aca61006a00045228a6f0142195c0018035000200f421584590d060f3c350836d01d2247449483331c66234c35290b1034a0fbc5d7809c807b00d4001800d007a28dc0268296807b000c01a8001007a28e40268a42807b29bc215800308b200d432b8050806b017c001ca151a9a000c00680350d2a05d466f403583a6000c01f80fc8007000c50a40138366285a001cd4d14c2074c00180130d2e10ac34a8fe102d611cc59f80830d02028451c84571e6a0ccc08f80bc800728540098001007a291453080030856040c23781dd03f200346f0834b0eca27fc7718681014200d4350891d123e3aec4378e3703da05ec5378a7914fe146c2c088e10f1a029a01ec01303a629840068a79085600f40fc867f147202f422b80a11e6900f61aa8a61085607e4006868101421a8448f886f13fe075c0f781ed1746028c0bc8091007a29e2048ca390d42115c0708a7e807b1a0405086a11252234c48f88ed123a024401e8a32812310ac06e403d889e1a0434a81dd146a2eac28d8673081a230410c8848807328dc0d98a3a8027004c01c8a15001a1a5c01e86288073004c01c8a15007f0d5c0068213028a053453780a10ebe29fc5148c49186100e60808d5d03a600fc50a8dbb1fc205ac34080a101d2069408e816b001a00e4096800d046e05e453c806981ca29ca01fcd5d0026285401ecdbb028a03ec07f817c807300343408091007e29ea013ca010456298a009c0390262009c50a8d4d014200343408465012201fc0e980691b763f8407480ff034a1a7448f8e37007a049c009403d82aa08dc057816d07b200f4442406988863ebc6b98bd5027e01a4398841a804f285409880390056353400684650d2e3ddc6dd8fe101d203ec07f81a5004e04b423281dd08822b4c1e6848e804f19f434a81dd0a4a009c2038b5102ce171a098ca151a9a00e4006869703a635746dd8fe102d603a407f81a5023e04b653c81278142) (ReplayFast.packedGroup 6 0x645298a4508da05a453f8a9b128a25844b583331c6620cc3e489e10116056a015c015142a29cc00085a70cd63edc0158a7f00fa294a007c015009217d43378001142a00ac007404983c600542fa804900aa3edc00a405594fe27fc00a8459008229143c98dc30bea000451485a701a207dc0bc80e514e6064c2f585e90c4a3144533873b007a093c25f805508510106020800080ab133c6ef82c119a9003e7f0800f04a636ec07d84730d1e19bc0fb81b480a308fc60a8240809b205c453402188920f140108dbb1c7e3f82025c68701ed01262d4862a805711ac6e9868f1e5e242c41f85a7005618aa023c3f51a41010e22c89ca807f1e1474a403d8d722dca01dca7f1312294c50a89ff059e22b2003c447084e304400380cb082a2ce2008c5a70181000600080108073086c81d4035820a023a019c68d008e1ac2018c347179d00be1aa8250805b1efc58b402b81f601ac0ee8167037607042e38081036e066c329872f01c500963478dd30dea3962011c471118500863378708803b177c5734009843a1164333842f01660dbc00488c8802b000453e401388aa10dc23e8d0d0c6a06f2005caad006d001632f8d288007068c02f40018002004c010800308e6002c0178ab51a9a00146dd89a3167a15ca001c0010026001434b8015031a000a00ac1870001004e00580130056002c00a8225140d004e00581c9002900060008012802f111c11f83bb06f22d3a00ac00b000a2c32009ca450017004c011800a8027004c0058055000a05ac601400b8026005c016800b003a005446888f102d601dc4ff401582d6010c1fb842b002a00360e28a7880170094016801700260dc40028697003a0fdc006800b1312065453c81c508063a9403a8d7e8017113c4358c270f0a1e640058ea507ee30b43518339124220843e987b1110a213c094400b90d61e141c88757089e0fdc215899901ba014460e8409123e2484494886f115e2084469838507061f4c2418179046a1ec419982f3110a028c00589e11321003600e83f7004a003453c803103f2307449488d3004e120a018c01d004a004c00b803307460fdc61686a306660ce448f892910de234c06b80311526265c58340338026003453c801d07ee10ac01280171332307406e80511252115446984830666270c018ca5305522bec227847303ba36ec0428f11020e2bdc440402d804a27fc1cd8a72804f262419d8a28804b005c0b58012802f007400b8a1507ee1a0c22c80d513fd005e00b80550025005e00e8a1501762344478820a802700140098a7f0cb210dc00b80231c4e00d40068a790cfe1e4c3f2896b11e2029434e4023800a357200bc01300de005c7138002802f29fc00981b30721004e00286970026005c0138003003a008c6a6863d009203440fb87931f120fdc53381790b4a0094199808b02c1008e1128005004600143c98f8907ee259c4b688b111a600b40f98a28805b00cc001806d146e07dc4858179139228b2011c659005a008a013c013002e196400286971806009c0258a8a804f004c00280170d2e25f47c4896b11e21a042cc80491e52016c52b8a5b0c420c2200bc0050d2e298c01e8027045a1e2c34a8fe11316330c00180330cf2206453d8ffb01ce22a430c90988027005c0018a7f0cb2004c00e81710f9d00760028a60802f29fc32c80050d2e06cc3c98f8914f225b4469801707ee09242418ef5143a0cec4bd401794fe3e244b588f1000a00c44be4013800a1a5c09d801313ea01c4500801713f61e4c1fb8a8b0f8602544f9401380260bec09d800500f21a5c01d8a8b0f6200fc00e811500721e4c7c483f7175a2f444b3896b081222c4410883307061f444ce81e0803b00fc34b800500762a2c09d801d00971ec4482401d803a287a01fc0130d2e001401d8a8b0f6204ec03c8a6314560fdc197898b0066040c53d8ee316ae069445a8a548077001453f80391ab2285201ccbb714b606cc0248a5d0c42295a00ecb9f12f9004e002801313ea27bc0618a00802700140098035001a00fa009c03b000a01e40098033009a00e43ec81d71f1225844b688d30096007450f404b9bd2012c5e84039976e001402b8bad08ae00e40e28a3480af296c0e28a5c809b00ec0098033027600145318a2b020228ec53d823d11a223c406c862114d1004e01d84730d2a077409d8371000a004c4d8803f12162dc4201809d011900fe09d8013036629e201dc00501fe005a00eca2f015e292200bc03f13e9004e531898b145621d451d4005800a0074001807b002e2914002801d000601ec069801306a2109422084670552109c1ae82ef046a0bd439d8d7b1c76353409d8065086a00ec02680690f260fcc02b4065940227cc1f9843700fd00ee00e80031c76001403d8d7b1a9a019401d407f8f26015a009c46700261db406340658362019203dc01d000a0d447bb8117003a000c0028e3b1a9a06c400e80031c7601be032803b94f229fc4ff8bb7009229cc3108a66803b01bc01d8005003a11040ee82670d2a119c7f08b3f079a24e2029c44103ba099c154834915f63fec1b08490803b01bc029803b0d2e02dc00e405380a62912037c11700a70014233806f03ba1a547f08b3f00a6110401d8939079a099a029c00500de3a946dd80e91fc2069404d869508ce014c22180b91cc201ec0898a7880a7))) (q (ReplayFast.packedGroup 6 0x69400489ff1bf610bc4c485a71a9a03ec7db8a390016291400380bd001a29e4015862500e2003c52981bb02ce070400880cd032e12c401e8eb900c2317a007c3f50f6a255c095804a801b000c002800913fe37ec4c48d4d1472001c05e80150002169c7db8a7f0cce298422b800e800f00244ff8005002a00046fd89890b4e3edc53f866714c2000c6a68a3908ae001c006800f9216187c529804714e500360038005001227fc6fd898906aa0004069800b148a000c00a8fe103fe298453c806b00561894038819f0091001e00280031b7600244ff8dfb131203ec02d8473001629141aa8007002a00042d38fb714fe3f845308479005e08fc129808f212230545298a790f0a20ba005c00913fe001400a80011bf626242d38fb714fe199c53080031a9a28e422b8dbb01f63f8400d8905017a00bc047909110a10026001805b1fc211cc5308015000205ac0108e2714fe29147268a2907ee1e4c00480270026294c48581bb14f2031479b81790016007c539873b003a0092004ca61002a000c0108a4507ee05ac53f80011c4e35340ce8a3914e6115c05e8d088007298400a868d000a00043358a151ed2116410e898913fe169c00181db029e389c0ea81f701a2010453c8a7f1452104c0bc85a1148a188c30f83f70f26079c5398c450a321a245b08d09009e1ec44b089670666126c4088ebb104205743b287d701d201ec2c540058012298400a8001001a1a3c0028473062a204c461880f021201e45148e9f0f621d944ff8a451312009c05583f7008a29cc007805914a6060c51c80ef058d003e312807c801b2854006800914c200540008005062a204c51488a714a60fd40918a3908e200b45f280230ed604cc084809104ea291405a89fe801b0054000800d0b46002400a8fb700090036315800d142a1a240048a6108b20054000868d000a3c4c0198e0f062a27fc2c68989011628a401380ab15990036004801510260012004c00d14f2005407889ff000219ac49388171cce3c9c72d8a7f13121d943d88009037211dc62a858d01d200c40d280530c762e045144009802a03c44ff892714fe199c3ec8e5b0f623c9c3b280010cd6399c4c48817001a29e40eb8a15005200243438a290f7a00e43b18a3910da21c44278e331d76241c481808b0d8e1f2c1028409035201d43128a730b6e04bc3c880370bfa14ac28e851f03020a42006c0150222005407889ff0002013452982f9148a10fc0318009802a00043358e671312205c49380f113fe00a451480ab0075001653f8a610002001450a81dd08e600d40048989004e020c71389ff0cce003c5228e770f262edc4b0896b04923aec4198a53042e2f0408d81350eca01dc00b800d14e5005e00a80730c4a01c2007c2a9088e249400b400994c200d41998473000200542d38d4d1dd228e46dd80bd08ae03ec71380d313fe00bc5d689c10382094c5228a7914a62cb43da83f5007d001653f8a61086211640288005175a291400785c900de29e4343805700860024529833307de01a451480bd00ce28e47198064801f29845d68a4514e6003c4a28c0f14f20fd452987c300d20e2400c4005802a29fc02a89ff14f2010430f8a45000a29ca028ca6108b210c44c4805113fe2bbc0ed898914c210c40008333004e020c06d8963089a02b423882a9077639fc0bc89bf06f22914788879300ba294a028c98914c211643338bad05ee2914514844700a20ccc041805f00d2107a028c459086200544a28a7300860a6201ac01500023f8402d81a500fe291401089ff0cce00d46a68a3908ae3c2c4a28c37119229cc39d89070c3e18940088a7903e201c452987b5009500d600a807f148a00844ff8667131201441f783f514a601a45148a8710ea1e143c88a3914e60ec401a40519312005403f8a45004227fc3338fe10d1a0004241832f1192232c51488b310de38dc10b8b4305722cac5b580a302f229cc3c2873b00a2187c5c3813914a623ec53c8d1708aa1ed4036407f9fc2069400a800117a20fdc3c989ff0906389c46488cb1452241c71b801316c223545298a730c6218cc4858625010229e2018c68d0cd607742398e9f01ce3fec3878bcd0ca61df43048bc92026171c2eb8a230acd00a604280010cd61a3435885a3006215542a087550e9e00a40878099010d00a6346802900461db44168347084900c604488bb00fe0004335868d00463dc43588d9717de00c40388a7880631f1c2388f010c12335c2a180308117285407689888113043c04c8085010f01fc67a408586a637fa041c98907d62982040c0710bfd01fe0008e2701e500e6333821b179600e2005c00b153501ee47e807b1c1501f62cb8a6680f71374533402583260092022c227008900d601a8e9c805f032c017402d8d2200b203cc169002901de2c486390b0901d661f8a66804f009c5304071897e299a025c6050c6e180a021c4811192199c5e888cb10de38cc025804280df187c00a406d88de2ad459883cb015101a61fe827e80cb1da45d887ca80c7119434781dd0cd6205c5c2809280bf087407a40079bb2001a02dcfe100c636ea02cc0a101d62e9202bc3f504d2000a024ccc103ca347a001c00f002a27fc00085a71f76000c02a8a14801f005400784d900b1006605e8a38801f003c4ff802b14ce29cc217821d0b521a1c22c81410cc2) (q (ReplayFast.packedGroup 1 0xc0788e671e4e396c0dc81250eca3d043d886170b1a168c23b81a514f201c407480771062012a001c0150d1a00140008a61000607fc7f08dbb00b6) (ReplayFast.packedGroup 0 0x2005433580050d1a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41325 : (runProg 6 (evenMask 217) (s41325,get4 s41325 0) p41325).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [51] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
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
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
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
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h20 h56 h60 h64 h76 h80 h103 h108 h120 h124 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u17 := (R (R (R (R Z4105 u12 12) u56 56) u76 76) u120 120)
  have u81 := (R (R (R (R Z4106 u12 12) u56 56) u76 76) u120 120)
  have u33 := (R (R (R (R Z4107 u12 12) u56 56) u76 76) u120 120)
  have u97 := (R (R (R (R Z4108 u12 12) u56 56) u76 76) u120 120)
  have u84 := (R (R (R (R (R Z4948 u12 12) u20 20) u56 56) u76 76) u120 120)
  have u39 := (R (R (R (R (R Z5032 u12 12) u56 56) u76 76) u103 103) u120 120)
  have good : Claims4 f s41325 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3244 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z729,(R (R Z4919 u12 12) u76 76),Z729,Z729⟩,⟨(R u84 Z1450 84),Z6378,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R Z2212 u44 44),Z7665,(R Z2212 u44 44),(R Z2212 u44 44)⟩⟩,⟨⟨Z174,Z3467,Z174,Z174⟩,⟨(R u84 Z1025 84),Z5060,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1630 u64 64),Z6690,(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R u45 (R u39 Z2384 39) 45)⟩,⟨⟨Z332,Z3707,Z332,Z332⟩,⟨Z1154,(R (R Z5528 u56 56) u120 120),Z1154,Z1154⟩,⟨Z1854,Z7087,Z1854,Z1854⟩,(R u49 Z2589 49)⟩,⟨⟨Z477,(R (R Z4742 u12 12) u76 76),Z477,Z477⟩,⟨Z1327,Z6094,Z1327,Z1327⟩,⟨(R u39 Z1998 39),(R Z7441 u80 80),(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R u113 Z2939 113)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3320,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z785,(R (R Z4956 u12 12) u76 76),Z785,Z785⟩,⟨(R u93 Z1493 93),Z6454,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u108 Z2270 108)⟩,⟨⟨Z244,Z3531,Z244,Z244⟩,⟨(R u84 Z1041 84),Z5148,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1734 u33 33),Z6876,(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R Z2459 u64 64)⟩,⟨⟨Z359,Z3760,Z359,Z359⟩,⟨Z1190,(R (R Z5757 u56 56) u120 120),Z1190,Z1190⟩,⟨(R u109 Z1905 109),Z7240,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u84 Z2664 84)⟩,⟨⟨Z510,Z4773,Z510,Z510⟩,⟨Z1351,Z6154,Z1351,Z1351⟩,⟨(R Z2056 u56 56),(R Z7466 u80 80),(R Z2056 u56 56),(R Z2056 u56 56)⟩,Z2990⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3357,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z921 84),(R (R Z4981 u12 12) u76 76),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1528 93),(R Z6530 u64 64),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u109 Z2314 109)⟩,⟨⟨Z277,Z3594,Z277,Z277⟩,⟨Z1107,(R (R Z5264 u56 56) u120 120),Z1107,Z1107⟩,⟨(R u39 Z1771 39),Z6973,(R u39 Z1771 39),(R u39 Z1771 39)⟩,(R u113 Z2512 113)⟩,⟨⟨Z379,Z3816,Z379,Z379⟩,⟨(R (R Z1224 u20 20) u56 56),Z5958,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z1953,(R Z7301 u80 80),Z1953,Z1953⟩,Z2751⟩,⟨⟨Z555,Z4817,Z555,Z555⟩,⟨Z1370,Z6246,Z1370,Z1370⟩,⟨(R u109 Z2116 109),Z7504,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u127 Z3043 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3399,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z969 84),(R (R (R (R Z5008 u12 12) u56 56) u76 76) u120 120),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u93 Z1580 93),Z6606,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u45 Z2336 45)⟩,⟨⟨Z296,Z3642,Z296,Z296⟩,⟨Z1134,Z5455,Z1134,Z1134⟩,⟨Z1824,(R Z7053 u80 80),Z1824,Z1824⟩,(R u113 Z2552 113)⟩,⟨⟨(R Z405 u80 80),Z3873,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u29 Z1261 29),(R Z6026 u64 64),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1972,(R Z7409 u80 80),Z1972,Z1972⟩,Z2785⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4869,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1406,(R Z6326 u80 80),Z1406,Z1406⟩,⟨(R u108 Z2173 108),Z7537,(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R u127 (R Z3258 u125 125) 127),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z748,(R (R Z4925 u12 12) u76 76),Z748,Z748⟩,⟨(R u29 Z1473 29),Z6394,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u108 Z2218 108),(R Z7731 u64 64),(R u108 Z2218 108),(R u108 Z2218 108)⟩⟩,⟨⟨(R u84 Z183 84),Z3489,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1029 84),Z5092,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1641,(R Z6706 u64 64),Z1641,Z1641⟩,(R u45 (R u39 Z2397 39) 45)⟩,⟨⟨Z347,Z3719,Z347,Z347⟩,⟨Z1165,(R (R Z5582 u56 56) u120 120),Z1165,Z1165⟩,⟨(R u108 Z1858 108),Z7093,(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R u113 Z2603 113)⟩,⟨⟨(R Z485 u12 12),(R (R (R (R Z4747 u12 12) u56 56) u76 76) u120 120),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1335,(R Z6110 u80 80),Z1335,Z1335⟩,⟨(R u39 Z2002 39),(R Z7447 u80 80),(R u39 Z2002 39),(R u39 Z2002 39)⟩,(R u60 Z2950 60)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3325,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z792,(R (R (R (R Z4962 u12 12) u56 56) u76 76) u120 120),Z792,Z792⟩,⟨Z1500,Z6474,Z1500,Z1500⟩,(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,⟨⟨Z257,Z3546,Z257,Z257⟩,⟨(R u93 Z1070 93),(R (R Z5174 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1749,(R Z6936 u80 80),Z1749,Z1749⟩,(R u108 Z2467 108)⟩,⟨⟨Z363,Z3764,Z363,Z363⟩,⟨Z1196,(R (R Z5848 u56 56) u120 120),Z1196,Z1196⟩,⟨Z1925,Z7251,Z1925,Z1925⟩,(R u49 Z2682 49)⟩,⟨⟨Z525,(R (R Z4780 u56 56) u120 120),Z525,Z525⟩,⟨Z1355,Z6178,Z1355,Z1355⟩,⟨Z2074,(R (R Z7478 u64 64) u80 80),Z2074,Z2074⟩,(R Z2994 u124 124)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3366,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z926,(R (R Z4991 u12 12) u76 76),Z926,Z926⟩,⟨(R u93 Z1532 93),Z6550,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u109 Z2319 109)⟩,⟨⟨Z284,Z3614,Z284,Z284⟩,⟨Z1112,(R (R Z5303 u56 56) u120 120),Z1112,Z1112⟩,⟨(R Z1789 u33 33),Z6984,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u49 Z2523 49)⟩,⟨⟨Z385,Z3830,Z385,Z385⟩,⟨Z1229,Z5974,Z1229,Z1229⟩,⟨Z1960,Z7307,Z1960,Z1960⟩,(R Z2757 u56 56)⟩,⟨⟨(R Z559 u76 76),Z4827,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1382,Z6262,Z1382,Z1382⟩,⟨Z2136,Z7516,Z2136,Z2136⟩,(R u60 Z3056 60)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3422,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z979,(R (R Z5019 u12 12) u76 76),Z979,Z979⟩,⟨(R u93 Z1590 93),(R Z6626 u64 64),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u109 Z2356 109)⟩,⟨⟨Z300,Z3649,Z300,Z300⟩,⟨Z1139,Z5466,Z1139,Z1139⟩,⟨Z1831,(R Z7071 u80 80),Z1831,Z1831⟩,(R u113 Z2556 113)⟩,⟨⟨(R u1 Z415 1),Z3877,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1292 93),(R Z6042 u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1976,(R Z7415 u80 80),Z1976,Z1976⟩,(R (R Z2809 u56 56) u63 63)⟩,⟨⟨Z685,(R (R Z4899 u56 56) u120 120),Z685,Z685⟩,⟨Z1410,(R Z6341 u80 80),Z1410,Z1410⟩,⟨(R u108 Z2177 108),Z7542,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3183⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 (R Z3263 u125 125) 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z771 u80 80),(R (R Z4930 u12 12) u76 76),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1483 29),Z6418,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u108 Z2222 108),Z7789,(R u108 Z2222 108),(R u108 Z2222 108)⟩⟩,⟨⟨(R u1 Z195 1),Z3496,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1033 84),Z5104,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1654,Z6723,Z1654,Z1654⟩,(R u127 (R u109 Z2420 109) 127)⟩,⟨⟨(R Z351 u103 103),Z3735,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1177,(R (R Z5621 u56 56) u120 120),Z1177,Z1177⟩,⟨(R u108 Z1862 108),Z7165,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u113 Z2613 113)⟩,⟨⟨Z502,Z4754,Z502,Z502⟩,⟨Z1342,Z6118,Z1342,Z1342⟩,⟨(R u39 Z2032 39),(R Z7453 u80 80),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u60 Z2958 60)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3335,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z799 u12 12),(R (R Z4969 u12 12) u76 76),(R Z799 u12 12),(R Z799 u12 12)⟩,⟨(R u29 Z1504 29),(R Z6490 u64 64),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u45 Z2297 45)⟩,⟨⟨Z265,Z3566,Z265,Z265⟩,⟨(R u93 Z1083 93),(R (R Z5188 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1756,(R Z6941 u80 80),Z1756,Z1756⟩,(R Z2485 u80 80)⟩,⟨⟨Z367,Z3793,Z367,Z367⟩,⟨Z1200,Z5903,Z1200,Z1200⟩,⟨Z1936,Z7285,Z1936,Z1936⟩,(R u113 Z2714 113)⟩,⟨⟨(R Z533 u12 12),Z4803,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1359,Z6198,Z1359,Z1359⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z7485 u64 64) u80 80),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,Z2999⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3375,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z936,(R (R Z4996 u12 12) u76 76),Z936,Z936⟩,⟨(R u93 Z1536 93),(R Z6566 u64 64),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u109 Z2326 109)⟩,⟨⟨Z288,Z3618,Z288,Z288⟩,⟨Z1122,(R (R Z5427 u56 56) u120 120),Z1122,Z1122⟩,⟨(R (R Z1813 u97 97) u103 103),Z7001,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u49 Z2528 49)⟩,⟨⟨Z392,Z3854,Z392,Z392⟩,⟨Z1235,Z5990,Z1235,Z1235⟩,⟨Z1964,Z7312,Z1964,Z1964⟩,Z2777⟩,⟨⟨(R Z563 u76 76),Z4838,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1391,Z6282,Z1391,Z1391⟩,⟨(R Z2157 u44 44),Z7522,(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨⟨Z141,Z3454,Z141,Z141⟩,⟨(R u84 Z1017 84),(R (R Z5027 u12 12) u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z6666,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u109 Z2360 109)⟩,⟨⟨Z314,Z3677,Z314,Z314⟩,⟨Z1143,(R (R Z5477 u56 56) u120 120),Z1143,Z1143⟩,⟨(R u108 Z1846 108),(R Z7076 u80 80),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2575⟩,⟨⟨(R u65 Z441 65),(R (R Z4733 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1307,Z6058,Z1307,Z1307⟩,⟨(R u39 Z1984 39),(R Z7424 u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z2893⟩,⟨⟨Z696,(R (R Z4908 u12 12) u76 76),Z696,Z696⟩,⟨Z1414,Z6350,Z1414,Z1414⟩,⟨Z2182,Z7559,Z2182,Z2182⟩,Z3198⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3316 u120 120) u124 124),Z35,Z35⟩,⟨Z776,(R (R Z4952 u12 12) u76 76),Z776,Z776⟩,⟨(R u93 Z1487 93),Z6438,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2231,Z7846,Z2231,Z2231⟩⟩,⟨⟨(R u65 Z226 65),Z3503,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u84 Z1037 84),Z5127,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1658 u80 80),(R Z6791 u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,Z2444⟩,⟨⟨Z355,Z3741,Z355,Z355⟩,⟨Z1183,(R (R Z5703 u56 56) u120 120),Z1183,Z1183⟩,⟨Z1871,Z7207,Z1871,Z1871⟩,(R u113 Z2617 113)⟩,⟨⟨(R Z506 u76 76),(R (R Z4764 u56 56) u120 120),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1347,Z6134,Z1347,Z1347⟩,⟨(R u39 Z2039 39),(R Z7462 u80 80),(R u39 Z2039 39),(R u39 Z2039 39)⟩,Z2978⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3351,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z905 u17 17) u20 20),(R (R (R (R Z4975 u12 12) u56 56) u76 76) u120 120),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R u29 Z1508 29),Z6510,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u45 Z2303 45)⟩,⟨⟨Z270,Z3581,Z270,Z270⟩,⟨Z1098,Z5224,Z1098,Z1098⟩,⟨(R Z1762 u97 97),Z6951,(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u113 Z2506 113)⟩,⟨⟨Z371,Z3800,Z371,Z371⟩,⟨Z1209,Z5935,Z1209,Z1209⟩,⟨Z1945,(R Z7296 u80 80),Z1945,Z1945⟩,(R Z2731 u125 125)⟩,⟨⟨Z538,Z4813,Z538,Z538⟩,⟨Z1365,Z6218,Z1365,Z1365⟩,⟨(R u45 Z2089 45),Z7492,(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R Z3025 u63 63)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3385,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z960 u17 17) u20 20),(R (R Z5003 u12 12) u76 76),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R u29 Z1556 29),Z6586,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u45 Z2332 45)⟩,⟨⟨Z292,Z3633,Z292,Z292⟩,⟨Z1128,(R (R Z5439 u56 56) u120 120),Z1128,Z1128⟩,⟨Z1818,Z7011,Z1818,Z1818⟩,(R u49 Z2532 49)⟩,⟨⟨(R Z401 u80 80),Z3860,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u84 Z1244 84),Z6010,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z1968,(R Z7399 u80 80),Z1968,Z1968⟩,(R Z2781 u120 120)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4850,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1396,(R Z6302 u80 80),Z1396,Z1396⟩,⟨(R u108 Z2165 108),Z7533,(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3460,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z1021 84),(R (R (R (R Z5043 u12 12) u56 56) u76 76) u120 120),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1623,Z6681,Z1623,Z1623⟩,(R u109 Z2364 109)⟩,⟨⟨Z321,Z3684,Z321,Z321⟩,⟨Z1147,Z5514,Z1147,Z1147⟩,⟨Z1850,Z7083,Z1850,Z1850⟩,(R u49 Z2579 49)⟩,⟨⟨Z459,(R (R Z4738 u12 12) u76 76),Z459,Z459⟩,⟨Z1321,Z6078,Z1321,Z1321⟩,⟨(R u39 Z1990 39),(R Z7432 u80 80),(R u39 Z1990 39),(R u39 Z1990 39)⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z720 u80 80),(R (R Z4912 u12 12) u76 76),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1434 u12 12) u20 20),Z6366,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨Z2207,Z7635,Z2207,Z2207⟩,(R Z3208 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3245 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z732,(R (R Z4922 u12 12) u76 76),Z732,Z732⟩,⟨(R (R Z1462 u76 76) u124 124),Z6382,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R Z2213 u44 44),Z7679,(R Z2213 u44 44),(R Z2213 u44 44)⟩⟩,⟨⟨(R u84 Z177 84),Z3469,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1026 84),(R (R Z5069 u56 56) u120 120),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1631 u64 64),Z6694,(R Z1631 u64 64),(R Z1631 u64 64)⟩,(R u45 Z2386 45)⟩,⟨⟨Z334,Z3710,Z334,Z334⟩,⟨Z1155,(R (R Z5538 u56 56) u120 120),Z1155,Z1155⟩,⟨(R u108 Z1855 108),Z7089,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u49 Z2590 49)⟩,⟨⟨Z478,(R (R Z4744 u12 12) u76 76),Z478,Z478⟩,⟨Z1329,(R Z6098 u64 64),Z1329,Z1329⟩,⟨(R u39 Z1999 39),(R Z7442 u80 80),(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R Z2942 u125 125)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3321,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z786,(R (R Z4957 u12 12) u76 76),Z786,Z786⟩,⟨(R u93 Z1494 93),Z6458,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u108 Z2273 108)⟩,⟨⟨Z247,Z3536,Z247,Z247⟩,⟨Z1042,(R (R Z5153 u56 56) u120 120),Z1042,Z1042⟩,⟨(R Z1735 u33 33),(R Z6886 u80 80),(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z360,Z3761,Z360,Z360⟩,⟨Z1191,(R (R Z5775 u56 56) u120 120),Z1191,Z1191⟩,⟨(R u109 Z1906 109),(R Z7247 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u84 Z2670 84)⟩,⟨⟨(R Z511 u76 76),Z4774,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1352,Z6158,Z1352,Z1352⟩,⟨Z2067,(R (R Z7467 u64 64) u80 80),Z2067,Z2067⟩,Z2991⟩⟩,⟨⟨⟨Z87,Z3359,Z87,Z87⟩,⟨(R u84 Z922 84),(R (R Z4982 u12 12) u76 76),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1529 93),Z6534,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u109 Z2315 109)⟩,⟨⟨Z281,Z3595,Z281,Z281⟩,⟨Z1108,(R (R Z5273 u56 56) u120 120),Z1108,Z1108⟩,⟨(R u39 Z1772 39),Z6974,(R u39 Z1772 39),(R u39 Z1772 39)⟩,(R u113 Z2515 113)⟩,⟨⟨Z380,Z3821,Z380,Z380⟩,⟨(R (R Z1226 u20 20) u56 56),Z5962,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z1954,(R Z7304 u80 80),Z1954,Z1954⟩,Z2753⟩,⟨⟨Z556,(R (R Z4822 u56 56) u120 120),Z556,Z556⟩,⟨Z1374,Z6250,Z1374,Z1374⟩,⟨(R u109 Z2121 109),Z7506,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u127 Z3044 127)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3413,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z970 84),(R (R Z5010 u12 12) u76 76),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u93 Z1581 93),Z6610,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u45 Z2337 45)⟩,⟨⟨Z297,Z3644,Z297,Z297⟩,⟨Z1135,(R (R Z5460 u56 56) u120 120),Z1135,Z1135⟩,⟨Z1825,Z7054,Z1825,Z1825⟩,(R u113 Z2553 113)⟩,⟨⟨Z406,Z3874,Z406,Z406⟩,⟨(R u93 Z1281 93),Z6030,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1973,(R (R Z7410 u64 64) u80 80),Z1973,Z1973⟩,(R Z2786 u120 120)⟩,⟨⟨Z671,(R (R Z4872 u56 56) u120 120),Z671,Z671⟩,⟨Z1407,(R Z6330 u80 80),Z1407,Z1407⟩,⟨(R u108 Z2174 108),(R Z7538 u64 64),(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 (R Z3259 u125 125) 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z750,(R (R Z4926 u12 12) u76 76),Z750,Z750⟩,⟨(R u29 Z1474 29),Z6402,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u108 Z2219 108),Z7745,(R u108 Z2219 108),(R u108 Z2219 108)⟩⟩,⟨⟨(R u84 Z186 84),Z3491,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1030 84),Z5093,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1645,(R Z6710 u64 64),Z1645,Z1645⟩,(R u109 Z2409 109)⟩,⟨⟨(R Z348 u103 103),Z3721,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1167,Z5599,Z1167,Z1167⟩,⟨(R u108 Z1859 108),(R Z7094 u64 64),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u113 Z2604 113)⟩,⟨⟨Z491,(R (R Z4749 u12 12) u76 76),Z491,Z491⟩,⟨Z1336,Z6113,Z1336,Z1336⟩,⟨(R u39 Z2003 39),(R Z7448 u80 80),(R u39 Z2003 39),(R u39 Z2003 39)⟩,Z2952⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3328,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z793,(R (R Z4964 u12 12) u76 76),Z793,Z793⟩,⟨(R u29 Z1501 29),Z6478,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R (R u108 (R Z2292 u76 76) 108) u124 124)⟩,⟨⟨Z261,Z3547,Z261,Z261⟩,⟨(R u93 Z1076 93),Z5176,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1750,(R Z6937 u80 80),Z1750,Z1750⟩,(R u108 Z2472 108)⟩,⟨⟨Z364,Z3765,Z364,Z364⟩,⟨Z1197,Z5875,Z1197,Z1197⟩,⟨Z1931,Z7257,Z1931,Z1931⟩,Z2705⟩,⟨⟨Z528,Z4782,Z528,Z528⟩,⟨Z1356,Z6182,Z1356,Z1356⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z7481 u80 80),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R Z2995 u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3368,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z927,(R (R Z4992 u12 12) u76 76),Z927,Z927⟩,⟨(R u93 Z1533 93),Z6554,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u109 Z2321 109)⟩,⟨⟨Z285,Z3615,Z285,Z285⟩,⟨Z1113,(R (R Z5308 u56 56) u120 120),Z1113,Z1113⟩,⟨Z1800,Z6992,Z1800,Z1800⟩,(R u49 Z2524 49)⟩,⟨⟨Z386,Z3833,Z386,Z386⟩,⟨Z1230,Z5978,Z1230,Z1230⟩,⟨Z1961,Z7308,Z1961,Z1961⟩,Z2768⟩,⟨⟨(R Z560 u76 76),Z4829,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1383,Z6270,Z1383,Z1383⟩,⟨Z2145,Z7518,Z2145,Z2145⟩,(R u60 Z3061 60)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3427,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z980,(R (R Z5022 u12 12) u76 76),Z980,Z980⟩,⟨(R u93 Z1591 93),Z6654,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u109 Z2357 109)⟩,⟨⟨Z308,Z3651,Z308,Z308⟩,⟨Z1140,(R (R Z5469 u56 56) u120 120),Z1140,Z1140⟩,⟨Z1834,(R Z7072 u80 80),Z1834,Z1834⟩,(R u113 Z2557 113)⟩,⟨⟨(R u1 Z420 1),Z3878,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1293 93),Z6046,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1980 39),(R Z7417 u80 80),(R u39 Z1980 39),(R u39 Z1980 39)⟩,(R u127 Z2828 127)⟩,⟨⟨Z686,(R (R Z4904 u12 12) u76 76),Z686,Z686⟩,⟨Z1411,(R Z6342 u80 80),Z1411,Z1411⟩,⟨(R u108 Z2178 108),Z7543,(R u108 Z2178 108),(R u108 Z2178 108)⟩,Z3195⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3293 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z772 u80 80),(R (R Z4932 u12 12) u76 76),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1484 93),Z6426,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u108 Z2223 108),Z7810,(R u108 Z2223 108),(R u108 Z2223 108)⟩⟩,⟨⟨(R u1 Z206 1),Z3498,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u84 Z1034 84),(R (R Z5111 u56 56) u120 120),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1655 u80 80),(R Z6733 u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u109 Z2421 109)⟩,⟨⟨(R Z352 u103 103),Z3737,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1178,(R (R Z5643 u56 56) u120 120),Z1178,Z1178⟩,⟨Z1863,(R Z7200 u80 80),Z1863,Z1863⟩,(R u113 Z2614 113)⟩,⟨⟨Z503,Z4755,Z503,Z503⟩,⟨Z1343,Z6122,Z1343,Z1343⟩,⟨(R u39 Z2034 39),(R Z7455 u80 80),(R u39 Z2034 39),(R u39 Z2034 39)⟩,(R u60 Z2959 60)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3337,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z802 u12 12),(R (R Z4970 u12 12) u76 76),(R Z802 u12 12),(R Z802 u12 12)⟩,⟨(R u29 Z1505 29),Z6494,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u45 Z2298 45)⟩,⟨⟨Z267,Z3572,Z267,Z267⟩,⟨(R Z1091 u81 81),Z5208,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1759 u97 97),(R Z6944 u80 80),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u49 Z2490 49)⟩,⟨⟨Z368,Z3794,Z368,Z368⟩,⟨Z1201,Z5907,Z1201,Z1201⟩,⟨Z1937,(R Z7293 u80 80),Z1937,Z1937⟩,(R u113 Z2719 113)⟩,⟨⟨(R Z534 u12 12),Z4804,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1360,Z6202,Z1360,Z1360⟩,⟨(R Z2082 u120 120),(R Z7486 u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u60 Z3002 60)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3378,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z957 u17 17) u20 20),(R (R (R (R Z4998 u12 12) u56 56) u76 76) u120 120),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1553,Z6570,Z1553,Z1553⟩,(R (R u109 Z2328 109) u125 125)⟩,⟨⟨Z289,Z3619,Z289,Z289⟩,⟨Z1124,Z5434,Z1124,Z1124⟩,⟨(R (R Z1814 u97 97) u103 103),Z7003,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u49 Z2529 49)⟩,⟨⟨Z395,Z3855,Z395,Z395⟩,⟨(R u84 Z1238 84),Z5994,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1965,Z7314,Z1965,Z1965⟩,Z2778⟩,⟨⟨Z564,Z4839,Z564,Z564⟩,⟨Z1393,Z6286,Z1393,Z1393⟩,⟨(R Z2159 u44 44),Z7523,(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3455,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z1018 84),(R (R (R (R Z5038 u12 12) u56 56) u76 76) u120 120),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z6670 u64 64),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u109 Z2361 109)⟩,⟨⟨(R u39 Z315 39),Z3680,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1144,Z5479,Z1144,Z1144⟩,⟨Z1847,(R Z7080 u80 80),Z1847,Z1847⟩,(R u49 Z2576 49)⟩,⟨⟨(R u65 Z446 65),(R (R Z4734 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1309,Z6062,Z1309,Z1309⟩,⟨(R u39 Z1985 39),(R Z7425 u80 80),(R u39 Z1985 39),(R u39 Z1985 39)⟩,(R u49 Z2895 49)⟩,⟨⟨Z715,(R (R Z4909 u12 12) u76 76),Z715,Z715⟩,⟨(R u60 Z1417 60),Z6354,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2187,Z7597,Z2187,Z2187⟩,(R Z3205 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3317,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z779,(R (R Z4953 u12 12) u76 76),Z779,Z779⟩,⟨(R u93 Z1489 93),Z6442,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2235,(R Z7847 u64 64),Z2235,Z2235⟩⟩,⟨⟨(R u65 Z227 65),Z3505,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1038 84),(R (R Z5134 u56 56) u120 120),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1712,(R (R Z6792 u64 64) u80 80),Z1712,Z1712⟩,Z2450⟩,⟨⟨Z356,Z3756,Z356,Z356⟩,⟨Z1184,(R (R Z5713 u56 56) u120 120),Z1184,Z1184⟩,⟨(R u45 (R u39 Z1873 39) 45),Z7209,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,Z2626⟩,⟨⟨(R Z507 u76 76),Z4766,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1348,Z6138,Z1348,Z1348⟩,⟨Z2041,(R Z7463 u80 80),Z2041,Z2041⟩,Z2979⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3352,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z906 u17 17) u20 20),(R (R Z4977 u12 12) u76 76),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u29 Z1509 29),Z6514,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u45 Z2306 45)⟩,⟨⟨Z273,Z3585,Z273,Z273⟩,⟨Z1101,(R (R Z5231 u56 56) u120 120),Z1101,Z1101⟩,⟨(R Z1763 u97 97),Z6953,(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u113 Z2507 113)⟩,⟨⟨Z372,Z3801,Z372,Z372⟩,⟨Z1215,Z5939,Z1215,Z1215⟩,⟨Z1946,(R Z7297 u80 80),Z1946,Z1946⟩,Z2734⟩,⟨⟨Z550,Z4814,Z550,Z550⟩,⟨Z1366,(R Z6234 u80 80),Z1366,Z1366⟩,⟨(R Z2107 u33 33),Z7493,(R Z2107 u33 33),(R Z2107 u33 33)⟩,(R u127 Z3037 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3392,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z962 u17 17),(R (R Z5005 u12 12) u76 76),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u29 Z1564 29),Z6590,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u45 Z2333 45)⟩,⟨⟨Z293,Z3635,Z293,Z293⟩,⟨Z1131,Z5441,Z1131,Z1131⟩,⟨Z1819,Z7014,Z1819,Z1819⟩,(R u113 Z2549 113)⟩,⟨⟨Z402,Z3861,Z402,Z402⟩,⟨(R Z1251 u120 120),Z6014,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1969,(R Z7402 u80 80),Z1969,Z1969⟩,(R Z2782 u120 120)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4855 u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1401,(R Z6310 u80 80),Z1401,Z1401⟩,⟨(R u108 Z2166 108),Z7534,(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3462,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z1022 84),(R (R Z5045 u12 12) u76 76),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1627,Z6682,Z1627,Z1627⟩,(R u109 Z2365 109)⟩,⟨⟨Z328,Z3688,Z328,Z328⟩,⟨Z1148,(R (R Z5517 u56 56) u120 120),Z1148,Z1148⟩,⟨Z1851,Z7084,Z1851,Z1851⟩,(R u49 Z2586 49)⟩,⟨⟨Z465,(R (R Z4739 u12 12) u76 76),Z465,Z465⟩,⟨Z1322,Z6082,Z1322,Z1322⟩,⟨(R u39 Z1994 39),(R (R Z7433 u64 64) u80 80),(R u39 Z1994 39),(R u39 Z1994 39)⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z721 u80 80),(R (R Z4915 u12 12) u76 76),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1440,Z6369,Z1440,Z1440⟩,⟨Z2209,Z7646,Z2209,Z2209⟩,(R Z3209 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3246 127),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z746,(R (R Z4923 u12 12) u76 76),Z746,Z746⟩,⟨(R u29 Z1468 29),Z6386,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2214 u44 44),Z7680,(R Z2214 u44 44),(R Z2214 u44 44)⟩⟩,⟨⟨(R u84 Z179 84),Z3471,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1027 84),Z5088,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1632 u64 64),(R Z6698 u64 64),(R Z1632 u64 64),(R Z1632 u64 64)⟩,(R u45 (R u39 Z2393 39) 45)⟩,⟨⟨Z340,Z3715,Z340,Z340⟩,⟨Z1158,(R (R Z5547 u56 56) u120 120),Z1158,Z1158⟩,⟨Z1856,Z7091,Z1856,Z1856⟩,(R u49 Z2591 49)⟩,⟨⟨(R Z480 u12 12),(R (R Z4745 u12 12) u76 76),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1330,Z6102,Z1330,Z1330⟩,⟨(R u39 Z2000 39),(R (R Z7443 u64 64) u80 80),(R u39 Z2000 39),(R u39 Z2000 39)⟩,Z2946⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3322,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z787,(R (R Z4959 u12 12) u76 76),Z787,Z787⟩,⟨(R u93 Z1496 93),Z6462,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u108 Z2279 108)⟩,⟨⟨Z255,Z3540,Z255,Z255⟩,⟨(R u29 Z1044 29),Z5158,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1736 u33 33),(R Z6932 u80 80),(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z361,Z3762,Z361,Z361⟩,⟨Z1193,(R (R Z5803 u56 56) u120 120),Z1193,Z1193⟩,⟨(R (R Z1920 u97 97) u103 103),Z7248,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨Z512,Z4775,Z512,Z512⟩,⟨Z1353,Z6162,Z1353,Z1353⟩,⟨Z2069,(R Z7475 u80 80),Z2069,Z2069⟩,Z2992⟩⟩,⟨⟨⟨Z88,Z3361,Z88,Z88⟩,⟨(R u84 Z923 84),(R (R (R (R Z4987 u12 12) u56 56) u76 76) u120 120),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1530 93),Z6538,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u109 Z2317 109)⟩,⟨⟨Z282,Z3596,Z282,Z282⟩,⟨Z1109,(R (R Z5281 u56 56) u120 120),Z1109,Z1109⟩,⟨(R u39 Z1782 39),Z6976,(R u39 Z1782 39),(R u39 Z1782 39)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨⟨Z382,Z3823,Z382,Z382⟩,⟨(R (R Z1227 u20 20) u56 56),Z5966,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z1956,(R Z7305 u80 80),Z1956,Z1956⟩,Z2754⟩,⟨⟨Z557,Z4824,Z557,Z557⟩,⟨Z1377,Z6254,Z1377,Z1377⟩,⟨(R u109 Z2122 109),Z7513,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z3049 u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3417,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z971 84),(R (R Z5012 u12 12) u76 76),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u93 Z1582 93),Z6614,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u45 Z2338 45)⟩,⟨⟨Z298,Z3645,Z298,Z298⟩,⟨Z1136,Z5462,Z1136,Z1136⟩,⟨Z1828,(R Z7068 u80 80),Z1828,Z1828⟩,(R u113 Z2554 113)⟩,⟨⟨(R u1 Z408 1),Z3875,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1286 93),Z6034,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1974,(R Z7413 u80 80),Z1974,Z1974⟩,Z2787⟩,⟨⟨Z682,(R (R Z4885 u56 56) u120 120),Z682,Z682⟩,⟨Z1408,(R Z6334 u80 80),Z1408,Z1408⟩,⟨(R u108 Z2175 108),Z7540,(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 (R Z3260 u125 125) 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z767,(R (R Z4927 u12 12) u76 76),Z767,Z767⟩,⟨(R u29 Z1476 29),Z6410,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u108 Z2220 108),Z7760,(R u108 Z2220 108),(R u108 Z2220 108)⟩⟩,⟨⟨(R Z189 u76 76),Z3493,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u84 Z1031 84),(R (R Z5098 u56 56) u120 120),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1650,(R Z6716 u80 80),Z1650,Z1650⟩,(R u127 (R u109 Z2411 109) 127)⟩,⟨⟨(R Z349 u103 103),Z3722,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1169,(R (R Z5604 u56 56) u120 120),Z1169,Z1169⟩,⟨Z1860,(R Z7117 u64 64),Z1860,Z1860⟩,(R u113 Z2605 113)⟩,⟨⟨Z492,Z4751,Z492,Z492⟩,⟨Z1337,Z6114,Z1337,Z1337⟩,⟨Z2030,(R Z7451 u80 80),Z2030,Z2030⟩,Z2953⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3331,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z797,(R (R Z4967 u12 12) u76 76),Z797,Z797⟩,⟨(R u29 Z1502 29),Z6482,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R (R u108 (R Z2293 u76 76) 108) u124 124)⟩,⟨⟨Z262,Z3550,Z262,Z262⟩,⟨(R u93 Z1077 93),(R (R Z5179 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1751,(R Z6938 u80 80),Z1751,Z1751⟩,(R u108 Z2473 108)⟩,⟨⟨Z365,Z3767,Z365,Z365⟩,⟨Z1198,Z5879,Z1198,Z1198⟩,⟨Z1934,Z7259,Z1934,Z1934⟩,(R u113 Z2708 113)⟩,⟨⟨Z530,Z4799,Z530,Z530⟩,⟨Z1357,Z6186,Z1357,Z1357⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z7482 u64 64) u80 80),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,(R Z2996 u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3370,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z928,(R (R Z4993 u12 12) u76 76),Z928,Z928⟩,⟨(R u93 Z1534 93),Z6558,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u109 Z2322 109)⟩,⟨⟨Z286,Z3616,Z286,Z286⟩,⟨Z1114,Z5418,Z1114,Z1114⟩,⟨Z1811,Z6993,Z1811,Z1811⟩,(R u49 Z2525 49)⟩,⟨⟨Z389,Z3837,Z389,Z389⟩,⟨(R u84 Z1232 84),Z5982,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1962,Z7309,Z1962,Z1962⟩,Z2769⟩,⟨⟨(R Z561 u76 76),Z4831,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1389,Z6274,Z1389,Z1389⟩,⟨Z2154,Z7520,Z2154,Z2154⟩,(R u60 Z3067 60)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3451,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z988 u81 81),(R (R Z5023 u12 12) u76 76),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z6658,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u109 Z2358 109)⟩,⟨⟨(R u39 Z309 39),Z3672,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1141,Z5474,Z1141,Z1141⟩,⟨Z1837,(R Z7073 u80 80),Z1837,Z1837⟩,(R u113 Z2558 113)⟩,⟨⟨(R u65 Z434 65),Z3879,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1299 93),Z6050,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z1982 39),(R Z7421 u80 80),(R u39 Z1982 39),(R u39 Z1982 39)⟩,(R u127 Z2831 127)⟩,⟨⟨Z694,(R (R Z4906 u12 12) u76 76),Z694,Z694⟩,⟨Z1412,(R Z6343 u80 80),Z1412,Z1412⟩,⟨Z2180,Z7544,Z2180,Z2180⟩,Z3196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u127 Z3294 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z773 u80 80),(R (R (R (R Z4933 u12 12) u56 56) u76 76) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1485 93),Z6430,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u108 Z2224 108),Z7835,(R u108 Z2224 108),(R u108 Z2224 108)⟩⟩,⟨⟨Z218,Z3500,Z218,Z218⟩,⟨(R u84 Z1035 84),Z5120,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1656 u80 80),(R Z6781 u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u127 (R u109 Z2424 109) 127)⟩,⟨⟨Z353,Z3738,Z353,Z353⟩,⟨Z1180,(R (R Z5648 u56 56) u120 120),Z1180,Z1180⟩,⟨(R u108 Z1864 108),(R (R Z7201 u64 64) u80 80),(R u108 Z1864 108),(R u108 Z1864 108)⟩,(R u113 Z2615 113)⟩,⟨⟨Z504,Z4756,Z504,Z504⟩,⟨Z1344,Z6126,Z1344,Z1344⟩,⟨(R u39 Z2035 39),(R Z7459 u80 80),(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R u60 Z2962 60)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3339,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z883,(R (R Z4972 u12 12) u76 76),Z883,Z883⟩,⟨(R u29 Z1506 29),Z6498,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u45 Z2301 45)⟩,⟨⟨Z268,Z3575,Z268,Z268⟩,⟨Z1095,Z5213,Z1095,Z1095⟩,⟨(R Z1760 u97 97),(R (R Z6945 u64 64) u80 80),(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u49 Z2495 49)⟩,⟨⟨Z369,Z3797,Z369,Z369⟩,⟨Z1203,Z5915,Z1203,Z1203⟩,⟨Z1940,(R Z7294 u80 80),Z1940,Z1940⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z536 u12 12),Z4806,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1362,Z6210,Z1362,Z1362⟩,⟨Z2083,(R (R Z7487 u64 64) u80 80),Z2083,Z2083⟩,(R u60 Z3009 60)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3380,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z958 u17 17) u20 20),(R (R Z5000 u12 12) u76 76),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R u29 Z1554 29),Z6578,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u45 Z2330 45)⟩,⟨⟨Z290,Z3620,Z290,Z290⟩,⟨Z1125,Z5436,Z1125,Z1125⟩,⟨(R Z1815 u97 97),Z7006,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u49 Z2530 49)⟩,⟨⟨Z398,Z3858,Z398,Z398⟩,⟨(R u84 Z1239 84),Z5998,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z1966,Z7318,Z1966,Z1966⟩,Z2779⟩,⟨⟨Z618,Z4840,Z618,Z618⟩,⟨Z1394,(R Z6294 u80 80),Z1394,Z1394⟩,⟨(R Z2162 u44 44),Z7525,(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u60 (R Z3076 u44 44) 60)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3456,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u84 Z1019 84),(R (R Z5040 u12 12) u76 76),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1606,Z6674,Z1606,Z1606⟩,(R u109 Z2362 109)⟩,⟨⟨(R u39 Z316 39),Z3682,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1145,(R (R Z5490 u56 56) u120 120),Z1145,Z1145⟩,⟨Z1848,(R (R Z7081 u64 64) u80 80),Z1848,Z1848⟩,(R u49 Z2577 49)⟩,⟨⟨(R u65 Z447 65),(R (R Z4736 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1315,Z6066,Z1315,Z1315⟩,⟨(R u39 Z1987 39),(R Z7426 u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z2916⟩,⟨⟨(R Z718 u80 80),(R (R Z4910 u12 12) u76 76),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u60 Z1420 60),Z6358,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2189,Z7599,Z2189,Z2189⟩,(R Z3206 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3318,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z780,(R (R Z4954 u12 12) u76 76),Z780,Z780⟩,⟨(R u93 Z1490 93),(R Z6446 u64 64),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2241,(R Z7848 u64 64),Z2241,Z2241⟩⟩,⟨⟨(R u65 Z232 65),Z3506,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u84 Z1039 84),(R (R Z5144 u56 56) u120 120),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1723,Z6798,Z1723,Z1723⟩,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z357,Z3758,Z357,Z357⟩,⟨Z1186,(R (R Z5734 u56 56) u120 120),Z1186,Z1186⟩,⟨(R u45 (R u39 Z1885 39) 45),Z7219,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,Z2628⟩,⟨⟨(R Z508 u76 76),Z4770,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1349,Z6146,Z1349,Z1349⟩,⟨Z2045,(R Z7464 u80 80),Z2045,Z2045⟩,Z2982⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3353,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z907 u17 17) u20 20),(R (R Z4979 u12 12) u76 76),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R u29 Z1510 29),Z6518,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u45 Z2312 45)⟩,⟨⟨Z275,Z3586,Z275,Z275⟩,⟨Z1102,(R (R Z5243 u56 56) u120 120),Z1102,Z1102⟩,⟨Z1765,Z6963,Z1765,Z1765⟩,(R u113 Z2508 113)⟩,⟨⟨Z373,Z3811,Z373,Z373⟩,⟨(R Z1222 u20 20),Z5947,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z1948,(R Z7298 u80 80),Z1948,Z1948⟩,Z2742⟩,⟨⟨Z551,Z4815,Z551,Z551⟩,⟨Z1368,Z6238,Z1368,Z1368⟩,⟨(R u109 Z2110 109),Z7495,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u127 Z3038 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3393,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z967 84),(R (R Z5006 u12 12) u76 76),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u29 Z1565 29),Z6594,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u45 Z2334 45)⟩,⟨⟨Z294,Z3639,Z294,Z294⟩,⟨Z1132,Z5445,Z1132,Z1132⟩,⟨Z1821,Z7029,Z1821,Z1821⟩,(R u113 Z2550 113)⟩,⟨⟨(R Z403 u80 80),Z3866,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1254,Z6018,Z1254,Z1254⟩,⟨Z1970,(R Z7403 u80 80),Z1970,Z1970⟩,(R Z2783 u120 120)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4859,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1402,(R Z6314 u80 80),Z1402,Z1402⟩,⟨Z2170,Z7535,Z2170,Z2170⟩,(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3463,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R u84 Z1023 84),(R (R (R (R Z5047 u12 12) u56 56) u76 76) u120 120),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1628 u64 64),Z6683,(R Z1628 u64 64),(R Z1628 u64 64)⟩,Z2381⟩,⟨⟨Z329,Z3690,Z329,Z329⟩,⟨Z1149,Z5522,Z1149,Z1149⟩,⟨(R u108 Z1852 108),Z7085,(R u108 Z1852 108),(R u108 Z1852 108)⟩,(R u49 Z2587 49)⟩,⟨⟨Z466,(R (R Z4740 u12 12) u76 76),Z466,Z466⟩,⟨Z1323,Z6086,Z1323,Z1323⟩,⟨(R u39 Z1995 39),(R Z7435 u80 80),(R u39 Z1995 39),(R u39 Z1995 39)⟩,(R u113 Z2933 113)⟩,⟨⟨Z722,(R (R Z4916 u12 12) u76 76),Z722,Z722⟩,⟨(R u84 Z1441 84),Z6370,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R Z2210 u44 44),Z7654,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u127 Z3242 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3257 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z747,(R (R Z4924 u12 12) u76 76),Z747,Z747⟩,⟨(R u29 Z1469 29),Z6390,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u108 Z2217 108),Z7725,(R u108 Z2217 108),(R u108 Z2217 108)⟩⟩,⟨⟨Z180,Z3488,Z180,Z180⟩,⟨(R u84 Z1028 84),Z5089,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1639,Z6702,Z1639,Z1639⟩,(R u45 Z2395 45)⟩,⟨⟨Z343,Z3716,Z343,Z343⟩,⟨Z1160,(R (R Z5555 u56 56) u120 120),Z1160,Z1160⟩,⟨Z1857,Z7092,Z1857,Z1857⟩,(R u113 Z2602 113)⟩,⟨⟨(R Z483 u12 12),(R (R Z4746 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1333,Z6106,Z1333,Z1333⟩,⟨(R u39 Z2001 39),(R Z7445 u80 80),(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u60 Z2947 60)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3323,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z791,(R (R Z4960 u12 12) u76 76),Z791,Z791⟩,⟨(R (R u93 Z1499 93) u125 125),Z6470,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u108 (R Z2290 u76 76) 108)⟩,⟨⟨Z256,Z3545,Z256,Z256⟩,⟨(R u29 Z1056 29),(R (R Z5161 u56 56) u120 120),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1737 u33 33),(R Z6934 u80 80),(R Z1737 u33 33),(R Z1737 u33 33)⟩,(R u108 Z2466 108)⟩,⟨⟨Z362,Z3763,Z362,Z362⟩,⟨Z1195,(R (R Z5807 u56 56) u120 120),Z1195,Z1195⟩,⟨Z1924,Z7249,Z1924,Z1924⟩,Z2681⟩,⟨⟨Z524,Z4777,Z524,Z524⟩,⟨Z1354,(R Z6174 u80 80),Z1354,Z1354⟩,⟨Z2071,(R Z7477 u80 80),Z2071,Z2071⟩,(R Z2993 u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3365,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z924 84),(R (R Z4989 u12 12) u76 76),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1531 93),Z6546,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u109 Z2318 109)⟩,⟨⟨Z283,Z3613,Z283,Z283⟩,⟨Z1111,(R (R Z5294 u56 56) u120 120),Z1111,Z1111⟩,⟨(R u39 Z1783 39),Z6980,(R u39 Z1783 39),(R u39 Z1783 39)⟩,Z2522⟩,⟨⟨Z383,Z3825,Z383,Z383⟩,⟨(R u84 Z1228 84),(R Z5970 u80 80),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1957,(R (R Z7306 u64 64) u80 80),Z1957,Z1957⟩,(R Z2756 u56 56)⟩,⟨⟨Z558,Z4826,Z558,Z558⟩,⟨Z1380,Z6258,Z1380,Z1380⟩,⟨(R Z2133 u97 97),Z7514,(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u60 Z3054 60)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3420,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z972 84),(R (R (R (R Z5017 u12 12) u56 56) u76 76) u120 120),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z6622,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u45 Z2339 45)⟩,⟨⟨Z299,Z3647,Z299,Z299⟩,⟨Z1137,Z5464,Z1137,Z1137⟩,⟨Z1830,(R Z7070 u80 80),Z1830,Z1830⟩,(R u113 Z2555 113)⟩,⟨⟨(R u1 Z414 1),Z3876,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1287 93),Z6038,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1975,(R Z7414 u80 80),Z1975,Z1975⟩,(R u39 Z2803 39)⟩,⟨⟨Z684,(R (R Z4894 u56 56) u120 120),Z684,Z684⟩,⟨Z1409,(R Z6338 u80 80),Z1409,Z1409⟩,⟨(R u108 Z2176 108),Z7541,(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 (R Z3261 u125 125) 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z768,(R (R Z4928 u12 12) u76 76),Z768,Z768⟩,⟨(R u29 Z1477 29),Z6414,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u108 Z2221 108),Z7761,(R u108 Z2221 108),(R u108 Z2221 108)⟩⟩,⟨⟨Z194,Z3495,Z194,Z194⟩,⟨(R u84 Z1032 84),Z5100,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z1653 u80 80),Z6719,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u109 Z2412 109)⟩,⟨⟨(R Z350 u103 103),Z3733,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1172,Z5608,Z1172,Z1172⟩,⟨(R u108 Z1861 108),(R Z7151 u64 64),(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R u113 Z2612 113)⟩,⟨⟨Z495,Z4753,Z495,Z495⟩,⟨Z1341,Z6115,Z1341,Z1341⟩,⟨(R u39 Z2031 39),(R (R Z7452 u64 64) u80 80),(R u39 Z2031 39),(R u39 Z2031 39)⟩,Z2956⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3333,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z798 u12 12),(R (R Z4968 u12 12) u76 76),(R Z798 u12 12),(R Z798 u12 12)⟩,⟨(R u29 Z1503 29),Z6486,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R (R u108 (R Z2294 u76 76) 108) u124 124)⟩,⟨⟨Z263,Z3564,Z263,Z263⟩,⟨(R u93 Z1082 93),(R (R Z5183 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1753,(R Z6940 u80 80),Z1753,Z1753⟩,(R u108 Z2478 108)⟩,⟨⟨Z366,Z3773,Z366,Z366⟩,⟨Z1199,Z5883,Z1199,Z1199⟩,⟨Z1935,Z7266,Z1935,Z1935⟩,(R u113 Z2713 113)⟩,⟨⟨Z531,Z4800,Z531,Z531⟩,⟨Z1358,Z6194,Z1358,Z1358⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z7484 u80 80),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R Z2998 u124 124)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3373,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z934 u81 81),(R (R Z4995 u12 12) u76 76),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u93 Z1535 93),Z6562,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u109 Z2324 109)⟩,⟨⟨Z287,Z3617,Z287,Z287⟩,⟨Z1119,Z5422,Z1119,Z1119⟩,⟨(R (R Z1812 u97 97) u103 103),Z6995,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u49 Z2526 49)⟩,⟨⟨Z391,Z3841,Z391,Z391⟩,⟨(R u84 Z1233 84),Z5986,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z1963,Z7311,Z1963,Z1963⟩,Z2770⟩,⟨⟨(R Z562 u76 76),(R (R Z4834 u56 56) u120 120),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1390,Z6278,Z1390,Z1390⟩,⟨Z2156,(R Z7521 u64 64),Z2156,Z2156⟩,(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨⟨Z139,Z3452,Z139,Z139⟩,⟨(R u84 Z1016 84),(R (R (R (R Z5025 u12 12) u56 56) u76 76) u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u93 Z1593 93),Z6662,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u109 Z2359 109)⟩,⟨⟨(R u39 Z310 39),Z3675,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1142,Z5476,Z1142,Z1142⟩,⟨Z1845,(R Z7074 u80 80),Z1845,Z1845⟩,Z2574⟩,⟨⟨(R u65 Z440 65),Z3881,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1304 u81 81),Z6054,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u39 Z1983 39),(R (R Z7422 u64 64) u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z695,(R (R Z4907 u12 12) u76 76),Z695,Z695⟩,⟨Z1413,(R (R Z6346 u64 64) u80 80),Z1413,Z1413⟩,⟨Z2181,(R Z7545 u64 64),Z2181,Z2181⟩,Z3197⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u127 Z3300 127),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z774 u80 80),(R (R Z4935 u12 12) u76 76),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1486 93),Z6434,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u108 Z2225 108),Z7844,(R u108 Z2225 108),(R u108 Z2225 108)⟩⟩,⟨⟨(R u65 Z221 65),Z3501,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1036 84),(R (R Z5123 u56 56) u120 120),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R Z1657 u80 80),(R Z6785 u80 80),(R Z1657 u80 80),(R Z1657 u80 80)⟩,Z2435⟩,⟨⟨Z354,Z3739,Z354,Z354⟩,⟨Z1181,(R (R Z5668 u56 56) u120 120),Z1181,Z1181⟩,⟨Z1867,Z7206,Z1867,Z1867⟩,(R u113 Z2616 113)⟩,⟨⟨Z505,Z4758,Z505,Z505⟩,⟨Z1345,Z6130,Z1345,Z1345⟩,⟨(R u39 Z2037 39),(R (R Z7460 u64 64) u80 80),(R u39 Z2037 39),(R u39 Z2037 39)⟩,Z2965⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3341,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z904 u17 17) u20 20),(R (R Z4973 u12 12) u76 76),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R u29 Z1507 29),Z6502,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u45 Z2302 45)⟩,⟨⟨Z269,Z3578,Z269,Z269⟩,⟨Z1096,(R (R Z5218 u56 56) u120 120),Z1096,Z1096⟩,⟨(R Z1761 u97 97),Z6950,(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨⟨Z370,Z3799,Z370,Z370⟩,⟨Z1204,Z5931,Z1204,Z1204⟩,⟨Z1943,(R Z7295 u80 80),Z1943,Z1943⟩,(R u113 Z2726 113)⟩,⟨⟨(R Z537 u12 12),(R (R Z4809 u56 56) u120 120),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1363,Z6214,Z1363,Z1363⟩,⟨(R u45 Z2084 45),(R (R Z7488 u64 64) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3015⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3382,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z959 u17 17) u20 20),(R (R Z5002 u12 12) u76 76),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R u29 Z1555 29),Z6582,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u45 Z2331 45)⟩,⟨⟨Z291,Z3632,Z291,Z291⟩,⟨Z1127,Z5438,Z1127,Z1127⟩,⟨(R (R Z1817 u97 97) u103 103),Z7010,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u49 Z2531 49)⟩,⟨⟨(R Z400 u80 80),Z3859,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1241,Z6006,Z1241,Z1241⟩,⟨Z1967,Z7390,Z1967,Z1967⟩,Z2780⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4849,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1395,(R Z6298 u80 80),Z1395,Z1395⟩,⟨(R u108 Z2164 108),Z7531,(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3458,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1020 84),(R (R Z5042 u12 12) u76 76),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1620,Z6678,Z1620,Z1620⟩,(R u109 Z2363 109)⟩,⟨⟨(R u39 Z320 39),Z3683,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1146,(R (R Z5499 u56 56) u120 120),Z1146,Z1146⟩,⟨(R u108 Z1849 108),Z7082,(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u49 Z2578 49)⟩,⟨⟨Z455,(R (R Z4737 u12 12) u76 76),Z455,Z455⟩,⟨Z1318,Z6070,Z1318,Z1318⟩,⟨(R u39 Z1989 39),(R Z7428 u80 80),(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z719 u80 80),(R (R Z4911 u12 12) u76 76),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u60 Z1426 60),Z6362,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2204,Z7625,Z2204,Z2204⟩,(R Z3207 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3319,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z781,(R (R Z4955 u12 12) u76 76),Z781,Z781⟩,⟨(R u93 Z1491 93),Z6450,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u108 Z2269 108)⟩,⟨⟨(R u65 Z233 65),Z3527,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1040 84),Z5146,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1733 u33 33),Z6821,(R Z1733 u33 33),(R Z1733 u33 33)⟩,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z358,Z3759,Z358,Z358⟩,⟨Z1187,(R (R Z5748 u56 56) u120 120),Z1187,Z1187⟩,⟨(R u45 (R u39 Z1886 39) 45),Z7229,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,(R (R Z2651 u20 20) u56 56)⟩,⟨⟨(R Z509 u76 76),Z4772,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1350,Z6150,Z1350,Z1350⟩,⟨Z2048,(R Z7465 u80 80),Z2048,Z2048⟩,Z2989⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3355,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z920 84),(R (R Z4980 u12 12) u76 76),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1527 93),Z6526,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u109 Z2313 109)⟩,⟨⟨Z276,Z3589,Z276,Z276⟩,⟨Z1106,Z5259,Z1106,Z1106⟩,⟨(R u39 Z1770 39),Z6971,(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u113 Z2511 113)⟩,⟨⟨Z377,Z3813,Z377,Z377⟩,⟨(R (R Z1223 u20 20) u56 56),Z5954,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z1951,(R Z7299 u80 80),Z1951,Z1951⟩,Z2744⟩,⟨⟨Z554,Z4816,Z554,Z554⟩,⟨Z1369,Z6242,Z1369,Z1369⟩,⟨(R u109 Z2115 109),Z7503,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u127 Z3042 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3395,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z968 84),(R (R Z5007 u12 12) u76 76),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u29 Z1567 29),(R Z6598 u64 64),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u45 Z2335 45)⟩,⟨⟨Z295,Z3641,Z295,Z295⟩,⟨Z1133,(R (R Z5450 u56 56) u120 120),Z1133,Z1133⟩,⟨Z1822,Z7039,Z1822,Z1822⟩,(R u113 Z2551 113)⟩,⟨⟨(R Z404 u80 80),Z3868,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u29 Z1255 29),Z6022,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1971,(R Z7405 u80 80),Z1971,Z1971⟩,(R Z2784 u120 120)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4864 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1404,(R Z6318 u80 80),Z1404,Z1404⟩,⟨Z2171,Z7536,Z2171,Z2171⟩,Z3158⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3464,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1024 84),(R (R (R (R Z5052 u12 12) u56 56) u76 76) u120 120),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1629 u64 64),(R Z6686 u64 64),(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u45 Z2383 45)⟩,⟨⟨Z331,Z3706,Z331,Z331⟩,⟨Z1153,Z5526,Z1153,Z1153⟩,⟨(R u108 Z1853 108),Z7086,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u49 Z2588 49)⟩,⟨⟨Z469,(R (R Z4741 u12 12) u76 76),Z469,Z469⟩,⟨Z1324,Z6090,Z1324,Z1324⟩,⟨(R u39 Z1996 39),(R Z7436 u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u113 Z2934 113)⟩,⟨⟨Z724,(R (R (R (R Z4917 u12 12) u56 56) u76 76) u120 120),Z724,Z724⟩,⟨(R u84 Z1444 84),Z6371,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R Z2211 u44 44),Z7661,(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u127 Z3243 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41325 ok41325)
