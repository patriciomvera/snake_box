import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s36569 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140204310421687) (lf 101165472088096) (lf 57349)) (node (lf 100615985504407) (lf 10201096216) (lf 1044926382410612748) (lf 100615985504407)) (node (lf 103916265447589) (lf 7084252369413516525592) (lf 9002947953457562779696) (lf 103916265447589)) (node (lf 102762974726246480931749908) (lf 112161729380396) (lf 102762974726246480931749908) (lf 102762974726246480931749908))) (node (node (lf 13355901063) (lf 3293449) (lf 1062950677531951160) (lf 13355901063)) (node (lf 85837127537679366701088780) (lf 10939760680) (lf 1044953870335934478) (lf 85837127537679366701088780)) (node (lf 101717040857240) (lf 810733698323644444) (lf 101717040857240) (lf 101717040857240)) (node (lf 5973385241) (lf 1008905280899776564) (lf 5973385241) (lf 5973385241))) (node (node (lf 7527046286980775231620) (lf 3408183) (lf 7305541231908302716936) (lf 7527046286980775231620)) (node (lf 1026915284114751620) (lf 1597512) (lf 9002749780780306956310) (lf 1026915284114751620)) (node (lf 4362543137) (lf 1144001175226744862) (lf 4362543137) (lf 4362543137)) (node (lf 1826975) (lf 139646433460296) (lf 1826975) (lf 1826975))) (node (node (lf 7674638247921714299016) (lf 3342701) (lf 9002803816279254106120) (lf 7674638247921714299016)) (node (lf 91276186993368266130636814) (lf 7895918111459421437968) (lf 134155988795424) (lf 91276186993368266130636814)) (node (lf 44535388872717) (lf 918829986595848232) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577847527) (lf 1130512367516958732) (lf 16577847527) (lf 16577847527)))) (node (node (node (lf 1204359) (lf 958553) (lf 882795697320525860) (lf 1204359)) (node (lf 1253401) (lf 85766739353628) (lf 8707800028486463782924) (lf 1253401)) (node (lf 30239992635415) (lf 963853888912687128) (lf 9002902921859335503928) (lf 30239992635415)) (node (lf 8117540287063797563540) (lf 7084369475098456277038) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 79791760605869320014209030) (lf 3178773) (lf 1071964473856475204) (lf 79791760605869320014209030)) (node (lf 105014031999119) (lf 94566322036780) (lf 972858889278324756) (lf 105014031999119)) (node (lf 1564843) (lf 95667980976156) (lf 1564843) (lf 1564843)) (node (lf 1007709) (lf 918834387863830582) (lf 1007709) (lf 1007709))) (node (node (lf 96217938927759) (lf 3227973) (lf 9076437670186895654920) (lf 96217938927759)) (node (lf 31338833174565) (lf 116556554731587) (lf 1108013061749260310) (lf 31338833174565)) (node (lf 1614019) (lf 9371756724247253647390) (lf 1614019) (lf 1614019)) (node (lf 827459) (lf 14362312790) (lf 827459) (lf 827459))) (node (node (lf 29139004465171) (lf 3506557) (lf 1044949471886704648) (lf 29139004465171)) (node (lf 8781442908838841073806) (lf 774698305577123856) (lf 1044936279626022948) (lf 8781442908838841073806)) (node (lf 8117504253868195217548) (lf 100063880069160) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9224444023324234301610) (lf 882790748645785614) (lf 9224444023324234301610) (lf 9224444023324234301610)))) (node (node (node (lf 4630618117) (lf 1148555360443678942) (lf 972868789379727398) (lf 4630618117)) (node (lf 31338296188937) (lf 774708756708950046) (lf 792711602964267022) (lf 31338296188937)) (node (lf 7010591510958326464662) (lf 864774696171208728) (lf 1044953873959813188) (lf 7010591510958326464662)) (node (lf 135804250415315) (lf 117659421818926) (lf 135804250415315) (lf 135804250415315))) (node (node (lf 7453250302387237781643) (lf 3440927) (lf 972891879123910736) (lf 7453250302387237781643)) (node (lf 18143888220177) (lf 954862082686738484) (lf 7969822183543728963604) (lf 18143888220177)) (node (lf 8389107765) (lf 105563585773596) (lf 8389107765) (lf 8389107765)) (node (lf 2056395) (lf 112163071557696) (lf 2056395) (lf 2056395))) (node (node (lf 18143082831881) (lf 3457357) (lf 1044917586049024008) (lf 18143082831881)) (node (lf 8633859947400709554314) (lf 139646433460291) (lf 127554489204768) (lf 8633859947400709554314)) (node (lf 1630279) (lf 918821190503039006) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 747682759421771784) (lf 1990851) (lf 1990851))) (node (node (lf 86321931657349) (lf 783715955024183312) (lf 666609712812425228) (lf 86321931657349)) (node (lf 11215908654132681343016) (lf 8264961079325340647440) (lf 1071984265669754916) (lf 11215908654132681343016)) (node (lf 16040648847) (lf 1144026463994478632) (lf 16040648847) (lf 16040648847)) (node (lf 140203773485231) (lf 747682760227078164) (lf 140203773485231) (lf 140203773485231)))) (node (node (node (lf 1006706695) (lf 3187075) (lf 138004279984176) (lf 1006706695)) (node (lf 119309428007049) (lf 89620801880094) (lf 7674638246268285353998) (lf 119309428007049)) (node (lf 35737953542169) (lf 139648178307096) (lf 1062977069367787600) (lf 35737953542169)) (node (lf 9076798001593970114710) (lf 864790092823658548) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 112710479093899) (lf 3457321) (lf 138004548878444) (lf 112710479093899)) (node (lf 1368227) (lf 1144014369366499382) (lf 1108013061615042580) (lf 1368227)) (node (lf 4228243487) (lf 963856090486456348) (lf 4228243487) (lf 4228243487)) (node (lf 14832803997) (lf 112158508154952) (lf 14832803997) (lf 14832803997))) (node (node (lf 82208726765350394861289480) (lf 3440987) (lf 1044925282630533128) (lf 82208726765350394861289480)) (node (lf 130304007577765) (lf 702640711539064848) (lf 891820483057057824) (lf 130304007577765)) (node (lf 48933703852101) (lf 123155906297886) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906676901) (lf 1071941932593037320) (lf 15906676901) (lf 15906676901))) (node (node (lf 1237015) (lf 83567380332568) (lf 828739301008474124) (lf 1237015)) (node (lf 12282405043) (lf 1143993478645612560) (lf 1044953871946547238) (lf 12282405043)) (node (lf 14027432081) (lf 7822230229749414133804) (lf 14027432081) (lf 14027432081)) (node (lf 8389566549) (lf 738675561106538518) (lf 8389566549) (lf 8389566549))))) (node (node (node (node (lf 155655) (lf 1144050111280365782) (lf 114359611818016) (lf 155655)) (node (lf 118209782161559) (lf 1143997876692082712) (lf 7231952416195958210572) (lf 118209782161559)) (node (lf 134702591025301) (lf 85772107743256) (lf 1062977067220303920) (lf 134702591025301)) (node (lf 134704470319301) (lf 116559775957036) (lf 134704470319301) (lf 134704470319301))) (node (node (lf 22541129293831) (lf 3244301) (lf 1130537659237564472) (lf 22541129293831)) (node (lf 103914386137229) (lf 810742501865848876) (lf 1108013061212389390) (lf 103914386137229)) (node (lf 1007677) (lf 954848888546983964) (lf 1007677) (lf 1007677)) (node (lf 5973286937) (lf 864791188845625398) (lf 5973286937) (lf 5973286937))) (node (node (lf 25839664226311) (lf 3277113) (lf 8707493781512778776584) (lf 25839664226311)) (node (lf 30239724216359) (lf 13691543628) (lf 9076545764274534137878) (lf 30239724216359)) (node (lf 106115557171377) (lf 6715398556030482104350) (lf 106115557171377) (lf 106115557171377)) (node (lf 6510288929) (lf 963882478765523020) (lf 6510288929) (lf 6510288929))) (node (node (lf 1204243) (lf 3342703) (lf 1044936277746974728) (lf 1204243)) (node (lf 91277957943850287122137102) (lf 774698303698042896) (lf 6789149506826970382372) (lf 91277957943850287122137102)) (node (lf 114912724082885) (lf 819754091852234792) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577781927) (lf 127553751842828) (lf 16577781927) (lf 16577781927)))) (node (node (node (lf 1335435) (lf 1693418338862694456) (lf 138004279885860) (lf 1335435)) (node (lf 48929945346069) (lf 954870333855924252) (lf 1062977064804384780) (lf 48929945346069)) (node (lf 93696104730989123407855638) (lf 7527046284777389129752) (lf 1062977067757174840) (lf 93696104730989123407855638)) (node (lf 9003002018649834291348) (lf 9371765740242601426990) (lf 9003002018649834291348) (lf 9003002018649834291348))) (node (node (lf 684626317392527492) (lf 3375385) (lf 936857584546742342) (lf 684626317392527492)) (node (lf 999903581552459918) (lf 95668450951214) (lf 6125057704176870785044) (lf 999903581552459918)) (node (lf 1466523) (lf 8264952078723155656732) (lf 1466523) (lf 1466523)) (node (lf 1827037) (lf 123157516910646) (lf 1827037) (lf 1827037))) (node (node (lf 10671480971) (lf 3162439) (lf 6493920521460625080328) (lf 10671480971)) (node (lf 31338833174537) (lf 14362001475) (lf 882795691481792544) (lf 31338833174537)) (node (lf 1613893) (lf 8264961087021922041886) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 1144037459111149664) (lf 1892581) (lf 1892581))) (node (node (lf 46732801155093) (lf 3506559) (lf 1044953869933281288) (lf 46732801155093)) (node (lf 1450033) (lf 9371720687753653223440) (lf 7305793448880598712356) (lf 1450033)) (node (lf 8707854109071898083468) (lf 954868679756480552) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13429720636300764741676) (lf 936833944174329870) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 9463472261) (lf 9408965512754617893054) (lf 1062940781927301158) (lf 9463472261)) (node (lf 84628054252200188107210772) (lf 819744752982736926) (lf 972855590743441422) (lf 84628054252200188107210772)) (node (lf 9076653869361651826838) (lf 963853888912949272) (lf 1108013064836268100) (lf 9076653869361651826838)) (node (lf 135804250415303) (lf 9371954891426951331886) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 24740957921293) (lf 3277089) (lf 1062963871671484496) (lf 24740957921293)) (node (lf 53328528777233) (lf 12080930868) (lf 7674728321559367811092) (lf 53328528777233)) (node (lf 12953559221) (lf 1008892084880998428) (lf 12953559221) (lf 12953559221)) (node (lf 6510321741) (lf 9371900858127027437632) (lf 6510321741) (lf 6510321741))) (node (node (lf 44532435656719) (lf 3375445) (lf 738665108095631368) (lf 44532435656719)) (node (lf 59926672416781) (lf 6641512492847125954576) (lf 936845484885409824) (lf 59926672416781)) (node (lf 12027736542807803314182) (lf 86869740683294) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852630117) (lf 828747552714588168) (lf 7852630117) (lf 7852630117))) (node (node (lf 117108257235077) (lf 878307490117713936) (lf 7674512144379207122956) (lf 117108257235077)) (node (lf 106114751783085) (lf 7527136352371890192400) (lf 7231916401692590342182) (lf 106114751783085)) (node (lf 1071978771065159822) (lf 117656066375720) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16040911023) (lf 1130511268542185492) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1543626759) (lf 3260675) (lf 1130534360165761072) (lf 1543626759)) (node (lf 972878684850667656) (lf 107213926793256) (lf 9076590795872761413646) (lf 972878684850667656)) (node (lf 3825639449) (lf 6641539521041959993372) (lf 9003074071839315427408) (lf 3825639449)) (node (lf 5973401685) (lf 12080185396) (lf 5973401685) (lf 5973401685))) (node (node (lf 112709673787525) (lf 3440943) (lf 138005085749364) (lf 112709673787525)) (node (lf 29140078370853) (lf 1008913531800387648) (lf 891795194289324054) (lf 29140078370853)) (node (lf 12953575599) (lf 9371954881531346681884) (lf 12953575599) (lf 12953575599)) (node (lf 6510338079) (lf 14227767368) (lf 6510338079) (lf 6510338079))) (node (node (lf 79724190736521) (lf 3375457) (lf 7231871349203642138632) (lf 79724190736521)) (node (lf 130303739076749) (lf 85771570872336) (lf 1062957271447273504) (lf 130303739076749)) (node (lf 12101460473106039095364) (lf 139648580960286) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 9003074085041038983332) (lf 698139315498287116) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 47832447000599) (lf 783709902542848024) (lf 127552744325132) (lf 47832447000599)) (node (lf 16308953267) (lf 116557896908816) (lf 1099005863568244774) (lf 16308953267)) (node (lf 5839167571) (lf 100067101294636) (lf 5839167571) (lf 5839167571)) (node (lf 134705544077493) (lf 882790749182656534) (lf 134705544077493) (lf 134705544077493))))) (node (node (node (node (lf 286739) (lf 1144050110474928310) (lf 129752774836256) (lf 286739)) (node (lf 118208171532423) (lf 107212853018652) (lf 7305793435686459179020) (lf 118208171532423)) (node (lf 9002857885867424759956) (lf 711652308840333336) (lf 9076870037741356564528) (lf 9002857885867424759956)) (node (lf 121510599237781) (lf 123156845821996) (lf 121510599237781) (lf 121510599237781))) (node (node (lf 22541666230281) (lf 3211535) (lf 936856485035114564) (lf 22541666230281)) (node (lf 990895282651873420) (lf 918841537910636588) (lf 7969669061156398088212) (lf 990895282651873420)) (node (lf 417835) (lf 6641602571436743295004) (lf 417835) (lf 417835)) (node (lf 123709622493337) (lf 8265006136212335362102) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 9961448974183116652550) (lf 3473723) (lf 6493893499862860808200) (lf 9961448974183116652550)) (node (lf 88859811120685952352403462) (lf 112163273277516) (lf 8707691947592964833302) (lf 88859811120685952352403462)) (node (lf 106115624304816) (lf 95668115193886) (lf 106115624304816) (lf 106115624304816)) (node (lf 123709890961617) (lf 13691224140) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 12013707411) (lf 3449251) (lf 1044942874816839688) (lf 12013707411)) (node (lf 97318524477583) (lf 79169669365776) (lf 8707610890496253411364) (lf 97318524477583)) (node (lf 121510062301381) (lf 1008905279020367912) (lf 121510062301381) (lf 121510062301381)) (node (lf 15638249700) (lf 1098963530625744908) (lf 15638249700) (lf 15638249700)))) (node (node (node (lf 7158066364012550996100) (lf 1007723) (lf 792724804284579878) (lf 7158066364012550996100)) (node (lf 31337759301641) (lf 10469531676) (lf 675618011578810382) (lf 31337759301641)) (node (lf 135802102669491) (lf 95667712540696) (lf 1044943978355015748) (lf 135802102669491)) (node (lf 65426915254295) (lf 918829986596061230) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 83572548509830) (lf 3375389) (lf 127556637646918) (lf 83572548509830)) (node (lf 35736342749213) (lf 1008901984982138926) (lf 7305649324896429572116) (lf 35736342749213)) (node (lf 2056347) (lf 7896026204447548293148) (lf 2056347) (lf 2056347)) (node (lf 1810587) (lf 139650191573046) (lf 1810587) (lf 1810587))) (node (node (lf 11745222791) (lf 3293511) (lf 7674512142180183867400) (lf 11745222791)) (node (lf 31339370061833) (lf 15033983072) (lf 1062939679260966944) (lf 31339370061833)) (node (lf 97926681115941660810297348) (lf 864777994706092062) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876131) (lf 1130481580922486792) (lf 1876131) (lf 1876131))) (node (node (lf 83418980840614172431630340) (lf 878285499884830736) (lf 9003074032256896827400) (lf 83418980840614172431630340)) (node (lf 35737416622121) (lf 810727102596153360) (lf 1044943976207532068) (lf 35737416622121)) (node (lf 14966988999) (lf 116553870278696) (lf 14966988999) (lf 14966988999)) (node (lf 130307833233580) (lf 138004279705614) (lf 130307833233580) (lf 130307833233580)))) (node (node (node (lf 10000375941) (lf 1040481) (lf 882802294390292528) (lf 10000375941)) (node (lf 101715094462613) (lf 86866250981406) (lf 6789140487533087719438) (lf 101715094462613)) (node (lf 31339772813337) (lf 112160387203096) (lf 9002947965552190685254) (lf 31339772813337)) (node (lf 118211661586583) (lf 7527091336166825705524) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 80999653353768227677749252) (lf 3309861) (lf 1107999867945271376) (lf 80999653353768227677749252)) (node (lf 53330676293657) (lf 1144013272338382900) (lf 1044943975133790228) (lf 53330676293657)) (node (lf 12685058205) (lf 112160655638556) (lf 12685058205) (lf 12685058205)) (node (lf 6241820701) (lf 1008911877969543232) (lf 6241820701) (lf 6241820701))) (node (node (lf 44531361882121) (lf 3539285) (lf 882780298318970888) (lf 44531361882121)) (node (lf 90673421238059478307651596) (lf 8264825971336519286800) (lf 1071953475719790624) (lf 90673421238059478307651596)) (node (lf 127008023044231) (lf 7896161313535881281566) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852564517) (lf 891797947497889800) (lf 7852564517) (lf 7852564517))) (node (node (lf 117110136348821) (lf 10939924496) (lf 9002677717688710758412) (lf 117110136348821)) (node (lf 864788446912544912) (lf 864770301614358544) (lf 9076590809066900946982) (lf 864788446912544912)) (node (lf 53331750395977) (lf 1144037459110920232) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986913395) (lf 972862741596012564) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 9597689991) (lf 3482023) (lf 1130511270958104632) (lf 9597689991)) (node (lf 221203) (lf 100066497314856) (lf 1044942875219492878) (lf 221203)) (node (lf 3825541145) (lf 7526983236581629083676) (lf 1108013066178445400) (lf 3825541145)) (node (lf 53332287348761) (lf 112162266251316) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 95118293049477) (lf 3211569) (lf 1099008061853302892) (lf 95118293049477)) (node (lf 88255274378863047984037892) (lf 105564056027200) (lf 1062931982679539734) (lf 88255274378863047984037892)) (node (lf 12819292319) (lf 783713199668396062) (lf 12819292319) (lf 12819292319)) (node (lf 15101321431) (lf 14362001480) (lf 15101321431) (lf 15101321431))) (node (node (lf 114908697059465) (lf 3162467) (lf 8707610875103090622472) (lf 114908697059465)) (node (lf 8707709976289488486540) (lf 6346391609265000529936) (lf 127556636950560) (lf 8707709976289488486540)) (node (lf 13758980235) (lf 864785690750451752) (lf 13758980235) (lf 13758980235)) (node (lf 7449927719) (lf 738675560435449868) (lf 7449927719) (lf 7449927719))) (node (node (lf 84022336846697872777953286) (lf 819738699561877528) (lf 6789140486433576091660) (lf 84022336846697872777953286)) (node (lf 64325255864341) (lf 1008885489690476560) (lf 7969822198936891752496) (lf 64325255864341)) (node (lf 8929188018558074372242) (lf 8265006130714777223212) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1103514964915290292) (lf 138004279771158) (lf 1103514964915290292) (lf 1103514964915290292))))) (node (node (node (node (lf 1204357) (lf 7986913337) (lf 138005084799008) (lf 1204357)) (node (lf 7896026205551489900690) (lf 810737553593761820) (lf 7969885229540465754124) (lf 7896026205551489900690)) (node (lf 1499191) (lf 810731499300388888) (lf 1044942878038065208) (lf 1499191)) (node (lf 134705007206597) (lf 139649520484396) (lf 134705007206597) (lf 134705007206597))) (node (node (lf 79790579942186610048679940) (lf 3408145) (lf 127556503429188) (lf 79790579942186610048679940)) (node (lf 86440483642843358226989070) (lf 11544059948) (lf 738671705165398036) (lf 86440483642843358226989070)) (node (lf 1548459) (lf 94568469331996) (lf 1548459) (lf 1548459)) (node (lf 123159866687640) (lf 12214403126) (lf 123159866687640) (lf 123159866687640))) (node (node (lf 9731956875) (lf 3408193) (lf 7969633025762309292040) (lf 9731956875)) (node (lf 1035923583015338118) (lf 963886881576763476) (lf 1044943975268007958) (lf 1035923583015338118)) (node (lf 565315) (lf 7822230222052832739358) (lf 565315) (lf 565315)) (node (lf 123709958095056) (lf 1008922873085821012) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 7748434236364146507923) (lf 3391869) (lf 1044943974328483848) (lf 7748434236364146507923)) (node (lf 131403384938639) (lf 79173159026704) (lf 1044931881579446308) (lf 131403384938639)) (node (lf 130306960629957) (lf 100060390408232) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449976939) (lf 747682759824424974) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 2483101701) (lf 8389566573) (lf 1130511269750145062) (lf 2483101701)) (node (lf 48930482233365) (lf 107212853706780) (lf 7969669057857863204878) (lf 48930482233365)) (node (lf 135802102669463) (lf 98966247473176) (lf 1044949475913236548) (lf 135802102669463)) (node (lf 103367511432038939215151126) (lf 8265060175009817395246) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 9597722763) (lf 3490077) (lf 1071965573368102982) (lf 9597722763)) (node (lf 53328528793625) (lf 1144009973803499566) (lf 1044926382947483668) (lf 53328528793625)) (node (lf 4362575917) (lf 864776895194464284) (lf 4362575917) (lf 4362575917)) (node (lf 1826971) (lf 105561438355520) (lf 1826971) (lf 1826971))) (node (node (lf 9346855575561) (lf 3457353) (lf 9002677715489687502856) (lf 9346855575561)) (node (lf 11745468587) (lf 1597564) (lf 792724797103849504) (lf 11745468587)) (node (lf 954875284410613892) (lf 8265006123018195828766) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1892515) (lf 1130485978969063432) (lf 1892515) (lf 1892515))) (node (node (lf 117108257235091) (lf 878288798419763216) (lf 6493893502061884063756) (lf 117108257235091)) (node (lf 26941055115281) (lf 810727106085814288) (lf 1044953871812329508) (lf 26941055115281)) (node (lf 16040681671) (lf 8322089000) (lf 16040681671) (lf 16040681671)) (node (lf 130307430383788) (lf 1130538755930636302) (lf 130307430383788) (lf 130307430383788)))) (node (node (node (lf 13221666949) (lf 1024065) (lf 936845489918836784) (lf 13221666949)) (node (lf 119309428007063) (lf 1008895937332641822) (lf 1044925283033186318) (lf 119309428007063)) (node (lf 4362543159) (lf 123155503644696) (lf 1062977068696698950) (lf 4362543159)) (node (lf 8191327264458147414166) (lf 9371765743541136310324) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 86321394720907) (lf 3227943) (lf 1062968269717995608) (lf 86321394720907)) (node (lf 87046201075363972919787536) (lf 1008906383028650038) (lf 1044953870738587668) (lf 87046201075363972919787536)) (node (lf 4362592303) (lf 954848891231698972) (lf 4362592303) (lf 4362592303)) (node (lf 15101305045) (lf 1144019866925105216) (lf 15101305045) (lf 15101305045))) (node (node (lf 26940249612297) (lf 3490135) (lf 127552475889672) (lf 26940249612297)) (node (lf 95119232770189) (lf 702640709391581200) (lf 972878680487821344) (lf 95119232770189)) (node (lf 40136939708425) (lf 8265105202209998159902) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241477) (lf 127553751810056) (lf 15638241477) (lf 15638241477))) (node (node (lf 7822230220957885309074) (lf 79173159247888) (lf 9076473701182937939980) (lf 7822230220957885309074)) (node (lf 105564995960976) (lf 963849490866438160) (lf 9076626837863919976486) (lf 105564995960976)) (node (lf 12396644407632368042000) (lf 7822203208151649861676) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16577880243) (lf 1062934734143586324) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 10134610055) (lf 3178761) (lf 1130517868027969592) (lf 10134610055)) (node (lf 1269899) (lf 116559171977256) (lf 1044943974731137038) (lf 1269899)) (node (lf 106115288719513) (lf 711654511353249820) (lf 1099008067020685420) (lf 106115288719513)) (node (lf 53332287332425) (lf 954862085371232308) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 6346382602072256233604) (lf 3424565) (lf 630578716770140168) (lf 6346382602072256233604)) (node (lf 125906229502117) (lf 112163272884296) (lf 7231862349700968775702) (lf 125906229502117)) (node (lf 17114325151) (lf 86866250760222) (lf 17114325151) (lf 17114325151)) (node (lf 1827031) (lf 123153624596552) (lf 1827031) (lf 1827031))) (node (node (lf 114910844559501) (lf 3178861) (lf 7674638242969750470664) (lf 114910844559501)) (node (lf 26941189316623) (lf 7084261372214724771856) (lf 1071971067906097184) (lf 26941189316623)) (node (lf 59928551710789) (lf 11543085096) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040927463) (lf 828747552983023628) (lf 16040927463) (lf 16040927463))) (node (node (lf 87421443301523) (lf 918841536568459288) (lf 1044925282898968588) (lf 87421443301523)) (node (lf 93091568025198314593337364) (lf 5829873772398985314328) (lf 7969885249331675054128) (lf 93091568025198314593337364)) (node (lf 64327135043605) (lf 11543314476) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523800631) (lf 90170355646496) (lf 8523800631) (lf 8523800631)))))) (node (node (node (node (node (lf 90117) (lf 140204310323415) (lf 107762541953056) (lf 90117)) (node (lf 118208171548823) (lf 13087473688) (lf 7674638245168773726220) (lf 118208171548823)) (node (lf 103916265447573) (lf 702645109585575960) (lf 1044953872617635888) (lf 103916265447573)) (node (lf 119311307530437) (lf 918828890305691692) (lf 119311307530437) (lf 119311307530437))) (node (node (lf 13356032135) (lf 3326217) (lf 1130533261190987832) (lf 13356032135)) (node (lf 85837127663781805736280084) (lf 139648916504616) (lf 9076770939857856561166) (lf 85837127663781805736280084)) (node (lf 105565532897432) (lf 819740897712603164) (lf 105565532897432) (lf 105565532897432)) (node (lf 6510288969) (lf 9371954894725486215220) (lf 6510288969) (lf 6510288969))) (node (node (lf 7527046286980976582788) (lf 3424567) (lf 7674476113383164837896) (lf 7527046286980976582788)) (node (lf 1026919682161262724) (lf 8322089027) (lf 9076536757075279380502) (lf 1026919682161262724)) (node (lf 4362477601) (lf 6420241643651337650206) (lf 4362477601) (lf 4362477601)) (node (lf 17114587295) (lf 116561923440716) (lf 17114587295) (lf 17114587295))) (node (node (lf 936845489248256140) (lf 3162479) (lf 7231952413996934955016) (lf 936845489248256140)) (node (lf 91277957943850287122169894) (lf 8264852992934283558928) (lf 135255500439584) (lf 91277957943850287122169894)) (node (lf 59928820162573) (lf 963865983540641832) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911047) (lf 936833944040112140) (lf 16040911047) (lf 16040911047)))) (node (node (node (lf 1335431) (lf 958521) (lf 891802896575283236) (lf 1335431)) (node (lf 18143619768341) (lf 918820090991370268) (lf 9002947933666353479692) (lf 18143619768341)) (node (lf 65424633159703) (lf 1008889885857480728) (lf 1044949475107930168) (lf 65424633159703)) (node (lf 9003002018649834406036) (lf 7896026214343152943150) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 79791760605869320014209028) (lf 3277077) (lf 1098986069473263684) (lf 79791760605869320014209028)) (node (lf 855771350710796430) (lf 1144008874291871788) (lf 127553281196052) (lf 855771350710796430)) (node (lf 1564827) (lf 810733699665920028) (lf 1564827) (lf 1564827)) (node (lf 1007711) (lf 8265096208204882935862) (lf 1007711) (lf 1007711))) (node (node (lf 10671497359) (lf 3260741) (lf 5534689829625983565832) (lf 10671497359)) (node (lf 22542605918217) (lf 116561319788628) (lf 747687700647411744) (lf 22542605918217)) (node (lf 1630403) (lf 7084369466302363254814) (lf 1630403) (lf 1630403)) (node (lf 876647) (lf 139652339056726) (lf 876647) (lf 876647))) (node (node (lf 46731190509587) (lf 3539325) (lf 8707800026287440527368) (lf 46731190509587)) (node (lf 8781505959783715651726) (lf 7527046280379342618640) (lf 8707691955289546227748) (lf 8781505959783715651726)) (node (lf 8707800064226900869260) (lf 1144014369366392872) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941613) (lf 1130511268139532302) (lf 1941613) (lf 1941613)))) (node (node (node (lf 2483200005) (lf 1148555360443678910) (lf 1130522264866586662) (lf 2483200005)) (node (lf 48930482233353) (lf 783715955963707422) (lf 828740400520101902) (lf 48930482233353)) (node (lf 9076653869361651925158) (lf 8265006119719660945432) (lf 8707836088069808390212) (lf 9076653869361651925158)) (node (lf 119311441748119) (lf 9371909855430677545006) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 1155085) (lf 3473695) (lf 1130522267685158992) (lf 1155085)) (node (lf 35736342732825) (lf 963869287243235380) (lf 1044936278552281108) (lf 35736342732825)) (node (lf 4094009373) (lf 9371810766343270563868) (lf 4094009373) (lf 4094009373)) (node (lf 1663131) (lf 8265096213702441074752) (lf 1663131) (lf 1663131))) (node (node (lf 26939175854089) (lf 3539277) (lf 8707538817509052563464) (lf 26939175854089)) (node (lf 1417261) (lf 5756068777307456864272) (lf 828759092217905184) (lf 1417261)) (node (lf 56630687899719) (lf 963857187447832606) (lf 56630687899719) (lf 56630687899719)) (node (lf 1990819) (lf 1130494775062216712) (lf 1990819) (lf 1990819))) (node (node (lf 99516339658901) (lf 810737552788455440) (lf 6051198665889813790732) (lf 99516339658901)) (node (lf 11215841098488869093392) (lf 100065222246416) (lf 1099005863434027044) (lf 11215841098488869093392)) (node (lf 1071978771065159878) (lf 14227767336) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16040943791) (lf 792718756500865044) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 1543577607) (lf 3195139) (lf 1062946279485440048) (lf 1543577607)) (node (lf 828746454143238280) (lf 86869740642334) (lf 7969786151448175050766) (lf 828746454143238280)) (node (lf 4362543157) (lf 711654505716105244) (lf 1071984268622544976) (lf 4362543157)) (node (lf 1777753) (lf 918833285130944564) (lf 1777753) (lf 1777753))) (node (node (lf 112711552835723) (lf 3375405) (lf 130857454231662) (lf 112711552835723)) (node (lf 1400995) (lf 918841539252813888) (lf 738672804677025814) (lf 1400995)) (node (lf 8523341871) (lf 9371909845535072895004) (lf 8523341871) (lf 8523341871)) (node (lf 14832738461) (lf 1144026463994478664) (lf 14832738461) (lf 14832738461))) (node (node (lf 82209907356971112272592904) (lf 3473755) (lf 8707601867903835865096) (lf 82209907356971112272592904)) (node (lf 103915728511117) (lf 7526974222785304559632) (lf 936856480001851424) (lf 103915728511117)) (node (lf 44535120437257) (lf 1008893186271871006) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547845) (lf 1130537656016338952) (lf 16443547845) (lf 16443547845))) (node (node (lf 47830433718291) (lf 107212584583192) (lf 882782497342226444) (lf 47830433718291)) (node (lf 12148170899) (lf 112159850332176) (lf 8781623047872106397734) (lf 12148170899)) (node (lf 15101206673) (lf 7896017206044386557996) (lf 15101206673) (lf 15101206673)) (node (lf 8389566517) (lf 747682760361295894) (lf 8389566517) (lf 8389566517))))) (node (node (node (node (lf 548871) (lf 1144050111280365750) (lf 118757658394656) (lf 548871)) (node (lf 100615985488019) (lf 711654507528044572) (lf 7674674273965792755724) (lf 100615985488019)) (node (lf 134702322458773) (lf 711652306692849688) (lf 1099005864239333424) (lf 134702322458773)) (node (lf 117112149942421) (lf 954857687324721196) (lf 117112149942421) (lf 117112149942421))) (node (node (lf 40133315338247) (lf 3260685) (lf 1130538758749208632) (lf 40133315338247)) (node (lf 846763051944411276) (lf 819749701120606252) (lf 675621310113693716) (lf 846763051944411276)) (node (lf 516147) (lf 1008892084880736284) (lf 516147) (lf 516147)) (node (lf 123709622509781) (lf 7527136373262611120182) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 25840603766799) (lf 3359035) (lf 9002641686692668473352) (lf 25840603766799)) (node (lf 56628540203047) (lf 13690830915) (lf 7969786155846221561878) (lf 56628540203047)) (node (lf 869299194305118384) (lf 7084333437505344225310) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6510223393) (lf 123158993305676) (lf 6510223393) (lf 6510223393))) (node (node (lf 1543675923) (lf 3482023) (lf 8707691939896383438856) (lf 1543675923)) (node (lf 91277957943849737030778894) (lf 783705503087001616) (lf 7305658340891777351716) (lf 91277957943849737030778894)) (node (lf 114912724082829) (lf 864790088797028392) (lf 114912724082829) (lf 114912724082829)) (node (lf 15503777959) (lf 138004279689228) (lf 15503777959) (lf 15503777959)))) (node (node (node (lf 1597579) (lf 1024123) (lf 1062939682415673380) (lf 1597579)) (node (lf 18143619768329) (lf 963856087936163868) (lf 1099005861823414284) (lf 18143619768329)) (node (lf 93696104703966975552176150) (lf 7895981166252251250712) (lf 1099005864776204344) (lf 93696104703966975552176150)) (node (lf 1761367) (lf 864786790799114286) (lf 1761367) (lf 1761367))) (node (node (lf 684626317392527492) (lf 3408153) (lf 1130517868967493702) (lf 684626317392527492)) (node (lf 8191210140077751713934) (lf 918829992434565166) (lf 6493992585651732906004) (lf 8191210140077751713934)) (node (lf 2056371) (lf 98966515908636) (lf 2056371) (lf 2056371)) (node (lf 1810643) (lf 1008906380411404342) (lf 1810643) (lf 1810643))) (node (node (lf 11745222795) (lf 3211591) (lf 6789068426640514777096) (lf 11745222795)) (node (lf 31339370061861) (lf 1144031961552699459) (lf 891802890870751264) (lf 31339370061861)) (node (lf 46734412161093) (lf 100066161770526) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925349) (lf 17046683772) (lf 1925349) (lf 1925349))) (node (node (lf 46732801187861) (lf 107212852977692) (lf 1062977064535949320) (lf 46732801187861)) (node (lf 26941189365801) (lf 7084333429808762830864) (lf 7969876235535350530084) (lf 26941189365801)) (node (lf 14027415751) (lf 1008911876090232872) (lf 14027415751) (lf 14027415751)) (node (lf 130307900154029) (lf 972862741193359374) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 10000343173) (lf 1040509) (lf 1071947981182058534) (lf 10000343173)) (node (lf 84628054252200188107210760) (lf 819741998096760862) (lf 127552878542862) (lf 84628054252200188107210760)) (node (lf 9076653868811560468630) (lf 10201137176) (lf 9003074065242245660740) (lf 9076653868811560468630)) (node (lf 119311441649815) (lf 11677958190) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 42333143965709) (lf 3178789) (lf 1071971070926241872) (lf 42333143965709)) (node (lf 53330676293661) (lf 13087703092) (lf 1044942875622146068) (lf 53330676293661)) (node (lf 12953559213) (lf 10469572636) (lf 12953559213) (lf 12953559213)) (node (lf 6510321693) (lf 117660629778496) (lf 6510321693) (lf 6510321693))) (node (node (lf 44533509398543) (lf 3391829) (lf 747672307484590088) (lf 44533509398543)) (node (lf 59926403915789) (lf 7084234350616960499728) (lf 972874282441244704) (lf 59926403915789)) (node (lf 98531217821732469624815622) (lf 1144001175227007006) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693637) (lf 1130504670667014152) (lf 7315693637) (lf 7315693637))) (node (node (lf 117110136316053) (lf 79169669586960) (lf 7969660049559096819724) (lf 117110136316053)) (node (lf 97318524526737) (lf 7822284257551779889168) (lf 1044931881713664038) (lf 97318524526737)) (node (lf 1071978771065127054) (lf 1144031961552699432) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 17114718383) (lf 891797948303196180) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 2617368583) (lf 3293443) (lf 1098975076504469552) (lf 2617368583)) (node (lf 972878684850651272) (lf 95668450738216) (lf 7305793436785970806798) (lf 972878684850651272)) (node (lf 35737953443865) (lf 6715326497336932417564) (lf 1062977069904658520) (lf 35737953443865)) (node (lf 48934106603545) (lf 98964368588852) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 95118293082253) (lf 3457327) (lf 135255500742774) (lf 95118293082253)) (node (lf 29140078338053) (lf 12886237248) (lf 936831191234117654) (lf 29140078338053)) (node (lf 12953575583) (lf 10469998620) (lf 12953575583) (lf 12953575583)) (node (lf 8523604055) (lf 116556554731592) (lf 8523604055) (lf 8523604055))) (node (node (lf 97316511015053) (lf 3408225) (lf 7674593206973476683784) (lf 97316511015053)) (node (lf 6936768500368374268044) (lf 702640715028725776) (lf 1098986069003108384) (lf 6936768500368374268044)) (node (lf 99135164195684672269221896) (lf 1144001175227432990) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892455) (lf 1130484879725854732) (lf 1892455) (lf 1892455))) (node (node (lf 47832446984211) (lf 810737553325326360) (lf 1062926485121400844) (lf 47832446984211)) (node (lf 8929043885775664726162) (lf 954842294161932304) (lf 1108013062823002150) (lf 8929043885775664726162)) (node (lf 14430150867) (lf 819749698503360556) (lf 14430150867) (lf 14430150867)) (node (lf 134706416615636) (lf 1130512368188047382) (lf 134706416615636) (lf 134706416615636))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9372058511608756486326) (lf 130852286480416) (lf 77978150488493595035746308)) (node (lf 118209782210711) (lf 774708756574732316) (lf 1044942875085275148) (lf 118209782210711)) (node (lf 9002839869819446395028) (lf 8264852997332330070040) (lf 9076897059339120836656) (lf 9002839869819446395028)) (node (lf 134704738771141) (lf 1008900882853265452) (lf 134704738771141) (lf 134704738771141))) (node (node (lf 40133852274697) (lf 3244303) (lf 1130517868833275972) (lf 40133852274697)) (node (lf 8117414155484147122316) (lf 954857684640227372) (lf 1044917586854330388) (lf 8117414155484147122316)) (node (lf 94905178124558540946620442) (lf 774704902646890524) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 123159866687700) (lf 105565330604086) (lf 123159866687700) (lf 123159866687700))) (node (node (lf 9961448981879765196806) (lf 3506491) (lf 6789041405042750504968) (lf 9961448981879765196806)) (node (lf 100617059360903) (lf 1144026463994478659) (lf 9076626829067826954262) (lf 100617059360903)) (node (lf 106115624272048) (lf 783713204902936606) (lf 106115624272048) (lf 106115624272048)) (node (lf 1013431976714764496) (lf 139651667968076) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 14161191059) (lf 3187075) (lf 8707745983091911983112) (lf 14161191059)) (node (lf 131403519221927) (lf 954842291477217296) (lf 9002758795676143108132) (lf 131403519221927)) (node (lf 130306155323589) (lf 12080021544) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638249700) (lf 698140415144149006) (lf 15638249700) (lf 15638249700)))) (node (node (node (lf 1089541) (lf 2089211) (lf 828753601303609382) (lf 1089541)) (node (lf 48929945346057) (lf 13087506460) (lf 6051207674188580175886) (lf 48929945346057)) (node (lf 135802505339063) (lf 7084360455804573614104) (lf 8707755023276515573828) (lf 135802505339063)) (node (lf 65426780905495) (lf 954858784151896110) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 83572548509828) (lf 3391773) (lf 138004280164422) (lf 83572548509828)) (node (lf 53328528793629) (lf 11678277678) (lf 7969732111551181389844) (lf 53328528793629)) (node (lf 9224227824150015983770) (lf 8264961085922410414108) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827027) (lf 1144014369366966326) (lf 1827027) (lf 1827027))) (node (node (lf 11745353871) (lf 3342663) (lf 7969660047360073564168) (lf 11745353871)) (node (lf 10920724719606218145800) (lf 123156242071648) (lf 1071946878649925664) (lf 10920724719606218145800)) (node (lf 97926681115943859833552900) (lf 7527136360068471586846) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925351) (lf 698139315229851656) (lf 1925351) (lf 1925351))) (node (node (lf 83418980840616371656237060) (lf 702640711203520528) (lf 9076897037348888281096) (lf 83418980840616371656237060)) (node (lf 26941189333009) (lf 7822230214356251344912) (lf 8707755005684329529380) (lf 26941189333009)) (node (lf 16040730823) (lf 117653516124200) (lf 16040730823) (lf 16040730823)) (node (lf 1067481769849749676) (lf 1062934733740933134) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 11074117765) (lf 1040449) (lf 1130511270421233712) (lf 11074117765)) (node (lf 119307280507029) (lf 918821190502998046) (lf 7231862345302922264590) (lf 119307280507029)) (node (lf 3825655861) (lf 7896161310237346398232) (lf 9076734941847163109446) (lf 3825655861)) (node (lf 135804116164759) (lf 8264961099116549947444) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 81000833945388945089052676) (lf 3326245) (lf 1130538760359821392) (lf 81000833945388945089052676)) (node (lf 53330676293649) (lf 1144013269854871604) (lf 9076689878363098628116) (lf 53330676293649)) (node (lf 12684992669) (lf 918820094212669468) (lf 12684992669) (lf 12684992669)) (node (lf 8389369933) (lf 9371954901322555981888) (lf 8389369933) (lf 8389369933))) (node (node (lf 26940249612301) (lf 3359063) (lf 891787497707929608) (lf 26940249612301)) (node (lf 97318390292645) (lf 83572547584016) (lf 1098975073886666784) (lf 97318390292645)) (node (lf 1035945575395639430) (lf 8265096195010743402526) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6778560549) (lf 1130512367248523272) (lf 6778560549) (lf 6778560549))) (node (node (lf 117110136283269) (lf 9664225296) (lf 6051207673089068548108) (lf 117110136283269)) (node (lf 105564995961004) (lf 9371810759746200797200) (lf 7231952430489609371686) (lf 105564995961004)) (node (lf 44535388905489) (lf 1015848) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577896691) (lf 1130522263658627092) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 10134560903) (lf 3514795) (lf 891813891691561016) (lf 10134560903)) (node (lf 1286299) (lf 107215269134376) (lf 8707745986390446866446) (lf 1286299)) (node (lf 94298575369917379513745432) (lf 7822131141761518780444) (lf 9003074076237361938520) (lf 94298575369917379513745432)) (node (lf 5973401673) (lf 7896161325630509187124) (lf 5973401673) (lf 5973401673))) (node (node (lf 112710479093893) (lf 3244337) (lf 1130538762775740532) (lf 112710479093893)) (node (lf 88255274414891845003001860) (lf 105561438314560) (lf 1107967979624333334) (lf 88255274414891845003001860)) (node (lf 17114325175) (lf 810734797835272222) (lf 17114325175) (lf 17114325175)) (node (lf 1843423) (lf 117656066375752) (lf 1843423) (lf 1843423))) (node (node (lf 114910844559503) (lf 3195235) (lf 9002758780282980319240) (lf 114910844559503)) (node (lf 8707709974640019669132) (lf 6420178585559972954128) (lf 1107994367903711264) (lf 8707709974640019669132)) (node (lf 1663115) (lf 94562832187432) (lf 1663115) (lf 1663115)) (node (lf 7986798663) (lf 747682759690207244) (lf 7986798663) (lf 7986798663))) (node (node (lf 84023517546408279848181778) (lf 83567716098072) (lf 7231862344203410636812) (lf 84023517546408279848181778)) (node (lf 64324987297813) (lf 9371954874934276915216) (lf 1044936280431329328) (lf 64324987297813)) (node (lf 1744981) (lf 105564659515436) (lf 1744981) (lf 1744981)) (node (lf 134705476960436) (lf 1062934734277804054) (lf 134705476960436) (lf 134705476960436))))) (node (node (node (node (lf 1335429) (lf 974937) (lf 747687708499165220) (lf 1335429)) (node (lf 7896026202252887867526) (lf 819744752848519196) (lf 1044943974596919308) (lf 7896026202252887867526)) (node (lf 31339772698647) (lf 819738698689347608) (lf 8707746009480191049784) (lf 31339772698647)) (node (lf 121510330671253) (lf 98967723868206) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 79791760533807327459983364) (lf 3457297) (lf 138004280148036) (lf 79791760533807327459983364)) (node (lf 86441664369572614550798358) (lf 11543273516) (lf 792714901499150356) (lf 86441664369572614550798358)) (node (lf 1548443) (lf 9371720694350722990108) (lf 1548443) (lf 1548443)) (node (lf 123159866671256) (lf 1144014369366540342) (lf 123159866671256) (lf 123159866671256))) (node (node (lf 87420906365063) (lf 3547567) (lf 1044913188002447368) (lf 87420906365063)) (node (lf 1035927981061849222) (lf 1008922877850550356) (lf 1044949472826228758) (lf 1035927981061849222)) (node (lf 581699) (lf 8264952079822667284510) (lf 581699) (lf 581699)) (node (lf 123709958062288) (lf 14228095060) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 1220629) (lf 3416479) (lf 8707754990291166740488) (lf 1220629)) (node (lf 131404458745999) (lf 1143993478645350416) (lf 9002803831672416895012) (lf 131404458745999)) (node (lf 121509793800333) (lf 963870381587218472) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040960235) (lf 792718756098211854) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 4630585349) (lf 114852565098911132447113276) (lf 891803996086911014) (lf 4630585349)) (node (lf 31337759285257) (lf 1144000075715338268) (lf 9076473702282449567758) (lf 31337759285257)) (node (lf 135801968418967) (lf 7084369463003828371480) (lf 8707800059272789360708) (lf 135801968418967)) (node (lf 103367511405016791359471638) (lf 112161863598126) (lf 103367511405016791359471638) (lf 103367511405016791359471638))) (node (node (lf 13624254603) (lf 3522845) (lf 1130534361642156102) (lf 13624254603)) (node (lf 35736342749201) (lf 819754099167117364) (lf 6789194534027151147028) (lf 35736342749201)) (node (lf 4362575901) (lf 7527136358968959959068) (lf 4362575901) (lf 4362575901)) (node (lf 1728715) (lf 1144019866924679232) (lf 1728715) (lf 1728715))) (node (node (lf 18143082831885) (lf 3375437) (lf 675614713043927048) (lf 18143082831885)) (node (lf 11611234443) (lf 17046986878) (lf 828753594659684384) (lf 11611234443)) (node (lf 1026932878448541828) (lf 105563719991326) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990891) (lf 85221278220296) (lf 1990891) (lf 1990891))) (node (node (lf 99516339626131) (lf 89619861667856) (lf 7674485122781442850828) (lf 99516339626131)) (node (lf 35737416605713) (lf 9371756716550672252944) (lf 9002983975657512042532) (lf 35737416605713)) (node (lf 13624729743) (lf 139646433034280) (lf 13624729743) (lf 13624729743)) (node (lf 1957999) (lf 698140415546802196) (lf 1957999) (lf 1957999)))) (node (node (node (lf 13221798021) (lf 8389402689) (lf 972874286937866288) (lf 13221798021)) (node (lf 101715094446217) (lf 10940039198) (lf 9002749776382260445198) (lf 101715094446217)) (node (lf 31339772715033) (lf 1008889887736987672) (lf 1099005865715728454) (lf 31339772715033)) (node (lf 9076798002144061571222) (lf 7822284277342989189172) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 95117487743115) (lf 3260711) (lf 1130537661385048152) (lf 95117487743115)) (node (lf 303139) (lf 12215148598) (lf 9002983966861419020308) (lf 303139)) (node (lf 4362592287) (lf 9371900838335818137628) (lf 4362592287) (lf 4362592287)) (node (lf 15101305037) (lf 954875276826345544) (lf 15101305037) (lf 15101305037))) (node (node (lf 44532435656713) (lf 3539287) (lf 1062924286098145288) (lf 44532435656713)) (node (lf 130303739125925) (lf 6346382602065745772560) (lf 127555697311776) (lf 130303739125925)) (node (lf 48933703852103) (lf 117658348077086) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638241445) (lf 138004279656456) (lf 15638241445) (lf 15638241445))) (node (node (lf 7822230218758660702340) (lf 1143993478645571600) (lf 738667307118886924) (lf 7822230218758660702340)) (node (lf 105564995944592) (lf 1008885487811231760) (lf 1044942876830105638) (lf 105564995944592)) (node (lf 1513254010118275088) (lf 8264925065921484406828) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 16309182643) (lf 1071941933398343700) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 11208351879) (lf 3211529) (lf 1130522266074546232) (lf 11208351879)) (node (lf 1286173) (lf 117658683621416) (lf 9076689875064563744782) (lf 1286173)) (node (lf 106115288703129) (lf 9371657643955939688476) (lf 1108015266275442796) (lf 106115288703129)) (node (lf 53332287332377) (lf 9371900851529957670964) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 7526974222789667537028) (lf 3506485) (lf 6124949611188743929864) (lf 7526974222789667537028)) (node (lf 125906229436549) (lf 116553870278723) (lf 7305649325995941199894) (lf 125906229436549)) (node (lf 1581121) (lf 963857187447570462) (lf 1581121) (lf 1581121)) (node (lf 17114587351) (lf 1144037459110920264) (lf 17114587351) (lf 17114587351))) (node (node (lf 114910844559497) (lf 3195245) (lf 7969786148149640167432) (lf 114910844559497)) (node (lf 61026184060967) (lf 711647910793822224) (lf 127557845057568) (lf 61026184060967)) (node (lf 42336231399437) (lf 819750793317302312) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577798375) (lf 882790748511567884) (lf 16577798375) (lf 16577798375))) (node (node (lf 100615582834835) (lf 954846689523949592) (lf 8707601870102859120652) (lf 100615582834835)) (node (lf 93091568025198314593222676) (lf 702645107438092312) (lf 1044943977012838448) (lf 93091568025198314593222676)) (node (lf 102762974726248130400632900) (lf 94566322077740) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986667575) (lf 91269867290656) (lf 7986667575) (lf 7986667575)))))) (node (node (node (node (node (lf 155653) (lf 140204310323383) (lf 108862053597216) (lf 155653)) (node (lf 100615582834823) (lf 89620399226904) (lf 8707655913298387664908) (lf 100615582834823)) (node (lf 101716973625493) (lf 7895909108658213191704) (lf 9002983982254581809200) (lf 101716973625493)) (node (lf 134704738771155) (lf 9371864818334892130348) (lf 134704738771155) (lf 134704738771155))) (node (node (lf 1122313) (lf 3178765) (lf 1071957876786708536) (lf 1122313)) (node (lf 85837127663781805736280076) (lf 783720904101576748) (lf 1062977064938602510) (lf 85837127663781805736280076)) (node (lf 105565532881048) (lf 864776894657396764) (lf 105565532881048) (lf 105565532881048)) (node (lf 53332287234073) (lf 12080611380) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 1171471) (lf 3473719) (lf 7969624018563054534664) (lf 1171471)) (node (lf 8412526040113556504708) (lf 139646433034307) (lf 8707610882799672016918) (lf 8412526040113556504708)) (node (lf 96716463925156082222497824) (lf 7527046288075924013086) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1843297) (lf 954875279510765644) (lf 1843297) (lf 1843297))) (node (node (lf 936845489248256136) (lf 3285391) (lf 7674674271766769500168) (lf 936845489248256136)) (node (lf 91277957880799342247591950) (lf 86871082516496) (lf 1099008059235991584) (lf 91277957880799342247591950)) (node (lf 59928551661581) (lf 1008901980485435432) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911015) (lf 972862741059141644) (lf 16040911015) (lf 16040911015)))) (node (node (node (lf 1597575) (lf 7852466233) (lf 1130512369127571492) (lf 1597575)) (node (lf 13745439023113) (lf 918841536836894748) (lf 1044953870201716748) (lf 13745439023113)) (node (lf 93694038668630720082395158) (lf 10200875032) (lf 8707800052675719594040) (lf 93694038668630720082395158)) (node (lf 9002984002601856041108) (lf 8264961095818015064110) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 84122371432583) (lf 3162391) (lf 1130537660042870852) (lf 84122371432583)) (node (lf 999886538786652302) (lf 810743601377476654) (lf 1062930883167911956) (lf 999886538786652302)) (node (lf 2056383) (lf 7527082315773431414812) (lf 2056383) (lf 2056383)) (node (lf 1007699) (lf 116560447045686) (lf 1007699) (lf 1007699))) (node (node (lf 11745239183) (lf 3293509) (lf 666607513789169672) (lf 11745239183)) (node (lf 31339370061863) (lf 1144030862041055299) (lf 792723697592205344) (lf 31339370061863)) (node (lf 1663171) (lf 819741998432305182) (lf 1663171) (lf 1663171)) (node (lf 843811) (lf 15033401440) (lf 843811) (lf 843811))) (node (node (lf 29139004497941) (lf 3383707) (lf 9002947931467330224136) (lf 29139004497941)) (node (lf 8781505959783715618958) (lf 7895981161854204739600) (lf 9002839860469435924516) (lf 8781505959783715618958)) (node (lf 8707854109071898132620) (lf 105557948629032) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68726792233005) (lf 891797947900542990) (lf 68726792233005) (lf 68726792233005)))) (node (node (node (lf 4630683653) (lf 1148555360443547838) (lf 127554490163238) (lf 4630683653)) (node (lf 48932092911641) (lf 810737553727979550) (lf 891790796242812942) (lf 48932092911641)) (node (lf 9076653869361651925142) (lf 105563317338136) (lf 1062977068562481220) (lf 9076653869361651925142)) (node (lf 122610110881991) (lf 123156980039726) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 24740957888523) (lf 3490079) (lf 127557308735568) (lf 24740957888523)) (node (lf 53328528777241) (lf 963869282075697204) (lf 9002839851673342902292) (lf 53328528777241)) (node (lf 8389107757) (lf 918820090991411228) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956932425629850) (lf 116561118134336) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 44531361898505) (lf 3178833) (lf 9002686722688942260232) (lf 44531361898505)) (node (lf 26941055082509) (lf 5829855753602429288464) (lf 882802288551657504) (lf 26941055082509)) (node (lf 47833655336967) (lf 1008893184392626206) (lf 47833655336967) (lf 47833655336967)) (node (lf 8929278100447367282850) (lf 792718755695558664) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 117108525703317) (lf 819744752043212816) (lf 7231790286609372577804) (lf 117108525703317)) (node (lf 11215908654132681310224) (lf 9371765723749927010320) (lf 1108013062688784420) (lf 11215908654132681310224)) (node (lf 999913480043151502) (lf 116556554731560) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 17114718439) (lf 828747553519894548) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 2617319431) (lf 3219847) (lf 1130533260654116912) (lf 2617319431)) (node (lf 972861642219094152) (lf 1144001175226966046) (lf 8707655914397899292686) (lf 972861642219094152)) (node (lf 31339638497305) (lf 6346391615862070296604) (lf 1099005866386817104) (lf 31339638497305)) (node (lf 53332287348821) (lf 954862082686779444) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 86321394720901) (lf 3457325) (lf 138004683096174) (lf 86321394720901)) (node (lf 1466531) (lf 954870336271843392) (lf 747680004065984534) (lf 1466531)) (node (lf 8523341855) (lf 123155772080156) (lf 8523341855) (lf 8523341855)) (node (lf 1826911) (lf 963886874261880904) (lf 1826911) (lf 1826911))) (node (node (lf 82209907429036952849072140) (lf 3539291) (lf 9002749773083725561864) (lf 82209907429036952849072140)) (node (lf 130304007577741) (lf 7822122127965194256400) (lf 972885277557686304) (lf 130304007577741)) (node (lf 48933166948361) (lf 9371954882630858309662) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547813) (lf 1130538755527983112) (lf 16443547813) (lf 16443547813))) (node (node (lf 30238650343447) (lf 774708756306296856) (lf 936825693675978764) (lf 30238650343447)) (node (lf 16308936883) (lf 9371864802941729341456) (lf 9002983976757023670310) (lf 16308936883)) (node (lf 123709085556881) (lf 8264952087519248678956) (lf 123709085556881) (lf 123709085556881)) (node (lf 7852433461) (lf 792718756635082774) (lf 7852433461) (lf 7852433461))))) (node (node (node (node (lf 155659) (lf 1144050111280234678) (lf 15570526240) (lf 155659)) (node (lf 118208171532435) (lf 878288799225069596) (lf 1044936278015410188) (lf 118208171532435)) (node (lf 6936804533563976614036) (lf 6420178589958019465240) (lf 1108013063494090800) (lf 6936804533563976614036)) (node (lf 134704470319253) (lf 117659287601196) (lf 134704470319253) (lf 134704470319253))) (node (node (lf 40133852209159) (lf 3293453) (lf 891820488761327684) (lf 40133852209159)) (node (lf 990878240020267148) (lf 918828887084204067) (lf 6051207677487115059220) (lf 990878240020267148)) (node (lf 516139) (lf 10469310492) (lf 516139) (lf 516139)) (node (lf 119311441764505) (lf 7822284278442500816950) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 81604190059559036492267526) (lf 3391803) (lf 9076428662987640897544) (lf 81604190059559036492267526)) (node (lf 88859811084653856798556166) (lf 13691805772) (lf 9076590800270807924758) (lf 88859811084653856798556166)) (node (lf 869299194305118384) (lf 783713201413275678) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 106389051217826615441096736) (lf 1008918475039309900) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 82814444134824463330082835) (lf 3252619) (lf 9002839845076273135624) (lf 82814444134824463330082835)) (node (lf 97318524510351) (lf 819734300642836496) (lf 7969741127546529169444) (lf 97318524510351)) (node (lf 130305886871749) (lf 98960878764072) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638249700) (lf 1062934733606715404) (lf 15638249700) (lf 15638249700)))) (node (node (node (lf 1335443) (lf 1040507) (lf 1071946881670430756) (lf 1335443)) (node (lf 31338296188951) (lf 1008913529384468508) (lf 9003074034455920082956) (lf 31338296188951)) (node (lf 93696104730989123407757334) (lf 94568200896536) (lf 1108013064030961720) (lf 93696104730989123407757334)) (node (lf 65426915254343) (lf 8265006131814288850990) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 79174032212100) (lf 3424537) (lf 972886381565771846) (lf 79174032212100)) (node (lf 18144022470681) (lf 954870335063883822) (lf 6789140490831622602772) (lf 18144022470681)) (node (lf 1400987) (lf 810733703155580956) (lf 1400987) (lf 1400987)) (node (lf 1810635) (lf 9371954895824997842998) (lf 1810635) (lf 1810635))) (node (node (lf 96217938911367) (lf 3227975) (lf 7231790284410349322248) (lf 96217938911367)) (node (lf 26940786647049) (lf 15033720928) (lf 972867685371379744) (lf 26940786647049)) (node (lf 97926090784102505085681668) (lf 819742001921966110) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990885) (lf 698134917183275016) (lf 1990885) (lf 1990885))) (node (node (lf 83418980732527781374738436) (lf 734170311808974864) (lf 1099005861554978824) (lf 83418980732527781374738436)) (node (lf 35737416622125) (lf 7822203192758487072784) (lf 1044942876695887908) (lf 35737416622125)) (node (lf 16040730827) (lf 12885426216) (lf 16040730827) (lf 16040730827)) (node (lf 130307497500845) (lf 1130522263255973902) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 11074084997) (lf 8523849825) (lf 1130538757541249062) (lf 11074084997)) (node (lf 84628054252200188107194376) (lf 878307491057238046) (lf 1062927584633028622) (lf 84628054252200188107194376)) (node (lf 1515577) (lf 83571205799960) (lf 1044949476047454278) (lf 1515577)) (node (lf 135804250415255) (lf 139649654702126) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 42334217707533) (lf 3195173) (lf 1098992668690514000) (lf 42334217707533)) (node (lf 35736342700049) (lf 98966986260532) (lf 7674737328758622568468) (lf 35736342700049)) (node (lf 12953559197) (lf 7822338307344378200092) (lf 12953559197) (lf 12953559197)) (node (lf 6241820749) (lf 9371909865326282195008) (lf 6241820749) (lf 6241820749))) (node (node (lf 18143082815497) (lf 3424597) (lf 792708304429383688) (lf 18143082815497)) (node (lf 90671650296583557193433100) (lf 684626313029550096) (lf 127555160375328) (lf 90671650296583557193433100)) (node (lf 15503909063) (lf 112160789856286) (lf 15503909063) (lf 15503909063)) (node (lf 7315693605) (lf 882790748243132424) (lf 7315693605) (lf 7315693605))) (node (node (lf 99516339626117) (lf 918813493921603600) (lf 1044916486805815308) (lf 99516339626117)) (node (lf 106114751783057) (lf 8265006115321614434320) (lf 8707655927592038826022) (lf 106114751783057)) (node (lf 1071978770662473870) (lf 15033172008) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1144045712696983726) (lf 1130512368053829652) (lf 1144045712696983726) (lf 1144045712696983726)))) (node (node (node (lf 4764852231) (lf 3350935) (lf 1107982275759226928) (lf 4764852231)) (node (lf 237595) (lf 107214061027368) (lf 7674728318260832927758) (lf 237595)) (node (lf 4362543145) (lf 7084261378811794538524) (lf 1071984269159415896) (lf 4362543145)) (node (lf 53332287348809) (lf 1144013269854912564) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 112710479126669) (lf 3506479) (lf 138005219967094) (lf 112710479126669)) (node (lf 55528894341157) (lf 12885450816) (lf 972859988789952534) (lf 55528894341157)) (node (lf 17114341567) (lf 139648446742556) (lf 17114341567) (lf 17114341567)) (node (lf 6376054815) (lf 1144030862041055304) (lf 6376054815) (lf 6376054815))) (node (node (lf 114908697059469) (lf 3440993) (lf 7969741112153366380552) (lf 114908697059469)) (node (lf 8707709976289488486564) (lf 9371648630159615164432) (lf 936857579513495584) (lf 8707709976289488486564)) (node (lf 1663051) (lf 783720896249823272) (lf 1663051) (lf 1663051)) (node (lf 7986864231) (lf 698140415009931276) (lf 7986864231) (lf 7986864231))) (node (node (lf 30238650327047) (lf 810731500307120152) (lf 1098955282677235724) (lf 30238650327047)) (node (lf 1482805) (lf 117657408552976) (lf 7231952435987167510576) (lf 1482805)) (node (lf 14295916691) (lf 864785691287486508) (lf 14295916691) (lf 14295916691)) (node (lf 134706416615604) (lf 936833944711200790) (lf 134706416615604) (lf 134706416615604))))) (node (node (node (node (lf 1106053) (lf 974965) (lf 138004682096672) (lf 1106053)) (node (lf 6715326495144419672198) (lf 878296495806578716) (lf 9076680866765797359628) (lf 6715326495144419672198)) (node (lf 9002857884217955877012) (lf 86871619387416) (lf 7305793459875714990136) (lf 9002857884217955877012)) (node (lf 119311307415701) (lf 9371954890327439704108) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 40134926016521) (lf 3260687) (lf 972885282054144068) (lf 40134926016521)) (node (lf 1302559) (lf 963864889196724268) (lf 8707538824106122330132) (lf 1302559)) (node (lf 1564861) (lf 7527046286976412385308) (lf 1564861) (lf 1564861)) (node (lf 1008925627905638552) (lf 9371810780636921724982) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 87420906365067) (lf 3350935) (lf 7305550239107557474312) (lf 87420906365067)) (node (lf 819750800901554310) (lf 1144026468625399884) (lf 1044942875756363798) (lf 819750800901554310)) (node (lf 106115490054320) (lf 6715425577628246376478) (lf 106115490054320) (lf 106115490054320)) (node (lf 1013431976714764496) (lf 117661971955796) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 12013723795) (lf 3219847) (lf 9002893888271801679880) (lf 12013723795)) (node (lf 131403519221903) (lf 1008885487810969616) (lf 9076545771971115532324) (lf 131403519221903)) (node (lf 114912724033677) (lf 98964368425000) (lf 114912724033677) (lf 114912724033677)) (node (lf 1908966) (lf 85221680873486) (lf 1908966) (lf 1908966)))) (node (node (node (lf 872488965) (lf 2056435) (lf 1130504672680280102) (lf 872488965)) (node (lf 18143619751945) (lf 89620667662364) (lf 6493929531958414721038) (lf 18143619751945)) (node (lf 101717107859607) (lf 810731500642664472) (lf 9002902928456405270596) (lf 101717107859607)) (node (lf 103367511432038939215151174) (lf 11677532206) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 1138699) (lf 3440925) (lf 1062958374113345606) (lf 1138699)) (node (lf 18144022437905) (lf 13087653934) (lf 1044925283435839508) (lf 18144022437905)) (node (lf 1548349) (lf 100066027552796) (lf 1548349) (lf 1548349)) (node (lf 1827019) (lf 1008911876090298432) (lf 1827019) (lf 1827019))) (node (node (lf 6420178585566483398790) (lf 3375433) (lf 1044916486537379848) (lf 6420178585566483398790)) (node (lf 1400875) (lf 1335420) (lf 1098968476816801824) (lf 1400875)) (node (lf 117111747289221) (lf 7822284265248361283614) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990887) (lf 1130484879457419272) (lf 1990887) (lf 1990887))) (node (node (lf 86321931657363) (lf 878287698908119056) (lf 639588115048153100) (lf 86321931657363)) (node (lf 35737416622097) (lf 8264952072126085890064) (lf 9002902910864219226148) (lf 35737416622097)) (node (lf 14027382927) (lf 123151745351720) (lf 14027382927) (lf 14027382927)) (node (lf 130307833036972) (lf 1071941932995690510) (lf 130307833036972) (lf 130307833036972)))) (node (node (node (lf 13221601413) (lf 8523620417) (lf 891809493645049904) (lf 13221601413)) (node (lf 101715094462601) (lf 918841536971112478) (lf 7305649321597894688782) (lf 101715094462601)) (node (lf 35737953558569) (lf 116558433779736) (lf 1044953874094030918) (lf 35737953558569)) (node (lf 135804116066455) (lf 100067638165556) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 81000834017446539126980612) (lf 3162407) (lf 127557845606488) (lf 81000834017446539126980612)) (node (lf 87045020344130017658339344) (lf 100060390514742) (lf 1044949472692011028) (lf 87045020344130017658339344)) (node (lf 1564735) (lf 9371864809538799108124) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 12885917760) (lf 6241755165) (lf 6241755165))) (node (node (lf 44532435656717) (lf 3408215) (lf 936823494652723208) (lf 44532435656717)) (node (lf 97318390292621) (lf 684626316519211024) (lf 882806686598234144) (lf 97318390292621)) (node (lf 44535120453701) (lf 116558836432926) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906709733) (lf 936833943771676680) (lf 15906709733) (lf 15906709733))) (node (node (lf 6641530511650192507012) (lf 13087408144) (lf 7305586270103599759372) (lf 6641530511650192507012)) (node (lf 97318457409680) (lf 918813493921644560) (lf 1044936279760240678) (lf 97318457409680)) (node (lf 53331750395921) (lf 17046683688) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443662547) (lf 127553751908372) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 11208302727) (lf 3547567) (lf 1130512370469748792) (lf 11208302727)) (node (lf 1302683) (lf 13086818344) (lf 7674737325460087685134) (lf 1302683)) (node (lf 106115288719541) (lf 8264852999531353325596) (lf 9076897081329353392216) (lf 106115288719541)) (node (lf 48934106505241) (lf 8265096207105371308084) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 112711552835717) (lf 3309873) (lf 5239505895649074839560) (lf 112711552835717)) (node (lf 88255274414894044026257412) (lf 112155286896675) (lf 6125057705276382412822) (lf 88255274414894044026257412)) (node (lf 12819226783) (lf 819741997224230942) (lf 12819226783) (lf 12819226783)) (node (lf 17114603743) (lf 1144031961552699464) (lf 17114603743) (lf 17114603743))) (node (node (lf 97316510998665) (lf 3228003) (lf 6789194527430081380360) (lf 97316510998665)) (node (lf 8707709976289488437388) (lf 6641539514444890226704) (lf 127557308121120) (lf 8707709976289488437388)) (node (lf 1679437) (lf 918828887084204072) (lf 1679437) (lf 1679437)) (node (lf 7986798631) (lf 792718755963994124) (lf 7986798631) (lf 7986798631))) (node (node (lf 84023517546404981246148614) (lf 107212584845336) (lf 7305649320498383061004) (lf 84023517546404981246148614)) (node (lf 93089501971846011145191444) (lf 9664692240) (lf 1044942877501194288) (lf 93089501971846011145191444)) (node (lf 64327403610181) (lf 918828887084433452) (lf 64327403610181) (lf 64327403610181)) (node (lf 2023543) (lf 1071941933532561430) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1597573) (lf 974905) (lf 792723704772952100) (lf 1597573)) (node (lf 7896026205551489900678) (lf 864776894858919964) (lf 9076689873965052117004) (lf 7896026205551489900678)) (node (lf 65424767508519) (lf 864774695634141208) (lf 7674737348549831868472) (lf 65424767508519)) (node (lf 134704470204565) (lf 810743598760230958) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 79791760605864921497911300) (lf 3522833) (lf 1062957274601717828) (lf 79791760605864921497911300)) (node (lf 86441664369572614550798350) (lf 13087637548) (lf 828743699054985236) (lf 86441664369572614550798350)) (node (lf 2056381) (lf 7822203199355556839452) (lf 2056381) (lf 2056381)) (node (lf 778333) (lf 8265060179407863906358) (lf 778333) (lf 778333))) (node (node (lf 96216999387271) (lf 3178821) (lf 8707502788712033533960) (lf 96216999387271)) (node (lf 8486322024707295297670) (lf 14228676692) (lf 1044953870872805398) (lf 8486322024707295297670)) (node (lf 614467) (lf 98966650126366) (lf 614467) (lf 614467)) (node (lf 123709823844560) (lf 139652204838996) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 15944596496403) (lf 3441021) (lf 9002902895471056437256) (lf 15944596496403)) (node (lf 7010555477762724118670) (lf 6420241635954756255760) (lf 9076590807967389319204) (lf 7010555477762724118670)) (node (lf 130305886822541) (lf 1008906378532012072) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726091) (lf 1130500273023090702) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 1409392645) (lf 2089087) (lf 1130512369261789222) (lf 1409392645)) (node (lf 48929945329673) (lf 89620801191966) (lf 738668406630514702) (lf 48929945329673)) (node (lf 135802505322647) (lf 8264961083723387158552) (lf 9002947964452679057476) (lf 135802505322647)) (node (lf 103367511432038389123694614) (lf 8265096203806836424750) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 11476787339) (lf 3359007) (lf 1130537660177088582) (lf 11476787339)) (node (lf 53328528793617) (lf 98960878886964) (lf 8707655917696434176020) (lf 53328528793617)) (node (lf 4094074925) (lf 7822284264148849655836) (lf 4094074925) (lf 4094074925)) (node (lf 2056403) (lf 7822338327135587500096) (lf 2056403) (lf 2056403))) (node (node (lf 26939175854093) (lf 3391821) (lf 6789077433839769534472) (lf 26939175854093)) (node (lf 15772000427) (lf 17047249022) (lf 891803990382395424) (lf 15772000427)) (node (lf 1026937276495052932) (lf 864777998195752990) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925315) (lf 137997836353544) (lf 1925315) (lf 1925315))) (node (node (lf 117108525670547) (lf 107212047712272) (lf 1044913188270882828) (lf 117108525670547)) (node (lf 35737416572945) (lf 7084369458605781860368) (lf 9076770951952484466724) (lf 35737416572945)) (node (lf 16040681615) (lf 13690830888) (lf 16040681615) (lf 16040681615)) (node (lf 1648378493627318318) (lf 85222083526676) (lf 1648378493627318318) (lf 1648378493627318318)))) (node (node (node (lf 7231862348606289805445) (lf 794689) (lf 1130522265537675312) (lf 7231862348606289805445)) (node (lf 119307280490633) (lf 10603749406) (lf 9076536752677232869390) (lf 119307280490633)) (node (lf 3825655849) (lf 9371954879332323426328) (lf 1108013064970485830) (lf 3825655849)) (node (lf 9076770979996205891734) (lf 8265006135112823734324) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 112709673787531) (lf 3309863) (lf 1130538760896692312) (lf 112709673787531)) (node (lf 319523) (lf 100066497888310) (lf 1062977065341255700) (lf 319523)) (node (lf 4228309039) (lf 8265105201110486532124) (lf 4228309039) (lf 4228309039)) (node (lf 15101304989) (lf 1008918473160097864) (lf 15101304989) (lf 15101304989))) (node (node (lf 44533509398537) (lf 3359067) (lf 1098953083653980168) (lf 44533509398537)) (node (lf 103915728511141) (lf 6641530507245635469328) (lf 1062950674377408544) (lf 103915728511141)) (node (lf 44535120453641) (lf 963857189998084126) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443613413) (lf 1062934733338279944) (lf 16443613413) (lf 16443613413))) (node (node (lf 7822230220957683957892) (lf 702645109250031640) (lf 747674506507845644) (lf 7822230220957683957892)) (node (lf 1466419) (lf 9664266256) (lf 1044943976341749798) (lf 1466419)) (node (lf 1513262256791027728) (lf 95669054717996) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 9224480056519836713138) (lf 1107970730417373204) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 13355835527) (lf 3227913) (lf 127555698122808) (lf 13355835527)) (node (lf 18143888187405) (lf 123156241842216) (lf 7969930266636251168782) (lf 18143888187405)) (node (lf 864792845495992472) (lf 774704900767809564) (lf 1108019664321953908) (lf 864792845495992472)) (node (lf 5973385289) (lf 117659824472116) (lf 5973385289) (lf 5973385289))) (node (node (lf 7527046280383705464964) (lf 3522869) (lf 6493884492663606050824) (lf 7527046280383705464964)) (node (lf 810742502000967812) (lf 117653516124227) (lf 7969732112650693017622) (lf 810742502000967812)) (node (lf 35737953509409) (lf 1008893184392364062) (lf 35737953509409) (lf 35737953509409)) (node (lf 14967038111) (lf 1015880) (lf 14967038111) (lf 14967038111))) (node (node (lf 792713258540826760) (lf 3244397) (lf 1044931879700398088) (lf 792713258540826760)) (node (lf 61026184060943) (lf 7526983229984559317008) (lf 1098997064119549984) (lf 61026184060943)) (node (lf 59928551710733) (lf 864786790262095912) (lf 59928551710733) (lf 59928551710733)) (node (lf 15638257863) (lf 1130511268005314572) (lf 15638257863) (lf 15638257863))) (node (node (lf 118207768879251) (lf 963853888912908312) (lf 9002749775282748817420) (lf 118207768879251)) (node (lf 101716973740197) (lf 6346382606463792283672) (lf 9002902917461288992816) (lf 101716973740197)) (node (lf 102762089264516544363790356) (lf 7822338316140471222316) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 69826975031351) (lf 96767425511456) (lf 69826975031351) (lf 69826975031351)))))) (node (node (node (node (node (lf 90119) (lf 140204310192311) (lf 138001997414432) (lf 90119)) (node (lf 118207768879239) (lf 83571205759000) (lf 9002803818478277361676) (lf 118207768879239)) (node (lf 134702591025317) (lf 8264843990133075312664) (lf 9076770958549554233392) (lf 134702591025317)) (node (lf 119311307530389) (lf 7896161321232462676012) (lf 119311307530389) (lf 119311307530389))) (node (node (lf 13745036271623) (lf 3195149) (lf 1130534360702631992) (lf 13745036271623)) (node (lf 85837127663780156267462668) (lf 878297596391964716) (lf 1099005861957632014) (lf 85837127663780156267462668)) (node (lf 499763) (lf 918820090991149084) (lf 499763) (lf 499763)) (node (lf 6510288921) (lf 139650057355316) (lf 6510288921) (lf 6510288921))) (node (node (lf 25839664226315) (lf 3506487) (lf 1044912088490803208) (lf 25839664226315)) (node (lf 1368103) (lf 954875276826345539) (lf 9002758787979561713686) (lf 1368103)) (node (lf 106115691389105) (lf 94568603549726) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332287299617) (lf 117661435084876) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 936845489248239752) (lf 3309935) (lf 7969822176946659196936) (lf 936845489248239752)) (node (lf 91277957943850287122169870) (lf 9371657637358869921808) (lf 6494001601647080685604) (lf 91277957943850287122169870)) (node (lf 100344237589254090412032012) (lf 11677319208) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577781959) (lf 1130522263121756172) (lf 16577781959) (lf 16577781959)))) (node (node (node (lf 1204363) (lf 729145) (lf 127554355945508) (lf 1204363)) (node (lf 31337759301653) (lf 954848888547205148) (lf 9076770938758344933388) (lf 31337759301653)) (node (lf 93696104730989123407855654) (lf 774702703623634968) (lf 1044953873154506808) (lf 93696104730989123407855654)) (node (lf 9003002017000365523092) (lf 100067235512366) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 84122371432581) (lf 3277079) (lf 1107993270875504708) (lf 84122371432581)) (node (lf 999903581552459926) (lf 819750800632234030) (lf 1098959680723746836) (lf 999903581552459926)) (node (lf 1466539) (lf 7822230220953321111580) (lf 1466539) (lf 1466539)) (node (lf 104576584825608356753915930) (lf 117659958689846) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 96217938911371) (lf 3342661) (lf 6051198663690790535176) (lf 96217938911371)) (node (lf 26940786663433) (lf 1008923977362178134) (lf 828752495148040224) (lf 26940786663433)) (node (lf 1728707) (lf 7896026205547059920926) (lf 1728707) (lf 1728707)) (node (lf 106994141370981130044981282) (lf 139653010145376) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 46731190542357) (lf 3408255) (lf 9076734907762302648328) (lf 46731190542357)) (node (lf 8781505959233624260750) (lf 94567664025616) (lf 9076626836764408348708) (lf 8781505959233624260750)) (node (lf 8707854107422429315212) (lf 918839882200645672) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13429788191944845590572) (lf 1130512367651176462) (lf 13429788191944845590572) (lf 13429788191944845590572)))) (node (node (node (lf 4630814725) (lf 1148555359906676926) (lf 138004279902246) (lf 4630814725)) (node (lf 48932092846089) (lf 810734798842003486) (lf 936826793187606542) (lf 48932092846089)) (node (lf 9076626847213796245654) (lf 954846689523990552) (lf 1099005865581510724) (lf 9076626847213796245654)) (node (lf 122610110881943) (lf 1008901982364893230) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 42333143932939) (lf 3522847) (lf 138004280246352) (lf 42333143932939)) (node (lf 35736342732817) (lf 1008905283517022260) (lf 7305793440084505690132) (lf 35736342732817)) (node (lf 8389107741) (lf 954848888547246108) (lf 8389107741) (lf 8389107741)) (node (lf 1810525) (lf 954868682440998976) (lf 1810525) (lf 1810525))) (node (node (lf 26940249612303) (lf 3244369) (lf 9076473698983914684424) (lf 26940249612303)) (node (lf 59926672416805) (lf 6346364587667236257808) (lf 891809487940616224) (lf 59926672416805)) (node (lf 12027664485213765386246) (lf 10603790366) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1876069) (lf 1130500272620437512) (lf 1876069) (lf 1876069))) (node (node (lf 99516071190661) (lf 819734301515366416) (lf 7305577262904345001996) (lf 99516071190661)) (node (lf 11215908654132547092496) (lf 864770298124697616) (lf 9076897052742051069988) (lf 11215908654132547092496)) (node (lf 1071971074081079438) (lf 14362001448) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 140203773452463) (lf 882790749048438804) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 4764803079) (lf 3227907) (lf 1071953478740197424) (lf 4764803079)) (node (lf 972878684850667668) (lf 94568939094056) (lf 9002803819577788989454) (lf 972878684850667668)) (node (lf 3825639465) (lf 6420178592157042720796) (lf 1108013065641574480) (lf 3825639465)) (node (lf 48934106603593) (lf 1008905279020531764) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 95117487743109) (lf 3359023) (lf 134155989114996) (lf 95117487743109)) (node (lf 1351717) (lf 1008911880586788928) (lf 828744798566613014) (lf 1351717)) (node (lf 12953575607) (lf 1008892086760243228) (lf 12953575607) (lf 12953575607)) (node (lf 6510338135) (lf 1008922871206674504) (lf 6510338135) (lf 6510338135))) (node (node (lf 82209907429036952849072136) (lf 3318163) (lf 6789149491433807593480) (lf 82209907429036952849072136)) (node (lf 130304812884133) (lf 8264843985735028801552) (lf 127556502716448) (lf 130304812884133)) (node (lf 48933703852041) (lf 10604216350) (lf 48933703852041) (lf 48933703852041)) (node (lf 15369543845) (lf 698136016963354636) (lf 15369543845) (lf 15369543845))) (node (node (lf 47830836387863) (lf 783715955561054232) (lf 972854491231813644) (lf 47830836387863)) (node (lf 12282388627) (lf 8265096187314162008080) (lf 1062977066549215270) (lf 12282388627)) (node (lf 123159329734800) (lf 98967589650476) (lf 123159329734800) (lf 123159329734800)) (node (lf 68727329169461) (lf 828747553654112278) (lf 68727329169461) (lf 68727329169461))))) (node (node (node (node (lf 286731) (lf 1112522164304265398) (lf 16846225440) (lf 286731)) (node (lf 100615985488007) (lf 89620666974236) (lf 8707691942095406694412) (lf 100615985488007)) (node (lf 9002857885867424759972) (lf 7084261376612771282968) (lf 9003074054247129382960) (lf 9002857885867424759972)) (node (lf 134705007239381) (lf 963864886579478572) (lf 134705007239381) (lf 134705007239381))) (node (node (lf 40134925950983) (lf 3162383) (lf 1130512371275055172) (lf 40134925950983)) (node (lf 990895282651873428) (lf 918828892922937388) (lf 6789077440436839301140) (lf 990895282651873428)) (node (lf 1007679) (lf 6420241642551826022428) (lf 1007679) (lf 1007679)) (node (lf 123709622509721) (lf 7896071254737473241142) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 9961376916589078724614) (lf 3440955) (lf 639585916024897544) (lf 9961376916589078724614)) (node (lf 88859811120682653817520134) (lf 112158508154947) (lf 1044936278686498838) (lf 88859811120682653817520134)) (node (lf 106115624304824) (lf 8264925058224903012382) (lf 106115624304824) (lf 106115624304824)) (node (lf 123710025179345) (lf 9371954907919625748556) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 10134659219) (lf 3424633) (lf 9076626821371245559816) (lf 10134659219)) (node (lf 131403519221931) (lf 864770297587630096) (lf 1044926384021225508) (lf 131403519221931)) (node (lf 112713566560397) (lf 954862082686615592) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638249700) (lf 1071941932861472780) (lf 15638249700) (lf 15638249700)))) (node (node (node (lf 1597587) (lf 1007731) (lf 1107975678689460260) (lf 1597587)) (node (lf 48930482233367) (lf 10940022812) (lf 6051198666989325418510) (lf 48930482233367)) (node (lf 101717107957911) (lf 8264925054926368129048) (lf 7674737355146901635140) (lf 101717107957911)) (node (lf 48934106488855) (lf 105564793733166) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 83572078723204) (lf 3490073) (lf 1130522267014070342) (lf 83572078723204)) (node (lf 18144022470673) (lf 963865988708352046) (lf 7231862348601457147924) (lf 18144022470673)) (node (lf 2056363) (lf 7822239228152575868956) (lf 2056363) (lf 2056363)) (node (lf 2056413) (lf 12214829110) (lf 2056413) (lf 2056413))) (node (node (lf 10671480967) (lf 3260743) (lf 7305577260705321746440) (lf 10671480967)) (node (lf 31338833158153) (lf 15033172035) (lf 127554354970656) (lf 31338833158153)) (node (lf 97926681079912863791333380) (lf 9371765731446508404766) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 698136016694919176) (lf 1876163) (lf 1876163))) (node (node (lf 83418980840616371656237074) (lf 684626312694005776) (lf 1108013060809736200) (lf 83418980840616371656237074)) (node (lf 26941189365777) (lf 95667175669776) (lf 7969885242734605287460) (lf 26941189365777)) (node (lf 14027415695) (lf 112155286896680) (lf 14027415695) (lf 14027415695)) (node (lf 130307833233612) (lf 127553751859214) (lf 130307833233612) (lf 130307833233612)))) (node (node (node (lf 13221568645) (lf 8523849793) (lf 828759098861748272) (lf 13221568645)) (node (lf 84122774184073) (lf 86866250719262) (lf 1098956382188863502) (lf 84122774184073)) (node (lf 31339772813353) (lf 1143997876692123672) (lf 8707800060372300988486) (lf 31339772813353)) (node (lf 135804116164807) (lf 7084369478396991160372) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 42334217805837) (lf 3227941) (lf 1130537660848177232) (lf 42334217805837)) (node (lf 53328528744465) (lf 98964368547892) (lf 7969885233938512265236) (lf 53328528744465)) (node (lf 12685058221) (lf 7896125283639350624284) (lf 12685058221) (lf 12685058221)) (node (lf 8389369941) (lf 123158187999296) (lf 8389369941) (lf 8389369941))) (node (node (lf 26939175837705) (lf 3473749) (lf 828737101985218568) (lf 26939175837705)) (node (lf 90673421238059478307651620) (lf 7822104113566684741648) (lf 1062946276330831904) (lf 90673421238059478307651620)) (node (lf 14430036103) (lf 918821193724297246) (lf 14430036103) (lf 14430036103)) (node (lf 7852564549) (lf 1130511267736879112) (lf 7852564549) (lf 7852564549))) (node (node (lf 117108525670533) (lf 954842291477438480) (lf 8707529812508821061644) (lf 117108525670533)) (node (lf 106114751766673) (lf 105562780467216) (lf 9002803832771928522790) (lf 106114751766673)) (node (lf 1712209) (lf 123153624596520) (lf 1712209) (lf 1712209)) (node (lf 1990771) (lf 936833944576983060) (lf 1990771) (lf 1990771)))) (node (node (node (lf 4765048839) (lf 3449251) (lf 882806692436803640) (lf 4765048839)) (node (lf 253979) (lf 98966985670696) (lf 7969876223440722624526) (lf 253979)) (node (lf 4362543129) (lf 711654507863588892) (lf 1099005866923688024) (lf 4362543129)) (node (lf 6510288983) (lf 7822338320538517733428) (lf 6510288983) (lf 6510288983))) (node (node (lf 112711552868493) (lf 3178801) (lf 1071986464089030764) (lf 112711552868493)) (node (lf 88253503491431971867082756) (lf 13087801408) (lf 127553415413782) (lf 88253503491431971867082756)) (node (lf 12819292335) (lf 774706000279437342) (lf 12819292335) (lf 12819292335)) (node (lf 8523603999) (lf 1008923970718318664) (lf 8523603999) (lf 8523603999))) (node (node (lf 97316511015049) (lf 3514795) (lf 1044926382142177288) (lf 97316511015049)) (node (lf 8707655931444491223180) (lf 711647908646338576) (lf 972886377069330464) (lf 8707655931444491223180)) (node (lf 1679563) (lf 810742494416699432) (lf 1679563) (lf 1679563)) (node (lf 7449927751) (lf 85221546655756) (lf 7449927751) (lf 7449927751))) (node (node (lf 47832447049751) (lf 819744752580083736) (lf 6125057699778824273932) (lf 47832447049751)) (node (lf 31339638464533) (lf 123154966773776) (lf 7674674293757002055728) (lf 31339638464533)) (node (lf 14430134419) (lf 7527136367765052981292) (lf 14430134419) (lf 14430134419)) (node (lf 134706416484532) (lf 127553751924758) (lf 134706416484532) (lf 134706416484532))))) (node (node (node (node (lf 1138821) (lf 7986913369) (lf 134150821412896) (lf 1138821)) (node (lf 7895918115861830975622) (lf 783715955829489692) (lf 7674737324360576057356) (lf 7895918115861830975622)) (node (lf 9002857885867424645268) (lf 783709901133512728) (lf 7674728341350577111096) (lf 9002857885867424645268)) (node (lf 134704738771093) (lf 11543740460) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 40134926082057) (lf 3375377) (lf 1130522266879852612) (lf 40134926082057)) (node (lf 18144022421519) (lf 1008900885470511148) (lf 9002686729286012026900) (lf 18144022421519)) (node (lf 1548467) (lf 7895981168451274506268) (lf 1548467) (lf 1548467)) (node (lf 119311374647448) (lf 963870381587365942) (lf 119311374647448) (lf 119311374647448))) (node (node (lf 96216999387275) (lf 3375425) (lf 7674485120582419595272) (lf 96216999387275)) (node (lf 1035927981531652258) (lf 963886874261880899) (lf 8707745990788493377558) (lf 1035927981531652258)) (node (lf 1597507) (lf 7084360459103108497438) (lf 1597507) (lf 1597507)) (node (lf 123709958095064) (lf 123159530176596) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 14161207443) (lf 3375485) (lf 9076680864566774104072) (lf 14161207443)) (node (lf 131403384971407) (lf 9664004112) (lf 7969786163542802956324) (lf 131403384971407)) (node (lf 130306155323533) (lf 864791188308672552) (lf 130306155323533) (lf 130306155323533)) (node (lf 1908964) (lf 137998239006734) (lf 1908964) (lf 1908964)))) (node (node (node (lf 1409359877) (lf 2056427) (lf 882796796832153638) (lf 1409359877)) (node (lf 31338296188949) (lf 85770229014556) (lf 7305586271203111387150) (lf 31338296188949)) (node (lf 135802102669479) (lf 8264952076524132401176) (lf 9076689904751377694788) (lf 135802102669479)) (node (lf 103366625961301253300994070) (lf 95665833705518) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 1006739467) (lf 3473693) (lf 1130533262130511942) (lf 1006739467)) (node (lf 35736342749209) (lf 95668451377198) (lf 9002749779680795328532) (lf 35736342749209)) (node (lf 4362575925) (lf 9371765730346996776988) (lf 4362575925) (lf 4362575925)) (node (lf 2056415) (lf 12885491776) (lf 2056415) (lf 2056415))) (node (node (lf 1187857) (lf 3408201) (lf 8707529810309797806088) (lf 1187857)) (node (lf 3154485291) (lf 1015875) (lf 1107975676205760544) (lf 3154485291)) (node (lf 1026937276964839618) (lf 7896071241543333707806) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1892547) (lf 698140414741495816) (lf 1892547) (lf 1892547))) (node (node (lf 99516071190675) (lf 711647910458277904) (lf 6051171644292049518604) (lf 99516071190675)) (node (lf 35737416605737) (lf 98965710602256) (lf 1044949473765752868) (lf 35737416605737)) (node (lf 16040730767) (lf 589864) (lf 16040730767) (lf 16040730767)) (node (lf 1067481769849749676) (lf 1130534357884059662) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 11074183301) (lf 1024097) (lf 1130512369932877872) (lf 11074183301)) (node (lf 119307280507017) (lf 954849988058832926) (lf 7969732108252646506510) (lf 119307280507017)) (node (lf 35737953558553) (lf 117657945423896) (lf 9002983994349209714758) (lf 35737953558553)) (node (lf 9076798002144061571270) (lf 819754096549871668) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 81000834017453136398098436) (lf 3211559) (lf 138004280311896) (lf 81000834017453136398098436)) (node (lf 87046200935750735069642768) (lf 954863182198366262) (lf 8707800032884510294036) (lf 87046200935750735069642768)) (node (lf 4362592311) (lf 116558702215196) (lf 4362592311) (lf 4362592311)) (node (lf 8389369885) (lf 139650862661696) (lf 8389369885) (lf 8389369885))) (node (node (lf 44533509398541) (lf 3424599) (lf 972852292208558088) (lf 44533509398541)) (node (lf 130304007577771) (lf 5829873768000938803216) (lf 936849882931986464) (lf 130304007577771)) (node (lf 48933166964805) (lf 954849990743326750) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443580645) (lf 1130522262853320712) (lf 16443580645) (lf 16443580645))) (node (node (lf 7822122132367603810436) (lf 89619862355984) (lf 7969669056758351577100) (lf 7822122132367603810436)) (node (lf 864788446912544912) (lf 954842291477479440) (lf 8707691956389057855526) (lf 864788446912544912)) (node (lf 53331750363153) (lf 7084333445201925619756) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880275) (lf 138004279754772) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 13355786375) (lf 3383707) (lf 936849887965347896) (lf 13355786375)) (node (lf 1269907) (lf 112161125400616) (lf 7969885230639977381902) (lf 1269907)) (node (lf 101717107974297) (lf 86871887822876) (lf 1071986469256413292) (lf 101717107974297)) (node (lf 5973401625) (lf 116560312827956) (lf 5973401625) (lf 5973401625))) (node (node (lf 112711552966797) (lf 3375413) (lf 5534653800828964536328) (lf 112711552966797)) (node (lf 99517413499013) (lf 112155286896707) (lf 6789140491931134230550) (lf 99517413499013)) (node (lf 17114325167) (lf 864777994169024542) (lf 17114325167) (lf 17114325167)) (node (lf 15101321375) (lf 15033172040) (lf 15101321375) (lf 15101321375))) (node (node (lf 114908697043081) (lf 3309923) (lf 7231916385199915925512) (lf 114908697043081)) (node (lf 1433647) (lf 6715326490739862650896) (lf 1062963868517138464) (lf 1433647)) (node (lf 59928820162635) (lf 1008900880973791272) (lf 59928820162635) (lf 59928820162635)) (node (lf 6912794663) (lf 1130500272888872972) (lf 6912794663) (lf 6912794663))) (node (node (lf 84023517546408279848181766) (lf 918817891968114712) (lf 7969732107153134878732) (lf 84023517546408279848181766)) (node (lf 93091568025198314593337380) (lf 139647641436176) (lf 9002893910262034235440) (lf 93091568025198314593337380)) (node (lf 48933972254741) (lf 954857684640268332) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800663) (lf 1130537656955863062) (lf 8523800663) (lf 8523800663))))) (node (node (node (node (lf 1138823) (lf 7986683961) (lf 828752501791981604) (lf 1138823)) (node (lf 7896026205551422750854) (lf 878307490923020316) (lf 1044949472155140108) (lf 7896026205551422750854)) (node (lf 65424767508503) (lf 83567715876888) (lf 1044943977549709368) (lf 65424767508503)) (node (lf 9003002018649834406084) (lf 9371756733043346669614) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 79791760605869319544422404) (lf 3358995) (lf 1130533261996294212) (lf 79791760605869319544422404)) (node (lf 86441664369572064459407374) (lf 94568939749420) (lf 891794094777696276) (lf 86441664369572064459407374)) (node (lf 1564851) (lf 8264925057125391384604) (lf 1564851) (lf 1564851)) (node (lf 761939) (lf 112162400469046) (lf 761939) (lf 761939))) (node (node (lf 9731956871) (lf 3195205) (lf 9002650693891923230728) (lf 9731956871)) (node (lf 26940786663461) (lf 116559172304980) (lf 1062977065475473430) (lf 26940786663461)) (node (lf 680003) (lf 810734802667208734) (lf 680003) (lf 680003)) (node (lf 843877) (lf 123159664394326) (lf 843877) (lf 843877))) (node (node (lf 29138736029715) (lf 3473789) (lf 9076689871766028861448) (lf 29138736029715)) (node (lf 8781505959783715651750) (lf 7084324422609508073488) (lf 7305739405685070168100) (lf 8781505959783715651750)) (node (lf 8707854109071898132676) (lf 12214255656) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943787) (lf 828747553117241358) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 2483134469) (lf 115457101795695841518534718) (lf 936839992360697894) (lf 2483134469)) (node (lf 48932092846101) (lf 107212987236382) (lf 747675606019473422) (lf 48932092846101)) (node (lf 135801968320663) (lf 100065759117336) (lf 9076734940747651481668) (lf 135801968320663)) (node (lf 119311441748167) (lf 116559910174766) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 13624270987) (lf 3408159) (lf 1130538759688732742) (lf 13624270987)) (node (lf 53330676293663) (lf 954862087988478004) (lf 9002803822876323872788) (lf 53330676293663)) (node (lf 4094074909) (lf 8265006121918684200988) (lf 4094074909) (lf 4094074909)) (node (lf 1728667) (lf 8265060184905422045248) (lf 1728667) (lf 1728667))) (node (node (lf 44531361898509) (lf 3440973) (lf 7969669054559328321544) (lf 44531361898509)) (node (lf 11745452171) (lf 139648916504700) (lf 936839987327189024) (lf 11745452171)) (node (lf 8412670172895966150788) (lf 9371810767442782191646) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925283) (lf 738675560167014408) (lf 1925283) (lf 1925283))) (node (node (lf 117110136283283) (lf 774708755769425936) (lf 8707502790911056789516) (lf 117110136283283)) (node (lf 91880723694654925561987088) (lf 7896026197850478526480) (lf 1062977066414997540) (lf 91880723694654925561987088)) (node (lf 14966907023) (lf 112158508154920) (lf 14966907023) (lf 14966907023)) (node (lf 17114718443) (lf 738675560972320788) (lf 17114718443) (lf 17114718443)))) (node (node (node (lf 1105927) (lf 3162371) (lf 127555161251888) (lf 1105927)) (node (lf 119309428007061) (lf 13087522846) (lf 6494001589552452780046) (lf 119309428007061)) (node (lf 3825655833) (lf 10201563160) (lf 1044953874765119568) (lf 3825655833)) (node (lf 9076798002144061472918) (lf 105565196386356) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 95118293049483) (lf 3326247) (lf 129757942603884) (lf 95118293049483)) (node (lf 1351843) (lf 1144014371850010678) (lf 1099005862360285204) (lf 1351843)) (node (lf 4228309023) (lf 117658213859356) (lf 4228309023) (lf 4228309023)) (node (lf 14832804045) (lf 13690830920) (lf 14832804045) (lf 14832804045))) (node (node (lf 44533509529617) (lf 3391835) (lf 7969732104954111623176) (lf 44533509529617)) (node (lf 97318390243469) (lf 7084252365015470014480) (lf 1098979471933243424) (lf 97318390243469)) (node (lf 48933166964745) (lf 9371909846634584522782) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676933) (lf 1130533257969762312) (lf 15906676933) (lf 15906676933))) (node (node (lf 7822230220957885309060) (lf 89620398538776) (lf 792710503452639244) (lf 7822230220957885309060)) (node (lf 3691421747) (lf 79173159288848) (lf 1044949473899970598) (lf 3691421747)) (node (lf 15101206733) (lf 7527082324569524437036) (lf 15101206733) (lf 15101206733)) (node (lf 2007157) (lf 85222217744406) (lf 2007157) (lf 2007157)))) (node (node (node (lf 11208417415) (lf 3260681) (lf 138004280049720) (lf 11208417415)) (node (lf 85835946946058649289785356) (lf 1335336) (lf 1044949472289357838) (lf 85835946946058649289785356)) (node (lf 105565532897460) (lf 783712100156768284) (lf 105565532897460) (lf 105565532897460)) (node (lf 48933972287513) (lf 123157382692916) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 7527046286980976582794) (lf 3359031) (lf 6789032397843495747592) (lf 7527046286980976582794)) (node (lf 1026919682631049378) (lf 589891) (lf 1044925283570057238) (lf 1026919682631049378)) (node (lf 4362543153) (lf 10603528222) (lf 4362543153) (lf 4362543153)) (node (lf 2089183) (lf 17046683720) (lf 2089183) (lf 2089183))) (node (node (lf 936828446616682632) (lf 3309933) (lf 8707655911099364409352) (lf 936828446616682632)) (node (lf 61026049777679) (lf 7822131135164449013776) (lf 129757942218784) (lf 61026049777679)) (node (lf 59928820162629) (lf 95662343831592) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257831) (lf 891797947766325260) (lf 15638257831) (lf 15638257831))) (node (node (lf 87421443301511) (lf 10939990040) (lf 7231871351402665394188) (lf 87421443301511)) (node (lf 101716973740181) (lf 6420169582758764707864) (lf 1044949474571059248) (lf 101716973740181)) (node (lf 102762974726248130400632852) (lf 7896125292435443646508) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204310421719) (lf 138000520839200) (lf 140204310421719) (lf 140204310421719)))))))
set_option maxRecDepth 524288 in
private def p36569 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46ec0a99260ab8302e409a55bf8df21b12408c0b901f920364068735102156f62758510a96f09d4a5b86c4ab7756ec62c82bd182956ee15a82cf1ac156e63c4831ca9df53bc1608c09055e3052a97c4e92a5d56de35486ad0b854cf629086d90db614fa38ed33d2b6d1c6e38e86a90e35240e4c88902ab6f56dc60382af182556de15a82c118e956d6370947eab670db41ba833b01f553b627a94ecab63202c404843f0cb156be21c8658852309cc14841df83be0b4c16782c9180156b6ad682cd05760b1c5fc55adab5a30041578c0eab5b0ad41608c6cab57051c09d9202ab5302e407d55a784f209cc07d55a58b7a1b12ad1c14902aa057c8dc55a185c60cec018556d80ce55b2acfc41d061d5676274850aab37047c0c2559980461d12acbc7770a93146c2a45577807255daacac51b00de152aac9c3e10965564620a8484ab1f056c0a6921eab1b052488d558b84ae4912ac4c819102e509aac3c05903ad561617087850e89560e16e822b084602641879581a92a21e2abfc1970c8617c2abec6f30b8955ee3c28075063155e6038953897d72fac5dc87e117652fae3f187e517d555de16d855d064601941789575813a23364669573932a21ea479c98d11e555c64c988eeaadf55544a2556d8a36152404e956b9252264c43c556986720e72ab3c0710b8955962fd9563933a25364c8894caac3335c6aa82af17d1557e3e581350b895576290955b809e14f2aacc745106a1f5c362555799ca2fbc1578d60931f117c2378e8890df21bc4c7452f8a3214baaaac9931251554e9a69341063e4cbaaa8c6b10d861682aa7c41d1b31553616d82f0aa9701cc0555549829a056c0ac9202a51f08d41158241251d551e5a282b11695551603880770b893eee8068fd5046a088c7ac80731fdd3cde7dd8f3704463cca7ddc23504563eeaaa1c7790f19550604185c4aa7f15bc2d0553d86ae12caa9dc6f30e2954e619c80bd026954dea9b8157027a491aa9bd1b502964792081c70309f2211a07fc0ff002e040a0b2c5d5057a0592a4dc4f1293554d641986fb100e2112a99c26f09be079414d42a784ea0a9aa98c6f52a5954be19c83c9074554b641984ed108d545631c94dba9b62302a77cc09056a31da9a3c84b1e4d4cf616782c9057a2fe228acecf1e4e213c79241df83be301c1638c4283bf0b041668cbe83b3076400c81de8a270b7c0268765080e0c0a059c515092a144a058c0b3002a02c2922c0730161219602c853890c7004c4328862a47f0f24a6248ad932222b2918c4f71091022e3ac853681131d6c3c8408780ca019c030805f029a053c0439245268e4cf41c8952726e1021e0a6815100c6018404392eb0b6a48c2043c14f029a0544032806100be021c9a49247267e0e44a939374810f053c0a681510112021c045806500ce018402f94ef247e54542da9527249554a61709528aa57148c469551585c21e2c1c8924b2a2a5472a94c43506355456a8a831a8c33185c34a46098c121864362552785c21dfc18c5525887e5422a91c7570f1d54863e98439101d0fa61f484b2aa3f1b7c2d2551d8a461df42a9551ba7c2207c9f5551987c2110aa8bc18f043554561048c1e909320cc4244909930a242291fc5b5247d544e290853caa23148416f805b0061543e2f586c493071b7c36246519326260a2d8c5ab0b6219443624fb59f6e3ed4362550d8ece016c29d492592ce2492a85c995119954263e9880e91a7192c2a9486d90da234a060c2790181541e3c1878b073d541636d856f0bbe1682a81c84d1c2d54062da85b3074553d6013821e917b53d445e54ff90660c743c28789109153f63c4831aa9f70b8418e54f9831e085245cc6dd117153de269828ea9eb26944b454f38372072401854f18e761fb2147c6e1051d53be9a492410b6a4d1aa76c70104ea04cc15454d784e6535aa75c8330dfe1f2c42354e985c21e2c18e54e7899a1442a72c9211113263444454d584e65352451c985114525f64c6897ca9c71f4c3f548fd8db6168243ac87511f953864ca891ea9bf1e2c18d400b801600043a587a90a5e25f44c6892092a726944a954dd916625aa4acc96f12b1536e4378956a9b325644b78906a9af1b8ca6ac4cd0521534e492896711a1534626594bca90b1b8ca4254cf91f2264445a48439066210aa66c339073d532e3bd878ca9931ca44054797a6b620949bd47958f2a1ca43cb49a190e62682a63c78110155316265850aa98711eca4354c181e60a42a5fc2e305ca12caa5ec33906e152ee40c881726b121c6438889b02c952e648c88b3933622caa5bc197054d52d629285270d8952ce33485e90bfd52c62f48638a95f0f84a56c339099e12caa55c26d0dae0a0aa54c4d1038651faa53cbdd0576351a43bc87712a618e2a52d4a505860b345b054a5969a0b1c60154a385220a3426881daa9430e1c2488428a93f0f7c214549d839609aaa4dc27504020a9aa4cc7630a79525e4659495932623524b8c10b2481218643089710e4d23ae4c588ea91cf26944735493831e00c2a48c2750551523e2f586229333266c4cc548d922e522e4d288bc935326a4462c96f1189522624b8442a90f1324285548584e603dc45cc4d3052121ce43988b8a90709b406482852903059444cc8b313362262147c273038a0a3aa3fc273051d1e863d084ad0d89) (ReplayFast.packedGroup 6 0x24442494869921a124a0c6c89f0319004e434801290cf219c009485f90be004a435c86b00255916139965eac8301b4b2255e58d165792469c08111a5587e037961e8893148c224557f8abe590218ec2e106390c1616f8304aaf70b84abd42f18e9a0bc2293c5272afd565e037959690cb1484432523f89d248fa045c521011554a603f9528aa570204a9548b984e622e20ccc27703311f7641a87dc86830b8c1a0484190662102422c8331089211e419884686330b8418c431785c20c5a145c27305150a36139828c852709cc149430385be0c0a17fc2df05fd0c0616f8300862b0b8418a45398a4214e229fc5210a7d154e291855287d70b941f545f18a4e17c217ec2df05f90a9613a82a4855709d415542a384ea0a8a29dc5210a7514de2908536a9fb01fca7e52318dfe48c2b48c7872d21587603f961caa6b13cca9a41039066040aa74c08329d15436290950cadaf165429d56d5894e128422156d38902132424156d18bd6195ab67c1f900615b3608a8030a48b095492256cb80ea0b841c8831886eb15cc362436f86de12641ba56c98d5a1722453c8a7130a2252b63c16f01515b160b78134ad8702dc08856c18a46192422456bf8f361ebab5ec6a92d771ab42e2459d8ebe1672a56c3d9295a0f6ab5cc6f70d3152be27794aead6f01d418d48df922a237ab5ac6ab0cad5ace14b80b7021d5ac62b785a4ad5f013cafb54fd85c210fca7e56ad8d761982b55c37702215aa617084370f120c5aa5cc56f0b851ee637187b886370b8418d494b9336252a30dd4b90a09182e30d860aad4f0b741bf830c8a631464298430f85ba0c3ab52c3932b71585e16e964506fe585ab4ac139013956e603f82e1087e56e2001c003013959f603196a32cfa5a52a6fc2e129bd5a8e01b823d013d5a860958030ac0b0b74b02569f8c2a097c34b49578c6a1a9c4ab899112c1537e21a94dead3b02ec362569b8992144218dc78906355a663ce86c4a4631f2c9185697aae6027ab4ac18b045207d2b42c25b2d095a4eac08098ac9b0204b2646078c0e1b122dfc5bf0d895a4629180810caa154ab47c6df0c4500360068110ad1b0a5c089497b932a25ea2e5c56f0d89171e2e386b50b955a2e088888f9326223a219c3490e96161421955e980ce08940c595e8ad1323541e1565784b2595aaf4c4230c6657a4b0f43c585ba0f12b43c25d2d0b012c05749898f7a237c48a8988ad071bd438c56818692161406a567f824a02c2485c9a51216124ab3ec8a7130a21fab3dc4ed0a2159e60c582290bee01140d85677899e1052b0cc2dd064e5862b3ac7d3101159ce3bd96728a8f151c04d5673ab3e203ab38c755014159be38f85488a8f220c48a89330a36151aafdd5fb03e159b620d961eacd7097402580aaacd30b84a6f5667abde0442314c24f015d189631286ab0c51152e037854aaccb132c1b556638dee1c620d6c041031617dc13e81acacc3224c496565f8dc20a32b1ac757299555c6253839c923f247c4ca806f2c690f1618683c511ab55c446a565d89ce110424b850aacb71dfcaf048a593262292b2cc6bb0cad1676290859cacaf193421c8218acab10e4241440388060ffc259454b8a965824051c2dd014510ce3cc87a8886310c42198362aca704dc1ec56518fb212cab27c18b03e959363be952aac971cdc39c8030ac135824498459d80aa167429d560f8b36163c3624929ac1e24a2b24c75729c5591e3b787bcac8b1dbc2a4564384a21202b20c0670a9558fe38f956cac7b1ad438c563b8efa1e4a4b9c99512e61c9ab1cc77d2bc158deab9809aac6b24acacb559f8e5a1e3a3d9c0270201028e3ba959e81431e6c3d9400181420004051431b886e0c6ab19c77d2c631d543c6562f84a2545ab16c7772ad9580eb0187aeac571d54b14c77f0f1d4ede3ca93b6ac4f04940c25625916622faab9d573123d588e14481dcac4300ecaad561f85ba1ddc187561d8efe54a2b0dc2e1063514f629087590a7958661bc830cac2f24c4b04830c8a97146c3b9862d0a9558561c99526ac270984058561189f21c0c153560f932621e404f560d8c2a075a1b1c36306aa12cab05c80d101e1e04a98560992ce2372b03c73b0f99191e32386430d8958161bd830cac071cec3f5555b8a321d3c2fa85308cbf148caad465d8cba1acc32f56018d1a57fe2f5865aabfb1f4c3b18744abf7003408755f98ec6184caae54998a425262440c967110157de12b95f580e602ba224c78700ee154a223c447093e1122af9c04902d22042af8c2dd06f20c3408695ef91b2224e4c6889291a71d0439a88d2abdb006400a8214abd7005410b55e983ea236caf3c985114d105e2f1953a8827105c24b8412abcb1b643788714a9bf020ca6f55e38de61c62a75c4f729d557863ac878cabbf087494e823d26b1087611d82472541086610e8021043157768ac932f065e4d6aaedc2df00a60bf2aecc47108da30ca3f9c56f0b891fbe3f9872d0fdd1ee601380e129451ed63dc872b0f69575e4cf88e593162392763c7e30fca3b1aaeac337070d0c163b383048c17182c36255d3817203e2ae8c7d30fd90aa624d84950dee0aa2ae7c12900610c7627884f5063957362778440ab97063c10b55c98e52571e39587ccab8b1adc2e255c389d6143a178c2db007e0d2c17855ab831e076aad1d5a32b56)) (q (ReplayFast.packedGroup 6 0x474c97e92e29dbb104c8fa932b273e4ac49da93b31dba0fc414686e31cc55ba637b82a4ad6747d4995827d25614bf613e928ca3ef47dcb5992fcadcf01ac16e929923b64b8c0c5803d016e218a8f8cbd917b647c4b718b7aadc357c40c151f1a3e24ef414b870725f94ef6996862f25c54e2e67d899319f6004c05a96e1276d4bd697a938b271a4ef499156e1a7724bfc99793b1277b1c1c3178eeea74f1d7cb5851f1a75e1c1c995461d8c3a526267dc013009e02d403b8449133655bc2a987290a7615bc2e486ff0e0247c412e82612bf2104c22396e519f234946a58d4319f61ff49d351f1816a004c03b8449133655bc2a987350e52013c29d856f0b921acc37f87010de6013ca89853b0dbe5b84b42862323e25b946a28d251a96350c3fe866f27795b8613384472742072cb728cfb19f14e2603b951c80274e2403b902500254e26009951d20494ab638182aaa04b1d64635d5430b8d004e05a93b718d601dc03a925900264cba635c04f015a060c92c80b5276e31ac99795f10025345681190250d89004e3b982612742097411093b10a3601b497f91f9271e4ad420d818b052e02dc01e82dd03e2579c0094c6b809e02d42a98449133655bc39a87292a2614ec36f856f0b921acc37f87010de634541309685271e4ad4b22862323e24bfc997829718d6108c9e24c6b9a4e31ac694827d0cda47da8f8c4770fd9345622396e704ba57e4b2284132dca33cc67d92f7264e47c495693a7271209f42118c6a99f7117468a4cf399ea34046798cfb0ffa5b82b73c447271e4e8413396d703965b9467a8d1588ce3452b72d2ff052e4cbab71c70105492e062238b8116ee2e1c3fe93a72dae4e52b70c453274d5b7e97a829726455b6e97b8297264d5b5e20d841d26055ae643588dcacdf160429752b3acde14ba05ad6db2d7201ccb6b951d016a012c024804f25664edab5cc0732dae547405a804f00324edc9d58257042e086c27896b929215b7692a855524a55b5eb6b96db80e602d400c94a2adaf5b5c9db80b50032013c02496dd00964ace12b80a7256626964d2923d027e476a959cbd92d7a5b1c4c9828d0c422f6c5b08bd70cca47dc996827d25655b5e05a801900e6528c039956f276e02d400c804f00925b7412b80a72db6585c99789a52dad5b7603996d929465b6e12b93b8ad775aec9d856d98ac24eb205ac795016917762ee9596aadf1e0c2a945ddaade1772b6bc70717b502d605a8073274209540575609ac12587ab5dc555275902d605a8073276e02bcafb824f265e54742e396bd2d765b1caa19299265a11343ac87572652188420993350bee0fc4732561980da586246fc8df2b2d4ece2ba85810b064ea49d9875f0a755b1e35986bb0b895aee996855b26553b762268413256247d476e93b4accf03640185619ab2e1ddc1bc88deabdf1bdca484db58dba0a324d2c14902aa46da4cac1112bde0c323b9c9a5277102d603993b7015a02bcafb8137049e26540c18db505c253f44cd85c713261e1418c961b06ee07ecb0c93ab2cce495c9d793bd00da1dcc2a4892d1126044405a80310e5e1e449dc56678e0e3bdab0cd6bd0a4200c406e85730a7614e42e287630d66188a6dad3b72c32171c4c996671b6a495c9c693af272e01b4acb877706f20c9446fc93311be0c326dac7071b6a1e54b36d399064a4e3ab33d3ab2cce495c9c693af272e01b4192877709fa0de41e25667934a597e3bc95e0ac33154ca8e876b2bf9585ea9d86f32d9157f69cc9259271e13f4192837900d60f124cac073132a266caf8c5c727770e4c664c7850631265603980ad02ea02bc12795f7089a4edc4ca85c713265af414695f12a861d643aa87570b52104c31293ab19921c1c95991f727763b7613e8e6787e2328a664ccc91dba399c77381ab2386160495753ababfa4ebc2aa93aaabfb15842ad93a8abe34ee438389a519924ad49e0c27d23f147be954827d23dd265609b85410aa654743b5878324b24e3c8fc8995278201ac05b837f2cce0c4234cc7050d3156c634b86990db2578aac1c6f30fe553fe38084f9292153061f893c29887228c0094c079886304c1588c06a947085c10d84f129071c04a4849a58ab64ec24cdc78b0aa526569c793b1083a5a449e24993aa761bccb5d49918f1256c24c6c0632b05262e03595f0930b09cca5149778986520a4bac76f2c2d06b611c81ac92df0b84a7f47a1906e1e823cbc7972701259e29096d692cb01c4b63496380ca58624b0c5212bf9246e037966c843b090410e428384da0a0a14cc26f05310a76137829c922b1b8ca60483b905620ea17ac2db05e90bbe16d82ee85e70b6c179428584da0a12143c26d050d09fe136827e850309b4140452d8a3214b2299c5190a650a7e137829e853709bc14d431185ba0c42186c2dd061920fe416883e918f246c46348bb923622ea44ec91b113922be4b788ae91072454441486b92ce21aa498c967126122364b3888c9283262c4a04939931624e2470c98b11c1226e4c5889a91f3264447c490f9336243a434c99b10d124f64cd893c92232694488418d934a063247fc9a511fd23264c288c8928f26344a34887932a221a42fc99310bd1c9e4bb872692bf25d439346a792ca1a9a4aec9610d4d244e4b186a692232574353490f92be1a9a249c913092524364878492913f) (q (ReplayFast.packedGroup 6 0x548a959c6a90cb54ac63ad963aa55f1d6c18047218bd656fa16ac297016e0d1401f806905b6062c13e80d1110a222c446888f10be2324468810d0e420b541d8954ca51b1acc38a525b84aa57d292cc5f70a61495e02480aca4ab01248e15253ac360c6418194af060149463b38302a47b132c285923389420dc2917c29716f947ee03a804902ea02b28fbc35f060147d602682fca3e7011428c818b188659e28f8c79528f547be03b80aca3a71c0415351c380e202b28dbc04f0159409602580ac8b53070c26886e328fd168e2d186ad0b51237e3bb806f06f6237a1ccc3990f0a53ea664c18f2d9a572a308c3991991181e308860683e3062c11381f09ddf1e24a924ee788f2142a772c3e10819399e3c48318914f251445381f69a871ae436185c499f301d4af84c118e661eba4a2c0692d19219e3a580b700820d2406a94e50a5d1dce27594828d33399c2ed45d989e612ca217c42f0435078e274850e837f1b6431040b58e065242009c0b500ea004c05880af0092266cb704113837e0662087c74f0a6102d63ca9259016a1dcc0f1810f25fe004c058813710ce4ec4aa98297271e01a4acb892d1126044c1bc9398821f4e3c9db80b500261dcc0f180b1026e33e40ba85d900d2565c49688930d32043c05b91f88d3302d4b7245d980d24cac8fa8297016e30440878223045e223c95893af128a012c9d986990bb133e605a92fe98235b8c60841e38ee6004c05a80772ade02c405781370066012402581e290cf3b945278c1e83c75b8c97f806919f25b946a18a5103c6219c05b91db0446470a67cc06913e6304414b96df23b64cccb7380b706fe22440884c1f983e36cc0f38cf89dcb307c6d981e91b3135061bc830c9a4b1d6429d4773802656c43b94d0d87c2103a635c379132924be03a80ae8ee7004c9db8d0d0ee624bc3ac93b718d61dca686c92f19f7013c03b80ae8027004c3ca92588027004c05a87952dca5b8c6a34cf3899a51fa637c4eb0545293e27882a283d70f8c0cc4013a76e07ac05a8013125e09741308a4f276e5aec2e396c72d7a2dd431395e30d252dd63bc9522949f01dc224951d1336154c223925925fe4e3cb71876b265e5b949d08149083657f40ba8b7683d707ac67d902524b1269603a80ac8b1f2f0c0f78bec83d707ac2c7825d276e40943b9458f8b1e1d640f58c6a8b1f163c0f580b5276e4cbc97f8149052e09849d095f9082602d4b7189a5014a2dd4a6092b4934b004c02489a50a721fcc3798692934b02d4b7182612bf2104c29093b70d2226946b085d11a9926962e380b52dc65b1c9db93a1265e004c02487f30dfe293c0ba80dd273213f463789a52cda2034b2e8cf698df0b843c2961b00622e061f38198949f1c2c5c1458f83d6004c02493b70ee61d64a89853b0dbe171cb6387792a46188a0f5c013009202d49db8077089254744cd956f0aa65b8c39495130a76163c2e486ff0de607ac12d81cb265e4bfc0a48297134907ae0f582612bf2111c20996e5134a175c0a48d29264e5b5c99149a5888e2e040ba8cf3132759b49d041eba65e4bfc14b93b9278a1c1c3188d588027088405a93b70026264c12e8261134a31bc0f58a4f236e494c917923d0b0209f4b5e828d2a7e3312527c0b50026264c12e8261276e26941108c6f03d634346a093b704ba34942e38a4f0afe47ec6a2c7552a8535069db80b50026264c12e822104c231bc4d281eb1a4a34342c08a4fa76e097469289a5149e171cb5e96c72dc61de4a9f8d41052e548c94c8627266a17e476d4d25934a293c03491f3255e4ca49d480b7031600f414b851b2dc6219a686d1f9276e004c4c989a5016a088412e826118de07ac9d685812d7a5b8ca9f96e51a81293e8e992fb25f24bf405b80410b0201b406988851112555449092b283d701dc224951d13365b8c92c844725fe01a49d696e51a8634940f591f90a3202dc0208867821e293c4334c6f934a31bc92c93892db931be6378d0d00d235142aa91f3255e4ca405b803d04fa0a5c0878891112a221c46480d30ba20b5a6a2c069275247d499596b30082160405b829701a62214447810e9a1b4bec2aa92f898df01dca8e899b23f24e3c05b82dd00d64bfc9d6851900824ad4b72818b021e219e44988669327004c4c99259276e24bc6374cfb80ee547492c4b7b8d6a1c524c9d3b7134a34349c48013125e02d42e396bd2d8e264cb718b7b23e21d5c05281830c3e585497a806b19f64ebc99691f72cc2565a67dcd4519f64cac9949335277a17d47724d45a5c64be498087070bea3b9a686c0131a8a4edc49780b51326343276ec3932af5399e4a389209a8b4edc009892f016a01dcab793b72c2e3436b7192ff27724cbc67dc2970e0e3512497d3ab00ee5474b6c93b88027013c009892f236e33ec12e82612bf248bc91e925124b6104c13e83f11946591414686e30a7133ee497801324b231be92b80b524664e2492a862f276e48f438389931ddd24be497875916f74e24635492f802602d467d938b276e013c12e82612bf23b742e396bd051a5b8c49786910de61fcc29c492f9cce4edc4d2822116f602940c193bb265e01b414b8c6f1a8a33e416591ef1a62565c1e6892d125e343444995e7061257ea733c413251a4bdc98092fd1ccd2dee2098bb116c22f6c5bd96db05664a641f89334a5fb) (ReplayFast.packedGroup 6 0x5e6e0e29644af0f1344bcd57518322351cba882b11d6d5d460c897511d6d5de636e8718aea3351c15d97512f16332aba7d6d5073d5c9e3fb9778adbf1b74a5453d990b23bf2989c0ed051906466a381912dbe4f6498956ed8fc61f9477553d989921334bdf8df91b6e332c7348efd055e119c17487e317ba178c9ec871b0d223ba43f781ab274a5bac96253d9899239a42668ccb08f23a6438d86910d1e097c12c8ee90fde5d3c77853139a8e5b7cb76847b2e4e0abc6db93132f8202ca989c3772dbe351cbdf96ed2f8611ecbdb868f2db63a64184880d1dfe3bc43fc845d03de4c4cbc393d8af8713b4bd657b79a8e5c9c15797bf2e6a2f72b93d72719955bb6b9381911a8e5b7cb7697b6aebb0f7cbae56edaf7e37e46db8ccb2dda39a426182e90bc65b6cb8a871b1d3238d4348868f09be0c241ef8ee91de206ac0f783f5084a23fc47b57b7ae4e351cbdb8ccaae4f0644b6f97bf0dba51fcb9386dd28fe070c0e082fd051e37e46db96ed1dd239a43f282e90fde4e92be0cbdd079a38d2bdfcef72f7b215c77e57bb88f202cabdcc85110ae3c0218bc789062d5ede1578bdcaf6b1f9c1fc57b38bde0662bd8c4cd2db55ebe2ef8714aebf1b74266947f09da1bd4baf850eaf5b132423d850eaf5701ec18a57a9ad22266c22157538d225d4abd3c8f907ed5e96276850eaf471beca9657a1897a0ba423383faaf3f15cc060579d89d20f34285579b83860a2abccc76106015c2e261970b0fce22ec4d1977cac0f1cd4b0357978dba105a189c31309015e560c997938fae17c2a7cc43500fe53e2bc8c7d92d295b7e6a397912dbe312a4d4c83f13520a7abc8cc4b1a8e5e4415a8bdd0dba178c21896831dfd5e4677b82b918955e3e48588e3069d5e364628386af171b74b9857898dfe54b2988d31127ae5e1e03f831491db1d8417f48c5918a23b2bc2c4c92db52686bbe89a1050d5c0e36c9702ab6b1334ada578389220fdabc0c4cd0a1d5dfe07694d6aefb1e94369883aaef715bc2cf57798bd219a431c57778de21c62773c4e71dcd5dd6092839c832306446a35773879e1442a53c47b016506460c894a71d6d5dc60b780c0aedf1bd4bb6c5e30e31039e2f286db0e29036e07380db00611ad635a85a4aed71d7ca89576990ea2542bb3c0ef030d5d9636e9724aec31b74bb057638dea1c5abb0c8b928fe014406f81b500615d7e12f87169d6b3ad442b8eb8aebb137c37681ef0ff60a7c214975b92062302bacc7630a755d5e18b94e90f8a171abaac785062d5d4e37a9704ae9f07bc0d59296a94f5d3ca53575190b22f7aba7c1911d6e0ac477c8ccb2e8f134cba34ef9857e3be2ba6c32327955d2e4a8887507f55d2645d8950ae8f1b74b7b4ef990b23be20c8c4cb03220f3cb3d97449df703ac145837106d6070477d5739879e02ca77dc761060506462188efb09965d14b3d819119960abcb9c4191899659ec13996e50dba0644a3f574588623bfa77dcefb09da132c2888ef7057a5ce277dcefb057a2f82ba1c1c308215d0626583c92e255cfe2f58658ae7b0c24213573b81d60a2ab9cc3cf17b95cde4258bdeae6b178c38d57338ff23a5ab98c5e32bc55cbe378972d8d1e1c5ab95c68f2a755ca636c8691082d5c9e12f97258de61c5a218c84b1df90ffe3f087e31cc90646265883309da1bd41b188450a1e1f640c883ff08620faab91c8eb12095c8627385109fef10243f74f639ec608ac7fb571f8dee526ab8ec1a505055c6e250836c83a30744a3f57198f4a33aab8bc94d0bf55c561e6971389d21442302c6050d895c4636e8cf2ae1f0f7c48557038de25c0ab86d6ff0b0d5c2e25e86cd019e5c260d58286ae0f3c0c34897058db21c5ab81c68b0e2d5c063bf831690df21bc4ce56ff928222dab7ec04d015d5bee3b282feadf34a049bd829726395bde0758290adeb22cc45556f386d65bc619e87aeaddf1d743f6873b0f5d521e2738475290d5bb66db84671cd15bae02b82fcadcf1d6c17f56e58dba5352b70c2ff05fa1ca400a8318adbf0ab466556dd8dba0a42b6dc4e708f2143a0b2c0cd02160ebc14e81652db3226c46156d78ea600fab66c75b2d77013418056b380c2050c04c549380f2524ab4bc777061955d601f814f2ae95a560c883ea873301ec1cc568d8dfa0a9a043c09f010e000244fc38711d6227ab45c6f51089556e01d82472d2e556a087c5f9021d59e63b389668c2301ec308566f806e159492c566d8ece016c180566180a60c02b2ec3ef05dd59063b39524ac470cb43a883f30132233417953bd80ae4ef2b0ac6fd292158163ad9542abfb0144b1155fb92aa18d2af8c0550a7114fe3b3805b0a7d572e1a28b888f3f1e7c1a055bf8dfe55ee2798844a7570e449d5556b806a0184b4a554b8c96266a205c05708164bd2a92c05b2a2519162d5863f8c8a18fc36254e58c2a219230ec0590c39259e02a89669227250448945bf8b7616faa60c7712c09520e2ed947b928e21f29dec75b276b101418153b38ea659ba9d7c3e108894eae0b983d4a753106c6cc539f9736212c5cc538b8efa548a99ad58106194cce0bc83daa6575a2c43c53298f160c62980c35309654bfe03096412ad6026a97ec5cf0b02168c6ba52fb84ae552a6d7c5811b5d00fe01f83452a994be602695f6a5ef17fc4a6895ca5eb1d9418152e38efe)))) (q (q (ReplayFast.packedGroup 6 0x12b4251837702ba053c7c18f8f2a021e643de876f1efd002e25684a30f4e0e7c1d18377150e126c1b886c304ee1ac413c95110b4e002c0ae814f1f063e3c68195010f323dfc3b780670f7a152449889868017015c13c82772a220ddc01982750016323c7b68d0306920f0c47888f512f6220421980991f8e0884112823b1fd241bc7dfc4352bd9340e7bd85591a053db613c82772a22027443d887d29c223cc1e183491ef63da40878f9125c63e22647cf8f21420d24bf6400b84f209dca888007191e3db4000887b10fa538444388f300163e3cb4090a08017018c033800b07860d247bd8f691efe1d2cb37878b2a563e127b6c06300ce09e413b951104ea08847df800b042e08547b684351f9608ec8394f6d80c6002ca6f8ff50c9608ec1238fd080171e647b6800b1fd13fd63cc8f7920de002e1a4858500153efe03180671fb642e47fa823b29be4212647c067000e340c64790a12172158c2da90ca9a073dec7bf85630b6a3e0a647c349078623c44bd88870866035454dd08d0b6a406a4c4c0330d861ae435886bf1f6a3dc4816814f078623c447a897b110e2204219902100b23efc4c48099000e019c06a8d150b0616d49db498984ee09d4110823b044a407c7f0843504291e9e4c48c8f0f4e2a6c24d84ad06e23ed46bc4a9b9e820c643bf90268f4f323c4c487a71e820cb418c877f1eb11e9e6818c8f093612b41b88a871312404c7da827305e2233c4be84330f4e3d3402c8f3320963cea3d3cd03093612b41b88a871312404c3cc8fb50e9a0bc4467897d0f52160c47987a7086623440a783c3078e0decbf78a9b2fe2406a54dc14f05b63ed45438033093612b41b886c304e61ae402c97f51f9e170ca748c99018e2a6c1398c99110237e44cd97f9185a0674046886aaff30884104809900c63fb2bfac49b095a0dc4bf8cba70bc6216c70857ef84e640dc02c8fc11ff6412e13e8c989a07323c4c48fb51ee23cb4196849b095a0dc46bc4c8f893612b41b88a871312404c7da904b1ee2323c18f97f4991f1d340278799006609cc13a954d119e25f447987a920365fac7b3837d191e340c1e182af1edd5fae13c82752fe1412e35886c3150e013c2d3849b095a0dc44c490130f323ed413c827520965fac3a682f1119e25f447984330f52406cbf797f11f415fbe1be813d07855fae02797ed2041412e027904b2fde4082825c04f063e38042c297eaa0273ed436186b11f1e40b48098f61009e169c85085851aea0c7c82550139f1e1b0c13986b1065a31f48098fdb00b25fde2d390a12fdb16146ba5013a0263e3a4c4ca87093612b41b886c304ee09cc35882792a22015c2d3898921423e3c7ed85850692549e64a901384fa404a825d04b2a4e438a4c4c6b10d8609e413b95110b4e2a1c026849b095a0dc43cc97ed1e5a2624bfacf7306321dfc7c44989864e2622bf6c3492fda5fbe2c28e00afdb0d247a692af2fd740dc18c877f21314abe1bd83271ad9419e324844493130dec3b8806513120c32543c49b095a0dc4548849b095a0dc45438fb504ee09e4bfb4fb59f6a5fb47c64fb5868a0d248154a8f951e0df41bc904a951f1b0c35c86b10d7e3e641bd8fb4950f4abc24d84ad06e21b0c13b84a30d6209e413a90631eea419c80e8a8f069616942d3852100620b841cf9031150e0dfc7cd85e102694abe24d84ad06e21b0c13b86b104f24abc8318f752fd62a3c2d3852100621ce4398879120bd2a3e80e834b04ee09e454785852ff64142bf5c49b095a0dc454852af893612b41b88a910946126c25683712fde5fd41ce97eb0d8609dc35882792ff20d249578a87006214842d38a8f0b0a40dc1bc8fa0aff33dcc7b38f7106f20d1c54352afafd60d2424d84ad06e25fac53397ef04ee09e495783492fef2a74bfb4a9184ee09e454857f5afd6126c25683710d861ac42db85a52fe94abe7b9831f1ee24abc7c457f58b6e09dc13c97f506925fe2bfdc52100621cc429d57f58b6e09dc13c97f51ee20d1cbfcca8f20361484bfbca9900615fd62db827704f20b7ca88803120362c32548c30105be1cbc0184a8f84ee09e45478a910061406e80d85830afe3dea80dcf830b0a42427a0d01b063e0cb47a0501ba0360c9c79f57f3a04e0c7c82257eb893612b41b897ef04ee09e47c690492fd600c416f902b068a0c7c53357eb893612b41b897ef20923e3436186b10a42148c2d3909d216a01043bb806f2fd640ac1a28753063e2a44aa6858111964324a4a8d410b6e3ecabf8c17102695fbe13b827905c200c4bf7872f0f0a1e4486f57ef8d621b0c29085a72fde0d1c54e57ef8e5e1484bf78349152216141809020afdf0c047b84a8784ee09e45438a8500615fb61a38f70afd71cbc18057e98b6a3dfabe3c2d32f8d5f9e20382feafcb033c14257e38ebe1d7430f57e185c60b841ce57df8dc202fc05c86c5093a0a42beec6cb2e395f6e16582d116855f66106821100615f5e29085250b3d5f5627886fd04260a9abe9c7350e521fc2be8c6cb05925f2a100c4f104020a8abe7c6fd04060a92be6c6fd04060a9ab56c6f92d5a1732be5c4c301920a12be4cb5f05662de2be3c2c9057a31b2be2d43923421564a2657518c821b1277cc5e90cd617fa0c8c1911a8e5d4477c8eb4af831bfc42257b78386104a1d2c5e12a7d0e861d284a10741) (ReplayFast.packedGroup 6 0x432486c877d0b6616d4a9590ef1f663fcc05b837d00c24cac49844738eb60c9cb149048878f4274046902b0eb63f641e3887b10f221fca7095551212043c87892b1216a565c824877f05fe5f9cb0d83ed2102106411d84ff08e50f1e0a788671262027486c8ff300ce593485a408d829e0cb4b6b88d11102023485a80670ab20272046c7a1065a5b5c46889251102232c447808d2ad64ecc1e38fb2811b053c2b1808d219216cc2da90ef1f6602dc1be81108f430cb4b6b88d11102021cb5985590ac61e82177cf8d0066016c02780591f6a40ac7ae8fd9065a053c177886721b2437c01989311fe6593485a8067013208d4808493180c6089404c4867847a021cb59855f0ace1e867d990b5078f16d486442ef865a21eca85954d05de1d441f690df21e21e8486c83c7271642d23d0c6130fdd0f1e2af8d7281ab02dc09e80d48017126c2568371150e002c1e387a106921b0c3588931151a16947aa858302ae219a546c3c7093612b41b88a87001624c43d083490d861ac454685290b0a169c13a8d0504e6325424d84a31e760ac42888dee951b126c2568371150e002c1e389310f420d241398f4d00b23ccc79d815304fa2a345ad4a9b8f2a3d62546c5b702f924c63d0834904e6013c0258a8d12623f1c801815304fa2d6c0538c7d17fa0c7c1958223206e41bc84c961d1fd12a3635886c3009e169c02583490b0a1f3c4c4c7951fa91f3e1398c9504fa1f3c806498184e6325413e87cf009a09cc64a80331aea5fcc3088981185206940d38533124e21b417a90269303029ca9b8ba28f9f013c026804b16ea09cc64a849b0d6212a435f84150c4e377c0d58dfc8f433cb4027804d00963ed47c487792a463da47b88f7b09361ac425486bf1f2210543138980878f002c3d087cf1efe2a1c019827704f216cc7c1815d078e54447bd901b0e96158c34cc6990a5d0f1e3d08f8302ba1f3c7bf808500162a1c019849b095a0dc41398fb51ee21d341968989119e23444798881078e17047b381812d662d6c1618f6e8f9f1e840058a870f9e3d9c7c48779151a2a6c2ac95e11ef52a6e01981431f12019c04e887b29c2542c54d8f710e9a262254dc03304ee09e4a8880571ef63da408795231f212a367c4832d01123dc23e7c0330f9e16dc7c1855d15360c9c5464a9baada1ddc546c6111ee526267da954d1ee11f3e0ae85b71f051e860058a870f2a1f3c4c387a10b6e3eba3d0c0670a36053c1a48033016e1e8484c805b00b2409c7ea82db065a0bc446588cf11a2217c444888101a2067404c47a1829e15643d049878b6642c24bfc5c1216125f64688881010d1f3e36186b10b4a1e540a78349010a126c25683710f9e219e0c38ba28f9f160c86247bd8fc2380a3d3c5f91bf91e862c288668ca312a435f831b12f9002e543801b003a126c25683710d861ae425186b109521afc3d087a7073e002c328832d066225fc3de902d21c61f3c842497f89521afc7b88f891ef21f3e3ad877f0636261a3dec6b10d862a1c35c86bf0f4212b425187a7073e002c328832d06621ef42d383a30066006c00e849b06e2053c3e7897f0b0a2a6a4bfc349024a2e8a4bcc27d20191f3e3e790990e9610cc2c2855911eb25fc492852e8f9f1dbc28d83490f321dfc47a901f20de1d6c3a584330b0a1d144bc8a8d0f9e218247ac77f09521afcb0e831b11ea1d6c4c3c74512fb5f9c3ee48f58d72150435f866120423f8481785850c6637fa3dec01b003a12a435f805b204e23d480f4651801612b425187a7073e1ac435c86c30d7e1e84543801b003a12a43de86510a5224c41958f591e9223d63bf875906361d14a9187dc8ca31ef47968349093612b41b88a8709461e9c1d188f50f320ddc36186b10b4e3d34219858512f219440928ba32c8e26223dec4ad09461e9c1d18125150e01347da86b10d86013c2d3849b095a0dc425187a7073e002c47a82730d721afc3de89311ef60cac84c906f2d6e5874b0990a71fd2425432d8631192e37fc0658ba48f7b12b425187a7150e01347da86b10d86013c2d3804b0f32002c1cf83770066126c1b886b90d7e25f47b884330b0a25e45d1865102ae1ef49db876f2a0234524bec49b0d6212a435f832b12fa16147c48f691ef21dfca9196131f22188c20a89818bf20fcc6f0497d8e961e641398c950f5225e44bf89810ca2249443687bd0a660bd43b5876d0356586c7e284371fb923d636182730d623e3c7b08349009e012c2d390a11fb61614a93400b895a1e9c1bb8a870066126c1b8800b11ea261c49883470e9a553446588cf0ca225f46478f61009e4282647c9310e9a0d1c1bb84ad09461e643de87a90ede2624027901b2a0242324c4c4ad09463cb47a881572a023d524c3c49b095a0dc41bb88f509460e8c36186b10a52169c4c389890f32323c796815708663d544bc95010ca2591c7a84c8f809a3dc40a98ff893133d84026902c930f1d2c01983472a9a232c467865112fa261cbf68f8e930f1d2c29487990f7a10cc3d4876f2fd2406a47ac03311ea261c796804f009a3dec7da8f710e960f0caa6950b11e1261e1a483c311e225eca85843305e224c6498805b009e3cfa498cf4d009a408247ac6c30d623e3c7b08349009e5fda005c4ad09461e9c1cf83a306ee2a1c019800b1f6a26243a6954d1196233c32888f30786)) (q (ReplayFast.packedGroup 6 0x42642b18581018e409c02b8fd5124219447f7492184f209dc29182e1006200cc7c490c5018e409c02b8fd50b02158c43394df20fa0cc411d89208ca3018c1128932818f158c06386509267176ca3d809a924b028400387550f161e32490d48300011dbea65865a8e3f0274ac094c085f70194b4994c0818f534c9d940a181421df417d40a1807e1f3c2568277093609e47c48f59218a41140a78327018e438c38f90992a220dac813834501422e2238fc0c721c60194193814f006a16042b1809d10f621e4a7094950a5e1c7c4b18920818f0194193814f006a09dc13c837b2982236446e88f311020f0c04e83450ac6409ca889098810f16d47d7403f8f9e1e547ac803f095a021c25185b50746031c7c48faf21c60df40a7830d82fa2e2a063c3272652411201fc7951eb21f3c7c4814f010e001c25682770936128c13c90b100ce031c1bb839f05c20c34290875f2a22164c018836b204e016419683451faa00fc43f90d50abe5a8c43e88f307850c3687190b10ede3d640a7803521321564806806704ea55b42a48331126641f4441809b044208d41158fd529f23fba16dc33120f906767df8fee818f1e547ac808721c609d418682e1018e42642ac88cc818f1dbc3e78f89029e00d400384ad04ee126c13c85210ebe54442c9803106d6409c02c832d007e21fc86a855f2ad900fe7ea9027068a0cb416d80670a36053c01a849b04e612a487384150ea20fccb11803f1bbe32440ce88cb018e217a186c0870f2a438c3b78f5900ce1f3c7c4814f006a12b413b849b04f24114193837b061a2374440809d0ab24264a88836b204e0d1495748d1a0e61564837488d875a2e9a442d4f10f61021e0038d45010d194619696d6810f001c44680870f9e3e247ac9099006a194444290272dae1d4c468888112fa55d4ab58067124925f62ac8986924b42c4490c5c11f5d19463cd8327065a0cc4822902720fa0b843c287611522194400e8744911b001c256849b06d62234442c761110a242613a88cd83224032446c779000e126c256836b0ec21e3a442c27904ee54442d988852a863d62442c8850ab2550c8584885aa864262043c75f010d21fe309853690db1a342a9486782ba053c7c141818d861ae42e140a18b820602043c59301410006000808702ba3e0a3e7c79520bd1ef614b8bf88f4f09dc13a864b042d14ce3af83c78b2614ea17dd631000d0bc61948247013d0bbe13b82792c95028e0368006811b58c43bc85c280db1d543c986c30d721de43be85c2801709dc25184a904ea085c10f82590885001e543800b000e414402d804f203a3d14036832320be596c818406d893612b41b88a870016418c7ba800720a201b482f805b203a418c7ba82f111a22204465949500b23f0c0278f45006609d4177808d2bc241543bf877b00ce40c4836961f2bd2028c20c8fe5209e0964af642ef9eea418c80e834b1f86126c25683710d861ac425485a520b2022c2c1861320d610541f98dde811b59342da8fe51f3604e4498406d80b23f0c0278f4500b6407401984ad0946416c11e806d0abe159c82a905920be16d43be95011f36018409c808d05e2034e4668098811b0c8c18c903080db013c7a280591f86416c11e805b203a0d2c01982730d721afc046832f064601b482f904f20620c6cb0e877f20da196c7f2961b0c62325c6158e07035611dc6f1408d92fa0bc2036c04f1e8a016c80e80590d621afc3118d73064614ca003c00b1eea418c543849b095a0dc43a58585011a0d2c80e80072dce417a003c04d1e8a0bec003855920be58ec82a400780ae3f0c0268f45006614bc49089271112220c1778007029a3ff2003c09b000e01b406942ef80ae3f0c0268f45046a3ff2046c6b10d8614a42d3800b1eea418c2c28a87093612b41b8808d009a015c7a282ef078e413c6ba83290a67417c9719030878f0bbc3b297e685df3f0c29486b10d7e41ac31387a6811b1ac436185290b4e002c7ba90630b0a2a1c019849b095a0dc480e808d1e8a01741e382ef03a610246fe87bd20d50f1e7a2901d0b0a413c1978d7485df16143a582ef0442097c128905b1fca3ff42b28063029a58dc29742ef8b0a1d2c1398c2903b217cc299892710da0bc404b8df4811b09cc64a804b1f8601b613e8ffc80172a1c24d84ad06e21b0c358800b1f1a0bbc2d3909d011a3d740268fb5078e01b20cfc1570b022e8a036d0b5009601340368fb3033e43242c085551be9067e1398171033e11ce5d08c93019637d20cfcfd92056126c254855721b2584c840840d06560fbc6b7406da16a0134815875305b6012c7ec8519006609cc05b813d00da404413e8b5b01a2029c442888d17fa217c468819f05e90f1e005849b095a0dc454382ef213a02347ae804d00963f647da86b10d86169c7c683c70b6643242c087ce878f002c86f800b150e02347ae804d2056126c256837105de42747c684732dae233c44480331f6a012c7ec90ef078e128c35886bf27124bf486485b52a023ecc433837d01aa18842958dd890cf192c7f990110f43054c16ac22305a911ce25686b909461afc18f832b2092420486f877f29be0c64b5b93890746196c130967e878f09d40c89010811b002c24d84ad06e22a1c177909d1f1a00cc046902b00ae437c7ec909d011a40ac0a78473078e15642b18565216a) (q (ReplayFast.packedGroup 6 0xc9c82f493386f65a24a60465188820c9420d8d7a8363310c0d8452d8ca214b2490cd270216388a328c0010ca23dd40a6813b1e8a01c47cd465182b2054c0a38f2d00e23d9a296c0011ffa3dbc09e814f1f2a01c479d43c784e609d44da89b9056227221dfc19105ab426429690b0833f1cbc3988030818f01ac63540a38ebe013c1e3406d9ef641bc801827d080a3f1a000c0010146219c03640a381463e243e784ad09360b7c00d82e106d6031a036c0a321323e2403680010f9e12b413b849b04e609e40cf85b71f5e0efc806865112420dac81382d5068a3f5450a804b0061248613b827304f20134519803085ab04f4bf990270f0a0cac16a907d2a523fba328c27704f209f47ea804b0062148c858804b213202bc13a825d032214b62ab90d4877f028c7c487cf000201b42db8faf027a1944806827704e609e413a85b30bc642c40c8855721aa5a1c7ea827d1422318c64580310572029c5fd419f81463e2400087cf000e067c29683be8ca3028c7c480010f9e12b413b849b04f226f4018804d06d6572c81343bf895a128c1d183be8a5b01b40008171015a0004036817101463e243e784ad09360134025836b204e3f541a2852d02a64032296c27312f22d6a1dfc06d00021b0c35c97eb265217320cfd0e3213212b413b84a30d621afc13c9045073e0dec0cf97f3064a1d84026830320fa00c4289840521ce189c7ea85f91559067e13b827304f231fc5368031009640340c0c27d1fa9028e0368001000e1b0c25686b909461d543c887790efe1df41cf97eb0b9901b600380a300da3514862406d800e01b436186b100020b8443385a10146351430887cf030212b413b849b04f242642c08d430a4600c4026804b06d6409c7ea83450ea626020c0c0a30a5a001a062c0310a461712051c0a3218a000403682e10d8609dc35c8279018a01341df40c58f9e000403680a3018a1b0c35882e110ce1684256849b09460dac0c0932907463e2484c8125033d0efe01885230b8503161a180c50347013454840c592423e22036c0010f9e001c256849b094609e413a81a306d603141df8651073e060409a8523126601b4bf9493384ee09e46b6893314d600c2499c6c304e61ac413a804f014e16846788c7f1b02305c06782ad1edd19460628651014625fa1dfc0c5000e1f3c328806d12fe41141bd90e2818b126c25681a306d61f3c00380c5151e0efc498cfaf06f241121dfc6c30d7259c4aa896390b8903163e780c5094612b41ce86510936068c1b58273077e2a1450b8345019e408c55595512c72409a1dfc7cf018a128c256839d0936068c1b58001000e1b0c35888670b420efcbf98d6d12430d1481343bf8d861ae41df486784ee09e4290804f00610efeb3885c8818b12b4328849b03460dac00080070d8609dc35c86b104f23dfc29185c9018a00c402783be818b031425184ad073a1f3c7b98f6702960de40c189c0877f16841df4651893612b40d1836b018a00043e780070d861ac432880a310ce168449089258aaa4262490d7f304ea06446d7900290fb2f545b080cf1741031ebf980c690cf5fcc02780c7a04e0d1406346518a8219421dfd6711f11068e062827904ee544436186b10b420b7c000804d0062068c00383bf04f209dc16f804d0062148c328c6c30d72170c296cd451f110efe13c827705be013401882ef2a221d841df878d21310efe2c0855515f1068e2918001093609cc25182751efe42342c08a2514aa401413e82ad05623f2c4fc8ae304b6142a0cec2df009a00c2062d03f1f0600043e7827704e61ac435f8279018a0c7c19290c5276e41dc16f9511009a4ef4289803121223f3c86686270bf228a413e9008818b0004003827704e6128c13c82752012031416f8761009a00c41818a11147e0ab415889e3298629ca062cf8300021f3c256849b06d64edc1a280c5018f09dc13c8a6714d200c2062c27300963f3c13e8c7c81430ac41df403f864e58b2000c03f0f9e000405080070d861ae404640a18d8609dc13986b104f209d47c48f59218a42c401a88670aba146c03380c701420d1481382df2a22168484c8cc515ea2be4062803100ae3f540d1887b013a026c193833104420894822819d20f9068ea708863034614b2050cf891eb243148588867018e019c2ae80350d8609dc13986b104f2028481382df2a22168484c8cc51bea2be4018805705ee3f5473181a50356026cab9852c8143019c2ae80350141031e033855d006a09dc13c85812132544481380a1865a58fcaba4001807e1f3c00384ad04ee126c13c852301420b840188033124a3e247ac90c510ce031c3af951100b20dac8138fd5065a0d143288575124224c486a823d000221ec43e950b11e659741e1907d06ee53a420c8435086e3fbc87586312cf924c613c82770a460b8401880591faa552c7f7899b0a6e08943468c26924315d413c82770a460b8401880591faa5444813849b0952159c2e8899b0a6e4354309868b21ce10541f98de48ca33e2413c82772a22409c1a2832d0a460b8401880591faa219c86280330ca2159c86a954b1fde248449846519f1209e413b9511204e0d14196852305c200c402c8fd510ce431401986511fde552c86a823d0002248643d888712f2035a063c7cf007e24948628f5910ce3e2413c82770a46028417080310066) (ReplayFast.packedGroup 6 0x23c13c82772a2212b413984a30d621afc84c8f891faa3ebc4be855904fa42c45aa907d2fce067431390e7137a0e9c2fc8c9c9743229c1e3818102e604dc03686c30d7209d43ca814910fe403483e93bb0322023c04b819d0b99229e1e3801515f214cc3ca827510fe403404188d10321115622a907c830306045c4487fa08a0c8c8134181830221fcb19806d1eb121fe0c0963304ea064404a809716aa229c299805b10fd2d5625184a9089a0ca4822878b2cd2020ca9590670aa5229e13a8191012e02540479633095a128c83e9099033a4114191902706c20f544be85b5074d0676a6f89870f1659a40418fef06ee0e442a984191f5e18ac14b88a6830309d40c8819d03020f1c04a809710fe1e54468d0b10ab2426243fc49b095214cc2c9875f10fe016429b87950bce10543488b4916aa1f8c87343c780da2a6a0c0c06d0ec22be41b0805b00ae014c17f83db153609cc04a809711a21e5423d8f8903022d0a0cec49b094611340ce8361078d11561949044833b01b43ca81499eb20cbc813406d8d861ae413a819d0292064422a82e100ea3b74433962b00da1e2c492817b16ee17323dec2971fdd01b60a4806d08aa01d40ce8275032258ac5d08edd0d861ae4b65961b0b9a01d425184a90f7a266a5d0c2e100ea219c76e82d50a464ca4b34899b14da0e440258ba513930824133445588aa052457a879513912dde13c8275072204d23dec64b20cd1156036879520f90f1e28783da877f093c05441a386ca03e20a4c19d00da12b42518275077e068c0388075073a0f1c05281491fce413c7cf9033028e0a5c1bc8b728293068c1e380a500da12a425183bf00ea11040388015033a126c2858bad0f7a09d414b84550a5a05240a3876f20b111565bc845516ed0f1e0d1807700e21b0c35c83c70b991ef67cc83251f350f1e6a283c7033a128c036849b0a16068c13a82730162178c03a8071077e3ebc83e8bad052e08b46098bf90596303a1e3c98903450da63b083690601068e0008049033e0bbc0d1827704f20f1c01882e10f221ef21e3c001033a128c036849b0a161b0c35c852317420f1c5d181770b89287e50f82b1057e28b250fca1f05662ba25d0c27304ea2e821dfc19d04ee09e403980010092068c5ea87bd05c2219c01885232bea09d412b83be97ab01cc0008049033e0bbc3c8419da01a0674b158ffa833b01b48008325064206725d6cfe3064a0c847f28af51fc127268138321208906767fc8af51ff901b635c86bf04ea01b4130825513920674170831b10ce196cb15899b05aa23325d0cba1149a0b1c5064ba1855e0aec50f476f8b2e569a0cec06d04aa098435c86bf174206743aa876f271106764e48ba10a460674036826104b612b425186b10d7e40343de90d517aa188484c8c29180a29cc2da85b3074e438c8228fd51f123ebc1bf85f702762eb2602d0d504ea3012614c27502f630160c8856121892f564e4806d04aa098435c86b104ea028c02788670e2a02b40c8816f04ea1a0c7f78faf052e29625d0c9c900da09845d08ba30f2a403413a80ad0322013c16a4ba382d205bc0004ba18f2a01b412a826104b640346a180a30d7e1ac431086b90cb23ebc86a827521623f5484c8fef0bee0a5c3178d50939309d40388077174240340c8806d00e201dc5d080a51392350a5d0c6b90d862e8a036c6c30d7201b45ea8ba100022ffe02480ae83470da40d14ba1974201b436186b917ab01c403b80731fde2e8e6a285cc97432e2403686b90d7e1e545d08ba31fde10e45ea86572d5e09d4058819102f62496862892521612f560368b890f2a3fbc13a87a721aa02c4057819102f6013c862856121312e9636186b9016205ec2e44ba384ee09d410a8fee974309dc13a82171fdd2e263ca900c95eb013457c498dab5a2bd2036c06d131a1e6c00a804900022d6c00a804900021b0c35c80b102de17224c6c06d131a1b0c02786b1009200540008b5b16c316843da4b5b82f602c24c6c98d01612bd6aa38b42931b01b400a80490002013c36186b102f60f3c2d0806d0096013424d84a90f5e1d74ac8419f84ee09e40cf406d80da02bc4c4c6c30d725512036c0b102ee05ec000807513121d84181840500d926263ca87bdafe6417a036c0b102ee05ec000807700ea05c4051844d0d621afc3b085130606189c036898903c209cc35c86bf04ea1a5c33094cb201a088c7c48faf04fa1ef2036c4a3095a0e74000805f03c209cc35c86bf0cb22bd416e806d1fa2416c7d58f8520160de413e822317fd01b61f6806d1f4a42347e58f7f016e47ca036c27500da3f1c7de8557032101b63178273045226340368c0495f30d84bcc4af58d7e1ac431086b903c21964820903b206e3f044c6c62f0bee08a462947758eea2632571c75b2a861732556c321083633d2555c79521bd2a463b1887e951f525caa64a8d895a126c139827901f603fc029836c950f15642a44a7382ee495a536c27704f20b84041803094d34eec2e44a558d8609cc358827901fe03e402a859e942b0e4403d93bb1429067613b8279033926561bf877113292896377829c800f09e413a80712d8a001a4bfc55d12fd285636186b9130e170a4fccb83055a2d9a4f1c85110ba2f4a4e4c0a300ee02c413082d4937b41141bf90e2930f020c994498184ee09ccb064963a08a))))) (q (q (q (ReplayFast.packedGroup 6 0x3acbc3499581da5e6a4c4c6af052526067c38f850d8925fe26f845f03ca0a6446188c111d6240ca50497d8426293a4bcc6db2f5d25d6a8a829a82cf0a74b6c8166836302dc01e81b092631bb40f3829a924b1c04491c1232921199633294b092131c0c27c8844919b52440c848a78dae0a12452c62d247122462b785df0b49221e2768eb690ff177c38c47a78f4e17223eec0590c165daa3dec6e305211ece06582848f4f570403e85c28b3338d475b83b517b9122e27c92ac885b16342cc86c4885710b4245842a863b0c74153471f80a20a243d995fc8e2b1b7c2b787208e0f01cc0c7824f043505f613b827902f91156324880c878f1d74b0142f3855a0ae45b342ef87e60bca005c0810c96002a0cec079043d021e66280c91be900fe01f8a9b05de021c062c0711745021e0438aab018a1c1c03b819d0a520f1c16a419d9556021c062870700ee1b0c35c819d212a028c2e2419d894612b4555808705de03143838075073a02940398077026e00340ce80a320a23e8481b8fe908aa0de41178c16833b1ae435f80870cb2128c256839d001a2aac3d3859d0e2a42a40ce8fed0c5e360a38ac05f001a2aac2ad8fa51efe40ec85880b71a8a265485c47078ede12b413b86b909461ac413c80010e3e167438a87a70a4629b4018839d0f7a1f7482890951f42400c81b870706f22ac23eec4a3095a0e742b0905b1f5641041bc8ab28f7b128c256839d04e609d40ce90091562290c1598a168f4f1e9c85690a90ac242323d3c7a7212a156c84847a78aae15548604455a006402c2ab9004818b0bbc3b78087001a2aac36182770d7209e422a80010e3e031413a81911ffa3e5425182e12fc22aa41bc8ffa88ab12b435c84a30d7e09d403b807500e602941ce86591afe307c3d38fe485df115482f800d05de000429684a300ea12b4038839d1716115449847a79fc60de47c9445585de000455583c79a8a01dc22a42ef8ede0bbc056430d8ea60c32177c76f15561c7c4c44087878e021c3b78077015a021c1e380770a461dbc13c827700620004555871f05de154c32586c30d7205a42e48d45201a3ebc3de87a68f9f03bc3d747a7801a09d451e4087878e00fc0438f58878f1e5401f800d1556417c7ac90b10ede1e9c38f83c7201a00047c4807500e201cc8228faf1fde1ddc05b829713151e9e3ca803f1eb22aac36186b92ace09d4000859d124a23323b7c01500920002186c04706191c960378974833b067482c471f82ee1dba2a3c0470ea6553222ac6c30d7201c42e6403f8f2a00fa1e3c1370ede14b21b4c0252b310c3629794d32a990b6e16582bf17f103561598c00813302645a481a716b902660d581a91685021e3be9631155500fe484803f1556167482f800d095a09cc2518275213200ec2ac856321624314291808714da03543b7904502da0e74498900d0b6631fc67890e3055a0bea043c56521aa158c8628559216200ec25684a3002a0144043897d1faa438c2da8faf0746018416d809905f621e482288a50f16266ca74952b0c561064b278fee85b7088411287a71fdd05f616f80530061021e0ae8143010e431206ac13702ba1dbc862403f801a2aac00080d502fa01ec01f82db0002017c296905f1f12411487180350e3d00fe0be85b7000205f403d80d50a5a0c3482f90b11f12411401a803e861b25fc86242db8002005485882db0aba431216dc5590a6642620bec00d0a5a02140be8b9681ab035482f41a38b26543206ac00100fa020c006893101a9067681f83791f510356251800100fa12b4041839d0a5a0214186400d955600343ca83c712c60524047800101061e541e38149011e00044b1807b01a9052682f832d204d03561e386c30d7217343cd879509521afc4b18785029254a43e7832d21623ebc7f790270a36019c0a18761011e00047c48025002a00d405b958506060c04202840706863f543ee818b2d520ddc08888911126221c431892d01aa1c9454385752a1a42620a4c2db20bd023e0298368811b3d04818901d06463d12006c795001901b602d8af8801b2aac046806d011e00343b08af906c2015c02997e70066016c17f83ed1eb243547ea8f8921ce426411e85f70e9e59bc49188a312f206ca006c06d1eb201b40bc800d002a01ec7d78149026e04e40d18f8882930234047806d02f205247f790d5001a020c858862f0abe409c01c823300c6151a006c08d011e01b40bc81491fde409c01c90d50466018c35c86bf063643ac32d819d001a21e404d855f133642c2006c6310466018caaa888f114a55fc85889872cd20ddc1c884191f5e00340fa419d80da05e4139813716ee3ebc09c81451f1243141b2859701fd052613b86b90d7e09d403f94fd086a537c32b821e811f01b4047814920f9023e036808f011a2be41b08053002a00cc02d93bb033a4eac7ac806d011e3ebc871806121aa41f47c490990aca091c05b813901364bfc43c90b1111e5aac4c3419d811e00549dd819c811f11547ac408d811e01b436186b9114e21fc3aa808c914f1b0c3588af906c2014c02d8b6090ff1b0c35c8179142a29a435c86c32a8205e20d1c27304f2068a046d63b0119067635c86c3142a17220c0c059130105e643f8f5882e70494028817e811f229c1e3818102e605e409b8ba10ec22be41b080570f2a403413a8191012e) (ReplayFast.packedGroup 6 0x496602a95d29acb213c6b24e139be2384c4278e14a4af13aca4852398dbe167a84ac471049532762628c132bae327281dd03b0122425281dc84b18b93ab63c3880a8dcb13742718eac870f1c04a4d429d89c2522c473829d070e1b9481d46a3a9161a8c7968eac8c731fec2f4866903de18e28fbce1310963852817c8bb205d47ce27084e31ac9339e70980c919cd33a667480c91c2942468488e67088946e635e86af0c4145a6472834ca08b41149ad514ba2960ebc1d98d76a29736141dc8ddaa2931c0ca5a49758ff617a43768974a2230c8c8ee50e3adea09327aec6d121c53d56ae080152b513a7682f80491d393d367488dab1c5a3d547ae8f4d02160c5469c90f183fe5b8a877d3992e9a45f2873c6d10976438e0d38282a1bf0d7c20650d980e201d41ce50cd8f92586c1ce4ef9834e3be2865c4cf05ee40c2864c6ff108e21143df8800a183127c28750b9803e0c5285ac77b2b3e202a140c0cb050142c61d98e44a15b131c3d950a986620c9c9ea50a7864a45a2846d08d11813b4e769902109da4212850cfc32dc5426626394aaa0434d1c7924ed3a04253ac7f090991da6212c792509d8bd225d284cd021099e0f24288509590963742848c3e108814236456824aa0434084842cfe11d9d40be4d1883aa04340848175081854e01e4a48507d899e0734078828aa0ef02a482f804b051541ce99c924106fe4d42837d11123720544930413fa22243f409f9178a0db0ecc6e6506b80e60852831c4a706d5417e02480aaa043408482f8f252ca65aa423a975510864d1a82fd02120be11d4b294989899e0ff41af84051311417e6e69021026e417c1ec496580e204d400b8964a0bf11ec09b80b118b2391475480910612452a82dc3091d5141663c4807b063141563c795430ef6210a828c071015a005c09a504f8be21b12825c7bb2f112266453889902c14126824832f06524c8a824d14b06424522822d34106524562820c3e3096540fe47f88b0a0434084b294fe58e020a9c7f29490a0771eec423503780e6086a819c7812c0e202a818c04906d540be2678510a05b5d5418b8842a057006410d502787460e743c2902380ea586a810c4cf0a1d3a7600f80fa861b024c1864e399c720c2474e501f8cd652c21c0c8c3021623ac1c0501d83ca10a27f9d7551fe5406e3779532a0275aa4baa94e9062a5eac808c07f2d59402e00a8314a0071b8cb584ffbad8e19627fac31729d20c5403f865c9fe753a4bd585c692df1c0c27c896e9ae7316c7238d631ae63aaa7eccfd91d553fbe25384149fdb201c4244fe9893e0f8c7e194909fcf080c1334fe583f23f0a7bcc7790e891a8ea45810b1ef21a8c14e4fe38c22122a751d2311ee21e241cf4e3d9c7a0c247514fe190b23c927eec0cb29013f6e25d87b29fb3373c1848e46836701c403c8264835f09641534005836600140d74fd585ca3dfa35ac6a90d693f4641b833d09653de6137948b11ce3de44854f2d8dde3cb27e5c1ff2d9d3f167088d1519c93e3e7c78e44900b03dc40240b589f2041405a487190e2230a7e1c12f2b9d3f06270829c9d7f16a475f4f8d82625a82096c12d1f19360608584e11b013ed6bd597569f670c2499d4faf91ca22da7d5c49107013ea617b95a89f4b570400a88109f4301fc18c4f9f8e06526a7cdc6ff108d3e663f584109f2706ec0e680309f23136426d8d0e9f1f042c6b0496f92de01ec05a4f8d824e00c27c3c1b700613e1615394b704353e0e5968b310e893dfe1f180309ef707447614f798702108414c4f75933220ea402c6e30525200640288009ee706ec0184f71873e3da41d14f67a8fe3d9c1484f6d89b6135c6944f6980f6586a7b3c05101f93d86148947f00a220427aece2d1b560ecc9208f559b5638b474897ab1e993d46b1784149e9b0c241d993389e9354dc8ef9349027e49027a0c15123bd3cfe1f284b29e5b042c14e4eef8e5a1ca44074d039a06105276ed48d0a090ff626783fd2601398e013821a9c0f21647674e038fae1d126fac6ff108137be03a83149bcb12441c14de3817a0d026efc3bb1c2137661fe84b29b5f1c0c27c88488f8f1f1c3a2480190021d1264ec7a51939360e42c8e5c9b031bb414e4d7f820a52426b9c10b03ca0a626b7c4f10965354602991f683a313440e84d4183de1bb414d4d158dae5f2a681c4a706e532760668350992b1344a3f4c938df217220b2c4e102c92eb65d28bac85f70c9c17d4c9184e65f7a178c06505e11ee600b87b8942f15bc50b475189d65dca332c6e70cc90bce15a82f285df1d441774a8780ce2a1a647c2c52fb931fe16997da98d71344ba14c53897e5c72621c04524b110be0ca842e84e301ac6a0418d84e206325d0c4c317412be63798af898571bcc4bc48a7898e229a448c6db112130a603b8a72983f01bcb4b4c178aca5882087c045021d304e262977c980b134cb7b41d18dc207425fcc64d1ddd2f5627595ee922b09cc48a499b899a0a3a041c08313350c1602d8304975b1c0c081890929361e044074ba589d65f325d1d78306992e8636a97e496ef1b5430d97e496c31bdc348871696bb54342ce836a96ab1b3c0d384c705052d2637a957a95f315bc2ef85c8955312e41dd850494db1b44be547b38daa1eca534c4f502660aaa327c7870c9e154a50bd3a70b4128562699760937b)) (q (ReplayFast.packedGroup 6 0x57041b187d906d1380ea5a8e030d89166e9ba8341026e1cb440787150fde1da4b01859b06e655e48ac815123d1580e36296b10bde0fac1b149659b9a0e8c1e491692bd22594afec7951f1e492a4b2d16907460f246e684792bd204dc4b287951da64562af4d02109da0d044848703054e10e424082550f2a4564aebc0951ded45a6810813722d2573aae9c369005604d27f1d6a51fc5573ea7583d8aaaf1bfc2d9952ca3ef0fac2595169a0420e8c26597a4a297065437243a387464212372c7d907d50e8e1d181372aae1b9481084ed22d25eb409b81030e0653fc5d182a70c2202cc12a8bad0e5a415417f90ef1b993f1626f914a9747534c1ea43a3a04204dc1d180b329d60f521d1c44d1b9a0e8c1a08f2519ca39fc7088fc52b02131c06488b7116a1f8c47288f9174545a68fb84fb03be45a28fbcecf23ee1c748b4cdcd0682316473f846522d147de81084ed0e060a9c48495cf1f22534c8fb80b2ab9f40842768703054e242409b83d5016614448fbc4392da545a66e683a31e4a339462c8e7f1c223f14ac084c723ee032445b849122d1572e25f86d12e113796184845d1bca5cf26f7c3151bde01fc13155bd87aa55ca079c6e3038203caad3d5a7058e0aec63a55a7997e0abc69c4d29ae460e12659ccb3055e34a2654cd1b055e32a2acfcc8b055e33f2687cd0f055e327aacccc230582322a617cc9f058230ba61eccb3058230f2402c4d310091ee60f287b8a3a753b41ea4f2d89d6474a271c4e31e59564664f8309196556163c790eeab0337341748e109f8b3f1479240f381e60a32878cfc321e200c2aacc7872ab155ee2f4852b0bf555d680d88c112061fe480e4869866e12f44345573899a56f280ec3df08a24072ab6c4c11075324e2f38c92aad711441fc554b802e009c0ed4f0d9e4a3c3470855478b6e53faaa2c7610f5d433625f90cd25fd550601480230269520e62c8f1f034a520aa9bc451085154a627694d6aa4f1374b8755158dfe1d1440087c510911f6e3ed85ef07d552c6a8a94b11cb9545623184531d21543e35496c883ef5f3440641f3804e006407d400983ee00240f950cd83564332a85c04901f553e639487cca9e30c1c1c254d789961442a46c51b29192436bd3890ca9a7040c1ca94fe83431f4c405418d834206327f6c4f31fd9533e0d587e507f152f63be8744a963116472954ab88c61412a50c701092a5242a46c06f2d72307a3dcc4df11fe522c2128299060e04141ce43978f7222d205ec3970179520e33b8248a8f70144ae94e8390963a0a442c75d11090e263b08388a7770ce4a5e836d2767014c246c75b06050e260268302870b0e242468384a7571d6c1b753a7860a25849d24c3788ce11c461b534783565ed2980c77f1ed14bfe25f86d103560a0a6a0c4df1a814bf639487eca4a30c5cbaa8848a3ef13048fb8d14a407016c92851f7834a477645a88f907e9452e0f786ed08525d6c14d50cda99e0fe2858c019004202a2817c6d7098e40bc453507386e20db4837c05325e941b683690b11b0940ee323934a8f8f05148a647c18f821f1a815cffd205603f23cec79d0b993ff600f801501f93fee015801d01f128962728a249f2353fc27a8511072a040a794c4d11e51316e62d804d08190d061a08f249e9b132479fc4750a1d3ca60e18e492f0d0d069a394eb06813c3e3ab87eb0e6a1e3a786c7a51e153b4e62c80911b99389637c8ffa9c271cec399880e9c0f22b44604d73877236aa6b2c33f2f3d33a637d884899cf5d6c2124c5b881a4e2c1804aa98ec21ec23e1c7c30f921d12107c20f041600c244cc38100fe0e7244bc8351e7d1b966e683a3877238421c0d0cd07450d067699301229604dc1c0847507a23ffc7fe847707c2145427986e5229a381c44b8e4709a212cc83b801f00ea01c41a087bf20e5225e09b8d6519ce477a1c0d30107023ca4241479f8dbe543a372ce0718b50e06769813707aa0e04351c4ed2d350e061c084c90a290e061c08514817b02f43cf43818d463b4c980914b08f60e0427591f70dca1aa48409491020a226406688970dc63c3c7864899862a2aa409b90f923ba41dc7ec889919c91b9614886e5112f33a467346e5955204dc05890f887034c0423d8ed32296225c8fb8e45019a0cdc37283811e1e535c674c84b19d11a8e351851498b74bf462d4d65a0be012400f80f88d47030c35184eb25fe1442554cc5920764bf2351ced32602452c22688971e523b3c7c88e1309722aa448b948b1c4a35cc19b86a31ac93ca676981371fc20f447a648979da64c048a5847b1c8a47dc62c83371e52131444b8d60827f04fc8378139028a480a7b9c7d329921faa48ac8c10f7322b412445a983a2134413986e30b5224543dc8f72a7331f849944f739ee63252724d38b2cc21032712cd0f1c9230bc80d8e24a6033f84980538b881a1d9420853518f6a4d3a980d3011d9d3fa63808fe8a65715cc07e5329898a0d44991d5d7107535be1f08d6e9d7f327475f509d8dda19ac84e530181664bfe09b8ed307a931ae635849f2f594bf60488dcea3e71eecbc64897821647cc3518dcd112e02440b04f29a3e6358c7948dcf1e5a042c97e43819ac635cc7ec8380a5fb02449714f0f90963c3a971d6d902c14ac602581d69f5f3ebc1a852af80f20852956c47101220932930c3370699) (q (ReplayFast.packedGroup 6 0x1d8c209506d8eae1d6c20743c58ee20f127a0c1a70491340e27384e929d12d1602d8d0285e71c7417987050e3a2d141628b5685e70bcc1598b4299631fe46584b7789860edc5bb43a39e820e8caa4815502be43f27a0d06d1e8142a6854916f064a462234cc57f0e961a628afd38d22da0c7c8af538d865a0c9c9c653e3ab72195a18ec7892b720c729d3d50d082531960658c64a74b14ec00d87449f6b03a401843e387c213cc220411387c6044a607c7c70286052c8aa42d180f60b42307c017002a04d2302c60f0c090b6e37f8daf09f25a4415342d18dfe3ed473384f31091035616880d505a2303c1628c6c85a30b4416d40d5857203529c7c75f0a6d477e24f849508293e1e0258f87015d42c6858846d08b233d287cc143027a43e28edc07722f3013405648bd917a0a6a3e3d2410f8e4d228b5c0cd019231c26ecc04d238510062008dd88bb320cc1f085d8a2d33bbca7151619836116460e514ba2964584190832f22dd45869ea83232311452e9d0938f0652458287dc1c7036e3f0a63fd3b923520c8c9f04b4b8e0a31fc0ef8b5f058a2d2a866c7630fd5340e267805500b2340a836d06d23ca053c8aa506d82ae057487c4fef894e126420a4f41a6923d048a64f7fa79645f419493f29baf154c39a85f09afb1d6c3ab95b306de0db40288fee9ae30f8c0db8198857f5f1cbe482cb057e2d5a5cfc5eb0e4216ac32c488d911a2e7a5d5d4bf1efe12ca5cfcbab173e41b46b84bab9bae35f41dc8baa9a170df41bc93e2911b35b44464cf18e6a1ca43f54b7396e6342c1da83bd19e12dce5b98b7907622dba685cd0b076633da3dec0ed0f7942c667b845d1a45423626e973ca0db0eac1d78b8ea0b71aec2e6503788d6115c5c64f9988221f4c5ced38b1f3122364468b9d076e2e2a6b6c3bb076a0ef46b6502188be2ef2731c01f1cc52e7e1d983ab173d3fa609197ce9fc7008400a81dc853f1bb40f7829e9fb315bc07785e12a3d3e3e27889249663048ca7f44c1898239fa4cfc4ed1f1d24162708930910b483413e92c289834084a758f5109da39144428ce52efe539c7928f0b07520f3c26095811c223c3419b834f11ca267c3f18c12910b4084a758e450dfe54b47a889231ac213846e684ed108a1fd43dd88851d522cc422783df2e7a24144758ed31c223e3e26597729da70eac7694885a04253ac72286ff2a5a1efc3e28f51124635842708dcd09da2114a9a84671f1e11e4b6d84cb1e4a1f8c36b8dcd08ce2cb4ac08e1107560cdc9d388851e163c340679328910b17842b788ed274a1fbc44292389f1f3c7c62c82ad03ce24c470394829ea3001c5f74ef7879e539a769c337070538f624080b291db59b447695db0b45373e0d591dd25fd3566aa187792b8d343e3f290cc99bb40741ef8869120132ce33b81e7122a24c22dec5bd2ae5248e38084eb124530de1ef886886670aec68d4007a10a0ccc81084ed000e0d04bd695ba870b576cb75828a800f408427694eb186e1bfc422952d0fea1eec1998007089a41b47228f8f1b9a35845988ea91cfe13841c283df2e465cf261bd0212a6a53ac199800708f256ec1998ed31c8a37346b08f1f18b230dc6c0867703ce4232654c4ed2f8130f63b287ec800f40840038c2f899a5e925d1d5412ba61d120ced11103392cc6722905b1b990cce00383332ae642124c4c0f111c30704145433391c20cca21dc43b22952386810890902061e0427c8703000e09cc4198137099a52fcae194ff21020a9c2de8ba3131241f40948b3108725f647f495091ea116f648484cd2b8613e438182a7087253fc08182731066452c25980bd06c6590c1454007800e42121d1d5492206054c8bc4333a04204dca6983d8800f001c1d1902109da132c28797410a2211341d485bd1a1e1c74acf96db2f5a32cc65483df09ba0c246178333120a109c3fa87fb108a1bec6ac82af19b90cce47088eb066605041c24c2fa09640822ded021000e0e8c26584ed0a1e5d0428883a9089a2424081870329fe0a9c3fa87bb020a078421c85bd185e5eb46e74c2f987a30bc71cc309070a5c8c2154dcfa0420e8c00385bd1212132c276850f0e060a9c21c81030f0220cc13a94bf29fe14447f19741229612041b184b3174a2eb44b281f904a20cec1a995210e5a1d0487885b700ba4154ac78e391b9e39fa71cd16b02aa43ea6e7d5911fb23bdc04a889f1c7a14d471c80cb0ba6440a44fc7e7035644e22dec909099613b42878703054e10e4a7f810502061eecba08511075256646ce8c8b1b0a5eb42de826d09ba373c6c883351056131c1ef889e800f001c8425009a3be453409c924092cb09541534007800e0e8ca9490208b3742c481b43eb809a02a2003d021026e573c1d1859b06a60d841af91690792132c81084ed1b9a0d044b284812f8240842768341106616f4003900907d612ca804cf8f1f290fae1a087d907d6008400c8137015a575c7c7910e800f13b4419813722221bfc372952d096616dc7b780072012054479d45bd89da20cc13a96511759166e81084ed2f8245a46e683a3079257a4afe91691b9a259481083a3079213b481695e9099620cc37f952d0f0216dc3df85bd0f2a40341a0813722221b94a9e859aa223009c01081348b3737349ba813722223d542cd9602a22304dc1b9957922b2054488891daac07) (ReplayFast.packedGroup 6 0x18c007909b0ece0b7c35b85230d5e20dc36084b12ab2590430990e90edb2054876474f80c63d6a20fd68704c210421bec13b245d003e03184af093a12940078f5b009a476c3a787610eca4384874841f0b6605c40bb817b21ca3ec47c590612a020dc41a4837d1bb9107e8708077015e14a4360849d094a1abc25590c70b3e15842bf90d72bee5a1c13096c11fe211147eb938b20fe43b420f83f11ca11d3e031800f1eb601dc02680af23b6148c41b84af0d8220d425886b7094a1abc25586bd05be43e4aac874506020c0c82390ed0f0607d4863856121ae57dcb4382611fe211140cc907f083e00c406d97711c4107d616e83ed015e088428c84af0d8212ac35e817102ee3ec47c580c100d600c47c3818903323f5c0d895f70bee435a031c2df0eb63daa007c5650ac6146429490c721ae306c06390e90e9e23640078ff1187a43b4b349047084612bc35b84a50b6616d487283a71f620aac1bf8d09052e403a007cc3d094a12ac20c844b010616d42d9862b1f62003c008c141201d003e87282df21f21d848708799187a43b43b68fb1130e0ddc7f880c721d21f44007895f11262512007cfb1130e0ddc7f880630956003c0088111112a579c0fa8221044a3f5c202906e91b330f487680c721d21f443a78519010254ac32594df2ade1dac2da904721ca3ec416e806506fe35ec20c831111ae23644b988930f3243840478f8b02725b0a6bdc2590d6e1294a4882189837021425784a5095641fc40995a7010254ac32590ed2ade1e2cafe85b521ca411c1d38fb1065210741bf8d7a902741fc41a86b7094a20cc2558ff10462419c82384410652106c60d8da3102643b440c87f721d2366c3b296010fd5204e41a88330f0e204a833d66920ce020aae7d637201d43e641b88350a4643e2a8bd6410c2a573aa60c83510661e244044c3d906a20cc61e4ead906a20cc7564c3d8f0e192440448dd80b612bc24e965a818f20d4063488180f2545a063c4071879000e0329609216616cc2da90e51f621dc4a60814311ba031c4408002ac13237cb0c960921c925164a2900eacb759e42998370acb30d0cb29876700ca41843c190e52cb23e2c4b390c702ba24cab2cd6530f0643941a1806520c2053c49956098b6e3ec2ad3d6912ca1027e04f8241201d52f641a88331012202c31584192c1223d27b5c837106a148ca5e4e29831e094c10d4035806a00dc7b54e238b0a14ba554c83706c22aa2409c649102532fe71187f71c51301e2118633180d31d632c880c980f0dec71142bf857e569c5c18bcd05622d9a06ac0d5180e31d415b82ad197d31d669c82c318e938868309047095e12941cf90e506f6418483f849d094a142c80784fd1c41594e41b883505be14843b38744aca342cc84d85591eb5151e3bb831f04e2525c2a3554d868e55328bcc07522f1593e388863eac971d8ca4741d783ae5eb40ee564797ea1e945f15643899a0a2ab1fc1a7072e3d72b1dc2c70f6558de1538190aa5f1bdc27582a6a0df59a44c396eb09de54bc2428444930715bc4c140098c5e002246ac40720dd18a6039804b0c510f06037837b298223541e05633831606c2acac35f2cd902760328327013923d63bb95948867161402088f50865505ea0e8557282d58b6993933b0646453a17ac04705e95606ac08e7eac5738243d28f02a7af570c05984cb07a94e8e270810b0dd2059a9c8c6f12e7d17468c58bdd0ba22f8a8c5c5d70baa3b7a8b8cfe32049458e6288c2d019e3022197c32f22c6462c1909170865f4e8c197832927214e8e9d1832327ad58968e185cc934b012c4d2562382f602cab10d6211b6d566626495990a1d58866128093172d523e36c868b291d5876bf187af106e5a62b06d0992c4a0a6aad1cc532c4a24c2421c4f71085416625f8282949f4164527510385fa0bfc00a87292c3518e6376863885031b541404c6b88f631aa7a4d5a31e91359615b9102853f137c14f4b61899a570a177c6d916c1010e02182ee8ea3132c3a84c8f897e323a095c12b1ac9580e256803f0f46126c1b84efb89a63bea664c079199157f604097a8abd31cbc3c94f9389a23e4c7ea8414abaf0c7c9ef55d38a9a5522200d553201a0d648078400a7db048c0c253d3a7a6302c1628c6296332c6408053d385660ae45fd461d881e18742064b19804e075a526c5c90ae60402165c7050595287e00f8015020119e6336867916310b2e50f8a4d05962832514ca290fc228e2853d0a727a60c9c8c150a78662429a9e4d17727920ca49f652398c2a48e2ae7c6130821440e26d89309f83042c7e0414b827e050c09e814b220553f637c865882af05740ab90f4a0b71acc82d52478102154a8dac01f002a03e287cc78b0e89402680490f9221e053c8da4c0fa9fa195a3e3c7c7181e443c0ae9246ab8f0c8c9ef55b9a7ea15649fd4b45968a14e2ad9d48323514e9e9d38626ab3f1ca42a9559da9da0f42527d4fd149e0c5aaccc49f092a103aac8d6590b99563e013801901f947962c291e4aaf3064c0eb538d85be4e327d4c4cf06da3ea41b850a9a1524182aa4c6b70d82170aaa0c4c92b390bce38282f2822717b4089553d858a26d26b7c2751add547eb20835f0b4542a67ad833120fd3dfe8548f7e878b0dec1e25483a8821564a2a538d85c60db28b6c7a3007d43f6a86853710ca)))) (q (q (ReplayFast.packedGroup 6 0x426c3ef8837106a127435784ab0d7a0b7c20886271fae0c0c1f885f9003a01346c787451eb61e2419490468a6314bc0ef8795001220d425288330956426c86b907f21d243b43b2840b1fae1fac02285f3124243843a58531123a555438e86510752228c823832911ea3d6c315891e91471d9441a87eb001220dc16f87892982228c3a2868d047627d238ec7950a5e435c87487651242438484d80090d821abc419871d20c235447c585a70b0a37044258dbe8e3b0ea483f849d094a1c72490d07f001212742528aa920c2194438ec50d0e39247e40692f90881228e2058765001220dc41a82df11463d9479a8bf90f121faca608f390e8a1a3411389f49147002435b84a525f245e4b1b817b1ffd14be3ca80c721d2077c3ca90ed114600243ca852f11b7426c7eb810f123a555446d87892b2e411a46dc83510662024405862b086e23d4823452f8f2a002441a8833057e101412f96eb0e8e1ca43b08481101210dc31588db21363d6c8709047007652f447a832712564184a70835f0a5e16147c548db814602c2451c1df0a82002441a86b710661af484b90dd018e436c4518fd3057e1ca440495af1015228e2a088350d7a20cc35b89912086247c087488b84b21a5a01ac765006910ce2198f8a8e3b13fc6d2465180121adc25290a9083f4be4ae7437d88860ca4aa742f382e2376215fc0572769077e3ca81df018e25120f8c25d16b5077e40a90e88363205c8f84035906a102c01a40d79b76212c6dc40a3895e12740514035a3721faa004c7950011003e36086af0b42023c2cf40098012003cb288f5b216659b4901950d2c82157c2ae834307da15d42f990d7218e59e430a8f8b1fae00d4002d00f029a09f411a80d7000a228c44541898e3a0bcc4fc8b50804f077c5a58b51179a0b0c5b34009801e0134004848d004e42ca051c17702f60dc2013c00924060134246802700e201cc03a80a3031235ec0bb80b121361294257839d0aae41847d8904721ae0de413081b083130024901804d091a028c181876105fa129401380710d6e01cc15586c10d5e05ec1af85a7213643847d88ff11f1616141be900e8013009c03886b7001e1b0400485c480bf12c4a864009801e009c038807500e60024058817702f6009441b86c1106a1adc16f818900be3fc20c4c6b7106e1b0441a82df0312017c823418983121294257839d106e20d435b84ab0d7a0b7c0f88fb11f3a1d6c3a2877b0ef2112c3308fb9180e3eda0f8c837106a0b7c15f829703e20de41bf906120d21d6c7bc42bf8d6e20dc360883505be017c80741f1894a12bc1ce82bf03e2418215fc4a50d6e0aac357849d0522319c0f88f8b0362403c13e84051fad07c635b88370d8220d416f805e83131abc24e8291094a12bc1ce86b705563e9c81e8feb1f02415c8038379052e319c606827d045a3f3483a93bd2165002601380710d6e009400788370d8220d416f80092166017e3ad86510e89002601380a5094a01c435b8073055601d402f800f0d5e062420f8fb1208e3fc44908377001241fcb09840508f632548078717057d00263bb822108360c4446d95e7201e0a5c00481f121ae09747eb49219fe2411c7d884a50d6e0aac41b883309561af44c087cd07b21e0423d844b21da198483f8633083a24845df49818d6e1b042e6441f804e01c400786c10d6e2b8a0c4c027014a01c435b807300ea003c3608189083e19463bc85cc883f1294257839d0d6e0aac7d89061208e3fc41bc81b108f6403c14b8b7283633fc482384a50956194483f4189894a12bc013807100ea0e740528025106e20d416f87450eb60be483094c31119009e026800f015e02b401385210e5e1cdc1808303137a06243c890d72166155c84d4189815e129405685210e6e06240bd94c302e229cc24e84ab2bee5a1c130841f2a461adc25294911fae41fc8078ff11f163ec483084ff052e09f46364189893a12ac710841f2a4642cc051d09b0aaa431a013c04d015a02bc25786c1093a12ac0518189004e394460d9202804f1b04257804d015a028c0c48027015e003c24e84ab05be3884b4382610362036c72482fc83630134057800f0d8212bc05680a3031238841309687106e127435784ab018216840b78d7b18b64e2c3d78370831329cc0b880c0814701340578221015a003c41b84af0d8220d424e86b7094a1abc25586bd05be00c40c48d0915ea394453981711af60fb47c3819904aa07ec62d938b07020dc43a28def014606c485790d720ba260484b8fad20f6410c3bc8d0b008202dc19282dd291906c67d1903d1f023e9c8478fcd05ba01ac28c85f703613e8e2ab8f7d1f4640e48298fc920e200f405b82dd06f20c94a464e51801e1e5486b90c70ab642ca57ac00f0d821abc57a817b02ea1694a868e219c4239448578555218539462b085572155388684790930ab6425a6bdc4af093a0bf4181876106e13426afb96870331306eafc841e92bf013403b80af23b6018c25784a505be426cb3687672406594c32f950d137a43e43c181cb01de411c8728fd71f16257c830839f06f6328413e900e92bf05ec258489380c60b7c3b390f9208e59b483083272cb112c636086af00da56542d2400f80c6003c84d86b70a460b7c35788370d8212c43b3955921da480c44990d712be205c874495f880e251640e907e9127) (ReplayFast.packedGroup 6 0x1f444b9403d895612943bd877f0886016c01e8db680b71adc35e86571e863d947a98f57083a18b474b403d8efe1dec1949043103e413201bd0e920fe209486b40058006480c24e84ab2a2e003c00196532cda001446e8089218d00163ca8003240659b4aca8767057e0fb41a18fd71f16077c01e950d2c823d6c2ba85f3000900d66ea884d1ba500461bd8e3e801f003c00885cf0006594c901805b00121294255964100be00dc01a90b320ea1dec3bf90bf088640f420e8e98806b173c36086b700da072c01a406d893a12ac20895f90f2a41fc83090d700da411c3c4881f21d901b6192854b11be43b43c090e4806f173c00196412a1a003c008876700b61b0435b86bd0a260afcb478261006b559c0574011800614a44af400f8022000c3b3809b006a0afc04e800f00c6224c03690e0801f000cb29876b001242dc8598fcd011e01b43bc877f006e3e0482b90bb001e40f204ec09b013900d604d8035013b1d3c7a940358136000cb2980350efe1e2c8594035813a00d404d80032cda0d0cb2988932166415c83a903d0ef20cc403289332175027604d8011000601b485b806321c1026e04e80032ca6026c01a80670006594c3b580090a9224b44a385db0aea543204dc5410b9e14bc7ad4035802205740a89065011e3dda008c01101363d6c001966d0f4612bc24e809d06e2173c01a809f0006594c901805b0a421b0435b84ab0d7a0b7c2e287c900e205a405c81350152544487d8fcb033100d6001966d0f4612bc24e809d06e200d404fc0032cda476c077950c8137000c2e796530113018c2974011802202143d185cf0006594c04e88930136022204ec5cf00be000a04dc77900690226001876700121b0435786bd2a1a590402f8db70b4a42a446a82bf2d1d018635b86af0e3100d62e795488023173c001805f1126173caa480030d821e8c2e7950d2cda1abc2d280ef0022594c00488330ef21e04807815b17b22f843fb90ec802302143d185cf0006594c901966d00b6148400486c1093a1adc25286af09561af416f950d0b4a12c407780e32c8248e43098411006a01843bc8785002223343e38401172101862e780032ba6594a01ac0032ca6480c2a8864b02265442008c7810cc25f6403c87c90269003e1bd809c8007000c2e7800f006a0b7c008875b00c6423c03090b70afe552441b88350ef21d1441983f0802300d400890b280c3000c2e7800f083d004600885230006173c0078009106e12bc41a84a505be438484d808f0ec219447c590f90e8a41842c090470f0643941cf837b1c610046001909b0afe000c2e78530800700d4004809f03ea1e8c00180112166426c7ad874b0e4a30a421988a280231d6c0318f532d9a550c05188792175000e04f81f5006a002441b88350d5e1af416f8003211e42cc28c874b0eb600449de80c71f9a189c85e810f0bf2247403083690e8901863b587790ef61dfc85d90bf207a1e643e882dd10c1004601a8009011241d425284ab0ef61dfc85f837d2079000e031909b000607c4178907f0652411c3c583eb00c6261c1c88fb100c20b7c87c876521d241fc01d8009048e305c49388830022026a178c09f00c6426c06390e905e2208486b42f180c6002435b84a511b2573a0f8c00300c6426c04f81f503e2031c87482f1187a1db2178d0e921361abc35e90d70c3e17d441c8dc483e300ec3a58063001241fc38e904700ca204c86b82f12ab621ec87494e10eca102c0f88c431aa24732409c0630012129441984ab102636ec32596911b6657f487687fd1b311c76031907f00120b7c4c3878b21f20e443b28fb121d20184aad83eba1ae54ac409400380c6027c00484af094a1c741f590610006411a38ec06320c20c9c38e9046877f01cc1df48a380121adc25291db0b6605c44669014910337544258dd290f301343dd86c10d6e5892392c0090d6e12948ed87b70e4907d601a81f50f2a42ca0fac009106e20d416f852300c6426c870808f0ec22aa47c590f90e8a418402090470ed61e0c872837b013a3d6c026807723b607d4181409d864e053c032933501391ede0bd91da8e4b05c44668ffe8e3b12bc25283ebaa02261a04fc0352156018c8634035806a027c86380350a825814aa4436990722c8a04fc3eb2c0a0da404f80350a63003c0048ede87e32c544258b1086d300d4007883721361d6c298836907d7150401a954886d31c743d1909b0eb600d4849800f106e20d416f87790e8a0da47be858316190da684d875b05be20d441b87790e8a007418183010c2240e41b483f1006a003c25786af1aa2414c1938f4f02d20faca548fa88e3b00d42a086c12b89194641b876106c21eda298c7af213d14be3bc9548883f20dcaa243f1801236da0f8c0411c45027e2c0857f1f16023c87040358f2a426c04f866300121abc35e80350c3e43a4b7688250bea205c732907f21da101446d41df80121adc252841e813f077c3ca90ed21ae002441a86b7094a20cc04f872910121934ae7409f83be1e54876852f21ae426c2988009106e1b0441a86af05be0fc404f87890e8a29d43288aa91aa243842d38f8b0b0a2c3204fd07f001212942559047013e3d6c97c81f11fe2110432893a8813f01bc01d8329297a1e0487287251f621c7443c809e8e3b5254aaa891b2c3e23d47f884190c56094c44043f1a0fe)) (q (ReplayFast.packedGroup 6 0xb6638287410eca1de416c8bad0f111d9e3b386d90ed91d9e3b597310be9148e29187a082271e84089852387d61db2192c7670be90bc634796db2c15044e3b687a100121f2c08985b70e22178c38e810d13aa0c941788f9482271bd4519873d0e5e148c00e85250a4217143d481130e3a275436d95a9161a1ebc3e882c10bb6280a3d4c6f50a4a148c2e285210b86297c3d487c9161a1cf439785210f5e1f44158899f15dd1f469b191e526ed1f260b58b392a52216457747a981de54123d0cb3d10962ce23ccc8d11eb101be1e4806e8ecb1d944da82bd14191d9615987648f130b244d84779859e54f23b6c5f50ed7215c59c4325864a27523b3c85d15dd1d2e365874a8ecb0b244dc45c38dfe148c01285250056557c2e1475b9eba069c87145db9212526c2ed471d84ea1c723a5c2c50e951d3e36582c912ed1d2e38694dd191d1d2627095a28e4b069412447238dfe1f342e3471d90664522341c6d10fca52ca33cd2ff2e9217fa328c467264d17d639e87370e5e1d047c145478992151a2edc7370e82203c40585a189f25f322bbc6e3262515469b393710ab245622a5c3df08a61fec7e24549a7364e4c19391648a8f0f8423a84108a630f8423a84e7088114be20a825f081d145e824962c8a271cf439785250a42167c2d083650f6112c6164870c88671ae438b441f82760504884440ba23a05348df4401aa620fc62db871a87d709cc36e810c86630f24a68432594be042c55a42f194be0abc51941df961a1e9454e400980122c02063c06325d901a618f93e0808f031c9fc40418de21962004c025003a0bc405781df008e0024020855700d20bc4397801d0a424d9c192817b02e205dcb1193f524e2484c12a825b08f64c5496583030f424eb2192c01d004a02b417841ad89d65852023c047001206b402380092e4a1b6433e8ae48083077c2908523008250c2165c47b2a8101be27495688083148c020806f283d0106004806905e2148c012801d015a05ec02093fa835b1a0c57440418a464dc40b88177008249e2037c827001101a6004852303be01bc2ab856128990106291921b016e01043978517004a0074057925b2d0a4c6496881ad00d2062c13e87a111424ec442f83032f0e26aa023c00905e2009400e8047015a05ec0ef82cb0aae148c9fd850326e10b2e29093f50a064d9a100c6f701a31b7438b40a18e9a5532023c009008e148c2ab8561289a0344a0e850126d9011e2918521001201bc06880470a0202842ad936081a3007401282f100121cdc39785230a42496cb42952329961974312871b06610286280936280df148c29094310ab650e2023c5230a42505c2ad9414801f18cc8eb40098e6e1cbc3c9852128820bc400e8025015a148402383eb02e229cc00480030e5e1cdc29182d524a6003c0578301060626f41f68221026e145c9f0922525020b74037877701420c94a1382550a26101498e946f25b217e4b1940a1a50202dc9bd8a11131609f4b7c824f25b1011e2919454801f007401282f1015a148c29081df001e5152004c7370e5e148c004879328a9002600e802505e202b4290800903be003e1f5817b2805002639b872f0f26007401282f1015e02b409b852107d629cc0b880090e6e00942909441277248949bd9281008e02dc1a296d70a8e233c9f0888911e6586c18c80d104020ddc0508a3e80130bc400e8025015a14841f5817114e60ea409b80af0e6e4ee4912937b063e0cac9f094272c360c6412a820108f20ddc00482cb001d0faea2f855528810bc6290852305e2077c1c2d4830abe1594a18437d8aae46421b4cb3d109a2ce2178c72f0e6e0bc43c691a885e31cbc39b852306d2155c17843698a421cdc397878d23210cc633c8b270cce2c6a178c78d23310b66516885714710b5e3f0938484e315dc48841f78db65f5a0fac6f30d8907c6291852126ce15549b841df8e6e57a20d1c33909960db20a8c3cd290d044e29185250e02048c2e2410f8b064da2086c8330dea52d2071d0a72791031ea038633261502a613887230f51028e0d481a51911027e6c78c81034e306204ed32d26960cb48ab408f811e026c8ab81432491026e0ac81472231023e931917b02824d2a044d5b922f901b6b8f81f680b70ac41618c0a807b016c01e937a80c7018c974863126e5018e317862d25e5017e31097590c45016e02d805f26320a5c93c405f8ab65be202dd31b052e49fa01ed3750ab64dc201bd42306564ffa007c221250202dc9bd96f9263a01a4086889511920b5c16c827d09fa4b6412d9426801301d4940800f015e012c00484950515003e912937b28065e1c053800f1df60bf49dc832b284e5a1412a92d90f424c72007c49906720a2c1c2825b27720caca13400980ea4894940937b2806013402593b925b20a2c19587a10932509c98e8435070100163cd94f90f5d000e002800f0012430c0019653240600f483c8407219e205c01b403d903e00de869877b218d002600192030012101c01b8795104e41fa01bc0090006480c002840720f6594c40e90dd0ef6435a004c003000a00243b382bf0d5e1af431195248013000cb208005006e000c901849d095610440e5966d034612bc3b3896706e22d6c00296530ed6002403187790ef61dfc01e8f4b20ea420c83d9087211640d428d87992afe0b7449590890e92) (q (ReplayFast.packedGroup 6 0x12d45078a6f15021b5c14288bb13461f8cab6428595021b5c39f873105be0a143d8834494bf00fca5f8b23167213342648a75003600a409b80f914be2aa259cc73f0e621ec49a74b23807e52fc26484cd003600a409b80f90e621d0c3f68b271646054c588922c964f1cfc39887b096471cc43a187ed1622503a58ec7e314692c6e00d8023005209cc07c8000962b0b8c17284cb271a45b42594b1195921f8c59a4b0d958e1f8c5994b0193ae1f8c4e14af5865a0c7c8b9487f8db621fa578c2372245087610e823904860914895421d843a461c11b9132843b087411a92c0845f08bc578822b046a4a42578c22f2266088c89f422f8472090c117912295df45649a08323265d2ba62d89590883f296c1578a2e8817107c2054ae593a2042c5594ae3812244e2565c5b30cb925ce37681e712e52b0e5618acb259a158c9634acb8ab215749644ac3a25e44b42aa9130957f2a243f18a9e956b27ac3f18a04955329bc54087310e861fb43f191ec92e30ebc4b8434595524cc41a2934e95530d2c1a49324953b3fe41a58aaa952b2b343f28b1e951f1f8455f4a7587722a6252fca670192283a0abc85d10ae2bc20a5c3df2a6d04fe09f814b02ae445c0a791ba947f03340658c9a9473591c5d34a33acd20da2516c01f002a03ea514c397213128560f784530ff6137ca4f49758cd225d24dcc01f002a26e2208c3e108ee1042508c82b0d9e243a506c6f711e9280e42c8e9293eb13d4af749d582465b8a4dec4f512ed26c64d88e9310b23aba4dcc6f7119e046c15249b58b9e578a4d8ceaf136a2f0c4de89f51372133436e947f136234aca98975f2d06275461f87950b6e389c15a89f98216492a4fac8571d51275626685110a1e09cc41995312ebe0e3c201848090ff1bcc43f49bd89da26e64258eb0936b3abc42b978b1d5126c656d899113573aa44d0c8571d5d264626686dd2dba2644a3f499390061ffc3a24991aa5e24cc5ea498b8dea13b442249818df621024bbc6f72bde00241534973856e136c48ac9150535257e36e97628cf31b440d5867886cf079c84e430f8f8a1efc3a2406580720c8c0328a8f061d0d6e1ad83670965251e53d8a9505d22b0a4a2c7af0f620d94a9f493381720144004492da92224ae24a8290924f37346d6885b1ba5248619c94cd092a0db248fc79b0f061d1248ec2af2159246e37896d091eb1b6c2f2871891e707ec10280dc917b1ba445e870c91bf203c2ec880880130024a4948dd80124e9246dc0091f2523660048fd491ab00245d5420f8012083a468c00921e1233e0048fca91930024a8a48a3801242823e1c0090f851f0600487c08b5300242d448a180123f9244ac0092191224e0048f8c911300247e1412d801204b2400c0091001220e0048a1490f70024bec4879801253ca06dc00901b521860048cc890bf0024ad0474580121d12018c0090061205e02780770aa6197c38a853a9027367467a82bd17191f76a528c41178e0b0465c47c9809e14e23d4ce67088a0c523d0c6b710661af47568c748f1b20d435786bd0fda1fbc3b186208f133a146f387a51ce11de60258073031e086caf281da8edb1dfc811476b863e411a3b3ca3d14860eac52043bf80960efa3b2c72910110ffeb7683ff1cd51d060c994b7092a51fa39bc6dd04e620cc07687370aed1cf62f5868b0c3d1cde2b785e10dfe16962d287dd2a7d1cbe2768ce88e3b131c06789a08e17129c24c840c81bb002406e8fb48beb0024072966688c7118c973914f044a4a72231d28f2256088c89e40a3814630742318c18814711a42378d8a813f028c04f45db981630741588bfa82fb00240be80008b870064af5452fa69a456419393408a4b18cc9b74523929a24fa290c6f5108100260048aef10b22ce2289c4752a310da627483c9299907c693493d106fe5042004c1f10bea0024bc483688a03130c7ae43eb93260fac195831f27a90fae9f9832127950c9623d97b685b3098412a865c804b1324012852e83ef133477341f1801254c43d041df84ba51fa0ebc49d0a21044e196831f22dd04362c09228805f140428193ee80573b746b24025893e530a00ec5810afe47aa004c009003a1cdc3978b010f1a07c2004c01d0f42002401283eb0dea00ac27c89250bb628cc50182c113a900ae1f5802b1466297c1568a028057173c017810d0db200ac0fb86f507d61d0408984ed2f86211417884cb14662ce454e8b0d163a5c2c565411394662bbc1588a5e805f1ac4b41402b8e7a1cbc3d187af0db6144c01f810c804b17d4385801d8f4200240898025005e0c9441987370e5e0fac37a878d003a1b6c38881df28c1007600e802b0a421c6407c85e5020100be089873d0e5e1ec2012c76d05b2009429187a109da044c004873d0e5e00bc00e802b03ae1ec4b9886db0e2204040ef922125ae149413e8a3285b3009429181130f4200247fd82d90eda149639e872f0f6220cc37a85210db61c440ef93768a431cf439787b10a4a14843b242d98e7a1cbc3d88ffb1066149429082d90bea1bd438e85c30ecb52d42d381df1555170e38885c28e3b13b400e802f03ae1cf439787b10e821c7436d871103be48843f592d728d209f451441df83be2ce2012c52302261e8400487370e5e009400e87671ff61dac2fa86d90d220434055878d1f123d64806814d13a9) (ReplayFast.packedGroup 6 0x196a023c4cb05c20da41e484e9271a2c546a28046884f1ac421943f78bc6585a1f9c6e92a650f160f7897486f70794b1f434583c218da10ac67712e507c6340963e83db032413f41d790ba2164599402d90b22cd2009c01309da2cec3a1801309da139c39c880b03da075c27484eb09aa0b84011802d016611ec10a81f10ece1bbc1a28a6b13be1fe40f2930906f20dec4d4434585c20b7c3fc834513ce0794981831f26110d1617083ab061227940f2930883e307c43fc82e127a24c341848a4303ca279a0f8ca3d13be1fe40f2930c83db004c2738ada83af004c27484e70e621d0c16f8b110fda075c5458abb154e29c41d582e92735075e00984e909da075c56881f11545075e425801309d2139c27581d7148229145248a4303da28f20ebc01309d2139c27681d715a22a8c56f81f195722a0c0f6c2e105be0eac18482e9270d075e00984e9156e07b40eb802d0026139c01184eb042a13a4014813509da135439c8743101607c454589c513de0ebc08582b5248107c617081f102160d141d78a8913ca0ad4aba4345a4be49a4211923483e320b413789c3137e26b43fc8cdc83db075c1a2801309d2008c01484eb026a2c4427387310e8607b454589c5075e042c9209267055e1fc44cd8a1a83db1d0c00984ed09ce1ce4405826f0dde075c1a284e9004600a42758135105a135427d82e107e6270c4df87f908a60f7c43489a7120220fc214973d084e1eec0f683c503e10fce3a1801309da139c39c880b03ae0d142748023005213ac09a810b07e60ebc54c43f38ff249a21a2c01309d2008c01484eb026a2a1455289c109ce13a455384ed0e721d0c16f880b0ff20d141748a6a868b49749ce8147266d075e588801309d2139c27681d7150a2a9455384bd07be29ac174844f07ee23dc47f8345142a2aba1a2caa70e721cc43a182df10161fe442893c715625c0c3f841d783ae20b4137801309ce13545668a9f186e2b720ebcac90026139c26a81d7068a2b7448087f9203a27fa1a2c743002613b4273873910162b741ef8901134e1bbc00984d505be28543fc8453107e109c1bd9735273a1a3c4a341d79202214456c87f908a60f7cb9e8a7c83ab1ba415e8fc08227214459f4047a0c20b8416f876b205100f64f58a988027075c398874302260fcc0598a990b3e132426680130fda075439c8731007a1e4c4ff92df15920694517403d83aa2ad4142883905be2b3451a89bb034a1b641a282c1055a275c5308bd50dee05c438c401387e602cc2cf84cd0992075454c873f0e721cc43a182610fda00f414286250026237201ec7310e861fb439c879314fe2b241748b388027167c26487310e8602cc3f683f3099a126c54c81130e72008c16f8817002646dc0bb803c80271cc4130801b0e36004c36f951280271cc43a187ed08f2098412a81d505be004c01ecb110e11004e39c95e10e62006c3a182df005203e40b48c6f2a26188c35985eb101e004c1a38947008e018c466803d0cda29622cfc0b307e6044c3d1873100360b8c011874305ca00a425986bf0d6209cc3618001163604040bb859f142607543f68b2304c25a3ca894a138036008c23d80ae941f481c13e92be83ab006c016825b03a9281639c87310f1d26ee16f8acd146a26ec59949eb966a1e9458449bb834a0b141a247098e120d2c1a4939a8e1347f41a3920687e7044c28880b3099a13241f9873105c21d0c16f87ed0a9229fa1f9c70913d611e455f87390e621d0c16f883913762b343f2881507e62c7c3468793101e4f124f5c839159a28d40d28a048e13006c0168abf0e12075412f89bb85c20b7c41c8acd15022084174915f272d1c2617082df10722b3454082e925564aa41939126868b4a6c1a39298850b2a543f18a8e822700fca5f8a5f068a0a1426684c9096a044c56487310e861fb43848b110e621d0c3f682e105be26ec53385498a922bd49e78323230126ee39887430fda02cc23c844d14ea2a044dd8a710dae0f7c41d8997133a23fc47c934714f2248c51e82b3142a2a5cb818a7a8227133426487310e861fb40898a190e13284c58e8a75141d044e384828509921cc439c8a6f0f1e0b8416f89eb022643ba537ca6f1502299c4dd8a7713bd27ae26487310e861fb401684cd0036075416f89eb14de2a044ef81a50fc64ada4f5c4c90e621d0c3f6802d099a006c0ea82e105be2aa42a48b01156a06944f547098e120a121cec12107391c263a1873109921fb4266870909922a5c5868ac713d6270a563cac714e92c3650782c513bd29d617082df14e92b1e55a82c516392a5e17082df158e2c3453e8a7585d215221a2c7390e621e4c1a24709952e284a1a2c03f297e13242668285096a02cc1a28a75167a1c2254bca97058a2792384ca9f0e621d0c3f687e30036008c05782612e6a51bc3848a96967b113439f87390e621d0c3f68b2304b6095413097bb167a283c5408a710dae0f7c3f1883b132e267447f88f9268e29e431288dd2d1e1acc2f582a714f6285451e4b3d8e621d0c3f682df05d22ce4b9a8b0d0e124ee259cc2df27852c8e00d8023015d29de15681a50dae1f8c51e871d141a29da554c2df256929d62648acd13d60984b9a8857158d27ae26484cd143227ac156892314890d1600d802301590a1614287390e620b8416f878f2aa50a1653384cd0992)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28840d38afa945f1bc40688a2e948325040618586945f27bc5768a3d145e28c251ed73513a52876136826f136628744918a0a946b1b1c38b4a2f85820abc5008ba514b918de28f851b0c6d0b6ea7f85c105b527ae37889ea943715bc39085eb04f209dc29a82070a9e5cfa29ac113005214d4310486189a622e406f947f01e22182055d15726ca02ac9b74a19acc62992509c8d12bf5281615883c48ad7146428d80930ad527fe29c8537002a567a4f7c859166d02ae0278077015527460da87b0937b1b7426988b9111251fa33cc7e50cf126e636b86d1164118de46889550c6d264eab2883a92271b5c28c851f122525de36b85190a3e1f842fd495d929617f2489c7e1058225745aa48c79226161a353c6ed04de147c28e866b142225da31ec51f0a361ff431e429b84de147c28e86a7118e0a6a487c26f0a3e14743768677121e25de4aa897692bb5c5c45a495b8d9e2572247c6ed12ee256c4638d65129609bc28c851f11a220ac2478b2115e624c42fe82ad03365c4451b49918fc21b3c2fd495d8a32147c28e882b0fc25c5c4ae49778a3e146c0f3863692c3173c38d49458992564a28ac51510ba1454499c85710a23b62034c0692771247e1a08bf091e7014c01448db98a640fc0a548d18a3a147c48748cf8bbe560a22cc45908be114c619410f80fa547200ec10f003923360da85f491931bdc10782a68b27164c9c7474187da1f8c3f7935e80131c042b786e305ca1d04252849d054e0024a3f474184e61d0436248a3864e0cb49ca433f867e0302450c6f30bbe52e23cec79d1142300c0d58c46914306940d48cc68f3b328c61a81a71cc91e6e3cd879c912b096421c848090d305a482f4013802621a2449c0131199222600989329107004c4dc487b802623ca43cc013123d0c3e009830e90cf004c4c94861802626f2400c01312ed1fb600989908beb004c2fa40dd80260372004c01300111f0e0098f6a8f83004c46d47bd8026380a107c013041d1ec600988d08f27004c4674745802623223a1c01311451cfe00987c28e73004c3e045a9802616a2398c01311411c8e00988948b2f004c44942e580262222096c01302590b86009880085bf004c4334285802621ea089c01310f1036e00980da808f004c441403d80262182018c01312c100b600987448053004c018402397922d8c1588b7c80371aa41534013803600f40168013099629fc0238a7f007a1e4c55983b313a1006e01e802d016600f40168013099629fc9c687a3001a0b9414287390e620b8416f80290036044cac2825b04c25c4438d859702ee542a00dc03d14fe0b8400d802305be281405790ee8c9f181c34b432f8dee5de2171c6d92e610a1601e82e305be599400941d7a77e4f9c19191aa82af0ba41fd40f989a21ef201ec0f90e7e1cc401e87b1079e00b201ec15703ae00f4142832e807b055c0eb811309da1bfc422883301f20f3401e82e100460b7c2f087ed2d6205d40b587232c72193cb0781790e8629f23f6c7ed02af00f407c873100364cf4b98401d803a478a01ec15701f200f42f0887f2ef61fb601681130d620b94142c4c90fd900f60ab80f9005a0f3c197803d09920a143f6c4c10e87215c59a42858e721cc43a197310fda1b643c7828528f10cbe4a280f90e7e1ce417082df079a0f3c01e8aab05ca1f3408980612e6252fca87850702de0cbc53f411382261cfc39c87310e863e0a4a2c0f90e7e1ce4398874302f6178c0eb83cf128a00f455582e502263e0a4a2c7390e620b8416f85090f22452c53f415781f21cfc39881570bc21eba0abc0f9164e0f3c39f87390e621d0c4a287af02ae1b6c7c149458e7e1cc44a247238e7e1ce439187f28f9f03b43718701024624b23b5c5e101da400a087c7d1003a043a2ecc4672bb1044e50c8112883f133c2ec40f9805a03e459a89d10e861dac59689ef145e107c16086f72a5e27fca4d82032c16262c3e749ef966a284c3e7476b8592286c51740f9805a2744398801b0e8600a43b584c9099a132c58887ed145e03e454c80c923d91dae39f87390e621d0c51a8275094628f41e48ba30ed627ba51ec2730e7e1cc400d82df00521ec407c8a99153a3dba51acb3505ca1f3a50dca131433213459d4a1384e61334172476789ee1d9a4f7cf951f2e52fa4f5c5eb0d16196a0ebc15703ae2b9a4f3d66d00ae18924f2d669181d277e3ca938293af013c8f7492b88f22032151c2a505461aa449549c58a76544c2c8c5910b12270e30186c48bb7006400a821a80b7176c4e18c6300b633da4e1c2ad056e321201bc037276d0d6e001835a878b137c1e2471d8daa1c72341c1ab0d050df62af837c82cb1ba40b2491b8d16246a3a9c2c321cd144e27385128e7b1b6439e42f58ea60bd24e0c4bb2c7526fe3ab95d0937726c465a49ada1023e124d4c4dd1bc9269e731902a92eb4e3c5a2497386c2547a464c4f311910ff600183fc82cb0af40b24947889a452a46ec4df203922562798894919b178438a8d4304f209dc2a780dd006214d4aa848698df6264c422483f892a249240bc68f2e690b9617182e5106613b425947f189ee12ca3e7c84b16751e4e39f873105c60b7c1b587cf271900b60168aea89ab032c26a476b95ca296a3b3c6f5108d1c267ee8fda8cdb180c293459f8d1e3f9a26ac1d5021621c2219c25504c2) (ReplayFast.packedGroup 6 0x22fc48788b1061e0a54272894f091206444f98d4125fe2b54bc28abc89130d14463856b0da209b43338488868b21fc4a188c70dd62444187856b12ae0d1457b8a230cce1b743f6893514a61a9c4fb43459286231c375830f0ad6146428f895b04de161c49d893f12a625341a286dd0fda33cc528819b0cce17f21a2c30f0ad6147c28d8a211416199c1a2952e8b0f244418785190a3a161a4adc943118e244418785190a3a243c49d85878b0e030cb728a3092af0c3c28c851d161e28dcb7287ed0186298c2c3826f121e24ea4a1c56b0d9a1b3c43f8b0e9223244436389b492232bfc2e789112bc524d6187856b0a32147c28d8cf3099a066cb6d85fd1292254c487863504de1ff4525491181562ca436d85cf0e36198c48889ef0dba24d4244493d90561fd44e349118db6231c4f786dd126a173c38d8663061e24445898b0f131620ac3fa8943138e2734376896092231b6c46389ef0dba24d42e7871b0cc6174c187856b127a2d044ed89231222299249ec30f131613b43fa8b3713a624944158a5d0dda271a49ac26d1446174c50e49118dda256a487c51f0a3a20b437589108ad727bc5768957132226e44d98a3b16821b642b5953b0d2228240558b2b10561b5c4878a188ad72d042b58a090b9e09b441586d7126a0bbc532493581562cac58286730a32147c28d851d0dda244449a85688ad7173c36c856b126e24f4b9889db128219d643f8b128ad72c140558b2b0cea173c2b585e313b526ce36c80ab0dea262c3fa87190e2e198c34889cb136609bc4fe89dd140e1bb436b882b138d26ce36c86f50e321c5c4e595311066178caab85ad13860ab415a89b29387146428d9361200a270a4e5d531136e29724e3c51f0a36284a4dcc957164a262c3fa8991144e26e4276826d138e5f0c5608b2110562bec0558b170a3e146c3f786730fc6272c52b86ed1425272e0558b1715f619cc4ab8b250dea146c16d971f28ae2b5c0d784532841271e4ab8b25164220ac4c88a27137254c40558b1713f61a5c487871b14ae26de2db8bd49323255c0558991164a5d7c34b895e93231b74b9286dd2bc61b7467986150c2e074413985190a361c3c4bb8ad316821f8c85294350b56181a4bbc70f0dba33cc13988332a6216b4303495790962cda4a7c2ad1261231e0558b28913b139c7a64489905a147c28d851d0dd61fdc4ab429b905a1bac31b40ab861e02ac491889c81570c3c44e88c701561a3c33184890536069c0d58a0713da25dc42584c912922824b3d971513c2239c47f9531131654d41d489e90f761fd44d489f085371224187889d118e253c36a826d01561a3c345851f0a3a27ec52b81a5055a26445608b25105a1bbc2728911053622c40f28ba115ae2a4c1e7948689130c3c463894f0daa09b4055868f0d16147c28e848913f6295c1568991164a20b437784e512220a6c45881e520b20a0c56b8ac1096a26be2738f3e932302ac345868f13f6231c156830f0a36262ca9a864d0c922b5c0f292e88913231c4a786d501561a3c33185190a3e17f44a489511176280452e830f113a231c4a786d504da147c28e82ad16aa14047ae848912221bbc550899f16812276463894f0daa2274055868f0d16198c28c851f139e26444d7494f918e2274055868f0d16198c28c851f129e273c4d786d11323069c2fe8951117626444db82ad16aa27624c8c0ab0d1622744e788c70d1e26bc0d3827b061e146428d952f2faa192c326820d138e262c4ed87f9286e561c969494f861e1bc447a894f12c3248c529494f918e02ac34586f111ea2c1c36885190cc6147c34789f7034e17f44a888bb055a2d5458749398de25de2463c8c70b9e1bc4bbc8a30918f02ac3458663118e26445138a21145e253c49c89609323227418780ab0d16198c28c851f0a3a1b74b728cf30186066cbc589cf0a471b342c385230bf9258628c851b0ad1231e44e86f1118e253c49c89610dba2644bb689cc93230c3c44e80ab0cc6146428d977f0ad2272a4b0c89d0de22582463c89d0de2231c4b0ca2311ea26ca463c89d061e02ac34588c7160e5dfc4e748c7861e1b74679819b113a02ac33185190a3e17f43678b0f2efe276244ec0ab0d1e1a2c331887f12c226444638b0713ee15ac49b894b113a2c3a463c99112c20c3c055868f0d16198c28c851d118e27ec2b58937127a250451396e50186161c3698b209283146428e80cb0daa161a463c30f0156198c28c851f0d9a25044a785fd03365c445178977118d28be44e8a36928326444b0830f01561a3c33185190a3a24e44a0856b0b0e030c06596e513b926464b0887f061e02ac347868b0cc6146428e8af713e62bec3668b0312262274510894f14825b924b0c87f15fe250e2e98b0a918f1b44055868f0cc6146428f85fd034e281a44ec5190a3e2642187c9ef15d90a06b08864d121102ae4f78aed0de203444b08a3d061e291451786f10a32147409b88c717aa2e940829703146a02ac06585871286227445d8163114e0a045218a06815704dc28c851b1442289c4ee80930cfe02aa463ca35149220b452c8a310a32147c28e826d0196231a524ca65147629245a04a598dde2972524c5190a3a032cb86891c861f262c3ff9531145e1c6c28c851b2aae0c3c9b0875926e1291637887170db62c2a521ca43012626cc0d389ce9487)) (q (ReplayFast.packedGroup 6 0x27862eb85d51dc5187e90192f50c3d277635680c0938f081c4e3429d81be0a7232cc2070cb201dc13249db8942420442f49d988ba4232212c44f07be0c24212472faeaa0c5c39749d38a9e19724e7c6ab28fd271e0fe802885a70b4c4adc85717e90b4e16982bd0b43215c6b343f190a2215c6b542d38b420b4c4ad83f10b7a26e65fb884d17e926ce1b5836f0eaa5bc24adc2d3174a168416783f10b7a24d6630884d18bd0fc61f881ac85a70b4c42e885717a10b4e49a82d3059e31121f8c1eb07e124d62d089891269255e03e8028926b5f3424f97cf040604a43d889d12f65168649a8b4b0b42255c16982c910a2330a4abc935169616844f14935974a255c49a8b6892af2e9416482cf181124d61628b5283b7008400a81da85db075408592e285d74964bbd42cb8042154a14ec0f1005102ae17582ed0155049e3eb81970be100c67908bed053a00c44e340f59d9a1fe4747403192ae0a741d4803117da26e426595291dce203449a89cf139a277c0a9815901ea337c1578d5a81eb13a4265923f05960ce4a948ee7101a1bdc5ea952f035e25940938251221a1e4c07a805512b618944d991b2939f48fc165899b2e22011c4d987ef04b6273c0a381590262447a4e7d15d028604c49274935853a24d45f649cd9e461fe475349cb87be114c68749c79b8e0ee470649c39b361fe46e54935926a390214ec29d1e41135615e85d509a92346027826a853b0a74468495badde41ca468c95710fe270c5f688d11e0e032c7208d5b02160abc47085d31de123464e1827b1372255c01888d12a5e2f5427586f717da54c44c597c3175a0bbc3e989b30b6e1c6c0d782572b86132c07f895b244647b40ad910a9387255c4dc88d10bfa337a4dcc8591d9526ce3f187e11ce5264624a8f9a9313134c4c4497781be1aac3d88793033121aebc986c485970f2416540ab90d602aa070ccb119c5002638080f30dc60024b7180e1125925861a9835d0965257672187f9197d18de31b8d5e92b7256c06680cb192d256e6ff80c9199d255e42b8f1e92870704078964292830cbc37b84f92a8e211a018c0311e4124fe058914a927b032c470403190b200c249dc21b134e063c6da43e9906a0fa2430c19900511c9e36e8860815702ac393486b815621aa431c0ab10c5237e26985fa8063315c46f80311d9524de30189828b2f03d42cb47d1ae663bd20b3c09302cd00c6333887f00610fe6448976b2a0900c6018829da9d62342018cbed19be0b04263866711a254c43dd8f0709da42b401888b1116a522c47388f91ab63904270810b053207840f28ea70fa239f40d287e308d20fe4248829d126b0ecc6e347d1a90e14c41d494f08063032c4c595310f022f54a97807909d609d43df85b70e36244c3da80ff23d6007441c803123d9007600e87d09227132ca94850f0872542421788952c5e0ff420a49118d9e1f9cab6490f834e5832470d481114d237e76586670bfa23464258f22919302c4463c79522b121c64388a24905b57c44328db48ffb13442fd46e18dae314a353c3df211919d644b88de8ccf18f4333466b833656d2333c00717d9197e26697128c7b215c790463b8216138404883b302cd18de3fc8d268c6b5eac18a807f18dd17f6b8886dd04e620cc37a953113165a0c4af85ad12ee5e5436245fb8dba5b74a3f80510bdf13c446480b92bdd161e83e978701721e4a070c0e10f2515ae17e96fb13cd15a62fa88e08a4736bc2e0848a8a3f1d8c29b451d8f7e004a28dc7f52f81146634686df14350aae37e828505551396ab18600891f59249b344898dfa17ac3708273054a52444968285094a5a72004c12900111116269973a81572cdc42b80aa87e341f417240ab81562cba0f5c5ef041a06ec0f542a383f608142fa411b8546045608d811500510d1603b959f0cbd0c3e03b956e803713ac00d8cf285370c2421540ab87e20d1414d8911061e15ac0558a3b0dba5b9467980c3033619d428c851f0a3a148a055c30f0ad617cc055844509125d7c34b4489868a28c2222c34512be28c21f8c345053615ac33183f10cce2c144af8a2087e30d1414d80ab1656257c51543458ad602ac1a28afd0cfa0d1414d80ab165611142b586d10a32147c4ae83f0888b0c3c2b580ab034e06ac4fe97c315890fc61a280ab15fa244428c851b126e15a21a2c29b068a1bb41f88489091e11140f38a08888b0c3c14d834507e21224376848f03de2b8427381e10ad61b4413684792db6125c5a0893d0889123e2b586d104da18dc4158b4089131bb42b586d104da0c3c2f985190a3e146c4c587f50c6a271c4aa882b1296123c50385fd2f8606ac56743f18cd215aa1a2c29b061e12245828a512a622f541a2866307e112262b5866714ba0d1614d8911061e15ac2758489068a21fc49197ad1626276c56980cb12825bfcae54489861e2f542b5851b2a5e078437b86d10a32147ca98898b05b61fd431d8955129617f42db89110ad617cc28c851b0e324db4a1786db04fa57c490b4345861e15ac5048b411246244c4ed429b861e15ac28c851f105a231c375834504da1b44487894909121394333829b138e17f42fd81e10ffa066c0d587df2a5e292c2a38a4689cb1bac41688d112aa0c3c2b58a512a5e078414d863d0cd62b54b8f89f28913231c375882d0ad60d14368826d11a2) (q (ReplayFast.packedGroup 6 0x14766b68684847f581c28e421d843a08fa19ec33d2f111fce25f89328f9b139c4a2477990ba42123b0c00500611d7603888688e9304dc52446f98df22ba238ac6f9173d1c2e1278778813f088404f44b18d9612c2343c2ad0e9107ae37e81eb0d0e039406c8115050a0a92343c6fd03d61a1c08d8285022a174234dd5350a291a1e26881cd05151a1671783af1be51746a4884a113ba24b228ed5c910f1146601f8a472c050b4ea7482d329f90b66bd582d889ab0134025870b21950f0626584ed2a520ff42874005800a256a18ac3150df2261cb5484350cc10dc61b893b685db076495342d992fa42e43f942d3a9d24f8a0efd50d16ba0db2002c85d2e82001207bc80501ee1d82002c00510ba0bb451b81df09960b4c3ca8a4b06ca0ecc16c8ee72f5614ba16cc56f0df21c1414982d91e8e3d143cf869b0d0e45ea0efc85d07520b4c0ef8ba5078200d4bdc85a106ca175c04a93a2878321740ef86f90f2a0014169883309da54d4423872f0a32292c1768a370b6e25cc57742ed90ba077c5d285a10f2a0b4c925810b06c9077e16982ed03be001405882ed05b209d416983c11e7a1c521f8c85110ae3caa1e0c7050d360b4c34242ed81621be442e879509960b4c2769535108e0cf4397850f09020be45778a4a83bf5ee42eb851c800b077c42e82ed0166132c28884e720260014bd182d3146e2784265851109d613ec1a187050bce29041e041df90ba0014bd189e110ba0bb405984cb0a22139c80980052f460b4c38280350bce077c52043c18746570403e83c085db21741768a370f2a0bb442e83f1174a444430780052f120ea426582d3006a5b6cbd58aef208a000c1a9847b0a0e0c0c26a872d04e647da28ec9cf00690fc642e80052f120b4c2e842ed8f2a1c142f3885d05da2e9416989f926e90bb605883f110ba297417643f190ba0bb4002870519261ab4bc484cb05a65b6c148831506be2942176ca2b14b628ac42e80050e0a324cbc483a905a60fc406182ec87e31ab4a6a4371abae4ffa1aac75d08290b6642b8efd0126317a149c85718bd001600285b70f2a0b4c8c59374800b001442e83552a523562002c85d09960d540028ee710ce00141aa885d2c0e531c1b882930b660b64059429390ba132c0ef401389da004a002c35510ba132c00280b32e4212041498d451afa550a149c0b106aa2174149837186aa0b4c18a852f14950cf6276851c800b0014061886710ba0d54ab982d3149616841f882ec8527132cb90400590ce572442e83552ae6132c169800514420dc4250833d0a1a1f3415f854d05265af42e78a4b139f294c2d0486786aa54a442e43f18766282c529436590ae392a1aac35510ba29741f8435590ba0d54ae495432c0e1be41f884cb05a6250c14796db0fd60c54a638c6b0606292c5778a1904b6273c21943558df221741f88355106613b4a9a88450f7e1ffc4338a5f099609cc4a1828f09665eb4b4a87ef2c861e5429c835f06ca1da21f8c85d07e20b4c52c42ed926a292c2d0809114a60bb45054a598df2495c52585a113c2294a32ecf110a9f212c78943f190ba0fc41d481ad09a90fc637c885d09da21143fa953507521eec169925714b10d5642e83a909420cf419d835507e22e942a787cd0a9a1e0426a84cb1286590c28789c704be19722a7c85d07e20d542a78a5f90ba29765d28a5b875213562d0885719d6392c26a8f1094af215c78d454f8676250cb218c2f29aa271c12f81b50d56153a1f8c85d0f760b4c52b95c92a8606b401a83f12496294c0858a0a94af1be425083a905a654d442287f51456292c2d08a530baa282c6288a571d3d296652585a114a6175450589b118a2295e085897e94a71ba442b8c5f0c76392a528caef0069292e42b8dd2949300fc2968a478f462a32522c7e51aad044e089826a94871d549d54a41a2aa4d24193933e85a318441684a3d9ba632348568dbc94771cb4a6447f392fa402c15541df81621be47a48049015a007c03980770fe65af471281df2a1528de8288ba5016127e63ca82d30bae351c4fc8e34946b013c0258620946701cc03b973e900f1be47f6880715950f069a4936d267e0f049bc4a31a49e4d4c0a1915c945f1be4153820d05c9278642889e080d301a4a014a19a6b64cbc19093408ba3174449a4685816224d43428a1922ad08c61189124847f577c892914f047e455a515c1ad10b9289e3948c108fb71afc3ed4a258b8228ca511c33921b202b4026903094435bcc1b7484d9eaa0e8a342c67b0d0a3bb44268eea862b53a4bd59755062a0c5c8084a1daed654fa50dd0df0515174638285e70ba202c48aa8a19812258822a7d4fd0a9e217a4e9d5c100f2274a3b0c36b057e0dc43b0836a87d30fa43d547db8d7a1f6c2594a1380520a740604a0b8baa38ea499c3df034a55aa42ac93310aa216c795485d90ba215c76a4a099d1a3a2c2958e8892eb14dc3b18974940f17ac32b80812bfd28061da83bd1b0d16662cc934293fb16e431f49fb892a0daa4fbc6ab2d61026604c8b65169e06945d947f190660ce43f845a58b4a20124f9c46f204127c6269947e8b4b09cc37180f70ade16923d6c6110f59116622c8c3b08d2393a4f7cec71cc21f8472d49ed88be365a4f4c6ab2565279e2f594fc8f5b0f8422547ab8f5a1eac01645ff8fc217fa4f1c4830825) (ReplayFast.packedGroup 6 0x441c193920090c3029c12d8860869f4c8c1a74a7989821de253bcb310a2929d61ef83091a8207bc673402b856e00aa533ca67278529c653191a894df006400a821e94d71ca417f4a67a7d20c8c8d64a65a8524efc19093e6865350a49f383292355298e2ec85610ace4642119d2a1251608cc8924a618102085a52fc18f2b0d1c1e38389d48f531ea422049738f0200b239fc1250e7e0e82386d38f0e19238e10281fb01b5213e1e78ee6876f316c131435187560cdc06784c306a225cc42788e2875b0edc1d68d848ccb06941248665072d213e47388ff109d297652e8c228f1f11d41f0906d0f1e58a43bd851294bb33f41568c8a915306ac3f2974b0d05199633288a894b7079422f81f0918b1a0cbb489d88ae72314aea421588de0852155c5730555121e2438fc4889755c4225429f8c72536c14f4a4f9206423251eceef0f7928ae13a94ff09f224240818de3146d1a8e23b86a2900b0ba49d0411b81d6045408d81ff100928863fd845d03de18e4a6c829a93b312fca67496dab965d24341496bafa6548a424d72305351e1605280288d470f84794469f8a564d9a0e3c4f32a324ebc3c28848836f06dc0e380288cf317a4334867887170e2c62c867512d61a7c351896d17aa54bc630897daa62262c2db864d0e351a8e4be896d0bfa318234fcc510d46317c34f85fd12fa2f5436c9531122716dcb4146a393b22d4c4be8c5f0d3e317c60480cb2a62262c3c086f709d64204a978bd504ea53b42db86a312261c6a4ecc6dd0de61a5c38b497da9de2d4a4b5c96b12db212c62f496b8cea25ac4cf8c6092d7316433a8c512f16317c63082e329d6458c351cc550da61f846048c2d18621e9419b970b265230e41d486a28bff17a42ff4931aa1e55bcb5e4877ac0e17c2427c45d06120a6c4ec82971f551f0636c862285c30b84424475187c210523a7d5e30e2e16bc32347238bc6048c0c1470d8a7e0dca2ecd43928be15948d04491a53617dc9a540a38bb2028a1c5cc5918a219d41c587b50922317a16bc7ef05ad124661687a50e46124438647238d3e178c61687a50bfa5a0c60491630db240bc3f08c548e1b03fc8f5870d019a032c5fe470d9686033c5a3438b98a2317c1c584918bfa1a7a1c5cc5f0e1a2d4c2658c0901960e2c60a84eb17aa041428883a911c2174c625438b8e1a2d4c62f8c09215a22c447f88e7291621cc263882b0d3e30241368b532a62262cba087bb0fea30c4270810b1b020a6462b9535187e0e2c24889d918491c364cf86c998be1a7e4258c608bfb262c37a9531106609cc36e85fd01a25a0c2d697508ceb317c42c8c44894f120c7d943559442129c1aa466b98c231144278c5e8ccf079c1cb401b803625f2228c451072f0e5c62946658d3e21da2eac3c1194a06a466643c1834a069c7374035806a22c219dc0511631006e00d885c85f322c44a98664806b254c80f401b8cd6059417c801b059e1d3c01a875112b5006e00d83f1006b1334275827502062424a7f85bd0f0202f433a401b96c213ac13a87050ea2199c373867100361c0c08189092c2216f4840878108720cec2ed952107821f0200dcb61089a1b2452d89b9006a1c34048896d115a006a17cc2f9058a22f217cc66b02ca0be439186e70ce21b2449988bd174222cc4b5870d0baa248c4ad4723924600c217cc66b0ea224c438281650cd61d4433386710dce1b24386896d115a25ac459870502ca19ac3a886670ce2132c1f8810312121e04275827505f2256c33a8a3d094e0ce451589a1149e1c8c524820f08ea110483683bf2295296e2ea874f924626e2335c3f10e9e217443c85a102ca18f40f386710dd2133427686ff29d621141b2850f0fea13842268367122a19ac52b49318baa256a434c8c112060a6a3a7c3f10e0a1d3c3bc886902ca18f449985a129d60d942708931117e22cc5d088bd90ae33aa434c70510d2267c0c4486982ca18f42d088bd0baa256c1e78a5b117e0be4a4389a10ff621a452c42f99166215c17c4a5b9262138452cd4eb06c922f62d081e70ce21b2445e84e12e820d921cbc1a5072d294e1d5926094a30ed45fa403d89a603ac01e433b8676107c7314a498996083c523c4751dc92906265820f08ea343251fc09121291eb6b158f1a807b5844a7f85db007a0a2a17cce85191e33aa107c833099e35bc19d84f307c209d47e882f905ee0b841078daf0f5a122a51bc7810ce928ae0f48a0a80370934125819b03c2006a509c7fb1a5d282e048845b0495055e23484bd02ad05960b289f9a9d60fc24f0d5031c31277668387a51acd27465ab80cf16e1045e08b811d0051273e05184652bb1197e1e6865e82cb0a4c0b289cf059e256a4e7c85d12460a4c0b2887985721682210c4dd08411d3e15c82c518ed10861848ed282cb0d944be885d10f20fc44ad8005126605942d084212b7a00143da83af019a03fcb8c83d5240910860b285a1075e175427686fb1afe1d3a1c5c421071525f642b8f1092e72e840678fae90f3217443c894592461682499c8571c2d21e642e83f10df613b442287f52a6a21a614986e910ae3abca9981e508be2304481842b0612374a433c45b053521460668c648f0b1e147d0472588d21c92249ca3f16da033c5d444218842124a07bc4d301ed201642f8a128c770ad431d4569803215a2342c1c113a1)))) (q (q (ReplayFast.packedGroup 6 0x3e6a0eac495054d071e3e584f71d45063626d84d6820f136c2cd405d86720f2426583312c060fa2002c85d07e201742d08107099200140c6405d80ba13b4083895b057a5eb4107418d9f22071a084ce07147d041e18e8005800a0fc2070c107036a1a14070801f0539041e4c48731093e134c145897728fd038638081c1036a1a1417285d0815719ec070401b80e6085a002c7050ef20fb400d85bd000a01744ad82c911790016a7583ed003616f445e805d12b6242408187810f761c0c13a84ed10660d940ea89a112de02ac499800509961d84777880f058a1f64ae184b32a52292c82a896506a62bba055c4dd07be12fc13697d101920cdc1d788b1116e549c47388e50d4a20bc41882b907060d34082810702120b74185848b015607840c641d587da006c2de88bd00ba256c7cf9535052600c433886e706361d2a07bc479185d006e02e895b0b420be40ea8293063601744ad87610ce2006c374874b117a292c31d8365247e0f2407b41d580ba256c2d082bd05f21d8437494eb06ca075418288bd185e11e4486430580ba256c182831b8bae5ef2182d48b12d201744ad866f09610be62d0893314b201744ad81d50216138446188eb20960ae2159c44f0d4d0a36aed96eb05190596275968c80bb0acc42e805d063a05941e683f302c90ace1598a4b060a2684227885d05f202ca159c3ed05661204182c3f12a6a0d9a159c85d08f211341f683f11496268427683df05f254a4a738511126622f425a82e90d960d9c5d286fb0b4221141598803060a21b40cd8a570bd61a342b586590636554caf089bf0c490d9e42b836685f30f7c42e83f109da0f3c1e6893316620d9425e85a104de0be41b397a30df61eec42284210fea23a21b3c05d1e410c168ee905880bb0fc4a75885d00ba0c142868293117a0d9418e86cb0d0e2512162c293134222f416286cb10a90be61d5882a80bb0fc442e84ed2f5a0c7442e886910720d9c4998a4b08f213b4bd682e900ba5b84328405d86ce5b6c525850d117a125c23c97ad088611043fa81e105f2295cbde879500ba2862434c85d1072248c1b284ed2f5a243468e8e551b2611740f78d410ff621a2486ca4b0b4224a44d0483990ba24d4159894490570ba419b882b09ba0f7c227978f1072243249ac50d11792156338885485f30be497f4929889e138453a49158fee1fec74a48c58f260a9242ac1e908a11436286977f10b9143628683f110aa2174266899b2db60d945988a571342292c51085a0915320ac3f392f6884b13842124855a9d6215244bc1fb1701215632f8854912701cc0c246ff9e3606ac74245358dfe14d207ac83d01e908ce117823290f312fc454486d897e373a386d5f10e19216e277974e8bff4f4c52e411b8d9e17fa01ec11b0079059e0b38c5890a31b4477c46eb8dd65c9a427c66314c51f1600189608f63178c9f6478f899a5e721b3c4cb109d006e110801a860b0fb41b3416587da059217ec4d314350176aed96eb060a0bf417f91f50ad6017400a872910d91e1653782628b5316a4135476b879a589a39cc7e52af50cb619691a08b37136468940f381e626542f0859a8b0b5184a1c8585243d1bfe13c86fe80bb0174b7385508dff1b7c36285710a691a562498be487330e64adb467b8fee1fec65b445387be114c462463d8fee284a30cca6f143e53d4080460d9442323226bc4d71a59172e428916b1a09146e0338929150d143600d8292841f0fb44fc820e871f13dc39c838f112d0fce274969a870b1fdc6d1437dab660e141be919887771574a2a40f7867203da118c3bb1af1089e113823086cf071c10788790525083e149885d099226bc0b28365038e21741f8801b0c5616840f3820f0dbe13b4419801b04323f7c37f856f2f121f143df8a3d1089083e27684e114ae146c1b3416b90661bfc2e5416790b631120b2c63d02ca2174bd684ed07e10596306885d02ca059cbbf816b056622f20b5c85d0c1a059c1b284c909c20fc40b2977f09da54d4149816b14ae19ec107416b867a13b441985e10dbe224c50b816b0a21083e42b88bd1d5e069c37483f303ca22fc4608915116622b4226820f079e14320b3c85d02ce0d9215cc3af2ba9059e15c8619000a138437489351372042c4f083af2f72175c0b346198c320ae615c82bd16a5186600284e10dd2256c49997a31f82042c19b83af23e518360e385a08beb029c3c245a9911209a22cdc6e30ed603b450e456994724d420fbd4a90d5e070c139847b0992139c1f081f712c23b92280c73525f9071e0e3831d90ae3a12186c7e1194d071e1f881c709f25eb442e42cfa936293a0e3c3f11662071a107c2c50cf6069c280824908be37aa0e3c3f110ba15a4149895b059e1d8433884f90e064204b0880050686132441982750e0a006c2ba85a90ade166c23a820f1492290410581c70f1e18641df85f52b0e0c748229157265a0c349b2459b859e006c33896110e0613e44198705135a166c36f869522ae024452545f58c1a260a2b4c3f110ba13e4264854787aa144207ac7f701e911163fd8bc483ff151c4d641f982461c0449289d5092a07e40ff85f50ad217443d8411b888a30144c481b50d5a046a4aec80d13be32fc3fd895c90b7216c62f4a4faf8228ae7098a2a91d3293c474402b89b600aa089c68d022514d636f853494f7) (ReplayFast.packedGroup 6 0x16860028e148af700145ed42b9800a39fc2de8e872a621eec742828b19560ae46f395292e820ea470d810b10fe3a1409b8e71019615ec47042b9851632ac36b85a11162239ca758e1b09c2042c15c45bd90963a120f6c4c303d90a2e2de828b187217445db8e69012623222e8c0052f1639fa145c0051cfe1b7414585d11cf90a2e002828b1cfd16f60028e7f0dba16f461c85d72e5e39f22ebc0051cfe1b742de8c390ba35cc400345bd800a39fc36e82b52e622eda2d0c2af2f95166e3458c2a8b0f0a9cad6457d90b22f3a2bdcbb71cd2174c738457999820adc63b456d970e31ec1638d3e8a1b1bd4286871a8ad753ac07b454990b233aa292c0b902d2542a28dca2d14e5143634b86d90e311396234866489b3219402c83f889af1bd447a44c18dee57bc6488800805b20d441b802c896f40dc22d8bbc896b12ec30d8752896312c463e80cd190d12c606480cb1ae9121e24a9232883f01dc2a944118b7618fa1f9c6dd19290f5e0028a7886b3136c6ad406380c614944ef4333866621647904333800a21647928859064a214c675833316623caa199cd67056219e4b948f1a864b2164742431d800e00c4be783d72f990c161828d190fc2347a182c7e314890bf617e946f2856207ca3e42fdab1251c4412942c859f1654af842c9800a377a15eca71109e17642b19440852700146f88d7317990a3e1478dc50fc6363a147c7e10fca3652145c6f10dba5cb20e1c34d00131b74003972f0061001e1a680070012133427497110a1e097cbb240f781ee216416441079ba621646d64009820e212c42c80091dad041e00480f79e56214c76a4009a9d6001e00480072dbe041c07b85fd1c3e212c70e4107800e5b7c00480f70bfa041c14585fd13361fb4b6f97b11096070a145c84b1775041e004800701ee041cbd8899b0fda5b7c68f8e57051639e20e1cd211cf60a2c72c4107800e5b7c0048bb881ef03dc42c800700125b7c72f40f7800e5b7c0048e84800f122c0048007020e03dc0e184eb2f5a07de0028e828387145407bc0072c2253fc27c80f70b7a530c2c383d481ef001c27c870329fe584431580f709a2161c16740f7800a041c0048d82800f001400481c303ee03dc00383f283ef00140fb8d6305262fc20e1d7b10a2a03de0028009038603dc147899b09da5eb473a428f800a0a3c0fbc00503ee266c78c41f7800a011c0fb8bf1000a0d0415d8d6283ef00145da8e531a3652c419987fb090e0c1207bc0f7000a07dc0e18009051f0af426882fd063a0d0415d828f1aa50c7600281d117cd0bf60028f7a857b00146c141f78386002417e8005057a266c0fb8e74857b0d6420f84b101c1070e00481c3064a0af442c97c3096d0af6002800903860c7425b82bd17e10c960028bb51ca60a2c68d431d800a13020e1c1c300120bf442c80f7000a37c45e68e5d075e0cdc3f08ebe85fb002435180051d01070e00285f3001218ac25a841110b212dc276894309b2070c23d94c309ae5e1c6f782fd06be037c1f288d9064a0c743f580730eae452c5ca8cfd0516204a26cc0051ca6346c5108d90882300142f984f30822216407b8e5c8823134c0e183e108ee10447cc844319e23e849d74359800a134c13983591cb912d60028009096a3a045f881f7057912d60028009096a12dc260c4c109ae358c15d8bf089af00141a08b83078a2f02260c0051ca6346c19983c4896f001469c8bcd05163a4225ac0050012011c20f891f000a001c5da441f89a609cc199835983865e1c20f847706b23b92199c00506662ed2258c005123d03860028e7e808f00147684009896e216402384b7069a002407087ed05de12c2070c047069a5c7c3f6862b096e002448a880d096a038225ed6e9054e0f5e24a8f6081c30fb42f987ef0fce1fb4070888d282503863f683d680131fb4b8f83ed044253fc27c896f01c20f5c44680090e620b6c01981c11b6a57cc029805509821fbc3f184bc89831a4423f826a897b46049e793fd0a924fdc3bb85590a3512de25b84bd10a63caa25ec047020e1fb476a44b7808e250408344b581c2011a083c005000e2fd2023c10710b2011a222c7f7088912c64258ec88917001472243f3800a212c5f943f18d9e1f9c2bd857d09ca24421c1c6cf0fce252c4cc8a110c0215e44884047808e0d3408383830bfa0fa64258e4c870738bc023c34d020e011c1c185fd109635a21c1cd3b008f0e0c1a680470bfa266c08383e910963c721f4c10b099a0a7cb6d89b0808f041c02382c990963b5a023c38302160d3408380470d2253dcbcd888d07ae30ac3da8fa524ca05566f987a51d81011e1c1810b069a041c1f689ef0fde011c44683d726a6499c164815502b6481c8c080712b810b264f787ef24ce1b7416494011ec216dc4c8404782163b1436e84d328fe066c02380210dea20cc376826f0c5609cc2f486cf0cd20a7c4548a030ada21ac5a44383869a041c5e783678bfa0d964258bf6869b00147a8431d93361a4c133431b800a2fba182c3b509b20aec76e8d80820f392c6b38bf5060a12dc528810705763604a45891729550c2e0028006860b392c6b38bf51daa266c266810b2db63c6c14f8eae85f300141f684c0859327bc3f785df28010b1643b87a6857b00144cd85fd1ac6391c78c82939d560a2e085829e84db0014260420f8b6e)) (q (ReplayFast.packedGroup 6 0x2f5403c81e10dee0bac5e187f3109623dc47d88f917ee23fc439899d2a5a262c370828710761e043fa80c3029613745d794d32e822e9c51c83490db61c5c3268e292a12283a175c2d5035e1f8c1598b5305362e143e58b69034a13ac18d952f10962fdc4c584390a1e132c5d3871d07bd0b5614d8b85072a0d92159c29b170a13ac15997ad035d0ace18d829b170a5c7c5e18ba517da1f2c5b4845305de2fa214dc31b05aa0e3c1758b5306360b5414d826f05662fb43768bf507e21b6c36c8be317d206ac2f4970b07062e9c48084cb2e825b6c5cb8baf1786163c21243f18dae0acc5f686ed05d62d4c18d829b04de212c5fb86f50e2e198c3488be9035617a44b688a907e20f7e43f8be285670bac5a9831b0de21a3c38b829b07da0c6c36c82d505d62d4c3f78bf517d21b6c5f1970b174e132c3f3868f2e825b6c5cb8ff5175e2f0c227830907be4f944ec881b11ee23fc159438f96d217f424642eb97ea15f41758bed03ce1bb414d831b071e2fdc2fe898b16d21fd415683678cee1392175cbf506360bac5e7857306ce2da22b9c5731786079426f82eb179e2fd414d831b055a1b5c0d288db2c1a1fd4377898b17ed15ce5fa953506c9146644e81ae891b2fdc1c7c84b17e90a6e5fa829b06c90b561758bce853706bc1758bcf06365f0c5a985fd16d20ab41ca8b8506362fd42fe8b69098e262c3fa97c316a613b437a952d099259ec44e850f17862e5c22681e505aa07c445f88c117d222cc48186d92e06426414d968304323bbc5ad819b175e05e41c743958636262c3fa86f52a5a1eecbe18b53099254bc5ea8f9103c259ec44e8105175e0ea45e18b97061234a443342eb90b22fd216acd4117da0c6c2fe97c317ea2da45a984c703ca117c0f88be9067a1b642f5868b0fd22f743118689033628a215cc92314ed07068be93fb0abe500a07ac0f5122a3b3208ac8830dee1b7446681c1022a24b2136d69b1c7908fe1e494eb0477385c4258e18825b09d41c690410259078e2b785df0de6233c11f85c88313177c36d82eb112105f6205915b23d604e4926416d8db65dea098c4e1021615cc6c0411788c6045c578913a822f08ec947928a811b124c0648cd4807f27746a6403399325c64668402983ce07a4695400d801a00a413b849b04e609d42748131026e045c08e80c500660004285805100aa03740b6838b02f2085c01f92af08ea10d4046809f04e61ac435f82750c421a2c2ff8b88807f00fc7998fcf05723f1a0bccf371f7a3cec1128fde8263003413b81310a32165cb014131801a00fc3d1802904e609d4098800110062a342da85b7114205f2098c00d095a09cc274807b00e246d41cf8a9b0a5a00fc3d186c30d6228e42d3965f12c62e5a006c029079a0f24098800d02f228e4139827510fe05f60c48b8882f309cc13a879529de4032098c795201a09cc13a81308293340415a8b9a826353bc5cb402983c611ec014826c811b0234246801502f900a65c486b90d6200a42da8718805304c40f1879504ea06440bc814904ee09cc35c86b104f200a402a8001079a0e541e4871711421a449c78aab1472204c646417985aa09843cc41498f2a09dc13c817900f60e44014817d0ede05247ac417983c61e5423c847b084e1a3c1308179104a289403e8a6b0aa520960bc92030f31078e24d81e2902709d41578cef01923e22401c00102fa12b424d803f0f460db452a448d811a12344b18f588fdb12ac001840c8f9713ac49287cb0fda0c6a3ecd2bd269e08d48bf45f9a25217e48bb47cb8fda0c2a013d485004d1a6640e89de8b7b1de42de97388be7289cb1845bd87ae11ec3bc43ad892e418a192c25510c10c8e1e787788573158c34c428ba29a04dc99c852f06464c949d9848d0c1e40220d7ce8501c303841458d1d035e0ae465541af81c20a2c68e88591096397c7438bd52a6206bc36c8912835f03841458d1d10b2397c4258e870dae131c13d83251cfa06bc61c8e770fde07643f081a710a24a9c4a682c1133a2edc41d899f141a1e22192c0e10b7a03841458d1d10b2397ca9781af18720c9465581a70be607643f7884b0d021f8474392db0c9a262a192c28b1a3a038415cc7ed064906be070828b1a3a0ae45db87cb1cee1bdc42c8e5f09d60eb40d780b30a1e0ea4265884b0fc2379c74394d31c360cdc43f8c9d1ce10eb61458d1d10b2397c0708bd50e3616dc08183ac8f970a2c68e82ef01c10ae61458d1d10962cc4743428b81c20a2c65582b9055e0ab45db8c392e6a1a447428e770fde0a2c65582b90562397c07082af176e1f844258e870dea267c3ca88f50f6a1e24a3c47a78dda079c48745bdae0639da192c8591cbd0ae615c83251cbd0ae63d382b9176e0b5c2de8e8685af03842f186f52d0623d474286d90f6a1e2416b8e768f4f3a1415c8bb7133e0eb64258e86800b00141d6438b800a0e2a3bbc0052b011d860028f0c868300141a04757800a3db23a5c0051fc1177600285dc8e6300146ed4705800a3c92374c0051d851b9e0028f1e8d9f001469c46cb800a3582353c0051d9d1a960028e5c8d47001462e4693800a3162343c0051c211a160028c228ce300146c8466f800a35da32cc0051b5519460028dd08c7700146e64625800a327a30dc0051c5918060028f0a8bb3001467245d7800a3c5a2e8c0051e4d) (q (ReplayFast.packedGroup 6 0xc8c1e7801d020d0c3e4e181678ff60e12023c16f2d7a0c3ca87401d879e08541cb804701a25d1c2f183cb1fe6059c1c5879509060e0c1af83612a1a0074161854882cf0f3c1e58397042a011c1c597470bc63fcc06884830f2a0e0c1af83612a1a00740b38cc0870728641bdc57902cf0b0c1568d3a81df506ca128581241d011e43f8167079e011c43f892681ab18fc6eb404790fe0eac22d83cb0bc23fcca4280ef072e08cc3318215079e0ea41eb80d506f6011c7ec86df06c20e9430a861313c50dee2538624808f0e0c22d83df008e1b3c37484c706f50f7e22d84bb0a0a246445987530bad0eae43f89aa872f2cc41e780f682cf08541e78166847b10541f0848284670f3c11985e30ef108ce1e7871b0ef108be11c8243226908a611782330452089411e92ec8453455c114913a871f0ab43d3436781ce3c5210ac5bd042a5cd2168c8591ba508561e780f70b7a1a3c1b383cb079e1bd459888f5042a0b440c8838f1daa27fc69d80d1130e1e540838ec51c5e3b2c3f08a210a56511c74987ef19e211dca9583e2871f16f459882d12e8e152415882ea85a30f2c10a89870b7a1bd447a87950d1e0d9c1e783ab071e0b4442c80e71e410b46068869f1d8908562de85e306ca1bd41e587950d1e0d9c10a83cf0b8a0b441cb83ab0aa20e3e1c78eb687571e541b38215079e59045778106872f0f2c2de85e30dea0d942e282d111ea2cc42de81910f2a1a3cba38367042a0f3c1a18137072a59044ba85370fde0b543a3946527d246b4a2d957727850e56be283950ac615548cc4395a3221574a18438f81ce3bc21c1c7570c361384367436786ce1a442de436786ce1b642de4367882e16f21b2c6ad2c790b5619989ee85371ab45bd427b8b0615fc90942158b7a05bc0bd80a5079e1c6c34780f70dea24c438c40f381e63302084c29504420ab415b82b50296042414d827b0bb21b9c353870503a2197c44e85d7091626ec31d830903ca116c1b386810fc2212c2e884ed2f461bec928821507063bdc5ba817b078e101c3b081d684f70a6c15a827a8537042415a814b056e0ab414d84c9113a5c544dd81e505aa176466f8c8d19425cd43788309050613b44c5899f24a2193401987b526090b5608482b502960b54bc586e685ab074415682b702120a6c44e89bb03ca0ad40a584c92e2a0d9435486dd0e0a18ec24585d708b60c2416a964306ce102434087e104e20e0e2769251108a4c1c32693e486cf02cc1e787b50ec24c4216ac6dd0c761c1436380c301d61d8416a868686cb0344a6a8c0501865ddc382863b0916175c3b086870da60b5619b83ab27310a6e66086a712723b2a141cceb109633b210ac63b0992122c3978309042a03acb2181bb0812101498389b320d6299a10ac7610d0e1ed41d593cc82130ad40a582ad0506042410a428383a20b8c2ec42158bae5e2c66b4109856a052c15b82ad02123304bc586a682130ad40a582ad09922274b8a89bb02125e2c31d8a21091504263068ca081a33c442a782831d8203441c586010bfa3344084829b035e0854160892302950a6e1418ec10c0204245ea81052a5e07844c587f50dea54b43dd84ed09925a6c44e8f910a1e36f41d48e9f1c76113471c421585063b0430081092a5e07842fe8cd11e221b5c37a80d107161b8445a88f9042a3a7c3f984510fce198cb828f02842b0a0c7608601021254bc0f085fd19a2262c3fa80d1071654d478384690cee0a6a084c60105063b042fe8cd113161fd478880d1071635341568109035e1b8445888ff11ba3a7ca9a8f070dda079c1b3410981a20e2c30082831d8217f46688d4d055a3c4426381090296178cb41889d0db23a7c52d8f0282130b546a68215021603441c5860105063b042fe8cd1055a262c3fa86f52a5a1eec084897f1d3d08561d98dbc821318041418ec10bfa334427080d107160ab4a9a8f07129e079c33b81091b79034678880d110b23b02068c0d1042a06ba068c2830c020e3c378868f06ca034466843658c023b041c78ba51a9a1a3c1ca8601071e0fb41c183651d3e272cb818f02871f18047608f11071e33442fe854e871f18047608f1110963c4c37a9707071e3a7cb6d84cb1c023c443f18f0703561a0c4a888752f4236f21c7cf07072e35343e58cd108a60e3c78143978c02152c50a890712b218e47818691133633441cac2af2e6a052a1c7c2ef0c010e0e0d784671b790d9630082831d823c4423c81af0e821a449ac83652e063c1a1b2c6731dbd0b56a758e3a85072164788427b8bc6052a10ad7c30cb903ce09b836481cf1d2c1a482d50706039c110827b01e62814158862b06664f6426b88591d5e3c4423b8b490a5643f49aa8823091e4daa073c383026e0d9410a80e7034e0b52073c62b0d2e1bd4073838a842b12ec158821518aa19a43688283116a253408d8c5e87070bac598834884f704dc13d836484e3212c2e840f38e961bb4137885918be33acb6f9747035e0e0c78d87ef1dfa178c13880f31e2109c63f286690bd215d4366852b0f6a20b439c90a3289650f41388948870733ac348979681f35b7c07c838a86cb1d2c0a5978b0a910d2627d80f685d721646b342d590b23c6a159c1af0352335a0a5c14b17e90a6e332869d072d052e2be82d5035e1f8c1598b5305362e143e58b69034a131c36b831b2a5e) (ReplayFast.packedGroup 6 0x33689a92cb0ac64b52064c0cd199a03246fe422784520e2a08bc463022e08b41134313862611ac23286a4862719642308670826704cc239412d825a0e346b785da85f3590430e42e5ae8e070a15bc2b705862d5a16cc53b2c9614e2164c80d0592277a16bc30b0af50b263e887f70ff63a6a149c3c909964eec6a2875505ad09c62648a46824304840d7426f8d1e09920b2d61100f253fa070c2c9052500f63bc82f9007902f626f826f12160cd43dc403d85b21a4c07081af06d2052c0b282710d4e0b0c15b85d90d9609cc26881eb05ca20cc381961129fe13e401e90810bb6398c46a80bd02050b9628a827182ca06bc1b4814b05b21a4c18982e482cb06bc3bc836902960594264870505b21a4c07089ab2e2a18ec245845b061209c4276969b205a0074972868703d2101c10c41e989da1becbd188450f761fd4424842082cb0b6434980e1135607840f281e90d960594373436985b20da41a042d98ef20f5cbe182d8873b02fc30343698d260b0416695bb0bb20c963e586a686270ab4084977f0bb10b9649186ca85b309c438240e18e961a9c38282d9113a038216cc3ed07ad082e2788d6f054e082c4ed42d7ac520da2159c0a506490aae1e583bb07bd04761e684e90a22126408e84e9079a04942f190270ed5055e63b8cdf2eba26ea08ec4e9079a04740598511086e055a109c305055a1f8c108c7e519b107de94b822b22710706115913683471cb43b2415789325dd2090c7e30fca3c6a08ec11d02421c120a8c125079a178c0c1411d842211e41e681250bc6060c0c28bff079a047444981c08243084423c82ab0242212c351412182a2084415581f704261b5c263844d079a04840d286e1116a22ec47c89a310961f8c328815707f620ec2d082e70f46068a155c213042211e4ba08693089a054409082d7034a1f8c2639099116a23e4070877707f504861e684ef055a144424c86cb079a13bc0908c6f086a0e72109c2131316197c14142a18b8602ba117c5012a45084e32f85d88383084423c8151079a0c4c08e81c084230f3405941f58db615bc0fa420d81a235e43d28dd2838313bc225408d8686023434a41338686084c43e80c9198904a63b896a681af1a047194087884a021c15094fd0d565c9204cc08709f213ac07b4087810e28bc04386fd05561732043c42509e6109410689250566080c450809909f60e2c3e584c9099607643ce87b501fe035c0948213010d04a60e091c081af03fc51c887d239d0266bea801529da04a4a7d8275084a083424e86fd054e57bc2d784e502062494159820311420e2c27d87cb0992132c0ec80d72a1a022c027822f0132027c099912481af1fbc3ca80d6825309d4212820d093a1bf415395ef0b5e139408189250566080c16c857311421ca429b838b0d561b7432b877b01ee132426581d901ae1e7495181c10a9d035e07f81d90716084406b8129019a0f042a842d984ea1094106849d0dfa0a9caf785af09ca040cbea82b305b21aac7b9865685b31094106849d0af10ace106849d084a09d40e995ef0b5e579211cc1af034a0aca108c21125a1084e066887c84234b642ab92ca841b040c02b4133826644ca04cc093013208342af92d8841b4a7c12192ce826708e489a412981322fac96f40d7a3d2113c11c922480af109421d85e32d1a08341098133095e080c450838b04ea02c43ca8129090612045ea87cb29da18d417285af09ca015c17b80d706fa25d40e9c6d90e41035e3ca80d715de08bc20481d314ce07045ef87e117ad07061608cca80af1e546f180ff07aa1cec39587331016246c29b87eb06fa035c297805714f6054c43e40578a5e1ed4877940b00ae1f6451c8091058217e46634129884a10ec3ca85e3040602c4b468213026612bc450838b04ea0844a7695ef07aa04a42d7854b0a16100c272888d03810846212843b2d1a08441068133095e228419c885f04260b6421287950bc6080c058838b04ea57bc2d784e5043a016402b837d127e035a21dd68d026612bc2e395b70ae5100e285898f0fba16621feccaf0ff2336a169cb6b10962db2099c42511421bf416986c12a92173421281330bc620cc101838b0dfa0a9c07b97030a22143c922879507aa20cc38696510a9e035c0488f5a85a71094450810309f6151c27984252bde1bf4153892529da09d4101838b0b5e13942b986fd054e5f5413a84b30d561b6432b82d30e1a1444287843b248a0ff4201879506fa08bc06b4547924a13eca7685468af357bc37e82a70ae7109437e82750e9d1546669884b19a9153e5ef884b17c1152e36e89bd1ecd13ee08180f689e756dcaf144e58e22191a253d6b50e2d123e16184b4891b1a2c48d843b2e7d033606580cd1931109618582b90635080e101868f0849080e212871b084a5f3c10185b529fa1146355972e889f47148e585570ac2471c2da91c8884b3fa41a64355899e0dbc1aa836a882f0074a624407945624221f8d4292846160c90643df87be46a21f1d3b72b8e46821efc3cb0776156c8cc43bb8ace0eea1e7c83301ed0f2e8d0945f0abe51321d5c6ab25190e5e23789ec870b133c3a8422f95de08bc63f43838c2a297a1b0d2b904fa4802170c4f305c10c8e316862f264108ce978915b044a4a9210ad2ef044a4a8a00ec3cf01ee0c8c1718215003a08cca9a8696803b))))) (q (q (q (ReplayFast.packedGroup 6 0x15fc06841e9814a566a066c057019a547456141ad9f1e1c1c3d840898112015a0cdc75f2ab906460d281a71bc105863f087e31cf50176263805c826711145f64131826211c4236845d187504c61cb9160812f025c02b411b8556015a077c0ef241215fc90540d7872a015a05fc37d00ad02f62958056810f02fc4ab405d83e2207401ac0351eb9015e14597bf00ae0644491805d00ae0644043844f1dfd021e0988ccb00ae0b5c160973680bb017402b84250321017602b819109d61bf4b1b827500ba25e40f4864303e9017602b819109d61bf4b1b805d0c9a262cba2405dae6a015c0988ccb02c20e2c1608191035a10042a74057807a01745ea80bd00ae1a2caf285b50b6e021a02bc03d017a1b6402e86f700ae05840988ccb023625e477e90990336035c0f4856f026507a64199744826713ac13a860503fd035e09980d702c230d45d8879508963632099c1311996015c77e909902c20694625411b9dfa015c06b81311996052c8568ede81af248c02e40bd80ae04c46658efd07822d54774406f90fe00f202ec3c100de351c02b803d0262332c06b84bf0dc2314c97f81a508d21a8436a8eeb04fe3b84061813303da37ec265811b1c6e13a41e48339066214b41b582e706b60f741fa88f711f602f44578e990882017437895070919046e1e080570262332c06b86e118a61b5477092ff1dd611a40d28d47023600f2099c3c100ae04c466580d70dc2314c36a8ee125fe3bac23481a51a8e00f49ec838d023713842cd8cb31de5035e734806f807a0584037843101ae0e2c26b8c4e81af01bc01e889d1d32117c6a381e502c25d1408d899f01ad046e2f1850c81af00f40378795113a3a6408e86f111ea1ed49bf820d1c6a07a46fc406f8266351c0988ccb00ae3bf484c819b099200f40b0806f1d320f8423a884b1f32262c6278b551dd901be77e884b0262332c02b8efd114e030c01e816100de0e2c6278c47169a262ca988a6d078a1e04613811b189101be26f81311996015c77e88a70186132401e8b5503ca117c7768bd7131642b468a87f51db637dc1249533118222b4481842908560f741838db114160c2406b87f1001a01ba124c6db0dda00c419e85df142d046e3ff811a8267227409983ff059104ce01e82e313163a646a381612e0659cc018821903de4bba08dc7ab1121015e02b8d471162522c1e0811b026600f4a758e35120a0eea099c1331dfd046e02b83c1066a22d4456824909da046c7358eeb09922274340850f1d321134231411b87be092402b8d471dd204c466584c7078222d44a6803d034e1a0452d811b1d32178ca9a803088c704c46658d491dd607947a043df878200f40b0871b0d2e0924a9a8e9908be262c32686490cc61fd402b8d47116a22b445888ff2916137c0f2829925d24bac125842b028a1772124c05707820cd40988ccb0266352c7808e6d1dda131c44e8a5b1d3104ce02b83c1066a22c4a45884b1cd6352444e83de80af0f0445a88ad007a1bdc23180570e321c6c36c813280af00f419a83c108c622d4456805702665c0c77f82c9113a212c73541338cc600f4a9781e102c204c466586972faa193474c89df08be1fe412481a71dd9015e01e85e311620cd4231952f03c21bdc4a987170db2015c77f82c900621bac44e8e6480af00f437b8bd500ae16d42534057807a5f5437b87170db225e42f1952f09d65a447b9813309965d048198056826704c409980ff23ce20848f6446397aa54bc4be844faa6205844db850c866b0cd445a88ad08820cd445a88ad007a05840988ccb0dae312c77884690cee1c9433381e12a5e351a220c03d02c204c46658c4d1de619dc39281e103ce54bc6a44335807a0fb40b0813107fe0cd40ec879525450ffeb81803c878300f416bc3d702c300f40b097030d1e2e9438d819105ae3a641e0847b2f860ffc7b989df0ff23bfa1ffc7950f2d0f060b08ba5032200f4b8183c085af139c23c96db04122724059849704d211040bd89a482c35d1401e82d72e3e06440b083ed2ea60f063f783ff05df1e549c042d782c200f474c82ef2ea604c416b8cca85df058474c803d0262332c164819105de0b5e77884531dd1058616b819102c239a216bc4eb2f5a39a20b0c89d2f860b22098cefd026205842fe884b1dfd058609881612efe0b5a098d3d90262058475a83c10e6e3aea098d3d9178e3ad40b086e304e61bcc2ef8369032234c461583c11d7620cca75888702d61694715851d1f365a2c6f687bb0c8204c40184161a7b205840c887cb1d6d05860b0828ba7b23ada0b0c45b0f9600f426686dd1a8e2f74227816106863d844b897131c6905866fc81612e8238d20b0c7cb1a8e116c5ee803d0bfa3bfc27188c31136042c1bb844f2dca030c6db83b324820584ae08071012201ec62596df0515113e22d8bdd0f96351c01e85fd1dfe5b9406186dd0752113c6fc83c91c6a042c4da8870889f00f476f845b17ba5b94b88805106863ff477e87b50f4a36dc056915b0122312cb6f844e88b75e2c01e444f93361fbc1ff9384889702c40489158887711bc25a44078bf6100e23e914e87f70f6439383da87bf406c74c43d790fe0e2a1e5c3cb10422054a3843cba8fa206ca3743c190a63ada1ddd7031de10e3671b8eb9023a2f7a1b4c5df065d0cd60cd97110f3908a62e589d116f9) (ReplayFast.packedGroup 6 0x35e2262c4eb0752535a261c95d13be0ecc0b344bf8ff61fdc758423184620ef41dc8df2846308c46d64421a99a35141b74411827a016446843c1826e00c440689df01ea0ef40b341618ff61fdc0b08eb2871f4d9c21d937086a303d416380aa869f0d44200834e86a30d44205877886a304dc18394ed068d0d3e1de82c719190d1e25f8347058e31da174c6f10f3d0a1e0418446847701c405740cf88e21e5404b9188806b01bc068803d0bc600d400e83a92e6a08ecbc589232e620b8c06782e92a620a1c6838e090fc213841c7838b0d1e5f0c3ca80470fde130419bd1ad28ca112ca2d428793161fd43d282871b86335c6aa833706a2048444e8ea485d3386478e82878fc20cda067c23b00de00d400e803d1c2e3cac06895310bfa5dbc6e987bb19d61b1c36c80cf09860d3c14388b1116e239c472842114a63abc1748518869f3c6c2fe8ceb0dfe069cbe1838a866f1b4c3d2833718264ca41a789970186033c47388ff2dca323467682e9131654c40d787f50f7622744d489ba871f17f470b846b193210441c78de92a6a383211dc4c51246212c037838b107a00f400e978b05c608ec6b38dd31e3633ac23882ad09860f02262c923007a5cd4348868f107a007442584dd09ce11e444e823b1e42374c78d9781035e131467544dd909600f4b9a86910d1e20f401a88811e423c6c7578a211acd131623382e910f113063c185c10aa60fa650f817e879b178ca879730806b00d426083cd07d100d626084b5007a0f3400e84d70bfa11ac01a868b2a6a1a3c140838b1a22328471f84111c4d00d61e680351662344201ac3cd003a130401e84d7096a00d41c584c51bb900d600e84c1007a17f423583cd13161fd42fe8e4119425dbc37681e7055a1b6401a8e3e898b17f4be186911c7e03440d7970b194113061e68e4a896b5cd401e42d3855a0b4a253c09501261a121e0c3c1012e1d6a247c783248d11fe39d8de288d7131c2628c9888a311ac24744338a2e5c04aee436186c20c8444243978fa625ca16cc7e11da9096e26596da824f5844081890929fe049cad2425584c2095401e80c904b65c4423d839708fe1bc43ca952f08f211442198a3b2ba230aca4782d901a20484a23946f27020ec405e94650bc65582228c03d08a20e5a23fd5310e365d8c2d986ab00810e5e01e82611856098401e973504c200f4064879508f6096c12a97250db21fbc23f97250db21fbc35584f32e221c6c28d80310f2a54bc8288397027a115c94084a717d651ba253c13b244911fea75892b07950e5e3f7879508920f2a1aac7b50fde08341479472859327a4b9742b3946e211a064c0c9007a09843798c2b2e0a1f22064c79501920e5c01e8261027a01dc224956f0a4203da064c397056600f412a826104b61e5438d97032e5e1aac36d804101ee0b64b9a8c290b6a476ca9a94eb23d2492c23f83c306aa03240a5413da6e24dec2189366819304f416480c885b3013c16c439789ba130425382b304c2096c272851b0a3a1f243ca852b0a8a008c05e834186820e5c5bf4341855e12d2011c023058e0d022a2d2cb04fa484a295c52b288214d405e8b630a870d0415d8c708a6b32f463982bb16c914ae295847318e514ae2398397057632f228ec03d04c2096c36c851d0a2a188228ec03d0db21304130825b009e017c28ac6b30e2d13ee31891d489e7013c02f853889cb0984271c71b0079017e36c805e87ef4ee49d8843127590466ab7811907ed137601e82612e69130601e8261185512fe15d8346896b0b1c69a44afa7ea4fec2189402856700f4004825b0dba51fc24b8db504c205dc06c83ab05650c1e6d683070295129e12a961101ed124e0d194ca89234fec9ee831f276101a60348371076212369ed93f5063e4eb202bc56500ad025604a80568917174c02b44738cfa015a232c68900ad118e2b1805688c3159c02b44578ce6015a227c55f00ad112e2ae80568883156c02b443b8ab2015a218c55700ad10ae2aa80568853151402b43bb8a86015a1b3c68d0775031e0638366811b124c04642c3858610ea023c17b008d10461568a5a8613073c26040e1826e03820dac221139d04560da811482530884184406b80d604a21c1c2530705102e09b8008880304dc0e141278ca6049a1fac49d0fd90f7e3ac955c87bb30ac01e435189ba0d421a7c4c5069d0f6601687bc87a7118422b8d88878b1b746da804b13090ec62b08056800b001439883b10cdd0f0e1e9801d07b10f0633f805682b7056c8ac9375028a492a0adc15b24fe05048d0415b82b656321ddc5eb140e57fc0fe8534872f2d941588bca872b2db41588bd2868f33041578d3a868334cc1578cba86470d0418d40c786464c74319947080c7018c06340a9868e1d341bc83c311e223bc4bd949501510e361c5869101150df619c84cb09d212ca1b3d31928aa18c4a2e435b8f6a0834258840b23d5024e0498056867b051c3e3408d811a381219ac4110aa50c1e1de830686632e3c4298b9a861309cc13a82b7ab5a0adc5bc82ad16bd0c1e1d98e2e85cf36a464281ab1b150a8603982a0843b09ac10e838a844f099411342d78032008405742c989224d1215ec78b0efe035a155c01d2ecd0a2e15e805684ff16fc2088dd6849303d407389cc83e311c40f841ff86ce3b120f8c46f1b5907b69bf936726ea)) (q (ReplayFast.packedGroup 6 0x9c09b85e6804f050c09f8069026e055c25380e1004e0c8c2014157828604fc03484830bbe055c0acc15902be46120abd35702ba453a0a7c15902a643fa0a1c069026104fe09b80690161046e69d83bd19fd01a6185800d08160ecc1a38068811f122c6d388531b8101a60a1808f02ae0ea4034813f029e59a4980811a829f0ea40ab808f028600341188069027e053c1dc8339073e13dc07b414f8b82046c521954280d300341dc82310286023c1858157026e0ea40a781b900d20e6c7a44069875204dc11883b9029e0ce481391c31bb2071c027842100d207220a7d179204601d41b780ad009e541451341438752023c185800d02ae050c0a78231077205840d9813c83730ce41d0839f1bb227ea0d9c3390eda290caa183a1073e0bcc4fd414f82ae0c2c006808f02860ea41dc814f027a05862da8160829f08c40ab83a914861e443be84c50366053c02b844f2421050e1d485df028608c41dc875f0672077c24a8a272d7e3dc20a1c3a9112254341b78230818f1e541c7408f861600342058157076604dc04780c72b5201540a185b5068e06e42f9813c839336b44298dd483730ecc006808f028604dc185840b018e3d541d480ff068e16dc2da95a900aa014c92a892126020e3a0a1c30b02ae1c6a063c30b02ae30aa047c30b081604dc0478049015a28b403b88ce81374a0493c843124e1023e185800d0816055c09b83a90136051c0a18231077206e406381610366023a0dcc09b07520cf20d9d1530862454204dc30b001a102c0ab809b02ba04dc1d48231077206cc93e8057089e49b493a963924fd06ce06381b324de10ec0b092768367015c227816124d5026e04d910e82c359a42d983a0818f0ce42ca81df145a12541c0409b8616003420583b3068d003604d8401001a057c0a9814702b20c2c0ab8c2b026e1e5488d927f0a3646f204dc09b080200340af815302b20c2c1d48157076604dc0d986f318561d243ca80c70392487c91291b70b6a0582063c1b30a4a56a47aa85a901fe07cc7ad826514de13a423d84cb2a720df451287db0dca195a04dc401001a054c0ac830b02ae04dc04d80c7037240940e4c795220d06e60288c2b2b51031e04d80c70019068612a80b2818f051c0ac8137204a1e5488d409b88020ea401080150342026ca5381dc81371004006815f02a6051c0ac830b02ae04dc06380771e5e43d488b809b1e6228b42c582e90357115c01840c782ae0c2c36c9763001a051c0ac81b9101a06ac0638073013644543169120818f1e5406341b9840e4e420d0c401001a054c0ac830b02ae04dc038807900fa09a423d8fe30342131487b91010c5e4e4401841a1985628b20b3d22502c3486c2189212813b33c417e400d801a055c0d089df02ce05840dc80871e1e02720dcc3a902ae0ecc09b847b04aa1fbc090915d1462053c4e991ec82cf0c2c0d0898b001a130c0d54161801a0ebc18594f70db2132c0d0898b0752055c09b81610de227ac2f581fd0372142c25084a3094a1b141b3816683730c2c1d481a113160584af2891b0b6a17ac4f586d902ae0954128900905de18843b189668343003418583a902ae0ebca948a3b216a0684a71879708f604849c041a1aa525c0c40641678996587491e836d017628b4479400d87520034059409da9764d7c40f937c810f277c9ad881f26f5003620083a9061613a4a61815704aa0274265952906720a4c0b086f10fb6021c3f7800d04ca2794297828f27010036265833909d21f6c1288fe30cb60e04bc887a1001a0df2043c09d09960ce41d4830b09d2530ca9481610fb609542008157026e1b64af281a104a20724043861f02cd068619c8265037e2264901834f06d5027612a83a9061613a4a6181570372099404e86d92ec60bbc3c685010342058437895e512360d9c2da85b30e921be2177c6d90a2a1f0204ec25508020ea427494c30fde0bbc04e828f22065b9c29742ef8616055c09b915d029e47b461580fe8373095420083a909d2530c09b82512dd6059c04387ef22ba28c40a7947b23d9021e128825507520c2c27494c302ae1b640dc81c92ec6058437889eb14761e84ae89017010e28c20b3c25507520c2c27481570fbe027436c976302c21bc4af289eb0e7a5cfc51d89670b6a40220b0c1370062203425f89de813b09541d494c302ae0a3c410809c82af00f417783a9016604dc347800702ae0bbc34883b3075211e413081612a62262cb3d86f507461e047778e1309361c442d683d882c311ec23c81ab1256277c0b380950fde05848ae41ab826e00c2003c0070061055e17783a902ae09840594157828e0564177868f0d220ecc09b83a90f2a02cc226847904be11ec89a9561035e06ac0ab44e5a32e10ac8cf44d5a87e514c21d91a6871f0e3c8ac43c1a33a10ac8d2434f80aa1654ad442ef869e0bba1d1c6f5026e0e8c3e387190db653ac7aa42ef820e0bbc04a88c685df04dc1d4825d04c20c2c347840b05de0fd41a7823109aa02b48e180770782233c51643c1875214b41dc84cf026e0ea4a578a2309ee0f02177c34f06161a443f782ef051e0ef44f74287ad820a1a270d471086251221d9c3b309bb53b41dc44c5898a455c0a791e6898b05640a99104810f1b642f5973f010e1b121dcc13714020c1a1d9d4ed098a0ebe1d78ddd0772361a1d7c3af0766) (q (ReplayFast.packedGroup 6 0x44f4a7297ab23060d548b342b3862e28eca65914a85630b94a42838b054a0b343e58dac854b22e406f80f109a61b74a3f880109f25d1c3e5833085475d1c3e587270a060c1a14dc7cb09050a4e3ae83bf054907ce51681f3042d05c60b881690b460344086d445021a5182146c01d030d094e24580d0849700cc157803e847b16c492341c5838a4d8a069c4952e35028612b85c325f500e601c80d3014107be0f7943a843b16ac322864e842b0d0429a41efa89e10ec8d141c5a2aa10ec9b6417f82fe3c6a0dcd15108964d820c6c549198105fe42c8ec482f705ec215844b232505eea1984632335011e246842b092100d6391801d805600f4bc5818d02fe00d400e804705660ea40dc817b1aa906e60c6817f006a007402383a909b6371c2288f14831b007401a8cde82ff007401a839e82f70d64161416f82e6022ca35405d847a121201ac03d2e6a00f42f1806f00ba00d208cc11922b100d60b78047044200d424181b9090905be01e868b02de022c9c795f107e203420b7c16f01a105d6a11941908c646220b7c17b02ea453c0b7935682eb05d49ab93550b0247820bdc03d0de2011c1598035007a5de41bd416f88c64d52095c12b26ea0854225864b26e104ae11a822b25aa4a4c225864b25a1046604280d70c96046411580f882334c6c231931481f34d9c231937480bb011c01a81f080570b8c01e401d856600d400e8d3b06d6007622d8047003a0ea4015804703ce1bb422d82b3006a00f41bd80f31daa01741718ec4805711bc125802a808f01bc01e97350466011a060c4671009011e01e838b0d1e1a4402389ff0255011e1c580470182046401e868f031a0ccc07c8691051904661c5804701820464095415d838a51448d2843b287904ae01e8365006a55f409283c2823300f4bc5803d0d1e1a444ff808301f200d400e833303de05fc2a987290f0e5f4c17f844704be033417382d514cd03e601a83c302ea03e41f3812b0be903e601e868f02de095c12a825319f25732060c047007a0e2c00e80f907c211dc08c817b014a0304348868f04ae09743e4815d04a61ed43ca816105e60816a30944508565162060c0a502f605d40b7803d003a0eac14d80c10bea06dc44b40c188ee0f84060833f0942126462d824f212104661c58047052611dc01e8269040a08740db8209293a43f408c8795017d0a4e1c5804708ee00f407c86910d1e43f41f08035007a1e541e18253071e0a8c1c9876705250a8e01a801d0f6a041c179832884a713bc04195fd2b9907be03e83e882ff007401e951d0bc61bcc0bf418d84a60a8c6da4155a8c2118c8d5404788b60e2c02384b5007a1a3c348844d03de05541b3885902aa0acc00e818d07360df46708d5d05620e021cdc2b3003a355466c8dc51c160ac45bb437d803a0acc01f82b3031a007401982b1140a0df21b3c38b007a12d4348868f008e116c0f7815505660d9c6698d4f1e0a3c245028ea086cf0e2c25a804708b607bc42c815483df00f4347869104b2198c01a83670736330400e803507363b5423580351daa1b5c1cf81ef1d163af431c87e11eea25520f7c0351daa1b5c00e83a11d1a07bc3da8795263d0e862f480bd0fc2264a1cfc0351d950e6e226801d0752092c26d85490562141448b948b10b20ac426d837d1a820e066e48f0916ee383a1becda11bd62ddc7504367807a1a3c3488663089a0acc6aa836706d70acc1754367856600d400e8ed51a6e31b4691846b0dae1fec3f0882910de20ea1aac423141108461088cac85e70acc00e82f280831bc4b3489e500810cf68d5946b089e5162146c7ef003a1ed401a815513de0d9a0bfc015023e05fa0b9c46308c2510a0a7c21d10ca0a2a023c33d029e05ec01e80472bc5053e1c5833d007a053c34881730f2a0acc01e828d0bc6035a0b9c03d0bc600d41e1838b029e0d540b98035078600f419e801d0de60494bc5817e86cf512c8d8846328d105fe0bf84c114990d5601e82632a5604943c183cc851b14e44328784838b0714a1a844b2329071623183c0829f0e2c134833d056608740c7821f00fe02041b3803d0716087400e86dd01f20a340e28795105a452c3da87ef041a0a3c1aa814f28950d9e01e8269056608740c7821f00f2007430c85e302fd0bce0aa82f3007d039e0738dc6867b0e2c40b803c867300f4191c68f0e350bce158803285df20344ef8aef061d0ba625f89cc85672cc4149c03501ed08ce2f1803c82ab00d400e81551da9070611981c1046a088c8a141c183824a52132c2b31089092e25d84b9193107f60d381a918d1077e66c81a503bb39e40d38cac8323064464c41c9913a54d407b41b9aa6a06e407b41c7abe21f240c341b9806a521a0d9c5312d22144a0b0d37526ce10ac9b8415f8dba00f20aec47707c20edc24a87a882b3024c12541578e0226b20a7c43128b1050e39d96951fa104fe1eb803c818f02c4063411b874a285caae818681c3484c218922480d301a407086310c6649da070c8a5246d01a693d92830c5e48ea013c069027e050c013838b0126038408d80690905046e0ac914e81c301a424180e081f702f48a840e181c201a4013838b0126050c09f914f028e053c15a911304620ee408d86f701720e2c049914f05820b3409b84f50e4e161c07d834f1976176c4449183043a02f43458cbc81c3) (ReplayFast.packedGroup 6 0xf2197c7b100790ca6416803c864b17f401e432387f200f218ec8cf00790c6e2cf803c862f257c01e431391ea00f2036c06d00790c2eb88803c8613593c01e42f3adbe00f2178d72b00790b9eb41803c85cb5cc401e42e3ae4a00f216ad74700790b0e6da803c8573579401e42b3ac1600f2158d53b00790aa6a82803c854b1bc401e42a38e1e00f214ec68b00790a6e348803c85271a3c01e42918de600f2144c6d900790a1637a803c848f1bdc01e42458bbe00f2121c7190079090638b803c84631c4c01e421b8e2200f2104c6db0079031601e85e500c230ac0629505023605a4ab78af8823700f436d83a502d2233a062c03d0bca1b6c00e86f30412233c0b480c5126e046a104c03d0de601dc1a282df126d07be2c4860883db51248d7846328cd076e448803c837b168c0f64051807a1abc35b80090e2d008601982c1147100262528009079e143c288801d2c261e547ad4009807a002441a84a50d5e20cc010972f0d221fbc1e7851105e25b6c00e8051012a2fac09990f280a31fbc419828f061e43ca010c8330d92024c04b83cf094a20cc288801d273d006e16080aa80131e5400484a510660f3c28897ad003a1b24010801b273d008604b8f5a8037024c7ad4009894a0024b43801b07e9002600480030956008402883f5081e097430b92b080a3129400dc26116b614441e74009807a014400496df003604fa028c4a5003a539c1e7401b906603dc00d84a50a1e584c3ca900f1fe208ac7ad401b807a00240e896df0d5e0a44a3f80510d2e4bec325800903a21abc14882cf0411002601e86af28fe129435e82330012076c18481bd0d16185409f81ef00362984104c7951eb6426c21d90b283df00f40ed82330d1600c4357947f094a1af418488330f2a06b40f38ff083b700f4357829128fe014411980092b56076cb35803d07ae1fbc35b84a5054e07bc5f5830501260ad479e406180c200f2100d5e3007907e6bb2803c83df3d8c80c41eb899210520eac4e729123b9a0e6c01d03090726a8e80151a4906ee2bf85832429037e00e804f01bd05ee18584010bfa1f2c0d683d7056a04dc0bd88c8836b1f2c18585fd035b35a44258d6682f700f409b809300120f5a078c253029503ae075970301e105de1a3814a81fb02f4011c14b0046150a078c1c901d61a3c078820901fa09a44e4800922e103f6075868f041211e407e880701ed0456118814a81fb0c8c07540f1902e03ae1a6869b003a5eea072d41f07be505206fc055030d03663fb8b9a81770adc1c54099803a02ca048d76b0d6a219203fc6d90c2a180c30993a6806b1a4487e4005800a1f3c1a68369000b001401a82e50dee1b7418e81151b6a51fc07280d90f26075201ac005061607e418d4005884a00141f98035000a0fcc0e681bb0ffa1344b6e838b01d6024404c80bb053a1d0c39382930f96222403f80df004e27cc921933b06f22e2c193914e81bf1f2c09893428177026404880eb052600141f981cd0ffa1344b6e86dd07161f2c139817b040203f44d393431ffe453405d82472075026604880eb052600141f981cd0ffa1344b6e86dd07161f2c13980df02f608047b080fd134e0904af780bb094a191a048c0050ffa0a6a01ac01d03d606b2002c09907161f2c002813709ba00d4048847d01d606d49a140eb8f960fea048c38b000a026401a813705261f2c26e88df012100d61858005806a02641c587cb000a03c400e80eb062607ba075c0eb2bb60394a76801d0f9605dc2f7808508fa086c9a140f1800a00d404c838b0f960914078848504861f2cace9342848b0c6c14986dd000a00d404c838b0f9617bc23e82451ffa0804408893b05521224ad5947e848b0c6c3e582a50e4e12dc219835f26850016002814a82f7223440889f4800b05ec04283a9006a03ac3d894ed000905ee01a8099071605ec07594ed02ee0016002832482ef03acaed80e529da1f2c36e85ef02ee11f48a7821b88660f4c22c417b81320e2c3e5831b052605ec26988df080e40dc22c417b8f9605ea01ac7cb006a109445c817b0436109445c803501321f2c1ed85688437109445c8035052602641c587cb09ba02461ed87b5229a4d3c048820c806b00d415c41efa6863e3c23e41778eba05dc15496e90e1651fa04cc28501be1f2c04c817ba9da223207ac17b03dd026606f84250402086c04c86dd1ec20a24149838b0f96121421280df0f9603d4999832e8437037c212820105261b7437b838b0f960aa44fa892d0bf651fc7b383d11ffa563c23e821b2a961a2c12042438f9606d2100c6dd0dee12f20e7c2010849026615184250dba1bdc38b8db5031e073c04c892c839f5b7424e84950dee1b744968db504ea20041ce898481331b7437b8717039e16dc2da80990d2d090612093f1048645d2120c241048a45ea151c32f08490a4e1498073077e417c6da42938dee5ba41538071092a41da142c4250dba20fc2fd96dd28fe0a140bb875d0e165ba2142c425003a1ec207ac0f5048208dc89440f5a2ea08d495d40df807a5d1c26985fb05621f2ca4282e50716037c25b82a311721b74a3f86f705261c9c1e18483012e45d206fc2b105460b94a42838b059a024445c80df01e2134c36e947f100213e4ba387cb05ca1bdc14987270bf65214241813122ea0d7c10082b3231e03d4142868b2dd2)))) (q (q (ReplayFast.packedGroup 6 0x1bc0e3412580ee27f4ab740f5991a370c4b68dc6811704946ac4043828a05f402180f50326022c29e805503b5064e1448145040105f60a28043235651842259458828b010c5558233032e1e5419e83af0546086c9bf81b100b24b741228a9107160a4c14d82cf0a6e14e439680190be20dbc2d7817d03860a6c914947904fa2fac5b28549006a11ec16c40598012086c15194e500b218542ca8589138a0dbc396814503260a4c2f841b1a6fe086c1518aab044208d496e94e50c2a16542c4814506dd065e3ca91aa82e7086c15186c5076219b4396853682df16bc827414580b2064c4c2957880871e5402181452355055610d8081078a0f5c1108196828b4dfc09581410b6a4a12095c2330295010e3ca8155008501ae08281cd0295010e555806b00860f74087c245007a15bc1488209126e18fc1654043808601ae870909f0eb21f0a021caab00d616ac08783df0086074c184808b28d6089c0d8947880872aac1ef950d0b6a16cc04189ff0392075c1ed8042821f1e54a22406b80d60f9ca1d8173288a593409583e7287651140879273028a0e540a5412b85260e0c1c5406b85220f9c555806b044a074c432808b28c211840b7812b0799089655589ff03920a24a3086c508c2180ca35406baa1a0f9c2dd85b9044a020c4ff81c928c2075c230946b0c265394021d3bf250a51dc9f3947925ba01aca4b8042844b1ab41f3854d056254ac14e94e5079a022c96e8225263d0f9e555919323563d7c3ac83e70a6e14ec14480152a3a1c8414e85ab05610f9e3ac8f5f1556076c0fa80552a26180c1ee43df8a3e0a442d58608844f09142d5969103a6219411343db852216ac30543d7852216ac1b743d38c0607d21e8c29b05260b2e0ed81f500aa544c3968729059617c21e6c38b05360a4c4ff43c584360a8c46985ab048a0dbc1c5829b0a4d0ebe1d7944487074c5c9b4822b232508e63da838b03b20e0c11c92a487070e2c0ec838304724a521c1c38b04461e5496e40c580ee031218fd2d108564b2a054c4b501610246232822128e2517404891af0876112ca2494670436277c115823526424b841c1861500b2063c16789848123517404880a90466519c2159449009e00acbb540a9844202c2048c221016251741e69321078a519c2159449009e47c42329471044204dc00e940d07a24b8430a94e52c8215d49e289df045a50b449793eb063e02a49448169012227dc330969e87a30f34990822313bd0f362329471078a519c21596af28910f16110823301610f06251849b0a1e04a21dec4d509ca118c2259436877308cc00e93fe87571fbc09083aa876f0a2410495f087630a24151860306dd0ebea2c843b235502261c7850301110dbe36282410013127400443358afe502201fc03f055a00ca16ac3350a9a16fc2f68696837b0b5400e816906de121ca868795037a0344b7e82930536098412e841701e607fc05e854486a3001c1a8838704f10eaea3294470856516a1d0c2350446451219ac07d0669065e0cb83a08747115ca38439d873a456215dc2bb283d015e9fa940300ae45f21d0c5b50b62528a1b0c3f706c21384a2e43618cf60d84187439da6f6015c9b3416d873a05b21cac01d2712043c0c243938fee318215bc2b7131909e63fb827886a30d44099437f85220a2412043758f6a08a4258821514c90c6e1d092d88577509c218941884f30e542b682bb055e330a125c27906e9085651c82af006503f69f0946d06fe4a02011c21500460e4c05e944081cb092c51c408785260f7203acdf501ed012e07e8214803f0a4c025801f09c5012e14982a500e601dca7e86ab0481007e00f807504aa0a4c25a80e50092012c075831b04ce021c1d1879525850e8e1d186550f2a507a1d1c3a30f2a50621d1c7950586507ca13935b285a16cc2fb8885042a5e241fe408785260954072804b04ce0c6c02482c301d6013400f8075096a0e8cb3486550f2a0eac1d783b1010e546c1908c83191210742fb9470810f021c1b08a18810f021c1d2827d0bee48921d8d367289215149ed841d13750ebe97092a3257210741908b8d19ea0abc64143ab858647e495a951b075609f499743aba7724eb42fb93c5083a32ba1d1c79507450e966aa82af17250e8e12a804b00920b0c075801f00ea0a4c208943128aa4b4490d85f704fa322422e8cae81cb0a4c25a80ac80eb0a9414984b5051217ac5198a350159007e1528293096a007c51991b6803f59041ef8293096a275c9d88293096a275c294825501ca0f7c1528293096a275c027937101d6007c8e180ad138e231493c807526320a5c55693dc8623218c46b8310873b0e7422083b128610e761ce9438803f005c00f80ac87434b2c21892d0873f4894413920c873b10c4a2641bf8bd606fa1cac395170d0e6e32a82fc872711cc10a438d803a0f6a04ec78701390e0676280bd01a105b6a20945f0856515201ec16d007909be137803c8083010401e4035806a00f203fc07f00790b26164803c80bf017c01e41bf837e00f21bec3cd00790de6bb1803c86d70e3401e4369878a00f21b3c8fd00790d96213803c86b31c8c01e435589ae00f21a6d57d0079074e0e9803c83eb07d401e415182a200f208ec11d007906260c4803c868f5ddc01e434586ca00f20f1c1e300790d06b97803c867f143401e433189b2) (q (ReplayFast.packedGroup 6 0x5e24654832500fe024404b84710b5a3d648c486072cae44d4111914081232dbc1568b5880bb00b4144805d2aae0b9a02ec02b005a0b6c05d8795053600f605882b703a2121405180e7231100163ca829b005602c4002805d053604fa002c29b027e00b414d802b01620a7404982b5059a00f4048800503a234f424280a31a2e1f8c8c4822f2319024609482cd0582024c41982b7190a0ecc27c81652c2202c43ca80cf22fa121421794ac807b00b414d828905ce0c94276803d29dd01fe01684ed05120b9c01ec20f0ee500b614d802d018a03b409f82b5036a00b4062829b053a03b409f82c1012601fc01580b1007a1134116879501be00241e080e302aa024440681a3087e10f444e850f09960bfc4a38c8c81c71e548a040df802e0a6c01580b101c603d48a0403d805a031414d813f05820ad401e8c7b109631e201ec0c505360a7409f809300fe00ac05880df007903d6b4881ec81bf0a6c14e813f012600ac05880de81db031403f802d053600ac058829d01da024c16082cd01ea0adc642803d08e2037e3ca80de81eb00b406280ed059a0ad40028d3a81db0a6c33540e3802e0a6c01580b1053a035c24983bc807b091c79682a709e2120c098803c81bf46bc8c4843910190316015814a80ff00ac0a5802b053a00c43fb829b005a318416682c1056a33b4002817b1a7d00b6015829b053a01fc01689df018a024c04a8c610fee3082062cbed01b2025c1c9402d80fe005c14d802b01620a7414481a309260e3c3c3802d2cea20243eb862701f20a4400b829b005602c41c78289201a087203fc29b0056232201ec80d231d008614482732c8a27c436280552655005e00b801b8512080200bc29b053a04fc30a802b01620a8c00480170b221e5413a827702f23eec10b4017853a00ac309803d00621854185829b027e180c05882892a1a02ec06280df002e11d426481eb1fde12a41f280e30f2a0f5c15980910036111200bc02b053600f414e86130c2a02ec00482a30c060a243ca80ef004214cc3af8a270f6a005c00a87af2e8204d42a9879a804303bc058950d018a01fc09f830b01be010c01084cb01d903be13a87730b5e0dba076c0b10086008401880ed02f20dbc2d68847035a0ad416940edaa1a02c421c84350b8607ccadf853b06e61ca4256823d01221fdc0a4881514cd037e28784cb0f6a008402140c5827e139c27591df0902086408b40bb80560a6c09f87950162456404b962080ff04fc058848104da143c08b84cb23a6086202ec09322b100f630a86030c260a6c015828901be0a8c004807f0716543401e8485090601740e891df07c20e1424d80c506de126c05894ad022a16bc8a694a1017501fe06f800905460a6c01580b10b221e540738f58807b037c151802b0c060a6c144838b00fe028c076803d06dd03b60949000807b00ac30a829b01620e2c08b829d0b5e00f400c8015294500f63ca829b0c2a00f41c540e7820e025c09f40e3850a099206fc29d05360cfc07b40c5812e024c5c78859173100960129422814b007405283b8818708cc00e8185030602f603b8bfe814f06e4215846322a502969fa842b27f500f69ad92c3046a088c8c495f5261d0096a0c842b283d00463ca8193017a0a6c1498233003a0094052825d014e0044b2081c7293255742bb84130e52586c1f581af1b3e371c6e1845319190046012825704ba064c05e801105360a4c119803d018605a42d180c5040a03442c19212818b0a4c14d8011017a064c012825d04ae00f411980c302d2168c052801d01065b0420f81710e5206f4b5d80d107d6160c07781bb1b3e10748ff40c385260a6c00880bd0326009412b80a5018655bc1be40c3adc608cc0b0941901860eacbe180de818720341749448807b08cc00e803d2dc6030c0628161283202cc06fd0b124e20a5c98a40c38466289c1a2841f069900f6119801d020a05a40618a270166107c9fa81610362275401e40c384660074062836727ea0584a0c831f0d7615c40d885f5033235c424b849f0712142c0cb93ac804b064c05e801104660a4c00e8185004a035c071807d2ade154c3c38df4804b0a4c14d80bd032608cc14680c3003a0614b2081c701be52640e480ed0e523da47bf80f501ce06bc0128dac81c72034119801d01ae07b404180e3061d072611980df2a2506c627e9418832f0cac1f78d8a83271e5405e80990326051614d814483270e1c05e8011052608cc00e819304ba095c14393f502c2065c0b482c32832151427e8cc0832f506498a927109fa0a5c69d4193852608cc00e828d030a035c041807d01c6154c3c3844710f6238c513820d008502f61198261051a030c0c9819708ee0a440be80bc832f064c14d801d046601bc0e38261030a0a4c3ca80d700fa170414885530f0e07b44208248832701bc130847901e70a6c00e8233038e0614149879501ae01f42e085532f121e1c17481ec817b0a4c199829b03fe03cc0d7896d1d9500f60ff8e931d960a7c69d4011846614a40c9803d01a20a4c14d8193002210ac2bf879528b100462948233003a0e5404181e9007a55bc2a987350e52034439f83350afe02f49f3801128ed064e037829b0526007406880bd0326098405981fe83270a4c119801d030a064c03e8a270aa5064e29482330f2a035a0bec23302be090a0a2c233003a) (ReplayFast.packedGroup 6 0x5eb402082610f2a47d4059800f053613a4bd687ef0f6a015c3c4820d018208fa02bd38510464d72020c00f09d20a6ca7697410f6a039402182612f5a1fbc3ca9479104650a2007c00f09c5007e24b90c0801f1e541ee84b5001a00c404e8007001e007c02f80410f6a20341c3845704524dec10a946a8083015c02084b507924144275806c80bf010425a85b500e2003400380570a36027412a805f079246dc8128dd920a204f41c3863506c1017e04687f70745007e02084b5001e16bc2da8071001a001c28d8291013a014412a8167009e1f2416f853b0c12007a007c0bb008212d4006800700ae146c018809d018a003c052844900ee1edc041841f144e1dcc02b804104aa12d400680ad204a099c53784e72daa110c1d3849706e60f52007c0c50082003402787c90a761ca40d1841f20b6017c127800f00c604ec03440bb808212d42db85b3001a001c28d80c50f2a0b8c14487c9014b026c09e813b02cd0276062800d008212d400382552f120de4bd285b30f2a0a2410484cb01fe1f2409e81670b6e0292043c79528e1015e0d0804185220104120800d07ba1e5414489ff051616ccbc4805704d2027492340578f2a003423d892b01a9010600683dd0f2a02fc1718289076e147c29b833104d611e477783ca803f068c17e400d8f2a0a4c25a81c3001a095405d80b3001a015c19c8255003e15040438293096a2e9428d813d01c2010409d809b1bb2414491f839106e9031625a814a80af021c3e4400d801a010609583388027038c1578304801b033423d800d240611e41498ba502f60d041ff86ab0082004c182828f01c60abc5774013819a11ec1ff87ef0526138c0bd8137001a4e048d6814d028248ac1a79286801b033406c826f07fe3fdc06f8013001a4e02009c0df01b209bc0668293017e11e4043847b07fe3fdc14582332cd2004c02b952901aa28ec9cf82bf14cd004e06f80d904de033414980bf08f2021c23d83ff1fee0a2c1199669018a1424283836505925e44259801300af1ed451c947880270d5c1a981430ed2299c009939e801b037c06c826f019a0a4c05f8479010e11ec1ff8ff7051608ccb3480c503860034283836505925e442da805706c648ac09d928680af03fcb758a6706b5003614980cd08f2003402b40df819a0a4c23d83ff051608cc5d2830517d60a3c06f82af0386038e10887e30619037e06c826f019a11e414980bf2cd211ec2978aef0a0e5bac1b282c92f221f1206cc0cd052602fc23d82510caa06fc06ac7ef07950336043829304d609a410380d5036e02ec17984b5174a43f40a780bf073a5eb405985b30b6a12842748d032f3e03fc1af914b019a11cc07e8d8681ab0a4c134826b010e03543f78865073602fa06ac29304d2081c06282a5051217ac1258112819b0e9464440c58d5e014417840bb85360dfa053c45b0061014624e8050801f029c05d800f243102ee31684fa814f4764913862f2439029609d809a80470bcc25a8022814706fc25a89e7077e02fa04fc275024d0096012937480bb029c0e24047808e208c19b402d80ba088c0164025a2b2112c9b8401584120b2c216976b004a006400a80d481230cb49ff408f81f24562040c18100b101fe08d905f055100a60148ea703ca356a02ed31b00ba4c5203cc0090b5e05ca02ec42b2631016e0ee83ed0352077a024c30504260ab465387e11959011e8c4941f0896508a01bd467235e112ca2e40258b1a4e3a005c00b2d5e001414680552a261cb429395f1003a06140308079033e07d2005c02501ae192c92387330e52123c148803705c2001404196910016007434b825903aa03da01bc02501ae192c041969103da002c00e832f0522123c10c82591efe210418740258016007412b95f500920d6412b805d2bea0134005801d009218a416b8005054241ac3258643014a0094314802d05ae41acafa804d009205841b4805a804b00b41c5801d061605441388161013e08dc01b8047062a009202ec2572bea0124104953e80b7016c02e803786e23efc01b405d80ba009421a804680bb13f411b832b27823002016c31f25a9002eac5800501ae192cb4888d30106002c293802d00c207d2016c0f101ae192c2479691005a36bc0f6800523421a5c1c3805d012a04ca02ec387061d00f60028696805b001406b864b1116001406b88d30a4e192c041969100160204923806103ea00b4078803d043e06cc678946523422fac04a828e807b035c325800511a6149c0419691001601840fa802d01e24dd40188ca902ea07b4040818f019a08dc1c581fb061e111404a91a0805b035c32592470e52020c469800500ba01fc00c818f032a00b401e914b06060c041ae8b9c8113543c100407f81ae192c018800511a6149c0419691001601840fa92470e661ca40f6808114c2087c003874504f24dd4822808f01b1017606b864b00620014469852701065a44005806103ea491c399872903da123c7bf803d0e8a216c0168a61000e0d4406c884d0f8d00f606b864b2d2207b42478df5061d00b6325800503f61a5a00bc30f101a07b2002c017053600ac058802d000a1e5402e807f007a53fcb08810312121844048965501110246a6983c281133dfc0448b8e807b01fc14d802b0f2a00f405d407f853600ac0588795002e017406b80bb000a00b41428833027e))) (q (ReplayFast.packedGroup 6 0xf411980470062515421480bf00860f0c1bb803323f60e440b3809b016e02940884033a8aa00cc60f93e0804b510402280bf22f201349f083c3071a376401282dd06ee0d7c04d807302ce02dc98e818b08360c42025c3ef05ea0d0c1c64049807a08cc0d540478052010c01e80bf001a2d6a021c029095d00fe1758d3a807b05b401dc00f2b6100e6027807e806f131c76a4035805202a2016c02d02c100ce15d83f706424f849ee843127b500be03b804d004900a6007803c804b02bc00880ac800309dc00080dd100500662328158802b08040af8019002a125c24f8511003a03fcba08f548033026405980ff07923d5200ac20102be149414484e3001a0e2c05c80150992132c38f87ef143e040400c8055004a00cc10b402584020a243f7815f001a0e2c014802502424a9a012c2010512057c006838b0322016c2ea87a504710056017820102be1494144800d0172005407f81010676007402985110f6a0092014c049074207da012c00d09ce57b41c581c1003a0804144815f0902477c678803f041a548c2974015805e08040af852505125d047aa801d023e036c28884a1002a167429f836c802b007428884e7133e080435584e3001a0e2c240803508aa00dc0cc840501a617cc01c82ef002a08ac08482e9004a33fa00ac029002900e62718119021206b201bc64b043100d610095b70116035a019c64b02ba012402e402f8402057c29286b100c202e403d802f0066132c1b18510806703fc080811d00aa0af418c402f89ce340c1cc402591464c3200fc0510466020410e80c6802b203417491468027093c00b4011896a003e0078259001a0f3c00f829b002a0044119821b054603dc3ca809f00260e3cb2095dd020d0046007801504b2007c14d806f0f2a035c01a8010802b003c149800d091e5a4403a40118fde011a007c795001e0044119801f001a45640a58095020d003e0088233001e004a008c0150022015a00ac00d079e007c14d8293218a4684012931b26ea020c9ef803328ce00bc01b8039003a4ffc1488327002a1dd401d943880730034149803106a2148c0094037805e0824149829b003e00341e780250066519c9ba90c5026e056c018835100fa09fc2919231222100be11082930536007c00680250066519c9ba83cd287200bc09b840100620d44291804a805f007c012829304420f34a1c802f05221704a3191a100760034019946701064f7c9ba82fb27fe0f0c00e8a691086070c13c803080671e1c2a9807d005f056c035927e804b01bca268293004a00c41dd829b2342035cb2095f1271e14dc9db921f00861d1c1a5802f28ce3bbc20c806527be10dc037829b01ae14dc149802f28ce3bbc012938f008659049db95f1243e0d2c8d0944d00620eec3a3841900ca4f7c21f94e504c500be14d80d700de147ca328025289a0a4c01886332636096440c9422804b513414d8221026e00749ff801f2342035c0c380672c8216749db8043012200e200fc257002f005c006856a802f005c25a801104c2051403787950056007c1199374803f08cc3ca801d001a00bc1c09438802f003c3ca8013001a0f0c064935b269a13fc1834013801a070c0bb400fac2203dc006c00d001e00cc00b8013003e009402082571e5a01043ca905102c2107c3c18088804b00dc0598013002e00cc007800d04360a8c3ca935b004a096c1ea4025804a5e2465497a50f7e1e042d68eef09360f62012c80d0d31007e0078221003e01bc1b5401f801e009400f82751e5a1dcc1228078803f003c14d80250b2600dc00f806d0fde005c02f82cf2c82004c03180710936132c02c826300d2062403c4071801e0a6c0128037003e01b43f7801700be0b3cb2080130066003428796db09460164131819d00d101b626482f880d345649c0959923d2492c09c8bea80bf003c14d8025048a1f22012c00f0536004c110806f004901063ca808e804b0dac3e483cd0049004e0198013006e005c9eb4013806e005c031800f0536010414297c30f2a5e943f780130996017c12287b501ca51e202fc243041203c43da80e528d101060208037002e00cc1ea80b28083096c006800f101a018c00b805f006e00cc14d80692222183c148879521da50b4875806d01e2519c10d85af00821b143ea882328f901b614881f50ade0914162832280d31e54006800f101a018c00b805f053643b4875928900d2519c03781ad052e4c8412b815514de46bc29c945d08765122034c0170066003c078831d03c6043a02fc13301560abc31e863680834444148816f040100de00782591e5a1e5423d801700c60a6c3f780370082015e03780f0806f11ec007829b002e018c23c825504b23cb4006803719521fbc3ca805f0f2a0ba4a3e4037801e0964796879504aa11e423d801700c60a6c006892b1dde0914aab853700ad005e019800f0536003400e82330022018404c847b08f209540798795030e06141aa82ab01d223b4bd5892b07c60c3c00b90d1006e5dac1e84063801e0034003830b099a0074bbf825d1dce03ca019c00f001a00cc003830b04be1e3a02bc7ef071e004c02b405f97d6038c1478305012a0abc8ac4057a8b6511c21d91ac806701bc0194041a6ea5194009c01317d500ce08e97410f6a0104006803109d2003c14d97ad00ae010c01987890cf21eb202bc00f09d2) (q (ReplayFast.packedGroup 6 0x17ac0ab4003800a000c003800d061601bc00e81ae8007001c00997d51e5a1dcc13a800d0442132423a827107c20fd4a4387cd005a000c23f8b9c802700046aa8007001a0c2c0048013002e00646348c630fca025c89c896b2269006600b800d0012012c02f9124802f0004003800d061607f2009c89d000d0036006822100260764002c289000a0b8a009c00100d6001a006c001000e01ac00680290015003600080070992002402f800d0812033cae1879518c6012c8ac400d8016017c0048795235a1e5402f8009000e088440a91af0c9a3cb403391588017017c232800b0013088401340078012003407b8007062e20cc010879505b6004a003c00703190036000803e8013000401f800700120632001c4cf00060bdc02e4009802e073a003c0090032006c00c800900963b140d380070019006e0bf804b0d02069c02c82d0803300dc004804b115622cc7ae817e801b119401840098036000402f800908de012c2e7824501a2013c02b88b7116a226c456804d003204140f096e305d5002607b800100120344027805f0096018c69d803700aa22dc44d80b5009900260008221009634ec1ee83cf04ea091401c83d3008100060378001001e0e2c029800f00e60e2a000c00900020f7400f838b001a063200fc05f00a608840384009803e07e40178273052a0a7401980530046002430a86030f2a0c2c01280f719f600f40364033805e04fa011c03304e6057c032879501ee008c009403380de0a74053802f052a0e2c029805f03ce019414e802f2276011407b401f82be07e4008803300760d1c029801e806700bc09f806f02fe014c0688329004e017c07d403180be0932000c06f0086018c02383cf00ee198c232845708e60e2c00080eb0ad603440248ed51d8a3a4c717805b0572137c02888b100c2522c1d4829900620784019407780de01dc1c5800f0f2a01249bd4077809201d6110807380be01c63ca802722b1011e0248047001a0e2c02f88c680db017c0319154808f00340134043869253ac031806d008e014402180d080db2164725406b8f960c940d6401f8436003c139801f0615011610c87952b7e5a440124039807233ec0224039863a04bc01c823a808b02f4154401d803a011200cc0190089007e148801e80d30a440774067a9de0112032c17b0089010e021804480c7094c0224061927a011202fc09300890176148820a80631d240224001800200c202dc91d00890166956804480af270402240558f660112029c2b5008901460858044809f032c022404d82c60112025c2c1008901261578044808f0ed40224027800202c200bc0270021004e00b8012808b00040a54043858e1c2200bc29d014500260048016807b08240b5403580a20182017c001038500b627a812c80430a4400086030c2a0082015c2910486138c1448010803b0074675802b07da007402d87ef001a07643f282c1254d00ae78d801d87da1fbc00681d9003a00ac0d287e301a2032c8e880011b863a74571402b99ae00761f687ef001a076400e802b0fce06a41f6800d0d0211a442592db258a53bc6768f2d112a32a2015c7e703520fb43f7800d05d9007600087e703520fb43f7800d03b2034406591d11d3a024c44f40158206551c2714011801e1a5a005c79523510006005802b003a08cc0c2807d030e018425a8011002a082400082d501b90056172801d04660614091802b0b82061c25a801105121a5c00a8649130203da015c795046600ac00580d68057007403782330056071a005c4b5002208cc09f8035000a0b5c3ca82a5001605f4958804301320c4c01787c901a200b406181690079010e0088035054a05f425a8005027e001c042866301ee06340bf80370eb60a041bd4037897600da017c4b5000a066c00882d7006a0a940be92b104661e54005813f003a0c4c01683c70f6a010c03b802f01b60eb4b3b404380220074242848109ce144426587b4807b161413d810c8077003409f403385121c52013c7cb050203da011c28510665b040928840800f001c1ff8027001e0f744118827004e0034007881d000e00cc04387ff0f2a51bc86687ef0406008c9bd4027827e001c0199535004d00ce01980f6800f001c07b80070067003409f845f08d21464758884b1d5d001e0198007001a04fc013c47108be367a003c033026200cc4138823103a113401d800f050a20cca3890d528de384c77791690fa60e5cae882890396203c42382310f0e127c24a840d004e07bc00340278022070c00780d102960634065839f01fe0d7c01394028077003c142967310822dd4a3a4033806656fc41388230076003c008803d29d60f0c18394052c6a500a01ec46d05a100ee01981f1027d00ce006813f08d21462012c013001e1a5c1e7802b006200ec00b82b70cea00fc0f392ef01424564049814a80435914139960f0041005e15182330c2a180c13985910041004e0148007807a08cc018813d08ae00cc00992d9027e009401e8233000e011401280bf04aa0aec27e803d04660034003801700e6010a022c0bf028e054c04d8167048a1492021cb5f04fa29cc0b34033817e088401a4013802602fa012c03d008600a405f803305760094009c013006900ce12a8b5a804b00f41198047006200a4021844d06360124a2a944108520eec01283f70096232c44794950052) (ReplayFast.packedGroup 2 0x8003002a001407b40018002001401f40038006003c09f40058076000e0038005001600d40048011000600ac14480688013001c00580051e5a1934654805f001a0c2c004879522b2012c1414005800e0034185822100ce01d2001c289000e13ac00182210d76)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36569 : (runProg 6 (evenMask 217) (s36569,get4 s36569 0) p36569).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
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
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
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
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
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
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h52 h56 h60 h64 h80 h84 h100 h103 h120 h124 h126
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36569 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3038,(R Z6306 u80 80),(R u1 Z3 1)⟩,⟨Z544,(R (R Z4107 u56 56) u120 120),(R Z6965 u52 52),Z544⟩,⟨Z1344,Z4910,Z7664,Z1344⟩,⟨Z2161,(R (R Z5477 u56 56) u120 120),Z2161,Z2161⟩⟩,⟨⟨(R u65 Z129 65),Z3357,Z6514,(R u65 Z129 65)⟩,⟨Z693,(R (R Z4306 u84 84) u126 126),(R Z7152 u52 52),Z693⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5075 u84 84),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u60 Z2258 60),(R Z5645 u126 126),(R u60 Z2258 60),(R u60 Z2258 60)⟩⟩,⟨⟨Z298,Z3574,Z6722,Z298⟩,⟨(R Z932 u84 84),(R (R (R Z4576 u56 56) u100 100) u120 120),Z7317,(R Z932 u84 84)⟩,⟨(R u64 Z1625 64),(R Z5207 u84 84),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z5788 u100 100) u126 126),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z402,Z3817,Z6826,Z402⟩,⟨Z1169,Z4778,(R (R Z7476 u52 52) u80 80),Z1169⟩,⟨Z1937,(R Z5331 u84 84),Z1937,Z1937⟩,⟨(R u113 Z2612 113),Z6068,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u64 (R u60 Z3064 60) 64),Z6362,(R u65 Z25 65)⟩,⟨Z565,(R Z4151 u100 100),Z7011,Z565⟩,⟨Z1374,(R Z4946 u84 84),Z7702,Z1374⟩,⟨Z2184,Z5521,Z2184,Z2184⟩⟩,⟨⟨Z166,Z3412,Z6554,Z166⟩,⟨Z767,(R Z4363 u126 126),(R Z7195 u80 80),Z767⟩,⟨(R u93 Z1490 93),(R (R Z5111 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2300 45),(R Z5678 u126 126),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z334,Z3635,Z6746,Z334⟩,⟨Z991,(R Z4667 u126 126),(R Z7386 u52 52),Z991⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5246,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2493 49),(R (R (R Z5858 u56 56) u120 120) u126 126),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z465,Z3878,(R Z6857 u52 52),Z465⟩,⟨Z1197,(R Z4803 u100 100),(R Z7516 u52 52),Z1197⟩,⟨Z1972,(R (R Z5361 u84 84) u126 126),Z1972,Z1972⟩,⟨Z2731,Z6130,Z2731,Z2731⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3258 u128 128),Z6422,(R u1 Z42 1)⟩,⟨Z582,Z4194,(R Z7070 u80 80),Z582⟩,⟨Z1407,(R Z5002 u100 100),(R Z7748 u52 52),Z1407⟩,⟨Z2218,(R (R Z5573 u56 56) u120 120),Z2218,Z2218⟩⟩,⟨⟨Z244,Z3463,Z6602,Z244⟩,⟨Z788,Z4443,Z7241,Z788⟩,⟨(R u29 Z1507 29),(R (R Z5144 u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2325 109),(R (R Z5721 u56 56) u120 120),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z358,Z3675,(R Z6773 u52 52),Z358⟩,⟨Z1091,(R Z4731 u126 126),(R (R Z7417 u52 52) u80 80),Z1091⟩,⟨Z1765,(R Z5268 u100 100),Z1765,Z1765⟩,⟨(R u113 Z2518 113),Z5978,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z496,Z3994,(R Z6902 u80 80),Z496⟩,⟨(R Z1223 u56 56),Z4844,(R Z7553 u52 52),(R Z1223 u56 56)⟩,⟨(R u103 Z2022 103),(R Z5389 u84 84),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2828,Z6182,Z2828,Z2828⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3318,(R Z6472 u52 52),(R u1 Z89 1)⟩,⟨Z611,(R Z4246 u126 126),Z7110,Z611⟩,⟨Z1425,(R (R Z5053 u56 56) u120 120),(R Z7803 u52 52),Z1425⟩,⟨Z2241,(R Z5606 u126 126),Z2241,Z2241⟩⟩,⟨⟨Z282,Z3512,(R Z6656 u52 52),Z282⟩,⟨(R u113 (R u65 Z872 65) 113),Z4511,(R Z7281 u52 52),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1567 29),(R Z5181 u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2362 109),(R (R Z5759 u100 100) u126 126),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z374,Z3737,(R Z6800 u52 52),Z374⟩,⟨Z1134,(R Z4758 u100 100),(R Z7444 u80 80),Z1134⟩,⟨Z1829,(R (R Z5303 u56 56) u120 120),Z1829,Z1829⟩,⟨(R u113 Z2555 113),Z6014,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z512,(R Z4059 u84 84),(R Z6935 u80 80),Z512⟩,⟨(R u93 Z1281 93),(R Z4867 u100 100),(R Z7612 u52 52),(R u93 Z1281 93)⟩,⟨(R u103 Z2060 103),Z5436,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u60 Z2958 60),Z6238,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3046 u124 124),(R Z6318 u80 80),(R u1 Z9 1)⟩,⟨Z548,Z4119,Z6982,Z548⟩,⟨Z1349,(R (R Z4917 u56 56) u120 120),(R Z7673 u52 52),Z1349⟩,⟨Z2170,(R (R Z5490 u56 56) u120 120),Z2170,Z2170⟩⟩,⟨⟨Z147,Z3375,Z6524,Z147⟩,⟨Z714,Z4318,(R Z7161 u52 52),Z714⟩,⟨(R u29 Z1472 29),(R Z5081 u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u60 Z2262 60),(R Z5653 u100 100),(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨Z306,Z3585,Z6726,Z306⟩,⟨Z941,(R (R Z4606 u56 56) u120 120),Z7330,Z941⟩,⟨Z1643,Z5223,Z1643,Z1643⟩,⟨(R u64 Z2454 64),(R Z5805 u126 126),(R u64 Z2454 64),(R u64 Z2454 64)⟩⟩,⟨⟨Z406,Z3825,(R Z6833 u52 52),Z406⟩,⟨Z1173,(R Z4784 u84 84),Z7490,Z1173⟩,⟨Z1951,(R Z5340 u84 84),Z1951,Z1951⟩,⟨(R u113 Z2616 113),(R Z6078 u52 52),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u60 (R Z3076 u52 52) 60),(R Z6380 u52 52),(R u65 Z29 65)⟩,⟨Z569,Z4164,(R Z7022 u52 52),Z569⟩,⟨Z1383,Z4957,(R Z7718 u52 52),Z1383⟩,⟨Z2188,Z5531,Z2188,Z2188⟩⟩,⟨⟨(R Z188 u84 84),Z3432,Z6570,(R Z188 u84 84)⟩,⟨(R Z774 u80 80),(R Z4382 u100 100),Z7202,(R Z774 u80 80)⟩,⟨(R u93 Z1494 93),Z5122,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2313 109),(R (R Z5698 u56 56) u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u103 Z341 103),Z3642,Z6752,(R u103 Z341 103)⟩,⟨Z997,(R (R Z4679 u56 56) u120 120),(R Z7401 u80 80),Z997⟩,⟨Z1712,Z5253,Z1712,Z1712⟩,⟨(R u113 Z2506 113),(R Z5868 u126 126),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z475,Z3885,(R Z6863 u52 52),Z475⟩,⟨Z1201,Z4812,Z7522,Z1201⟩,⟨Z1976,(R Z5366 u84 84),Z1976,Z1976⟩,⟨(R Z2757 u56 56),Z6138,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3263,Z6430,(R u65 Z62 65)⟩,⟨Z588,Z4206,(R Z7075 u80 80),Z588⟩,⟨Z1411,(R Z5015 u100 100),(R Z7757 u52 52),Z1411⟩,⟨Z2223,Z5580,Z2223,Z2223⟩⟩,⟨⟨Z261,Z3472,Z6610,Z261⟩,⟨Z792,(R (R Z4454 u56 56) u120 120),Z7249,Z792⟩,⟨(R u93 Z1527 93),(R Z5152 u100 100),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2331 45),Z5737,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z362,Z3707,(R Z6779 u80 80),Z362⟩,⟨Z1111,Z4738,(R Z7426 u80 80),Z1111⟩,⟨(R Z1788 u39 39),(R (R Z5275 u100 100) u126 126),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2527 49),Z5986,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z500,Z4008,Z6909,Z500⟩,⟨Z1229,Z4850,Z7568,Z1229⟩,⟨(R u103 Z2027 103),(R (R Z5406 u84 84) u126 126),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u103 Z2832 103),Z6196,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3323,Z6480,(R u1 Z99 1)⟩,⟨(R Z616 u80 80),(R Z4256 u84 84),Z7116,(R Z616 u80 80)⟩,⟨(R u60 Z1429 60),Z5060,Z7809,(R u60 Z1429 60)⟩,⟨(R u60 Z2245 60),(R (R (R Z5613 u56 56) u100 100) u120 120),(R u60 Z2245 60),(R u60 Z2245 60)⟩⟩,⟨⟨Z286,Z3539,(R Z6664 u52 52),Z286⟩,⟨Z894,Z4536,(R Z7298 u80 80),Z894⟩,⟨(R u93 Z1581 93),Z5186,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2386 45),(R (R (R Z5770 u56 56) u100 100) u120 120),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z380,Z3758,Z6808,Z380⟩,⟨Z1140,(R (R Z4764 u56 56) u120 120),(R Z7448 u80 80),Z1140⟩,⟨(R Z1839 u52 52),(R (R Z5309 u56 56) u120 120),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2574,Z6034,Z2574,Z2574⟩⟩,⟨⟨Z522,Z4067,(R (R Z6940 u52 52) u80 80),Z522⟩,⟨(R u93 Z1293 93),(R (R Z4885 u56 56) u120 120),(R Z7620 u52 52),(R u93 Z1293 93)⟩,⟨(R u45 Z2084 45),(R (R Z5450 u56 56) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2992,Z6254,Z2992,Z2992⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3050 u124 124),(R Z6330 u80 80),(R u1 Z15 1)⟩,⟨Z556,(R Z4128 u84 84),Z6992,Z556⟩,⟨Z1356,(R Z4927 u100 100),Z7683,Z1356⟩,⟨Z2175,(R (R Z5499 u56 56) u120 120),Z2175,Z2175⟩⟩,⟨⟨Z158,Z3384,Z6538,Z158⟩,⟨(R Z721 u80 80),Z4336,Z7181,(R Z721 u80 80)⟩,⟨(R u29 Z1477 29),Z5089,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2281,Z5658,Z2281,Z2281⟩⟩,⟨⟨(R Z323 u39 39),Z3594,Z6736,(R Z323 u39 39)⟩,⟨Z962,(R Z4616 u126 126),Z7348,Z962⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z5231 u56 56) u120 120),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2472,(R (R (R Z5812 u56 56) u120 120) u126 126),Z2472,Z2472⟩⟩,⟨⟨(R u65 Z440 65),Z3861,(R Z6842 u52 52),(R u65 Z440 65)⟩,⟨Z1180,(R (R Z4789 u84 84) u100 100),Z7496,Z1180⟩,⟨Z1961,(R Z5347 u84 84),Z1961,Z1961⟩,⟨(R (R (R Z2677 u84 84) u100 100) u120 120),Z6090,(R (R (R Z2677 u84 84) u100 100) u120 120),(R (R (R Z2677 u84 84) u100 100) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u45 (R u29 Z3125 29) 45),Z6402,(R u65 Z34 65)⟩,⟨Z573,(R (R Z4175 u56 56) u120 120),(R Z7053 u80 80),Z573⟩,⟨Z1390,(R (R Z4975 u56 56) u120 120),(R Z7735 u52 52),Z1390⟩,⟨Z2199,(R Z5542 u100 100),Z2199,Z2199⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3451,(R Z6578 u52 52),(R (R Z192 u84 84) u100 100)⟩,⟨Z780,Z4402,Z7206,Z780⟩,⟨(R u93 Z1498 93),Z5132,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2317 109),(R (R Z5704 u56 56) u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u103 Z345 103),Z3649,Z6756,(R u103 Z345 103)⟩,⟨Z1006,(R (R Z4696 u56 56) u120 120),(R Z7406 u80 80),Z1006⟩,⟨Z1736,(R Z5258 u100 100),Z1736,Z1736⟩,⟨(R u113 Z2510 113),Z5960,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z483,Z3976,Z6875,Z483⟩,⟨Z1206,(R Z4828 u100 100),(R Z7533 u52 52),Z1206⟩,⟨(R u103 Z2008 103),(R (R Z5375 u84 84) u100 100),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z6148 u52 52),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u64 (R u60 Z3270 60) 64),Z6454,(R u65 Z66 65)⟩,⟨Z594,(R Z4215 u100 100),Z7084,Z594⟩,⟨Z1416,(R (R Z5025 u56 56) u120 120),Z7773,Z1416⟩,⟨Z2230,Z5589,Z2230,Z2230⟩⟩,⟨⟨Z268,Z3495,Z6622,Z268⟩,⟨Z796,Z4466,(R Z7259 u52 52),Z796⟩,⟨(R u93 Z1532 93),(R (R Z5161 u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2336 45),(R Z5745 u126 126),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z366,Z3715,(R Z6783 u80 80),Z366⟩,⟨Z1119,Z4746,(R Z7430 u80 80),Z1119⟩,⟨Z1811,Z5292,Z1811,Z1811⟩,⟨(R u49 Z2531 49),Z5994,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z504,(R (R Z4034 u56 56) u120 120),Z6914,Z504⟩,⟨(R Z1248 u84 84),(R Z4857 u126 126),Z7576,(R Z1248 u84 84)⟩,⟨Z2041,(R Z5411 u84 84),Z2041,Z2041⟩,⟨(R u49 Z2895 49),Z6206,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3335,Z6496,(R u65 Z115 65)⟩,⟨(R u45 (R u29 Z637 29) 45),(R Z4266 u84 84),(R Z7131 u52 52),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u60 Z1433 60),Z5064,(R Z7821 u52 52),(R u60 Z1433 60)⟩,⟨Z2249,(R (R Z5621 u56 56) u120 120),Z2249,Z2249⟩⟩,⟨⟨Z290,Z3546,Z6678,Z290⟩,⟨Z906,(R Z4546 u126 126),(R Z7302 u80 80),Z906⟩,⟨(R u93 Z1591 93),(R Z5194 u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2409 109),(R (R (R Z5775 u56 56) u100 100) u120 120),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z386,Z3765,Z6813,Z386⟩,⟨Z1145,Z4769,(R (R Z7455 u52 52) u80 80),Z1145⟩,⟨(R u109 Z1906 109),(R Z5316 u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2588 49),Z6046,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z533,Z4075,Z6948,Z533⟩,⟨Z1323,(R Z4896 u126 126),Z7636,Z1323⟩,⟨Z2133,Z5459,Z2133,Z2133⟩,⟨(R Z2996 u124 124),(R Z6272 u52 52),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u60 Z3056 60),(R Z6340 u80 80),(R u65 Z21 65)⟩,⟨Z561,Z4138,Z7002,Z561⟩,⟨Z1360,(R Z4939 u84 84),(R Z7691 u52 52),Z1360⟩,⟨Z2179,(R (R Z5505 u56 56) u120 120),Z2179,Z2179⟩⟩,⟨⟨Z162,Z3393,(R Z6546 u52 52),Z162⟩,⟨Z745,(R (R Z4354 u56 56) u120 120),(R Z7188 u80 80),Z745⟩,⟨(R u93 Z1486 93),(R (R Z5098 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2293 u100 100) u124 124),(R (R (R Z5668 u56 56) u100 100) u120 120),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩⟩,⟨⟨(R u103 Z330 103),Z3615,Z6741,(R u103 Z330 103)⟩,⟨(R Z985 u84 84),Z4652,(R Z7364 u52 52),(R Z985 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5240,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z5845 u126 126),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z455,Z3874,(R Z6850 u52 52),Z455⟩,⟨Z1193,(R (R Z4797 u84 84) u126 126),(R Z7506 u52 52),Z1193⟩,⟨Z1967,(R (R Z5353 u84 84) u100 100),Z1967,Z1967⟩,⟨(R u49 Z2682 49),Z6118,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u64 Z3169 64),Z6412,(R u1 Z38 1)⟩,⟨Z578,(R Z4184 u126 126),Z7061,Z578⟩,⟨Z1396,(R (R Z4987 u56 56) u120 120),(R Z7742 u52 52),Z1396⟩,⟨Z2212,Z5554,Z2212,Z2212⟩⟩,⟨⟨(R u65 Z221 65),Z3456,Z6586,(R u65 Z221 65)⟩,⟨Z784,Z4418,(R Z7221 u52 52),Z784⟩,⟨(R u29 Z1502 29),(R Z5138 u100 100),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2321 109),(R (R Z5715 u100 100) u126 126),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z354,Z3656,Z6761,Z354⟩,⟨(R u93 Z1070 93),(R (R (R Z4716 u56 56) u120 120) u126 126),(R Z7411 u80 80),(R u93 Z1070 93)⟩,⟨(R Z1760 u100 100),Z5263,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2514 113),Z5968,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z489,Z3984,Z6889,Z489⟩,⟨Z1213,(R Z4836 u126 126),(R Z7546 u52 52),Z1213⟩,⟨(R u103 Z2015 103),(R (R (R Z5380 u84 84) u100 100) u126 126),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R (R Z2786 u120 120) u126 126),Z6164,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u64 (R u60 Z3277 60) 64),Z6462,(R u65 Z70 65)⟩,⟨Z601,Z4234,(R Z7089 u52 52),Z601⟩,⟨(R u60 Z1420 60),(R (R Z5047 u56 56) u120 120),(R Z7782 u52 52),(R u60 Z1420 60)⟩,⟨Z2237,Z5597,Z2237,Z2237⟩⟩,⟨⟨Z275,Z3501,Z6634,Z275⟩,⟨Z802,Z4494,(R Z7272 u52 52),Z802⟩,⟨(R u29 Z1555 29),(R Z5176 u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2356 109),(R Z5752 u126 126),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z370,Z3722,(R (R Z6787 u52 52) u80 80),Z370⟩,⟨Z1127,(R Z4752 u84 84),(R Z7437 u80 80),Z1127⟩,⟨Z1822,Z5298,Z1822,Z1822⟩,⟨(R u113 Z2551 113),(R Z6006 u52 52),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z508,(R Z4043 u126 126),Z6930,Z508⟩,⟨(R (R Z1252 u84 84) u120 120),(R Z4862 u100 100),Z7586,(R (R Z1252 u84 84) u120 120)⟩,⟨(R Z2052 u39 39),Z5424,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u113 Z2934 113),Z6214,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3351,Z6504,(R u65 Z125 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4286 u84 84),(R Z7139 u52 52),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1445,(R Z5071 u126 126),(R Z7834 u52 52),Z1445⟩,⟨Z2253,(R Z5636 u126 126),Z2253,Z2253⟩⟩,⟨⟨Z294,Z3566,(R Z6716 u80 80),Z294⟩,⟨Z927,(R Z4556 u100 100),Z7310,Z927⟩,⟨(R u93 Z1595 93),(R (R Z5198 u84 84) u100 100),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z5781 u100 100) u126 126),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z395,Z3810,Z6821,Z395⟩,⟨Z1154,Z4773,(R Z7464 u80 80),Z1154⟩,⟨Z1930,(R (R (R Z5323 u56 56) u84 84) u120 120),Z1930,Z1930⟩,⟨(R u113 Z2602 113),Z6058,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z539,Z4088,(R Z6953 u52 52),Z539⟩,⟨Z1330,Z4904,Z7653,Z1330⟩,⟨Z2156,(R (R (R Z5469 u56 56) u100 100) u120 120),Z2156,Z2156⟩,⟨(R u60 Z3006 60),(R Z6294 u80 80),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3042,(R Z6310 u80 80),(R u1 Z4 1)⟩,⟨Z545,(R (R Z4108 u56 56) u120 120),Z6974,Z545⟩,⟨Z1345,(R Z4911 u100 100),(R Z7667 u52 52),Z1345⟩,⟨Z2164,(R Z5479 u126 126),Z2164,Z2164⟩⟩,⟨⟨(R u65 Z130 65),Z3359,Z6516,(R u65 Z130 65)⟩,⟨Z694,(R Z4310 u84 84),Z7156,Z694⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5076 u84 84),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u60 Z2259 60),Z5646,(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨Z299,Z3575,Z6723,Z299⟩,⟨(R Z933 u84 84),(R (R Z4583 u100 100) u126 126),Z7318,(R Z933 u84 84)⟩,⟨(R u64 Z1626 64),Z5208,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u109 Z2424 109),(R (R Z5798 u56 56) u120 120),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R Z403 u80 80),Z3818,Z6829,(R Z403 u80 80)⟩,⟨Z1170,Z4779,(R (R Z7477 u52 52) u80 80),Z1170⟩,⟨Z1940,(R Z5334 u84 84),Z1940,Z1940⟩,⟨(R u113 Z2613 113),Z6070,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u64 (R u60 Z3065 60) 64),Z6366,(R u65 Z26 65)⟩,⟨Z566,Z4155,Z7013,Z566⟩,⟨Z1380,(R Z4947 u84 84),(R Z7706 u52 52),Z1380⟩,⟨Z2185,Z5526,Z2185,Z2185⟩⟩,⟨⟨Z167,Z3417,Z6559,Z167⟩,⟨(R Z771 u80 80),Z4366,(R (R Z7196 u52 52) u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1491 93),(R Z5117 u100 100),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2304 45),Z5688,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨(R u103 Z335 103),Z3637,Z6748,(R u103 Z335 103)⟩,⟨Z992,(R Z4668 u126 126),(R Z7398 u80 80),Z992⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5247,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2495 49),(R (R Z5859 u56 56) u120 120),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z466,Z3879,Z6858,Z466⟩,⟨Z1198,Z4804,Z7517,Z1198⟩,⟨Z1973,(R Z5362 u84 84),Z1973,Z1973⟩,⟨Z2734,Z6132,Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3259 u128 128),Z6424,(R u1 Z43 1)⟩,⟨Z583,Z4198,(R Z7071 u80 80),Z583⟩,⟨Z1408,Z5007,Z7749,Z1408⟩,⟨Z2219,Z5576,Z2219,Z2219⟩⟩,⟨⟨Z247,Z3464,Z6604,Z247⟩,⟨Z789,Z4446,(R Z7242 u52 52),Z789⟩,⟨(R u29 Z1508 29),Z5147,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2326 109),Z5733,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z359,Z3679,Z6774,Z359⟩,⟨Z1095,Z4733,(R Z7423 u80 80),Z1095⟩,⟨Z1773,(R Z5271 u100 100),Z1773,Z1773⟩,⟨(R u113 Z2519 113),Z5980,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z497,Z3998,Z6903,Z497⟩,⟨(R Z1224 u56 56),(R (R Z4845 u56 56) u120 120),(R Z7554 u52 52),(R Z1224 u56 56)⟩,⟨(R u103 Z2024 103),(R (R (R Z5399 u56 56) u84 84) u120 120),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u103 Z2829 103),Z6186,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3319,Z6474,(R u1 Z90 1)⟩,⟨(R Z612 u80 80),(R Z4247 u126 126),Z7111,(R Z612 u80 80)⟩,⟨(R u60 Z1426 60),(R Z5057 u84 84),(R Z7804 u52 52),(R u60 Z1426 60)⟩,⟨Z2242,(R Z5608 u100 100),Z2242,Z2242⟩⟩,⟨⟨Z283,Z3527,(R Z6658 u52 52),Z283⟩,⟨(R u113 (R u65 Z875 65) 113),Z4520,(R Z7293 u80 80),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1568 29),Z5182,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2364 109),(R Z5760 u100 100),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z375,Z3738,Z6801,Z375⟩,⟨Z1135,Z4759,(R Z7445 u80 80),Z1135⟩,⟨Z1831,(R Z5305 u126 126),Z1831,Z1831⟩,⟨(R u113 Z2556 113),Z6020,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z516,(R Z4060 u84 84),(R Z6936 u80 80),Z516⟩,⟨(R u93 Z1286 93),(R (R Z4872 u56 56) u120 120),Z7614,(R u93 Z1286 93)⟩,⟨(R u103 Z2065 103),Z5437,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u60 Z2959 60),Z6242,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3047 u124 124),(R Z6322 u80 80),(R u1 Z11 1)⟩,⟨Z550,Z4123,Z6984,Z550⟩,⟨Z1353,(R Z4921 u84 84),(R Z7675 u52 52),Z1353⟩,⟨Z2171,(R Z5492 u126 126),Z2171,Z2171⟩⟩,⟨⟨Z148,Z3376,Z6528,Z148⟩,⟨(R Z718 u80 80),Z4322,(R Z7173 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1473 29),(R Z5083 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2269,Z5654,Z2269,Z2269⟩⟩,⟨⟨Z308,Z3589,Z6728,Z308⟩,⟨Z954,(R (R Z4607 u56 56) u120 120),Z7336,Z954⟩,⟨(R Z1653 u80 80),Z5224,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u64 Z2455 64),(R (R Z5807 u56 56) u120 120),(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨(R u1 Z408 1),Z3830,Z6834,(R u1 Z408 1)⟩,⟨Z1174,(R Z4785 u84 84),Z7492,Z1174⟩,⟨Z1954,(R Z5341 u84 84),Z1954,Z1954⟩,⟨(R u113 Z2617 113),(R Z6080 u52 52),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u45 (R u29 Z3115 29) 45),Z6382,(R u65 Z30 65)⟩,⟨Z570,Z4167,(R Z7024 u52 52),Z570⟩,⟨Z1384,Z4960,(R Z7720 u52 52),Z1384⟩,⟨Z2189,(R Z5532 u100 100),Z2189,Z2189⟩⟩,⟨⟨(R Z189 u100 100),Z3433,Z6572,(R Z189 u100 100)⟩,⟨Z776,Z4386,Z7203,Z776⟩,⟨(R u93 Z1495 93),(R (R Z5123 u56 56) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2314 109),(R Z5700 u126 126),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u103 Z342 103),Z3644,Z6753,(R u103 Z342 103)⟩,⟨Z1000,Z4691,(R Z7402 u80 80),Z1000⟩,⟨Z1723,(R (R Z5254 u56 56) u120 120),Z1723,Z1723⟩,⟨(R u113 Z2507 113),(R (R (R Z5871 u56 56) u120 120) u126 126),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z478,Z3902,(R Z6869 u52 52),Z478⟩,⟨Z1202,Z4815,Z7524,Z1202⟩,⟨(R u103 Z2004 103),(R Z5368 u84 84),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2770,Z6142,Z2770,Z2770⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u64 (R u60 Z3265 60) 64),Z6434,(R u65 Z63 65)⟩,⟨Z590,Z4207,(R (R Z7076 u52 52) u80 80),Z590⟩,⟨Z1412,(R (R (R Z5017 u56 56) u100 100) u120 120),Z7760,Z1412⟩,⟨Z2224,(R (R (R Z5582 u56 56) u120 120) u126 126),Z2224,Z2224⟩⟩,⟨⟨Z262,Z3488,Z6614,Z262⟩,⟨Z793,(R (R Z4456 u56 56) u120 120),(R Z7251 u52 52),Z793⟩,⟨(R u93 Z1528 93),(R (R (R Z5153 u56 56) u100 100) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2333 45),(R (R Z5739 u56 56) u120 120),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z363,Z3708,(R Z6780 u80 80),Z363⟩,⟨Z1114,Z4740,(R Z7427 u80 80),Z1114⟩,⟨Z1789,(R Z5276 u100 100),Z1789,Z1789⟩,⟨(R u49 Z2528 49),Z5988,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z501,(R Z4011 u100 100),Z6910,Z501⟩,⟨Z1230,Z4852,(R Z7572 u52 52),Z1230⟩,⟨(R u103 Z2028 103),(R Z5407 u84 84),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u103 Z2833 103),Z6198,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3325,Z6482,(R u1 Z100 1)⟩,⟨(R Z617 u80 80),(R Z4258 u84 84),Z7128,(R Z617 u80 80)⟩,⟨Z1430,Z5061,(R Z7818 u52 52),Z1430⟩,⟨Z2246,(R (R Z5615 u100 100) u126 126),Z2246,Z2246⟩⟩,⟨⟨Z287,Z3540,(R Z6666 u52 52),Z287⟩,⟨Z900,(R (R Z4538 u56 56) u120 120),(R Z7299 u80 80),Z900⟩,⟨(R u93 Z1582 93),(R (R (R Z5188 u56 56) u120 120) u126 126),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2394 45),(R (R Z5772 u100 100) u126 126),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z382,Z3759,Z6810,Z382⟩,⟨Z1142,(R Z4766 u126 126),(R Z7450 u80 80),Z1142⟩,⟨Z1840,(R Z5312 u126 126),Z1840,Z1840⟩,⟨Z2575,Z6036,Z2575,Z2575⟩⟩,⟨⟨Z528,Z4070,(R Z6941 u80 80),Z528⟩,⟨Z1304,(R Z4887 u126 126),(R Z7621 u52 52),Z1304⟩,⟨(R u109 Z2110 109),(R Z5452 u126 126),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2993 u124 124) u126 126),Z6260,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3051,(R Z6334 u80 80),(R u1 Z18 1)⟩,⟨Z557,Z4130,(R Z6995 u52 52),Z557⟩,⟨Z1357,Z4932,Z7685,Z1357⟩,⟨Z2176,(R Z5501 u126 126),Z2176,Z2176⟩⟩,⟨⟨Z159,Z3385,Z6540,Z159⟩,⟨Z722,Z4343,(R Z7182 u52 52),Z722⟩,⟨(R u29 Z1483 29),(R Z5092 u100 100),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R Z5659 u56 56) u120 120),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩⟩,⟨⟨(R Z325 u39 39),Z3595,Z6737,(R Z325 u39 39)⟩,⟨Z979,Z4619,Z7351,Z979⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5233 u126 126),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R Z2482 u128 128),(R (R Z5813 u56 56) u120 120),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u65 Z441 65),Z3866,Z6843,(R u65 Z441 65)⟩,⟨Z1181,(R Z4792 u84 84),Z7498,Z1181⟩,⟨Z1962,(R (R (R Z5348 u56 56) u84 84) u120 120),Z1962,Z1962⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),Z6106,(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩⟩⟩,⟨⟨⟨Z35,(R u109 (R u93 Z3147 93) 109),Z6406,Z35⟩,⟨Z574,(R (R Z4176 u56 56) u120 120),Z7054,Z574⟩,⟨Z1393,Z4980,Z7736,Z1393⟩,⟨Z2209,(R Z5544 u100 100),Z2209,Z2209⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3452,(R Z6580 u52 52),(R (R Z193 u84 84) u100 100)⟩,⟨Z781,(R (R Z4406 u56 56) u120 120),Z7208,Z781⟩,⟨(R u93 Z1499 93),Z5133,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2318 109),(R Z5707 u126 126),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u103 Z346 103),Z3651,Z6757,(R u103 Z346 103)⟩,⟨(R Z1014 u52 52),(R Z4702 u126 126),(R Z7407 u80 80),(R Z1014 u52 52)⟩,⟨Z1737,Z5259,Z1737,Z1737⟩,⟨(R u113 Z2511 113),Z5962,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z485,Z3979,Z6881,Z485⟩,⟨Z1207,Z4831,Z7534,Z1207⟩,⟨(R u103 Z2009 103),(R (R Z5376 u84 84) u100 100),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2783 u120 120),Z6150,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u64 (R u60 Z3271 60) 64),Z6456,(R u65 Z67 65)⟩,⟨Z595,Z4219,Z7085,Z595⟩,⟨(R u60 Z1417 60),Z5036,Z7774,(R u60 Z1417 60)⟩,⟨Z2231,Z5593,Z2231,Z2231⟩⟩,⟨⟨Z269,Z3496,Z6624,Z269⟩,⟨Z797,Z4467,Z7263,Z797⟩,⟨(R u93 Z1534 93),(R Z5163 u126 126),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2337 45),Z5746,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z367,Z3716,(R Z6784 u80 80),Z367⟩,⟨Z1122,(R (R Z4747 u56 56) u120 120),(R Z7431 u80 80),Z1122⟩,⟨(R Z1815 u100 100),Z5293,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2532 49),Z5996,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z505,(R (R Z4035 u56 56) u120 120),Z6918,Z505⟩,⟨(R (R Z1249 u84 84) u120 120),Z4858,Z7578,(R (R Z1249 u84 84) u120 120)⟩,⟨Z2043,(R (R (R (R Z5413 u56 56) u84 84) u120 120) u126 126),Z2043,Z2043⟩,⟨(R u113 Z2921 113),Z6208,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3337,Z6498,(R u65 Z116 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z4272 u84 84),Z7132,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1434,Z5066,Z7824,Z1434⟩,⟨(R u60 Z2250 60),Z5632,(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨Z291,Z3547,Z6704,Z291⟩,⟨Z907,(R Z4547 u126 126),(R Z7305 u80 80),Z907⟩,⟨(R u93 Z1592 93),(R Z5195 u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z5777 u100 100) u126 126),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z389,Z3767,Z6815,Z389⟩,⟨Z1146,Z4770,(R Z7459 u80 80),Z1146⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5317 u84 84) u100 100),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2589 49),Z6050,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z535,(R Z4083 u100 100),Z6949,Z535⟩,⟨Z1327,Z4897,(R Z7637 u52 52),Z1327⟩,⟨Z2136,(R (R Z5460 u56 56) u120 120),Z2136,Z2136⟩,⟨(R (R Z2998 u124 124) u126 126),Z6274,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 (R u60 Z3058 60) 64),Z6350,(R u65 Z22 65)⟩,⟨Z562,Z4142,(R Z7003 u52 52),Z562⟩,⟨Z1368,(R Z4940 u84 84),Z7692,Z1368⟩,⟨Z2180,(R (R Z5517 u56 56) u120 120),Z2180,Z2180⟩⟩,⟨⟨Z163,Z3395,(R Z6548 u52 52),Z163⟩,⟨Z747,(R (R Z4355 u56 56) u120 120),(R Z7190 u80 80),Z747⟩,⟨(R u93 Z1487 93),Z5101,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2294 u100 100) u124 124),(R Z5671 u100 100),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩⟩,⟨⟨Z331,Z3620,(R Z6742 u52 52),Z331⟩,⟨(R Z986 u84 84),Z4656,(R Z7371 u52 52),(R Z986 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5242,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2486 u80 80) u128 128),(R (R (R Z5848 u56 56) u120 120) u126 126),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z459,Z3875,Z6851,Z459⟩,⟨Z1194,(R Z4798 u84 84),Z7509,Z1194⟩,⟨Z1968,(R Z5357 u84 84),Z1968,Z1968⟩,⟨(R u113 Z2708 113),Z6122,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3183,Z6414,(R u1 Z39 1)⟩,⟨Z579,Z4187,Z7066,Z579⟩,⟨Z1402,Z4991,Z7743,Z1402⟩,⟨Z2213,(R (R Z5555 u56 56) u120 120),Z2213,Z2213⟩⟩,⟨⟨(R u65 Z227 65),Z3458,Z6588,(R u65 Z227 65)⟩,⟨Z785,Z4422,Z7227,Z785⟩,⟨(R u29 Z1503 29),Z5139,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2322 109),(R Z5716 u100 100),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z355,Z3671,(R Z6764 u80 80),Z355⟩,⟨(R u93 Z1076 93),(R (R Z4718 u56 56) u120 120),(R Z7412 u80 80),(R u93 Z1076 93)⟩,⟨(R Z1761 u100 100),(R (R Z5264 u56 56) u120 120),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2515 113),(R Z5970 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z491,(R Z3986 u84 84),Z6893,Z491⟩,⟨Z1215,Z4837,Z7549,Z1215⟩,⟨(R u103 Z2016 103),(R (R Z5381 u84 84) u100 100),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2787,Z6170,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u64 Z3280 64),Z6466,(R u65 Z71 65)⟩,⟨Z605,(R (R Z4238 u56 56) u120 120),Z7092,Z605⟩,⟨Z1421,(R Z5049 u126 126),(R Z7784 u52 52),Z1421⟩,⟨Z2238,Z5601,Z2238,Z2238⟩⟩,⟨⟨Z276,Z3503,Z6644,Z276⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4498 u56 56) u120 120),Z7275,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1556 29),Z5177,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2357 109),(R Z5754 u100 100),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z371,Z3724,(R Z6788 u80 80),Z371⟩,⟨Z1128,Z4753,(R (R Z7438 u52 52) u80 80),Z1128⟩,⟨Z1823,(R (R Z5299 u56 56) u120 120),Z1823,Z1823⟩,⟨(R u113 Z2552 113),(R Z6008 u52 52),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z509,Z4047,(R Z6932 u80 80),Z509⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z4863 u100 100),(R Z7591 u52 52),(R (R Z1253 u84 84) u120 120)⟩,⟨(R (R Z2053 u39 39) u56 56),Z5426,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u113 Z2939 113),Z6218,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3352,Z6508,(R u65 Z126 65)⟩,⟨Z671,(R Z4290 u84 84),Z7143,Z671⟩,⟨Z1451,Z5072,(R Z7835 u52 52),Z1451⟩,⟨Z2255,Z5637,Z2255,Z2255⟩⟩,⟨⟨Z295,Z3569,Z6718,Z295⟩,⟨Z929,(R Z4563 u100 100),Z7311,Z929⟩,⟨Z1606,(R Z5202 u84 84),Z1606,Z1606⟩,⟨(R u109 Z2420 109),(R Z5782 u100 100),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z398,Z3811,Z6822,Z398⟩,⟨Z1155,(R Z4774 u100 100),(R (R Z7468 u52 52) u80 80),Z1155⟩,⟨Z1931,(R Z5328 u84 84),Z1931,Z1931⟩,⟨(R u113 Z2603 113),Z6062,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z541,Z4095,Z6954,Z541⟩,⟨Z1333,(R Z4905 u84 84),(R Z7654 u52 52),Z1333⟩,⟨Z2157,(R (R Z5471 u100 100) u126 126),Z2157,Z2157⟩,⟨(R u60 Z3009 60),(R Z6298 u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3043,(R Z6314 u80 80),(R u1 Z5 1)⟩,⟨Z546,(R Z4114 u126 126),Z6977,Z546⟩,⟨Z1347,Z4915,Z7670,Z1347⟩,⟨Z2165,Z5480,Z2165,Z2165⟩⟩,⟨⟨Z141,Z3372,Z6518,Z141⟩,⟨Z695,Z4314,(R Z7158 u52 52),Z695⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5077 u84 84),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2260,(R (R (R Z5648 u56 56) u120 120) u126 126),Z2260,Z2260⟩⟩,⟨⟨Z300,Z3577,Z6724,Z300⟩,⟨Z934,(R Z4587 u100 100),Z7327,Z934⟩,⟨Z1627,Z5213,Z1627,Z1627⟩,⟨Z2435,(R Z5800 u126 126),Z2435,Z2435⟩⟩,⟨⟨(R Z404 u80 80),Z3823,Z6831,(R Z404 u80 80)⟩,⟨Z1171,(R (R Z4780 u56 56) u120 120),(R Z7480 u80 80),Z1171⟩,⟨Z1943,(R Z5335 u84 84),Z1943,Z1943⟩,⟨(R u113 Z2614 113),Z6074,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u60 Z3068 60),Z6368,(R u65 Z27 65)⟩,⟨Z567,Z4156,(R Z7016 u52 52),Z567⟩,⟨Z1381,(R (R (R Z4948 u56 56) u84 84) u120 120),Z7707,Z1381⟩,⟨Z2186,Z5527,Z2186,Z2186⟩⟩,⟨⟨Z172,Z3422,Z6560,Z172⟩,⟨(R Z772 u80 80),Z4370,(R Z7197 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1492 93),Z5118,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2307 45),(R (R Z5689 u56 56) u120 120),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u103 Z336 103),Z3639,(R Z6749 u80 80),(R u103 Z336 103)⟩,⟨Z994,Z4671,(R Z7399 u80 80),Z994⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5248 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2498 49),(R (R (R Z5864 u56 56) u120 120) u126 126),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z471,Z3881,Z6860,Z471⟩,⟨Z1199,Z4807,Z7519,Z1199⟩,⟨Z1974,(R (R Z5363 u84 84) u100 100),Z1974,Z1974⟩,⟨Z2754,Z6134,Z2754,Z2754⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3260 u128 128),(R Z6426 u52 52),(R u1 Z44 1)⟩,⟨Z584,Z4202,(R Z7073 u80 80),Z584⟩,⟨Z1409,(R (R Z5008 u56 56) u120 120),(R Z7754 u52 52),Z1409⟩,⟨Z2220,(R (R Z5577 u56 56) u120 120),Z2220,Z2220⟩⟩,⟨⟨Z255,Z3465,(R Z6606 u52 52),Z255⟩,⟨Z790,Z4447,Z7245,Z790⟩,⟨(R u29 Z1509 29),(R Z5148 u100 100),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2328 109),(R (R Z5734 u56 56) u120 120),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z360,Z3689,Z6776,Z360⟩,⟨Z1107,Z4734,(R Z7424 u80 80),Z1107⟩,⟨Z1774,(R Z5272 u100 100),Z1774,Z1774⟩,⟨(R u113 Z2521 113),Z5982,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z498,Z4002,Z6907,Z498⟩,⟨(R Z1226 u56 56),Z4848,(R Z7555 u52 52),(R Z1226 u56 56)⟩,⟨(R u103 Z2025 103),(R (R Z5401 u84 84) u126 126),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u103 Z2830 103),Z6190,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3320,Z6476,(R u1 Z91 1)⟩,⟨(R Z613 u80 80),Z4251,Z7113,(R Z613 u80 80)⟩,⟨Z1427,Z5058,(R Z7805 u52 52),Z1427⟩,⟨Z2243,(R Z5610 u100 100),Z2243,Z2243⟩⟩,⟨⟨Z284,Z3531,(R Z6660 u52 52),Z284⟩,⟨(R u113 (R u65 Z876 65) 113),Z4528,(R Z7294 u80 80),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1569 29),(R (R Z5183 u56 56) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2382,(R Z5768 u100 100),Z2382,Z2382⟩⟩,⟨⟨Z377,Z3741,Z6803,Z377⟩,⟨Z1137,Z4761,(R Z7446 u80 80),Z1137⟩,⟨Z1833,Z5306,Z1833,Z1833⟩,⟨(R u113 Z2557 113),Z6024,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z518,Z4062,(R Z6938 u80 80),Z518⟩,⟨(R u93 Z1287 93),Z4875,Z7615,(R u93 Z1287 93)⟩,⟨Z2071,Z5438,Z2071,Z2071⟩,⟨(R u60 Z2962 60),Z6246,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3048 u124 124),(R (R Z6326 u52 52) u80 80),(R u1 Z12 1)⟩,⟨Z551,Z4124,(R Z6986 u52 52),Z551⟩,⟨Z1354,Z4923,(R Z7676 u52 52),Z1354⟩,⟨Z2172,(R (R Z5495 u56 56) u120 120),Z2172,Z2172⟩⟩,⟨⟨Z150,Z3378,Z6534,Z150⟩,⟨(R Z719 u80 80),Z4333,Z7174,(R Z719 u80 80)⟩,⟨(R u29 Z1474 29),(R (R (R Z5084 u56 56) u84 84) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2272,Z5656,Z2272,Z2272⟩⟩,⟨⟨Z321,Z3591,Z6729,Z321⟩,⟨Z959,(R (R Z4608 u56 56) u120 120),Z7341,Z959⟩,⟨(R Z1654 u128 128),(R Z5225 u100 100),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2457,(R Z5809 u126 126),Z2457,Z2457⟩⟩,⟨⟨Z429,Z3854,Z6836,Z429⟩,⟨Z1177,(R Z4787 u84 84),Z7494,Z1177⟩,⟨Z1956,(R (R Z5342 u84 84) u100 100),Z1956,Z1956⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z6082,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u45 (R u29 Z3121 29) 45),Z6386,(R u65 Z31 65)⟩,⟨Z571,Z4172,Z7028,Z571⟩,⟨Z1385,(R (R Z4962 u56 56) u120 120),(R Z7721 u52 52),Z1385⟩,⟨Z2197,Z5537,Z2197,Z2197⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3434,Z6574,(R (R Z190 u84 84) u100 100)⟩,⟨Z778,Z4396,Z7204,Z778⟩,⟨(R u93 Z1496 93),(R Z5125 u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2315 109),Z5701,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z343,Z3645,Z6754,Z343⟩,⟨Z1001,(R (R Z4694 u56 56) u120 120),(R Z7404 u80 80),Z1001⟩,⟨Z1734,(R Z5256 u126 126),Z1734,Z1734⟩,⟨(R u113 Z2508 113),Z5954,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z481,Z3974,(R Z6871 u52 52),Z481⟩,⟨Z1203,Z4819,(R Z7525 u52 52),Z1203⟩,⟨(R u103 Z2006 103),(R (R (R Z5369 u56 56) u84 84) u120 120),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2779,Z6144,Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u64 Z3267 64),Z6444,(R u65 Z64 65)⟩,⟨Z591,Z4212,(R Z7077 u80 80),Z591⟩,⟨Z1413,(R (R Z5019 u100 100) u126 126),(R Z7770 u52 52),Z1413⟩,⟨Z2225,(R (R Z5583 u56 56) u120 120),Z2225,Z2225⟩⟩,⟨⟨Z263,Z3489,Z6618,Z263⟩,⟨Z794,(R Z4462 u126 126),Z7257,Z794⟩,⟨(R u93 Z1529 93),Z5158,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2334 45),Z5742,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z364,Z3710,(R Z6781 u80 80),Z364⟩,⟨Z1116,(R Z4741 u100 100),(R (R Z7428 u52 52) u80 80),Z1116⟩,⟨(R u103 Z1808 103),(R (R Z5281 u56 56) u120 120),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2529 49),Z5990,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z502,Z4015,(R Z6911 u52 52),Z502⟩,⟨Z1235,Z4854,Z7573,Z1235⟩,⟨(R u103 Z2029 103),(R (R (R Z5408 u56 56) u84 84) u120 120),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2835 u120 120),Z6200,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3328,Z6486,(R u1 Z101 1)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z4260 u84 84),Z7129,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u60 Z1431 60),Z5062,(R Z7819 u52 52),(R u60 Z1431 60)⟩,⟨Z2247,(R Z5616 u100 100),Z2247,Z2247⟩⟩,⟨⟨Z288,Z3542,(R Z6668 u52 52),Z288⟩,⟨Z901,(R (R Z4539 u56 56) u120 120),(R Z7300 u80 80),Z901⟩,⟨(R u93 Z1583 93),(R (R Z5189 u56 56) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2395 45),(R Z5773 u100 100),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z383,Z3760,Z6811,Z383⟩,⟨Z1143,Z4767,(R Z7453 u80 80),Z1143⟩,⟨Z1871,(R Z5313 u84 84),Z1871,Z1871⟩,⟨(R u49 Z2586 49),Z6038,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z529,Z4071,(R Z6943 u80 80),Z529⟩,⟨Z1307,(R (R Z4890 u56 56) u120 120),Z7633,Z1307⟩,⟨(R u109 Z2116 109),(R Z5454 u100 100),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2994 u124 124) u126 126),Z6262,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u64 (R u60 Z3053 60) 64),(R Z6336 u80 80),(R u65 Z19 65)⟩,⟨Z559,Z4132,Z6999,Z559⟩,⟨Z1358,(R (R Z4933 u56 56) u120 120),Z7688,Z1358⟩,⟨Z2177,Z5502,Z2177,Z2177⟩⟩,⟨⟨Z160,Z3386,Z6542,Z160⟩,⟨Z724,Z4346,Z7183,Z724⟩,⟨(R u93 Z1484 93),Z5093,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2291 u124 124),Z5662,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨Z328,Z3613,Z6739,Z328⟩,⟨(R Z983 u84 84),Z4620,(R Z7356 u52 52),(R Z983 u84 84)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5235,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R Z2483 u80 80),(R (R Z5839 u56 56) u120 120),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u65 Z446 65),Z3868,Z6845,(R u65 Z446 65)⟩,⟨Z1184,(R Z4794 u84 84),Z7499,Z1184⟩,⟨Z1963,(R (R Z5350 u84 84) u126 126),Z1963,Z1963⟩,⟨(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124),(R Z6110 u80 80),(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u109 (R u93 Z3150 93) 109),Z6408,(R u1 Z36 1)⟩,⟨Z576,(R Z4182 u126 126),Z7056,Z576⟩,⟨Z1394,(R Z4981 u100 100),Z7738,Z1394⟩,⟨Z2210,(R (R (R Z5547 u56 56) u100 100) u120 120),Z2210,Z2210⟩⟩,⟨⟨Z194,Z3454,Z6582,Z194⟩,⟨Z782,(R (R Z4408 u56 56) u120 120),(R Z7209 u52 52),Z782⟩,⟨Z1500,(R (R Z5134 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u109 Z2319 109),(R Z5712 u100 100),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z347,Z3652,(R Z6758 u52 52),Z347⟩,⟨Z1042,(R (R (R Z4714 u56 56) u120 120) u126 126),(R Z7408 u80 80),Z1042⟩,⟨Z1756,Z5261,Z1756,Z1756⟩,⟨(R u113 Z2512 113),Z5964,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z486,Z3980,(R Z6886 u80 80),Z486⟩,⟨Z1209,Z4833,Z7536,Z1209⟩,⟨(R u103 Z2010 103),(R (R Z5377 u84 84) u100 100),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R (R Z2784 u120 120) u126 126),Z6154,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u64 Z3274 64),Z6458,(R u65 Z68 65)⟩,⟨Z599,Z4220,Z7086,Z599⟩,⟨Z1418,(R (R Z5038 u56 56) u120 120),(R Z7776 u52 52),Z1418⟩,⟨Z2235,(R (R Z5594 u56 56) u120 120),Z2235,Z2235⟩⟩,⟨⟨Z270,Z3498,(R Z6630 u52 52),Z270⟩,⟨Z798,(R Z4475 u100 100),(R Z7266 u52 52),Z798⟩,⟨Z1553,Z5164,Z1553,Z1553⟩,⟨(R u45 Z2338 45),(R (R (R Z5748 u56 56) u120 120) u126 126),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z368,Z3718,(R Z6785 u80 80),Z368⟩,⟨Z1124,(R Z4749 u126 126),(R Z7434 u80 80),Z1124⟩,⟨Z1819,(R (R Z5294 u56 56) u120 120),Z1819,Z1819⟩,⟨(R u113 Z2549 113),Z5998,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z506,(R (R Z4036 u56 56) u120 120),Z6923,Z506⟩,⟨(R (R Z1250 u84 84) u120 120),(R Z4859 u100 100),(R Z7582 u52 52),(R (R Z1250 u84 84) u120 120)⟩,⟨Z2045,(R (R (R Z5414 u56 56) u84 84) u120 120),Z2045,Z2045⟩,⟨(R u113 Z2927 113),(R Z6210 u52 52),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3339,Z6500,(R u65 Z117 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4276 u84 84) u100 100),Z7137,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1440,Z5068,Z7830,Z1440⟩,⟨Z2251,Z5633,Z2251,Z2251⟩⟩,⟨⟨Z292,Z3550,Z6713,Z292⟩,⟨Z908,(R Z4553 u100 100),Z7307,Z908⟩,⟨(R u93 Z1593 93),(R Z5196 u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2411 109),(R Z5778 u100 100),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z391,Z3769,Z6818,Z391⟩,⟨Z1147,Z4771,(R (R Z7462 u52 52) u80 80),Z1147⟩,⟨Z1924,(R Z5318 u84 84),Z1924,Z1924⟩,⟨(R u49 Z2590 49),Z6054,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z536,(R Z4084 u100 100),Z6950,Z536⟩,⟨Z1328,(R (R (R Z4899 u56 56) u120 120) u126 126),(R Z7646 u52 52),Z1328⟩,⟨Z2150,(R Z5464 u100 100),Z2150,Z2150⟩,⟨Z2999,Z6278,Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 (R u60 Z3059 60) 64),Z6354,(R u65 Z23 65)⟩,⟨Z563,Z4147,Z7007,Z563⟩,⟨Z1369,(R Z4941 u84 84),Z7697,Z1369⟩,⟨Z2182,(R Z5519 u126 126),Z2182,Z2182⟩⟩,⟨⟨Z164,Z3399,Z6550,Z164⟩,⟨Z748,(R (R Z4356 u56 56) u120 120),(R Z7191 u80 80),Z748⟩,⟨(R u93 Z1488 93),Z5108,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2297 45),Z5675,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z332,Z3632,Z6743,Z332⟩,⟨Z988,(R (R Z4660 u56 56) u120 120),(R Z7377 u52 52),Z988⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5243 u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2487 u80 80) u128 128),(R (R Z5849 u56 56) u120 120),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z460,Z3876,Z6853,Z460⟩,⟨Z1195,Z4799,Z7510,Z1195⟩,⟨Z1969,(R Z5358 u84 84),Z1969,Z1969⟩,⟨(R u113 Z2713 113),Z6124,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3211,Z6416,(R u1 Z40 1)⟩,⟨Z580,(R Z4190 u84 84),(R Z7068 u80 80),Z580⟩,⟨Z1405,Z4997,Z7745,Z1405⟩,⟨Z2215,Z5567,Z2215,Z2215⟩⟩,⟨⟨(R u65 Z232 65),Z3460,Z6592,(R u65 Z232 65)⟩,⟨Z786,(R Z4431 u100 100),Z7233,Z786⟩,⟨(R u29 Z1505 29),Z5141,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2323 109),Z5718,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z356,Z3672,Z6768,Z356⟩,⟨(R u93 Z1077 93),(R (R Z4720 u56 56) u120 120),(R Z7414 u80 80),(R u93 Z1077 93)⟩,⟨(R Z1762 u100 100),(R Z5266 u126 126),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2516 113),(R Z5972 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z492,(R Z3988 u84 84),(R Z6895 u52 52),Z492⟩,⟨Z1218,Z4838,Z7550,Z1218⟩,⟨(R u103 Z2019 103),(R (R (R Z5386 u56 56) u84 84) u120 120),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z6174 u80 80),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩⟩,⟨⟨⟨Z87,(R u64 (R u60 Z3283 60) 64),Z6468,Z87⟩,⟨Z606,(R (R Z4239 u56 56) u120 120),Z7093,Z606⟩,⟨(R u60 Z1422 60),Z5050,(R Z7785 u52 52),(R u60 Z1422 60)⟩,⟨Z2239,Z5603,Z2239,Z2239⟩⟩,⟨⟨Z277,Z3505,Z6648,Z277⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4506 u126 126),(R Z7278 u52 52),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1564 29),Z5178,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2359 109),(R Z5756 u100 100),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z372,Z3733,(R Z6790 u80 80),Z372⟩,⟨Z1132,Z4755,(R Z7439 u80 80),Z1132⟩,⟨Z1825,(R Z5301 u126 126),Z1825,Z1825⟩,⟨(R u113 Z2553 113),Z6010,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z510,Z4051,(R Z6933 u80 80),Z510⟩,⟨Z1254,(R (R (R Z4864 u56 56) u100 100) u120 120),(R Z7599 u52 52),Z1254⟩,⟨(R (R Z2055 u39 39) u56 56),(R (R Z5427 u56 56) u120 120),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨Z2942,Z6226,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3353,(R Z6510 u52 52),(R u65 Z127 65)⟩,⟨Z682,(R Z4294 u84 84),Z7145,Z682⟩,⟨(R Z1460 u84 84),(R Z5073 u84 84),(R Z7840 u52 52),(R Z1460 u84 84)⟩,⟨(R u60 Z2256 60),(R (R Z5639 u56 56) u120 120),(R u60 Z2256 60),(R u60 Z2256 60)⟩⟩,⟨⟨Z296,Z3570,Z6719,Z296⟩,⟨(R Z930 u84 84),(R Z4567 u100 100),Z7313,(R Z930 u84 84)⟩,⟨Z1623,(R Z5203 u84 84),Z1623,Z1623⟩,⟨(R u109 Z2421 109),(R (R (R (R Z5784 u56 56) u100 100) u120 120) u126 126),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z400 u80 80),Z3813,(R Z6823 u52 52),(R Z400 u80 80)⟩,⟨Z1158,Z4775,(R Z7471 u80 80),Z1158⟩,⟨Z1934,(R Z5329 u84 84),Z1934,Z1934⟩,⟨(R u113 Z2604 113),Z6064,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z542,Z4099,Z6956,Z542⟩,⟨Z1335,Z4906,Z7657,Z1335⟩,⟨Z2158,Z5474,Z2158,Z2158⟩,⟨Z3018,(R Z6302 u80 80),Z3018,Z3018⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3044,(R Z6316 u80 80),(R u1 Z8 1)⟩,⟨Z547,(R Z4115 u126 126),Z6979,Z547⟩,⟨Z1348,Z4916,Z7671,Z1348⟩,⟨Z2166,Z5488,Z2166,Z2166⟩⟩,⟨⟨Z146,Z3373,Z6520,Z146⟩,⟨Z696,Z4316,(R Z7160 u52 52),Z696⟩,⟨(R u29 Z1469 29),(R Z5079 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u60 Z2261 60),(R (R Z5649 u56 56) u120 120),(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨Z303,Z3578,(R Z6725 u52 52),Z303⟩,⟨Z936,Z4595,Z7329,Z936⟩,⟨Z1637,(R (R Z5218 u56 56) u120 120),Z1637,Z1637⟩,⟨Z2453,(R (R Z5803 u56 56) u120 120),Z2453,Z2453⟩⟩,⟨⟨(R Z405 u80 80),Z3824,Z6832,(R Z405 u80 80)⟩,⟨Z1172,Z4783,Z7489,Z1172⟩,⟨Z1946,(R (R (R Z5336 u56 56) u84 84) u120 120),Z1946,Z1946⟩,⟨(R u113 Z2615 113),Z6076,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u64 (R u60 Z3071 60) 64),(R Z6378 u52 52),(R u65 Z28 65)⟩,⟨Z568,Z4163,Z7020,Z568⟩,⟨Z1382,(R Z4956 u100 100),(R Z7712 u52 52),Z1382⟩,⟨Z2187,(R (R Z5528 u56 56) u120 120),Z2187,Z2187⟩⟩,⟨⟨Z178,Z3427,Z6562,Z178⟩,⟨(R Z773 u80 80),Z4374,(R Z7199 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1493 93),Z5120,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2312 45),(R (R Z5694 u56 56) u120 120),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z340,Z3641,Z6750,Z340⟩,⟨Z995,Z4676,(R Z7400 u80 80),Z995⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5252,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2505 49),(R (R Z5865 u56 56) u120 120),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z472,Z3882,Z6861,Z472⟩,⟨Z1200,(R (R Z4809 u56 56) u120 120),Z7520,Z1200⟩,⟨Z1975,(R Z5364 u84 84),Z1975,Z1975⟩,⟨(R Z2756 u56 56),Z6136,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3261 u128 128),(R Z6428 u52 52),(R u1 Z45 1)⟩,⟨Z585,Z4203,(R Z7074 u80 80),Z585⟩,⟨Z1410,(R Z5014 u100 100),(R Z7756 u52 52),Z1410⟩,⟨Z2222,(R Z5579 u126 126),Z2222,Z2222⟩⟩,⟨⟨Z256,Z3467,(R Z6608 u52 52),Z256⟩,⟨Z791,Z4450,Z7248,Z791⟩,⟨(R u29 Z1510 29),(R Z5150 u100 100),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2329,(R Z5736 u126 126),Z2329,Z2329⟩⟩,⟨⟨Z361,Z3691,Z6777,Z361⟩,⟨Z1108,Z4736,(R Z7425 u80 80),Z1108⟩,⟨(R Z1787 u39 39),(R (R (R Z5273 u56 56) u100 100) u120 120),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2522,Z5984,Z2522,Z2522⟩⟩,⟨⟨Z499,Z4003,Z6908,Z499⟩,⟨(R Z1227 u56 56),(R Z4849 u100 100),Z7564,(R Z1227 u56 56)⟩,⟨(R u103 Z2026 103),(R (R (R Z5404 u56 56) u84 84) u120 120),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2831,Z6194,Z2831,Z2831⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3321,Z6478,(R u1 Z92 1)⟩,⟨(R Z614 u80 80),(R Z4254 u84 84),Z7115,(R Z614 u80 80)⟩,⟨(R u60 Z1428 60),Z5059,(R Z7806 u52 52),(R u60 Z1428 60)⟩,⟨Z2244,(R Z5612 u100 100),Z2244,Z2244⟩⟩,⟨⟨Z285,Z3536,(R Z6662 u52 52),Z285⟩,⟨Z883,Z4534,(R Z7296 u80 80),Z883⟩,⟨(R u93 Z1580 93),(R Z5185 u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2383 45),(R Z5769 u100 100),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z378,Z3756,Z6807,Z378⟩,⟨Z1139,Z4763,(R (R Z7447 u52 52) u80 80),Z1139⟩,⟨Z1836,(R (R (R Z5308 u56 56) u120 120) u126 126),Z1836,Z1836⟩,⟨(R u113 Z2558 113),Z6030,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z519,Z4066,(R Z6939 u80 80),Z519⟩,⟨(R u93 Z1292 93),Z4884,(R Z7618 u52 52),(R u93 Z1292 93)⟩,⟨(R (R Z2082 u100 100) u120 120),(R (R Z5439 u56 56) u120 120),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z2965,Z6250,Z2965,Z2965⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3049 u124 124),(R (R Z6328 u52 52) u80 80),(R u1 Z13 1)⟩,⟨Z555,(R Z4126 u84 84),Z6987,Z555⟩,⟨Z1355,Z4926,Z7679,Z1355⟩,⟨Z2174,(R Z5497 u126 126),Z2174,Z2174⟩⟩,⟨⟨Z151,Z3382,Z6536,Z151⟩,⟨(R Z720 u80 80),Z4334,Z7177,(R Z720 u80 80)⟩,⟨(R u29 Z1476 29),Z5088,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2275,Z5657,Z2275,Z2275⟩⟩,⟨⟨(R Z322 u39 39),Z3593,(R Z6733 u80 80),(R Z322 u39 39)⟩,⟨Z960,(R Z4615 u126 126),(R Z7347 u52 52),Z960⟩,⟨(R (R Z1655 u80 80) u128 128),Z5230,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2466,Z5810,Z2466,Z2466⟩⟩,⟨⟨(R u65 Z434 65),Z3860,Z6837,(R u65 Z434 65)⟩,⟨Z1178,(R Z4788 u84 84),(R Z7495 u52 52),Z1178⟩,⟨Z1957,(R Z5345 u84 84),Z1957,Z1957⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z6086,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u45 (R u29 Z3124 29) 45),Z6394,(R u65 Z32 65)⟩,⟨Z572,(R (R Z4174 u56 56) u120 120),Z7039,Z572⟩,⟨Z1389,Z4974,Z7733,Z1389⟩,⟨Z2198,(R (R Z5538 u56 56) u120 120),Z2198,Z2198⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3437,Z6576,(R (R Z191 u84 84) u100 100)⟩,⟨Z779,Z4398,Z7205,Z779⟩,⟨(R u93 Z1497 93),Z5131,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2316 109),(R (R (R Z5703 u56 56) u120 120) u126 126),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u103 Z344 103),Z3647,Z6755,(R u103 Z344 103)⟩,⟨Z1003,(R (R Z4695 u56 56) u120 120),(R (R Z7405 u52 52) u80 80),Z1003⟩,⟨Z1735,Z5257,Z1735,Z1735⟩,⟨(R u113 Z2509 113),Z5958,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z482,Z3975,(R Z6872 u52 52),Z482⟩,⟨Z1204,(R (R Z4822 u56 56) u120 120),Z7532,Z1204⟩,⟨(R u103 Z2007 103),(R (R Z5373 u84 84) u100 100),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z6146 u52 52),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u64 Z3268 64),Z6450,(R u65 Z65 65)⟩,⟨Z593,(R Z4213 u100 100),(R Z7079 u80 80),Z593⟩,⟨Z1415,(R Z5020 u100 100),Z7771,Z1415⟩,⟨Z2229,Z5587,Z2229,Z2229⟩⟩,⟨⟨Z267,Z3491,Z6620,Z267⟩,⟨Z795,(R Z4463 u126 126),Z7258,Z795⟩,⟨(R u93 Z1531 93),Z5159,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2335 45),(R (R Z5743 u56 56) u120 120),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z365,Z3712,(R Z6782 u80 80),Z365⟩,⟨Z1117,Z4744,(R Z7429 u80 80),Z1117⟩,⟨(R u103 Z1809 103),(R Z5283 u126 126),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2530 49),Z5992,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z503,Z4023,Z6912,Z503⟩,⟨Z1241,(R (R Z4855 u56 56) u120 120),Z7575,Z1241⟩,⟨Z2030,(R (R Z5410 u84 84) u126 126),Z2030,Z2030⟩,⟨Z2893,Z6202,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3333,Z6494,(R u1 Z104 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z4262 u84 84),Z7130,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u60 Z1432 60),(R Z5063 u100 100),(R Z7820 u52 52),(R u60 Z1432 60)⟩,⟨(R u60 Z2248 60),Z5618,(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨Z289,Z3545,Z6674,Z289⟩,⟨Z904,(R (R Z4540 u56 56) u120 120),(R (R Z7301 u52 52) u80 80),Z904⟩,⟨(R u93 Z1590 93),(R Z5193 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2398 45),(R Z5774 u100 100),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z385,Z3763,(R Z6812 u52 52),Z385⟩,⟨Z1144,(R Z4768 u84 84),(R Z7454 u80 80),Z1144⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5314 u84 84),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2587 49),(R Z6042 u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z531,Z4074,Z6946,Z531⟩,⟨Z1321,(R (R Z4894 u56 56) u120 120),Z7635,Z1321⟩,⟨(R u109 Z2122 109),Z5455,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2995 u124 124) u126 126),(R Z6270 u52 52),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u60 Z3055 60),(R Z6338 u80 80),(R u65 Z20 65)⟩,⟨Z560,Z4134,Z7001,Z560⟩,⟨Z1359,(R Z4938 u84 84),Z7689,Z1359⟩,⟨Z2178,(R (R (R Z5504 u56 56) u120 120) u126 126),Z2178,Z2178⟩⟩,⟨⟨Z161,Z3392,Z6544,Z161⟩,⟨Z729,Z4350,Z7185,Z729⟩,⟨(R u93 Z1485 93),Z5096,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z5666 u100 100),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩⟩,⟨⟨Z329,Z3614,Z6740,Z329⟩,⟨(R Z984 u84 84),Z4651,Z7357,(R Z984 u84 84)⟩,⟨Z1659,Z5236,Z1659,Z1659⟩,⟨(R (R Z2484 u80 80) u128 128),(R (R Z5843 u56 56) u120 120),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨(R u65 Z447 65),Z3873,Z6846,(R u65 Z447 65)⟩,⟨Z1190,(R (R (R Z4795 u56 56) u84 84) u120 120),Z7505,Z1190⟩,⟨Z1966,(R Z5352 u84 84),Z1966,Z1966⟩,⟨(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124),(R Z6112 u80 80),(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u109 (R u93 Z3151 93) 109),Z6410,(R u1 Z37 1)⟩,⟨Z577,(R Z4183 u126 126),Z7059,Z577⟩,⟨Z1395,Z4986,Z7739,Z1395⟩,⟨Z2211,(R (R Z5549 u100 100) u126 126),Z2211,Z2211⟩⟩,⟨⟨(R u1 Z195 1),Z3455,Z6584,(R u1 Z195 1)⟩,⟨Z783,(R Z4414 u126 126),Z7212,Z783⟩,⟨(R u29 Z1501 29),Z5137,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2320 109),(R (R (R Z5713 u56 56) u100 100) u120 120),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z353,Z3653,Z6759,Z353⟩,⟨(R u29 Z1044 29),(R (R (R Z4715 u56 56) u120 120) u126 126),(R Z7409 u80 80),(R u29 Z1044 29)⟩,⟨(R Z1759 u100 100),Z5262,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2513 113),Z5966,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z488,Z3983,Z6887,Z488⟩,⟨Z1212,(R (R Z4834 u56 56) u120 120),(R Z7540 u52 52),Z1212⟩,⟨(R u103 Z2013 103),(R (R (R (R Z5378 u56 56) u84 84) u100 100) u120 120),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2785 u126 126),Z6156,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u64 (R u60 Z3276 60) 64),Z6460,(R u65 Z69 65)⟩,⟨Z600,Z4227,Z7088,Z600⟩,⟨Z1419,(R (R Z5043 u56 56) u120 120),Z7779,Z1419⟩,⟨Z2236,(R Z5596 u126 126),Z2236,Z2236⟩⟩,⟨⟨Z273,Z3500,(R Z6632 u52 52),Z273⟩,⟨Z799,Z4487,Z7267,Z799⟩,⟨(R u29 Z1554 29),(R (R Z5174 u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2339 45),(R (R Z5749 u56 56) u120 120),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z369,Z3719,(R Z6786 u80 80),Z369⟩,⟨Z1125,Z4751,(R Z7436 u80 80),Z1125⟩,⟨Z1820,(R Z5296 u126 126),Z1820,Z1820⟩,⟨(R u113 Z2550 113),Z6004,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z507,(R Z4042 u126 126),Z6925,Z507⟩,⟨(R Z1251 u120 120),(R Z4861 u100 100),Z7583,(R Z1251 u120 120)⟩,⟨Z2048,Z5420,Z2048,Z2048⟩,⟨(R u113 Z2933 113),(R Z6212 u52 52),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3341,Z6502,(R u65 Z118 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4278 u84 84),Z7138,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1442,(R (R Z5069 u56 56) u120 120),(R Z7833 u52 52),Z1442⟩,⟨(R u60 Z2252 60),(R (R Z5634 u56 56) u120 120),(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨Z293,Z3563,Z6715,Z293⟩,⟨Z926,(R Z4555 u100 100),Z7309,Z926⟩,⟨(R u93 Z1594 93),(R Z5197 u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2412 109),(R (R (R Z5779 u56 56) u100 100) u120 120),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z392,Z3773,Z6819,Z392⟩,⟨Z1148,Z4772,(R Z7463 u80 80),Z1148⟩,⟨Z1927,(R Z5322 u84 84),Z1927,Z1927⟩,⟨(R u49 Z2591 49),Z6056,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z537,Z4087,Z6952,Z537⟩,⟨Z1329,(R (R Z4900 u56 56) u120 120),Z7649,Z1329⟩,⟨Z2151,(R Z5466 u100 100),Z2151,Z2151⟩,⟨(R u60 Z3005 60),Z6284,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u60 Z3062 60),Z6358,(R u65 Z24 65)⟩,⟨Z564,Z4148,(R Z7010 u52 52),Z564⟩,⟨Z1370,(R (R Z4942 u84 84) u100 100),(R Z7699 u52 52),Z1370⟩,⟨Z2183,Z5520,Z2183,Z2183⟩⟩,⟨⟨Z165,Z3401,Z6552,Z165⟩,⟨Z750,(R Z4362 u126 126),(R Z7193 u80 80),Z750⟩,⟨(R u93 Z1489 93),Z5110,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2298 45),(R (R Z5676 u56 56) u120 120),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u103 Z333 103),Z3633,Z6745,(R u103 Z333 103)⟩,⟨Z990,(R Z4666 u126 126),(R Z7383 u52 52),Z990⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5245 u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2490 49),(R (R Z5853 u56 56) u120 120),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z462,Z3877,Z6854,Z462⟩,⟨Z1196,Z4802,Z7513,Z1196⟩,⟨Z1971,(R (R (R Z5359 u56 56) u84 84) u120 120),Z1971,Z1971⟩,⟨(R u113 Z2720 113),Z6126,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3237,Z6418,(R u1 Z41 1)⟩,⟨Z581,(R Z4192 u84 84),(R Z7069 u80 80),Z581⟩,⟨Z1406,(R (R Z4998 u56 56) u120 120),Z7746,Z1406⟩,⟨Z2217,(R (R Z5568 u56 56) u120 120),Z2217,Z2217⟩⟩,⟨⟨(R u65 Z233 65),Z3462,Z6596,(R u65 Z233 65)⟩,⟨Z787,Z4442,Z7235,Z787⟩,⟨(R u29 Z1506 29),Z5143,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2324 109),Z5720,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z357,Z3674,Z6772,Z357⟩,⟨(R u93 Z1082 93),(R Z4730 u126 126),(R Z7415 u80 80),(R u93 Z1082 93)⟩,⟨Z1763,Z5267,Z1763,Z1763⟩,⟨(R u113 Z2517 113),Z5974,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z495,Z3990,Z6896,Z495⟩,⟨Z1222,Z4843,(R Z7552 u52 52),Z1222⟩,⟨(R u103 Z2021 103),(R (R Z5388 u84 84) u126 126),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2827 103),Z6178,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩⟩,⟨⟨⟨Z88,Z3317,(R Z6470 u52 52),Z88⟩,⟨Z607,(R (R Z4240 u56 56) u120 120),Z7095,Z607⟩,⟨(R u60 Z1423 60),(R (R (R Z5052 u56 56) u120 120) u126 126),(R Z7797 u52 52),(R u60 Z1423 60)⟩,⟨Z2240,(R (R Z5604 u56 56) u120 120),Z2240,Z2240⟩⟩,⟨⟨Z281,Z3506,(R Z6654 u52 52),Z281⟩,⟨(R u113 (R u65 Z866 65) 113),Z4510,(R Z7280 u52 52),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1565 29),(R (R Z5179 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2360 109),(R (R (R Z5757 u56 56) u100 100) u120 120),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z373,Z3735,Z6799,Z373⟩,⟨Z1133,Z4757,(R Z7441 u80 80),Z1133⟩,⟨Z1827,Z5302,Z1827,Z1827⟩,⟨(R u113 Z2554 113),Z6012,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z511,(R Z4058 u84 84),(R Z6934 u80 80),Z511⟩,⟨(R u29 Z1255 29),(R (R Z4866 u100 100) u126 126),(R Z7606 u52 52),(R u29 Z1255 29)⟩,⟨(R u103 Z2058 103),Z5434,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2946,(R Z6234 u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3355,(R Z6512 u52 52),(R u65 Z128 65)⟩,⟨Z692,(R (R (R Z4298 u56 56) u84 84) u120 120),(R Z7146 u52 52),Z692⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5074 u84 84),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2257,(R (R Z5643 u56 56) u120 120),Z2257,Z2257⟩⟩,⟨⟨Z297,Z3572,Z6720,Z297⟩,⟨(R Z931 u84 84),(R (R (R Z4575 u56 56) u100 100) u120 120),(R Z7314 u52 52),(R Z931 u84 84)⟩,⟨(R u64 Z1624 64),(R (R (R Z5204 u56 56) u84 84) u120 120),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R (R Z5785 u56 56) u100 100) u120 120),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R Z401 u80 80),Z3816,Z6824,(R Z401 u80 80)⟩,⟨Z1167,Z4777,(R (R Z7474 u52 52) u80 80),Z1167⟩,⟨Z1936,(R (R Z5330 u84 84) u100 100),Z1936,Z1936⟩,⟨(R u113 Z2605 113),Z6066,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z543,(R (R Z4106 u56 56) u120 120),Z6961,Z543⟩,⟨Z1336,Z4907,(R Z7661 u52 52),Z1336⟩,⟨Z2159,Z5475,Z2159,Z2159⟩,⟨Z3037,(R Z6304 u80 80),Z3037,Z3037⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36569 ok36569)
