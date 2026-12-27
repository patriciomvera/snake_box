import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s26353 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17047249040) (lf 57349) (lf 57349)) (node (lf 990878240020267148) (lf 7822230229749414133804) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1663171) (lf 138003205521478) (lf 1663171) (lf 1663171)) (node (lf 1108016365787996326) (lf 1098975073886666784) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 9731907719) (lf 15033958563) (lf 9731907719) (lf 9731907719)) (node (lf 12416491657) (lf 123159665180758) (lf 12416491657) (lf 12416491657)) (node (lf 14966988943) (lf 6493992579054663139336) (lf 14966988943) (lf 14966988943)) (node (lf 139104664576181) (lf 9076843010646034153510) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 79724190736521) (lf 954862086713409588) (lf 79724190736521) (lf 79724190736521)) (node (lf 106114751783085) (lf 1130531059214909452) (lf 106114751783085) (lf 106114751783085)) (node (lf 48934106603545) (lf 936825693676290060) (lf 48934106603545) (lf 48934106603545)) (node (lf 3547567) (lf 9076861052532334362712) (lf 3547567) (lf 3547567))) (node (node (lf 118207768879251) (lf 1135017067461279768) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288719541) (lf 114359611818016) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827031) (lf 936830091722801172) (lf 1827031) (lf 1827031)) (lf 3506487))) (node (node (node (lf 1597579) (lf 783715955829489692) (lf 1597579) (lf 1597579)) (node (lf 1297054836638056472) (lf 1008905284254859310) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 7047028807) (lf 1062968269717995608) (lf 7047028807) (lf 7047028807)) (node (lf 139104127639725) (lf 1044953867785797664) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 2885804043) (lf 17047716035) (lf 2885804043) (lf 2885804043)) (node (lf 11611234443) (lf 139653010849876) (lf 11611234443) (lf 11611234443)) (node (lf 14027399313) (lf 8560081958509419560968) (lf 14027399313) (lf 14027399313)) (node (lf 1144050111280365782) (lf 8707836077074692112432) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 10134659219) (lf 918844284810657864) (lf 10134659219) (lf 10134659219)) (node (lf 8929043885775664726162) (lf 1071941932995690510) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709622395033) (lf 6493992582353198022670) (lf 123709622395033) (lf 123709622395033)) (lf 3277079)) (node (node (lf 18143619768341) (lf 1135001674566696988) (lf 18143619768341) (lf 18143619768341)) (node (lf 1548459) (lf 1130531060825522212) (lf 1548459) (lf 1548459)) (node (lf 843811) (lf 936831191234117654) (lf 843811) (lf 843811)) (lf 3227975))) (node (node (node (lf 10000343173) (lf 918841536971112478) (lf 10000343173) (lf 10000343173)) (node (lf 12148121765) (lf 7527172400960118521908) (lf 12148121765) (lf 12148121765)) (node (lf 128107668971721) (lf 6051171642093026263048) (lf 128107668971721) (lf 128107668971721)) (node (lf 1144045712696983726) (lf 7674638258362913259556) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 112710479093899) (lf 105563586428956) (lf 112710479093899) (lf 112710479093899)) (node (lf 130304007577765) (lf 792718755695558664) (lf 130304007577765) (lf 130304007577765)) (node (lf 5973385237) (lf 8560226073697495678984) (lf 5973385237) (lf 5973385237)) (node (lf 958569) (lf 8707908139066776682552) (lf 958569) (lf 958569))) (node (node (lf 83418980840616371656237060) (lf 17047715984) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9002839869819446395028) (lf 1062934734143586324) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056413) (lf 9076861011850404134926) (lf 2056413) (lf 2056413)) (lf 3244321)) (node (node (lf 48932092911641) (lf 1144024266984456220) (lf 48932092911641) (lf 48932092911641)) (node (lf 12953559221) (lf 1130538757541249062) (lf 12953559221) (lf 12953559221)) (node (lf 8929278100447367282850) (lf 828744799506333718) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3514795))) (node (node (node (lf 4765048839) (lf 107215270035502) (lf 4765048839) (lf 4765048839)) (node (lf 15503646887) (lf 1008916279908171830) (lf 15503646887) (lf 15503646887)) (node (lf 7315496973) (lf 9076464691784659927048) (lf 7315496973) (lf 7315496973)) (node (lf 7315529777) (lf 8560226089090658467876) (lf 7315529777) (lf 7315529777))) (node (node (lf 7527046286980976582788) (lf 105564660170796) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 91277957943850287122169870) (lf 1098963530357309448) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 65426915254295) (lf 738667307118886924) (lf 65426915254295) (lf 65426915254295)) (node (lf 1139548161054572732) (lf 1071986461069115462) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 6641530511650192507012) (lf 864790094702608408) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 100617327796375) (lf 972862741730230294) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305045) (lf 6493992585651732906004) (lf 15101305045) (lf 15101305045)) (lf 3457325)) (node (node (lf 1269787) (lf 1144014371513876510) (lf 1269787) (lf 1269787)) (node (lf 12953575583) (lf 101165472202808) (lf 12953575583) (lf 12953575583)) (node (lf 1892455) (lf 792723697592205344) (lf 1892455) (lf 1892455)) (lf 107212988088350)))) (node (node (node (node (lf 9518673074317735018500) (lf 878297595049787416) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 18144022421519) (lf 918839888643194924) (lf 18144022421519) (lf 18144022421519)) (node (lf 1459221259950292996) (lf 138004547862598) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 15638241481) (lf 1044936275599491104) (lf 15638241481) (lf 15638241481))) (node (node (lf 84122371432581) (lf 17047249088) (lf 84122371432581) (lf 84122371432581)) (node (lf 15637881009) (lf 17047716032) (lf 15637881009) (lf 15637881009)) (node (lf 130856783577290) (lf 8707601867903835865096) (lf 130856783577290) (lf 130856783577290)) (node (lf 1135041812513980628) (lf 936845484885590064) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 114908697059465) (lf 105565331259446) (lf 114908697059465) (lf 114908697059465)) (node (lf 106114751783057) (lf 1098963530625744908) (lf 106114751783057) (lf 106114751783057)) (node (lf 5973385241) (lf 8707800028486463782924) (lf 5973385241) (lf 5973385241)) (node (lf 3227913) (lf 9076870070726705397868) (lf 3227913) (lf 3227913))) (node (node (lf 118207768879239) (lf 1008922874964770840) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288719513) (lf 129752774836256) (lf 106115288719513) (lf 106115288719513)) (node (lf 1826975) (lf 1098959680724058132) (lf 1826975) (lf 1826975)) (lf 3309881))) (node (node (node (lf 1089541) (lf 900809546141335580) (lf 1089541) (lf 1089541)) (node (lf 303139) (lf 1144014372587618350) (lf 303139) (lf 303139)) (node (lf 44535120453641) (lf 1099005862830047336) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307497500845) (lf 1108013059601661984) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11476787339) (lf 783709907710230552) (lf 11476787339) (lf 11476787339)) (node (lf 8633859947400709554314) (lf 698134917183275016) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 123709085524113) (lf 828737102924939272) (lf 123709085524113) (lf 123709085524113)) (node (lf 1144050110474928310) (lf 9076861030542101807152) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 7748434236364146507923) (lf 139651399680072) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325255864357) (lf 85222083526676) (lf 64325255864357) (lf 64325255864357)) (node (lf 1008925627905540248) (lf 7969732108252646506510) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3375389)) (node (node (lf 31338296188951) (lf 1008905283046899740) (lf 31338296188951) (lf 31338296188951)) (node (lf 1564843) (lf 1107975678689460260) (lf 1564843) (lf 1564843)) (node (lf 1990885) (lf 1107967979624333334) (lf 1990885) (lf 1990885)) (lf 3457357))) (node (node (node (lf 11074183301) (lf 783720904101576748) (lf 11074183301) (lf 11074183301)) (node (lf 15369412773) (lf 1144024268595068980) (lf 15369412773) (lf 15369412773)) (node (lf 127557846040777) (lf 9002650693891923230728) (lf 127557846040777) (lf 127557846040777)) (node (lf 7449976881) (lf 9002803831672416895012) (lf 7449976881) (lf 7449976881))) (node (node (lf 95118293082253) (lf 138548935262236) (lf 95118293082253) (lf 95118293082253)) (node (lf 6936768500368374268044) (lf 1130504670667014152) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119311307530389) (lf 8560262102494514708488) (lf 119311307530389) (lf 119311307530389)) (node (lf 7852597305) (lf 9076861034940148318264) (lf 7852597305) (lf 7852597305))) (node (node (lf 99516339626131) (lf 1008892088638734360) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772698647) (lf 1130538756333289492) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056415) (lf 9002686729286012026900) (lf 2056415) (lf 2056415)) (lf 3260709)) (node (node (lf 101715094462613) (lf 138553498763292) (lf 101715094462613) (lf 101715094462613)) (node (lf 12685058221) (lf 138000521019440) (lf 12685058221) (lf 12685058221)) (node (lf 7047258149) (lf 972859988790263830) (lf 7047258149) (lf 7047258149)) (lf 3277173))) (node (node (node (lf 10134610055) (lf 918833290969448500) (lf 10134610055) (lf 10134610055)) (node (lf 12416508069) (lf 1144031965310795830) (lf 12416508069) (lf 12416508069)) (node (lf 130306960662733) (lf 8559964864919107715080) (lf 130306960662733) (lf 130306960662733)) (node (lf 663601) (lf 9076734923155465437220) (lf 663601) (lf 663601))) (node (node (lf 1215988393071165446) (lf 138550009004076) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 131403384971407) (lf 698136016963354636) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311441748119) (lf 1098955282677235724) (lf 119311441748119) (lf 119311441748119)) (node (lf 1148555360443547838) (lf 9002983999846767853648) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 7822230220957683957892) (lf 864791194214252568) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7010591510958326464662) (lf 1062934734277804054) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832804045) (lf 8560027921910960783380) (lf 14832804045) (lf 14832804045)) (lf 3506479)) (node (node (lf 1302683) (lf 139650862923806) (lf 1302683) (lf 1302683)) (node (lf 17114325175) (lf 1130522266074546232) (lf 17114325175) (lf 17114325175)) (node (lf 7986864231) (lf 972867685371379744) (lf 7986864231) (lf 7986864231)) (lf 107214061830190)))) (node (node (node (node (lf 1335429) (lf 900827138058944536) (lf 1335429) (lf 1335429)) (node (lf 86441664369572064459407374) (lf 7822338316140471222316) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 47833655336967) (lf 138005084799046) (lf 47833655336967) (lf 47833655336967)) (node (lf 15906726059) (lf 114354578571296) (lf 15906726059) (lf 15906726059))) (node (node (lf 13490004101) (lf 139651400097864) (lf 13490004101) (lf 13490004101)) (node (lf 1044936280432230564) (lf 1135024767264014408) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 130856783577230) (lf 747672309632122888) (lf 130856783577230) (lf 130856783577230)) (node (lf 1135041811574325428) (lf 1071953475719970864) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 114910844559501) (lf 139650191720502) (lf 114910844559501) (lf 114910844559501)) (node (lf 12953460881) (lf 747682759824424974) (lf 12953460881) (lf 12953460881)) (node (lf 119311441764553) (lf 9003074034455920082956) (lf 119311441764553) (lf 119311441764553)) (lf 3178765)) (node (node (lf 118209782210711) (lf 1135024764042788888) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416622745) (lf 792723704772952100) (lf 12416622745) (lf 12416622745)) (node (lf 1013431976714764496) (lf 8560262109091584475156) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3350935))) (node (node (node (lf 73733) (lf 138551552606236) (lf 73733) (lf 73733)) (node (lf 1400995) (lf 139653010538542) (lf 1400995) (lf 1400995)) (node (lf 5973352521) (lf 1099008061853302892) (lf 5973352521) (lf 5973352521)) (node (lf 1067481769849749676) (lf 6494001601647080685604) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 42334217805837) (lf 954846693550620696) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926672416781) (lf 698140414741495816) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430150867) (lf 936823494653034504) (lf 14430150867) (lf 14430150867)) (node (lf 7986913369) (lf 1044936275599605816) (lf 7986913369) (lf 7986913369))) (node (node (lf 46732801122323) (lf 123159530569812) (lf 46732801122323) (lf 46732801122323)) (node (lf 93091568025198314593337364) (lf 1130500273425743892) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 778323) (lf 8560081961807954444302) (lf 778323) (lf 778323)) (lf 3490077)) (node (node (lf 48932092846103) (lf 900825489059938332) (lf 48932092846103) (lf 48932092846103)) (node (lf 1466523) (lf 91269867552806) (lf 1466523) (lf 1466523)) (node (lf 1990887) (lf 738672806958759958) (lf 1990887) (lf 1990887)) (lf 3539285))) (node (node (node (lf 1543577607) (lf 900814494413422636) (lf 1543577607) (lf 1543577607)) (node (lf 8412526040113556504708) (lf 138553498959924) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663051) (lf 6493920521460625080328) (lf 1663051) (lf 1663051)) (node (lf 909393) (lf 7969822192339821985828) (lf 909393) (lf 909393))) (node (node (lf 112710479093893) (lf 819742003264143390) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707709976289488437388) (lf 972862740790706184) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1098999269854716114) (lf 9076842994153359736840) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 729145) (lf 1071971067906097222) (lf 729145) (lf 729145))) (node (node (lf 117108525703317) (lf 1134993977716752408) (lf 117108525703317) (lf 117108525703317)) (node (lf 93694038668630720082395158) (lf 747682760361295894) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728667) (lf 828743699054985236) (lf 1728667) (lf 1728667)) (lf 3211559)) (node (node (lf 119309428007063) (lf 1144008873955655710) (lf 119309428007063) (lf 119309428007063)) (node (lf 16980091053) (lf 1044931880975925296) (lf 16980091053) (lf 16980091053)) (node (lf 7852564517) (lf 8707800033984021921814) (lf 7852564517) (lf 7852564517)) (lf 3219847))) (node (node (node (lf 1122313) (lf 139650057658420) (lf 1122313) (lf 1122313)) (node (lf 11879637129) (lf 138551888445512) (lf 11879637129) (lf 11879637129)) (node (lf 990906280989769868) (lf 9076473698983914684424) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16443662515) (lf 9076843009546522525732) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956871) (lf 954858788178526254) (lf 9731956871) (lf 9731956871)) (node (lf 8781505959783715651750) (lf 738675560435449868) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1108007568621101266) (lf 7674584201973245181964) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3187075) (lf 9076861048134287851600) (lf 3187075) (lf 3187075))) (node (node (lf 30238650343447) (lf 1144014371111223320) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651826838) (lf 1130538756467507222) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832738461) (lf 7674638249566820237332) (lf 14832738461) (lf 14832738461)) (lf 3309873)) (node (node (lf 18143888187405) (lf 1144024267118673950) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691389105) (lf 1130533261190987832) (lf 106115691389105) (lf 106115691389105)) (node (lf 7986798631) (lf 91264163037216) (lf 7986798631) (lf 7986798631)) (lf 109962102702152)))) (node (node (node (node (lf 1335431) (lf 139648916717592) (lf 1335431) (lf 1335431)) (node (lf 999903581552459926) (lf 1144030865128063020) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1468229559387742214) (lf 1062963871671484496) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 1941613) (lf 135247849635872) (lf 1941613) (lf 1941613))) (node (node (lf 13490135177) (lf 138552693514324) (lf 13490135177) (lf 13490135177)) (node (lf 1044936280432214152) (lf 139654889799752) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 14027432137) (lf 9002758780282980319240) (lf 14027432137) (lf 14027432137)) (node (lf 140204310421687) (lf 8707800048277673082928) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 936845489248256136) (lf 117660630253654) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12148170899) (lf 936833944174329870) (lf 12148170899) (lf 12148170899)) (node (lf 119311441666201) (lf 675618014128947214) (lf 119311441666201) (lf 119311441666201)) (lf 3162383)) (node (node (lf 7896026202252887867526) (lf 1144001177239928860) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516147) (lf 936838892849070116) (lf 516147) (lf 516147)) (node (lf 123709958062288) (lf 9076843000750429503508) (lf 123709958062288) (lf 123709958062288)) (lf 3293509))) (node (node (node (lf 2483200005) (lf 810737553727979550) (lf 2483200005) (lf 2483200005)) (node (lf 10773132750418740527108) (lf 954868686199095348) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5973286921) (lf 7674476113383164837896) (lf 5973286921) (lf 5973286921)) (node (lf 1957999) (lf 7969741127546529169444) (lf 1957999) (lf 1957999))) (node (node (lf 86321394720907) (lf 711654512695427100) (lf 86321394720907) (lf 86321394720907)) (node (lf 97318390292621) (lf 1130493675550572552) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134419) (lf 1071931485487415304) (lf 14430134419) (lf 14430134419)) (node (lf 974905) (lf 8707800052675719594040) (lf 974905) (lf 974905))) (node (node (lf 46732801187861) (lf 138552827576406) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322458773) (lf 936833944576983060) (lf 134702322458773) (lf 134702322458773)) (node (lf 104576584825608356753915930) (lf 1062927584633339918) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3440927)) (node (node (lf 31337759285257) (lf 7527172387765978988572) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227824150015983770) (lf 1044926383417786406) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925315) (lf 747680006213517334) (lf 1925315) (lf 1925315)) (lf 3490135))) (node (node (node (lf 2617368583) (lf 138550009159724) (lf 2617368583) (lf 2617368583)) (node (lf 10847144912192639614982) (lf 963875885588070454) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1679437) (lf 8559955857719852957704) (lf 1679437) (lf 1679437)) (node (lf 7315726417) (lf 1044925280483328036) (lf 7315726417) (lf 7315726417))) (node (node (lf 7526974222789667537028) (lf 123155906691102) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 61026184060943) (lf 1062934733338279944) (lf 61026184060943) (lf 61026184060943)) (node (lf 1098999269854716052) (lf 9003083039456151584776) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 2056435) (lf 1062968266563715142) (lf 2056435) (lf 2056435))) (node (node (lf 99516339626117) (lf 1135001674298261528) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015777091735) (lf 1130500273559961622) (lf 105015777091735) (lf 105015777091735)) (node (lf 1810525) (lf 1062930883167911956) (lf 1810525) (lf 1810525)) (lf 3326247)) (node (node (lf 119309428007049) (lf 1135006072747491358) (lf 119309428007049) (lf 119309428007049)) (node (lf 4228309023) (lf 1098975076504469552) (lf 4228309023) (lf 4228309023)) (node (lf 15638241445) (lf 9076843001849941131286) (lf 15638241445) (lf 15638241445)) (lf 107212585435160))) (node (node (node (lf 1188989884648439812) (lf 139651064447030) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 15637733513) (lf 139651668508748) (lf 15637733513) (lf 15637733513)) (node (lf 1062970472298815628) (lf 1044909887320227848) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 2007157) (lf 1044926379994955814) (lf 2007157) (lf 2007157))) (node (node (lf 10671480967) (lf 139649654849582) (lf 10671480967) (lf 10671480967)) (node (lf 1450033) (lf 1130504670935449612) (lf 1450033) (lf 1450033)) (node (lf 1108007568621101206) (lf 7969786150348663422988) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3293443) (lf 8781695132953935151192) (lf 3293443) (lf 3293443))) (node (node (lf 47832447049751) (lf 138551351246872) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825655861) (lf 101165472088096) (lf 3825655861) (lf 3825655861)) (node (lf 15101321431) (lf 828743699994705940) (lf 15101321431) (lf 15101321431)) (lf 3522869)) (node (node (lf 85837127663780156267462668) (lf 138553498779678) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 106115624304824) (lf 1130538758749208632) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638257831) (lf 96761721258016) (lf 15638257831) (lf 15638257831)) (lf 15033983120))))) (node (node (node (node (node (lf 155653) (lf 878287699444989976) (lf 155653) (lf 155653)) (node (lf 990895282651873428) (lf 1135006073687015468) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1728707) (lf 127553751547974) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 1107982273275625504) (lf 1908841) (lf 1908841))) (node (node (lf 110510650499207) (lf 15033983168) (lf 110510650499207) (lf 110510650499207)) (node (lf 15637880997) (lf 138552827969622) (lf 15637880997) (lf 15637880997)) (node (lf 16040730767) (lf 738665110377365512) (lf 16040730767) (lf 16040730767)) (node (lf 139104664461525) (lf 9076861025044543668262) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 97316511015053) (lf 123157383086132) (lf 97316511015053) (lf 97316511015053)) (node (lf 97318524526737) (lf 1062934733606715404) (lf 97318524526737) (lf 97318524526737)) (node (lf 5973401673) (lf 972854491232124940) (lf 5973401673) (lf 5973401673)) (node (lf 3383707) (lf 9003074085033454960744) (lf 3383707) (lf 3383707))) (node (node (lf 100615985504407) (lf 1144024266716020760) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416639157) (lf 118757658394656) (lf 12416639157) (lf 12416639157)) (node (lf 17114587351) (lf 972858889278636052) (lf 17114587351) (lf 17114587351)) (lf 3178809))) (node (node (node (lf 1335443) (lf 878297595318222876) (lf 1335443) (lf 1335443)) (node (lf 1297054836638056472) (lf 1135006073821233198) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 4899528713) (lf 1062977065811017832) (lf 4899528713) (lf 4899528713)) (node (lf 130307900154029) (lf 1098997064119549984) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9597722763) (lf 702645114417414168) (lf 9597722763) (lf 9597722763)) (node (lf 15772000427) (lf 139653010866262) (lf 15772000427) (lf 15772000427)) (node (lf 15101206673) (lf 8707655911099364409352) (lf 15101206673) (lf 15101206673)) (node (lf 1144050111280365750) (lf 8707908134668730171440) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 14161191059) (lf 963880281084444744) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 1130534357884059662) (lf 1482805) (lf 1482805)) (node (lf 1008925627905638600) (lf 6789140487533087719438) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3375385)) (node (node (lf 13745439023113) (lf 1144008873821437980) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548443) (lf 1062939682415673380) (lf 1548443) (lf 1548443)) (node (lf 13060808272824844976162) (lf 972859988789952534) (lf 13060808272824844976162) (lf 13060808272824844976162)) (lf 3293511))) (node (node (node (lf 11074084997) (lf 138549405138974) (lf 11074084997) (lf 11074084997)) (node (lf 11611185285) (lf 7822320306140008218676) (lf 11611185285) (lf 11611185285)) (node (lf 119311039013001) (lf 639585918575034376) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449976937) (lf 7969786163542802956324) (lf 7449976937) (lf 7449976937))) (node (node (lf 86321394720901) (lf 900805697045331996) (lf 86321394720901) (lf 86321394720901)) (node (lf 103915728511117) (lf 792708309462679560) (lf 103915728511117) (lf 103915728511117)) (node (lf 7852433429) (lf 8707800026287440527368) (lf 7852433429) (lf 7852433429)) (node (lf 958553) (lf 9076843020541638803512) (lf 958553) (lf 958553))) (node (node (lf 86321931657363) (lf 6346382606463792283672) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002857884217955877012) (lf 1130533258775068692) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810587) (lf 675621312663830548) (lf 1810587) (lf 1810587)) (lf 3178789)) (node (node (lf 48932092846089) (lf 1135019266753003548) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953559213) (lf 828759098861748272) (lf 12953559213) (lf 12953559213)) (node (lf 1876069) (lf 7969822184643240591382) (lf 1876069) (lf 1876069)) (lf 3162467))) (node (node (node (lf 9597689991) (lf 900827139535339566) (lf 9597689991) (lf 9597689991)) (node (lf 100617059360903) (lf 1135017069474545718) (lf 100617059360903) (lf 100617059360903)) (node (lf 100344827939109294114947084) (lf 6124994647185017716744) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 860241) (lf 8707800041680603316260) (lf 860241) (lf 860241))) (node (node (lf 1171471) (lf 900814493138354220) (lf 1171471) (lf 1171471)) (node (lf 97318524510351) (lf 1130537656016338952) (lf 97318524510351) (lf 97318524510351)) (node (lf 65426780905495) (lf 76970511826956) (lf 65426780905495) (lf 65426780905495)) (node (lf 1139548160517701820) (lf 1099008059235991622) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 7822122132367603810436) (lf 7379508360984463310872) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135801968418967) (lf 1130522263792844822) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101305037) (lf 6789140490831622602772) (lf 15101305037) (lf 15101305037)) (lf 3506477)) (node (node (lf 237595) (lf 900825489194156062) (lf 237595) (lf 237595)) (node (lf 17114341567) (lf 138001057890360) (lf 17114341567) (lf 17114341567)) (node (lf 7449944167) (lf 828752495148040224) (lf 7449944167) (lf 7449944167)) (lf 94568939913260)))) (node (node (node (node (lf 1106053) (lf 810737553325326360) (lf 1106053) (lf 1106053)) (node (lf 34636831121423) (lf 123158188621868) (lf 34636831121423) (lf 34636831121423)) (node (lf 1459221260487163908) (lf 130852286480454) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 128108541542600) (lf 1062950674377408544) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9731907717) (lf 918844280247222307) (lf 9731907717) (lf 9731907717)) (node (lf 15637815433) (lf 1135019269705793608) (lf 15637815433) (lf 15637815433)) (node (lf 122059750981774) (lf 8781388844198808289288) (lf 122059750981774) (lf 122059750981774)) (node (lf 1135041812513980596) (lf 972874282441424944) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 114910844559503) (lf 900819990696493110) (lf 114910844559503) (lf 114910844559503)) (node (lf 12953460909) (lf 698140415144149006) (lf 12953460909) (lf 12953460909)) (node (lf 5973286937) (lf 8560262104693537964044) (lf 5973286937) (lf 5973286937)) (node (lf 3260681) (lf 9076897092324469669996) (lf 3260681) (lf 3260681))) (node (node (lf 118209782161559) (lf 1135023664531144728) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639129) (lf 130852286480416) (lf 12416639129) (lf 12416639129)) (node (lf 17114587295) (lf 1107966880113016852) (lf 17114587295) (lf 17114587295)) (lf 3359035))) (node (node (node (lf 872488965) (lf 900827138327379996) (lf 872488965) (lf 872488965)) (node (lf 319523) (lf 123158188638254) (lf 319523) (lf 319523)) (node (lf 57730333745223) (lf 1108013062084804712) (lf 57730333745223) (lf 57730333745223)) (node (lf 139104127393965) (lf 1108015258624950304) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13624270987) (lf 810731505474502680) (lf 13624270987) (lf 13624270987)) (node (lf 1417261) (lf 698136016694919176) (lf 1417261) (lf 1417261)) (node (lf 1008921229187940496) (lf 7674674271766769500168) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 9372058511608756486326) (lf 9076870037741356564528) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1220629) (lf 123158993698892) (lf 1220629) (lf 1220629)) (node (lf 64325255864341) (lf 81372115107860) (lf 64325255864341) (lf 64325255864341)) (node (lf 1008925627771322520) (lf 8560027918612425900046) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3391773)) (node (node (lf 48930482233367) (lf 1135006072613273628) (lf 48930482233367) (lf 48930482233367)) (node (lf 1564827) (lf 792724804284579878) (lf 1564827) (lf 1564827)) (node (lf 1876163) (lf 6125057705276382412822) (lf 1876163) (lf 1876163)) (lf 3375445))) (node (node (node (lf 738671712145571973) (lf 878297596391964716) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 15369281669) (lf 1135019268363616308) (lf 15369281669) (lf 15369281669)) (node (lf 118761216090248) (lf 9076437670186895654920) (lf 118761216090248) (lf 118761216090248)) (node (lf 909417) (lf 9076590807967389319204) (lf 909417) (lf 909417))) (node (node (lf 112710479126669) (lf 139648446890012) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709976289488486564) (lf 85221278531592) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 134705007239381) (lf 8707836055084459556872) (lf 134705007239381) (lf 134705007239381)) (node (lf 7852466233) (lf 972891874627551302) (lf 7852466233) (lf 7852466233))) (node (node (lf 117108525670547) (lf 1134992878205108248) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424767508519) (lf 85222217744406) (lf 65424767508519) (lf 65424767508519)) (node (lf 1826971) (lf 9076473705580984451092) (lf 1826971) (lf 1826971)) (lf 3309861)) (node (node (lf 119307280507029) (lf 139653010391068) (lf 119307280507029) (lf 119307280507029)) (node (lf 12685058205) (lf 936845489918836784) (lf 12685058205) (lf 12685058205)) (node (lf 893029) (lf 1044917583901933590) (lf 893029) (lf 893029)) (lf 3252619))) (node (node (node (lf 11208351879) (lf 123157383241780) (lf 11208351879) (lf 11208351879)) (node (lf 11208532105) (lf 138553498976310) (lf 11208532105) (lf 11208532105)) (node (lf 121510062301325) (lf 8707538817509052563464) (lf 121510062301325) (lf 121510062301325)) (node (lf 7986913395) (lf 8560262117887677497380) (lf 7986913395) (lf 7986913395))) (node (node (lf 1215997189164187654) (lf 139649520631852) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 131404458746023) (lf 698139315498287116) (lf 131404458746023) (lf 131404458746023)) (node (lf 135804653084887) (lf 1107962482066194444) (lf 135804653084887) (lf 135804653084887)) (node (lf 1148555359906676926) (lf 8707908152260916215888) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 7822230220957885309060) (lf 7379517368183718068248) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076653869361651925158) (lf 1130534358420930582) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980353237) (lf 8707601874500905631764) (lf 16980353237) (lf 16980353237)) (lf 3178801)) (node (node (lf 1269907) (lf 7896107270340352737310) (lf 1269907) (lf 1269907)) (node (lf 12819226783) (lf 1044936279022436408) (lf 12819226783) (lf 12819226783)) (node (lf 7449927751) (lf 1044925280483049504) (lf 7449927751) (lf 7449927751)) (lf 98966986424372)))) (node (node (node (node (lf 1597573) (lf 918841536568459288) (lf 1597573) (lf 1597573)) (node (lf 105014031999119) (lf 1135019267826745388) (lf 105014031999119) (lf 105014031999119)) (node (lf 1468220762355195910) (lf 135250333057094) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 16040943819) (lf 118753161953312) (lf 16040943819) (lf 16040943819))) (node (node (lf 10268844169) (lf 123158994116684) (lf 10268844169) (lf 10268844169)) (node (lf 1044931881714614408) (lf 1144031966518755400) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 130856783528078) (lf 7674593206973476683784) (lf 130856783528078) (lf 130856783528078)) (node (lf 2023543) (lf 1098975073886847024) (lf 2023543) (lf 2023543))) (node (node (lf 114910844559497) (lf 109964048859208) (lf 114910844559497) (lf 114910844559497)) (node (lf 864788446912544912) (lf 792718756098211854) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 119311441764505) (lf 9076861010750892507148) (lf 119311441764505) (lf 119311441764505)) (lf 3195149)) (node (node (lf 6715326495144419672198) (lf 138553498730520) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953526425) (lf 828752501791981604) (lf 12953526425) (lf 12953526425)) (node (lf 1013431976714764496) (lf 9002983966861419020308) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3547567))) (node (node (node (lf 1409392645) (lf 139648916750364) (lf 1409392645) (lf 1409392645)) (node (lf 1466531) (lf 864791196093300788) (lf 1466531) (lf 1466531)) (node (lf 7047094345) (lf 1108015261108060268) (lf 7047094345) (lf 7047094345)) (node (lf 1135037413930401964) (lf 6789149506826970382372) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 9887652997285959254020) (lf 123155504037912) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 59926403915789) (lf 1130485978969063432) (lf 59926403915789) (lf 59926403915789)) (node (lf 16309199059) (lf 972852292208869384) (lf 16309199059) (lf 16309199059)) (node (lf 7986913337) (lf 1062950674377523256) (lf 7986913337) (lf 7986913337))) (node (node (lf 29139004497941) (lf 138552693358676) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973625493) (lf 1130504671472320532) (lf 101716973625493) (lf 101716973625493)) (node (lf 1007711) (lf 936826793187917838) (lf 1007711) (lf 1007711)) (lf 3522845)) (node (node (lf 18143619751945) (lf 954868684588482588) (lf 18143619751945) (lf 18143619751945)) (node (lf 2056371) (lf 137999849930790) (lf 2056371) (lf 2056371)) (node (lf 1892547) (lf 7674584207470803320854) (lf 1892547) (lf 1892547)) (lf 3359063))) (node (node (node (lf 2617319431) (lf 900827139401121836) (lf 2617319431) (lf 2617319431)) (node (lf 1368103) (lf 139653010587700) (lf 1368103) (lf 1368103)) (node (lf 1679563) (lf 6789068426640514777096) (lf 1679563) (lf 1679563)) (node (lf 909361) (lf 8560118002699601379364) (lf 909361) (lf 909361))) (node (node (lf 112711552835717) (lf 105563720646686) (lf 112711552835717) (lf 112711552835717)) (node (lf 1433647) (lf 1130522262853320712) (lf 1433647) (lf 1433647)) (node (lf 990910679573217428) (lf 8781713103371979554824) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 7047159865) (lf 1098992666072973382) (lf 7047159865) (lf 7047159865))) (node (node (lf 99516071190661) (lf 7379472332187444281368) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407855654) (lf 1130494776001740822) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2056395) (lf 81368558338068) (lf 2056395) (lf 2056395)) (lf 3227943)) (node (node (lf 101715094446217) (lf 1008901984646184990) (lf 101715094446217) (lf 101715094446217)) (node (lf 16980091037) (lf 1130531061630828592) (lf 16980091037) (lf 16980091037)) (node (lf 827429) (lf 9076734915458884042774) (lf 827429) (lf 827429)) (lf 3416479))) (node (node (node (lf 40133852209159) (lf 107215270101046) (lf 40133852209159) (lf 40133852209159)) (node (lf 15637815463) (lf 139651400073288) (lf 15637815463) (lf 15637815463)) (node (lf 1062963875027697804) (lf 792708304429383688) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16577880275) (lf 9076861023945032040484) (lf 16577880275) (lf 16577880275))) (node (node (lf 10671497359) (lf 963865987433283630) (lf 10671497359) (lf 10671497359)) (node (lf 8781442908838841073806) (lf 747682759690207244) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 999917878962176150) (lf 7969732107153134878732) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3195139) (lf 9003083079038570184784) (lf 3195139) (lf 3195139))) (node (node (lf 47830836387863) (lf 900825488791502872) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653868811560468630) (lf 90170355646496) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353181) (lf 8560081965106489327636) (lf 16980353181) (lf 16980353181)) (lf 3375413)) (node (node (lf 85837127537679366701088780) (lf 1135019266887221278) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 106115557171377) (lf 1071957876786708536) (lf 106115557171377) (lf 106115557171377)) (node (lf 6912794663) (lf 1098969576328445984) (lf 6912794663) (lf 6912794663)) (lf 109964250185800)))) (node (node (node (node (lf 1597575) (lf 139651064201240) (lf 1597575) (lf 1597575)) (node (lf 999903581552459918) (lf 1008923975818592300) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1646665) (lf 1130538760359821392) (lf 1646665) (lf 1646665)) (node (lf 7315742797) (lf 1044949469739221024) (lf 7315742797) (lf 7315742797))) (node (node (lf 7379382255801213173892) (lf 16913268899) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1400875) (lf 139653010784332) (lf 1400875) (lf 1400875)) (node (lf 15101206733) (lf 6789194527430081380360) (lf 15101206733) (lf 15101206733)) (node (lf 140204310323415) (lf 9002947953457562779696) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 936845489248239752) (lf 15033958544) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 16308936883) (lf 1044920335231418382) (lf 16308936883) (lf 16308936883)) (node (lf 123709622493385) (lf 738668406630514702) (lf 123709622493385) (lf 123709622493385)) (lf 3244303)) (node (node (lf 7896026205551489900678) (lf 864785696924467228) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 94905178124558540946620442) (lf 1130517866685792292) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 123709823844560) (lf 9076861015148939018260) (lf 123709823844560) (lf 123709823844560)) (lf 3342661))) (node (node (node (lf 172037) (lf 107215269904414) (lf 172037) (lf 172037)) (node (lf 10773348923200854310916) (lf 123158188687412) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7047028745) (lf 8707493781512778776584) (lf 7047028745) (lf 7047028745)) (node (lf 17114718443) (lf 8560036937906308562980) (lf 17114718443) (lf 17114718443))) (node (node (lf 95117487743115) (lf 774704907478728732) (lf 95117487743115) (lf 95117487743115)) (node (lf 130304007577771) (lf 747682759421771784) (lf 130304007577771) (lf 130304007577771)) (node (lf 8929188018558074372242) (lf 1098953083654291464) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986815065) (lf 8781587028970692018232) (lf 7986815065) (lf 7986815065))) (node (node (lf 83417800140907063963435012) (lf 139652339204182) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 6936804533563976614036) (lf 1130522263658627092) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1827037) (lf 1098956382189174798) (lf 1827037) (lf 1827037)) (lf 3490079)) (node (node (lf 48929945329673) (lf 7822320292945868685340) (lf 48929945329673) (lf 48929945329673)) (node (lf 4094074925) (lf 1130531060959739942) (lf 4094074925) (lf 4094074925)) (node (lf 1925283) (lf 792716002487304214) (lf 1925283) (lf 1925283)) (lf 3277145))) (node (node (node (lf 4764852231) (lf 138551552737324) (lf 4764852231) (lf 4764852231)) (node (lf 12282355879) (lf 123158188703798) (lf 12282355879) (lf 12282355879)) (node (lf 5436448843) (lf 8707529810309797806088) (lf 5436448843) (lf 5436448843)) (node (lf 7315726385) (lf 1062939679261245476) (lf 7315726385) (lf 7315726385))) (node (node (lf 7527046280383705464964) (lf 139648581107742) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 25841409253391) (lf 1130533257969762312) (lf 25841409253391) (lf 25841409253391)) (node (lf 1761367) (lf 9076870015751124008968) (lf 1761367) (lf 1761367)) (node (lf 2056427) (lf 1108004263508508742) (lf 2056427) (lf 2056427))) (node (node (lf 117108525670533) (lf 7379481339386699038744) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107859607) (lf 1130504671606538262) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241820749) (lf 1098959680723746836) (lf 6241820749) (lf 6241820749)) (lf 3375405)) (node (node (lf 828746454143238280) (lf 864791194616905758) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4228243487) (lf 1130537658700693552) (lf 4228243487) (lf 4228243487)) (node (lf 16443613413) (lf 9076861016248450646038) (lf 16443613413) (lf 16443613413)) (lf 89620667826204))) (node (node (node (lf 9740205143286557491204) (lf 109964250579016) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12416589989) (lf 123159530963028) (lf 12416589989) (lf 12416589989)) (node (lf 16040730827) (lf 1062924286098145288) (lf 16040730827) (lf 16040730827)) (node (lf 7852433461) (lf 1062940778772873254) (lf 7852433461) (lf 7852433461))) (node (node (lf 11745222791) (lf 105565197041716) (lf 11745222791) (lf 11745222791)) (node (lf 3288719405) (lf 85221546967052) (lf 3288719405) (lf 3288719405)) (node (lf 1108007568553951382) (lf 8560081960708442816524) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3350935) (lf 9003056061838852423768) (lf 3350935) (lf 3350935))) (node (node (lf 84023517546404981246148614) (lf 7527172385566955733016) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825655833) (lf 101163324604448) (lf 3825655833) (lf 3825655833)) (node (lf 1843423) (lf 7674674278363839266836) (lf 1843423) (lf 1843423)) (lf 3359031)) (node (node (lf 103914386137229) (lf 139653010407454) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115624304816) (lf 114359611818054) (lf 106115624304816) (lf 106115624304816)) (node (lf 16577847527) (lf 936845484885409824) (lf 16577847527) (lf 16577847527)) (lf 16912769168))))) (node (node (node (node (node (lf 155655) (lf 774708756306296856) (lf 155655) (lf 155655)) (node (lf 990895282651873420) (lf 1144013272941756460) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 5704884297) (lf 138004279394374) (lf 5704884297) (lf 5704884297)) (node (lf 860233) (lf 101159767834656) (lf 860233) (lf 860233))) (node (node (lf 10268778631) (lf 16913006755) (lf 10268778631) (lf 10268778631)) (node (lf 15637717129) (lf 16913268928) (lf 15637717129) (lf 15637717129)) (node (lf 16040681615) (lf 7674584199774221926408) (lf 16040681615) (lf 16040681615)) (node (lf 139104664461493) (lf 7674674293757002055728) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 114908697059469) (lf 138550545874996) (lf 114908697059469) (lf 114908697059469)) (node (lf 12953460911) (lf 1062926486128656396) (lf 12953460911) (lf 12953460911)) (node (lf 48934106505241) (lf 1044912086343794700) (lf 48934106505241) (lf 48934106505241)) (node (lf 3178761) (lf 9076861061328427384936) (lf 3178761) (lf 3178761))) (node (node (lf 118208171548823) (lf 1008918476918194200) (lf 118208171548823) (lf 118208171548823)) (node (lf 101717107974297) (lf 127553751547936) (lf 101717107974297) (lf 101717107974297)) (node (lf 14967038111) (lf 1044916484390305812) (lf 14967038111) (lf 14967038111)) (lf 3211577))) (node (node (node (lf 1597587) (lf 810737553593761820) (lf 1597587) (lf 1597587)) (node (lf 158331889238040) (lf 7896026214343152943150) (lf 158331889238040) (lf 158331889238040)) (node (lf 48933703852103) (lf 1071984265065775208) (lf 48933703852103) (lf 48933703852103)) (node (lf 139104127590605) (lf 1108004263508508704) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11476770955) (lf 711652313672171544) (lf 11476770955) (lf 11476770955)) (node (lf 11745452171) (lf 17047716064) (lf 11745452171) (lf 11745452171)) (node (lf 123709085556937) (lf 8781442887394336833544) (lf 123709085556937) (lf 123709085556937)) (node (lf 1144050111280234678) (lf 9076843016143592292400) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 12013723795) (lf 123158725263432) (lf 12013723795) (lf 12013723795)) (node (lf 29140480991253) (lf 698140415546802196) (lf 29140480991253) (lf 29140480991253)) (node (lf 1008925627905638552) (lf 738668408912248846) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3408153)) (node (node (lf 31337759301653) (lf 864790094971043868) (lf 31337759301653) (lf 31337759301653)) (node (lf 2056381) (lf 1071946881670430756) (lf 2056381) (lf 2056381)) (node (lf 1892581) (lf 1044917583901622294) (lf 1892581) (lf 1892581)) (lf 3342663))) (node (node (node (lf 10000375941) (lf 138551552622622) (lf 10000375941) (lf 10000375941)) (node (lf 15369347237) (lf 7896107282434980642868) (lf 15369347237) (lf 15369347237)) (node (lf 128107132035209) (lf 7969633025762309292040) (lf 128107132035209) (lf 128107132035209)) (node (lf 909421) (lf 8560081973902582349860) (lf 909421) (lf 909421))) (node (node (lf 95117487743109) (lf 954848892573876252) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304007577741) (lf 1130500272620437512) (lf 130304007577741) (lf 130304007577741)) (node (lf 102762974726248130400632852) (lf 8781587002582412951560) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958521) (lf 8781713129760258621496) (lf 958521) (lf 958521))) (node (node (lf 99516071190675) (lf 864776900562878488) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424645268) (lf 1071941933398343700) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1827027) (lf 8559964871516177481748) (lf 1827027) (lf 1827027)) (lf 3195173)) (node (node (lf 84628054252200188107210772) (lf 1135023664799580188) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12953559197) (lf 1130504673351368752) (lf 12953559197) (lf 12953559197)) (node (lf 7315726437) (lf 8560117995003019984918) (lf 7315726437) (lf 7315726437)) (lf 3285391))) (node (node (node (lf 10134560903) (lf 918841538044854318) (lf 10134560903) (lf 10134560903)) (node (lf 8486322024707295297670) (lf 1144024268729286710) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130306155323595) (lf 6789077433839769534472) (lf 130306155323595) (lf 130306155323595)) (node (lf 860209) (lf 8781587017975575740452) (lf 860209) (lf 860209))) (node (node (lf 25840603750411) (lf 918828891647868972) (lf 25840603750411) (lf 25840603750411)) (node (lf 131403519221903) (lf 1107970729612066824) (lf 131403519221903) (lf 131403519221903)) (node (lf 103367511432038939215151126) (lf 972854491231813644) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9335178535360133824700) (lf 1108015258624950342) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 7822230220957885309074) (lf 1008905282778464280) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 105015642742935) (lf 1044920335768289302) (lf 105015642742935) (lf 105015642742935)) (node (lf 16980386013) (lf 738671707447132180) (lf 16980386013) (lf 16980386013)) (lf 3359023)) (node (node (lf 253979) (lf 123158188507166) (lf 253979) (lf 253979)) (node (lf 12819292335) (lf 936849887965347896) (lf 12819292335) (lf 12819292335)) (node (lf 7047274567) (lf 90164651393056) (lf 7047274567) (lf 7047274567)) (lf 107213927612460)))) (node (node (node (node (lf 1138821) (lf 107215269855256) (lf 1138821) (lf 1138821)) (node (lf 86440483642843358226989070) (lf 7527172396562072010796) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1459221260487196676) (lf 138004682096710) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 16040960235) (lf 1098979471933243424) (lf 16040960235) (lf 16040960235))) (node (node (lf 110510650499205) (lf 918844288233209928) (lf 110510650499205) (lf 110510650499205)) (node (lf 15637880969) (lf 1135023667752370248) (lf 15637880969) (lf 15637880969)) (node (lf 130855844003982) (lf 9002749773083725561864) (lf 130855844003982) (lf 130855844003982)) (node (lf 1135041812513849524) (lf 1044931877553094704) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 97316510998665) (lf 123157517303862) (lf 97316510998665) (lf 97316510998665)) (node (lf 11879686289) (lf 85221680873486) (lf 11879686289) (lf 11879686289)) (node (lf 12691760790363645214744) (lf 8707836057283482812428) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3293449)) (node (node (lf 118208171532435) (lf 1144030863785885720) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953526453) (lf 138005084799008) (lf 12953526453) (lf 12953526453)) (node (lf 123710025179345) (lf 8560226080294565445652) (lf 123710025179345) (lf 123710025179345)) (lf 3391803))) (node (node (node (lf 1409359877) (lf 918841536836894748) (lf 1409359877) (lf 1409359877)) (node (lf 1351843) (lf 1135017068937674798) (lf 1351843) (lf 1351843)) (node (lf 48933166964745) (lf 1130538761970434152) (lf 48933166964745) (lf 48933166964745)) (node (lf 1135037413930598604) (lf 1108016358136594464) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1155085) (lf 105563317993496) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 1130481580922486792) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 8560117987306438590472) (lf 1728595) (lf 1728595)) (node (lf 974965) (lf 936849882932101176) (lf 974965) (lf 974965))) (node (node (lf 29138736029715) (lf 138552156487756) (lf 29138736029715) (lf 29138736029715)) (node (lf 64324987297813) (lf 738675560972320788) (lf 64324987297813) (lf 64324987297813)) (node (lf 778333) (lf 9002749776382260445198) (lf 778333) (lf 778333)) (lf 3440925)) (node (node (lf 31337759301641) (lf 1144013271868014620) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056383) (lf 1130500274633703462) (lf 2056383) (lf 2056383)) (node (lf 1876131) (lf 6493992586751244533782) (lf 1876131) (lf 1876131)) (lf 3391829))) (node (node (node (lf 1105927) (lf 810742501865848876) (lf 1105927) (lf 1105927)) (node (lf 99517413499013) (lf 1008922876843819060) (lf 99517413499013) (lf 99517413499013)) (node (lf 127557309112456) (lf 6051198663690790535176) (lf 127557309112456) (lf 127557309112456)) (node (lf 7449944145) (lf 828752496087728164) (lf 7449944145) (lf 7449944145))) (node (node (lf 112711552868493) (lf 774706006990356510) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707655931444491223180) (lf 137997836664840) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510599237781) (lf 8781623031379431981064) (lf 121510599237781) (lf 121510599237781)) (node (lf 860249) (lf 1044949469739221062) (lf 860249) (lf 860249))) (node (node (lf 86321931657349) (lf 7379409281792660979736) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424767508503) (lf 82471626735638) (lf 65424767508503) (lf 65424767508503)) (node (lf 1728715) (lf 738671705165398036) (lf 1728715) (lf 1728715)) (lf 3326245)) (node (node (lf 101715094462601) (lf 139654889439260) (lf 101715094462601) (lf 101715094462601)) (node (lf 16980091061) (lf 972874286937866288) (lf 16980091061) (lf 16980091061)) (node (lf 7315693605) (lf 1107967979624644630) (lf 7315693605) (lf 7315693605)) (lf 3449251))) (node (node (node (lf 11208417415) (lf 123158390014004) (lf 11208417415) (lf 11208417415)) (node (lf 15637733541) (lf 139653010604086) (lf 15637733541) (lf 15637733541)) (node (lf 130306155323533) (lf 8781325793804024987656) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577896691) (lf 8707836070477622345764) (lf 16577896691) (lf 16577896691))) (node (node (lf 1215997190170861574) (lf 105564794388526) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 131403384938639) (lf 698140415009931276) (lf 131403384938639) (lf 131403384938639)) (node (lf 122610110881943) (lf 6789140486433576091660) (lf 122610110881943) (lf 122610110881943)) (node (lf 9408965512754617893054) (lf 9076843033735778336848) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1237015) (lf 7896026202248525037592) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 1130537656955863062) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832803997) (lf 6789194534027151147028) (lf 14832803997) (lf 14832803997)) (lf 3211569)) (node (node (lf 1269899) (lf 1008916278297559070) (lf 1269899) (lf 1269899)) (node (lf 17114325167) (lf 1130531062167699512) (lf 17114325167) (lf 17114325167)) (node (lf 7449927719) (lf 1098968476816801824) (lf 7449927719) (lf 7449927719)) (lf 12886237328)))) (node (node (node (node (lf 1138823) (lf 138549405089816) (lf 1138823) (lf 1138823)) (node (lf 855771350710796430) (lf 1008922876306948140) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1468229558448218118) (lf 138005219033158) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 16040943787) (lf 127550328717344) (lf 16040943787) (lf 16040943787))) (node (node (lf 110511187435657) (lf 138552156905548) (lf 110511187435657) (lf 110511187435657)) (node (lf 1044936279761125512) (lf 138553499123784) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1712209) (lf 7969741112153366380552) (lf 1712209) (lf 1712209)) (node (lf 7986667575) (lf 1107982273275805744) (lf 7986667575) (lf 7986667575))) (node (node (lf 792713258540826760) (lf 112163072114764) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 3691421747) (lf 1130504671069667342) (lf 3691421747) (lf 3691421747)) (node (lf 123709622509769) (lf 6051198666989325418510) (lf 123709622509769) (lf 123709622509769)) (lf 3244301)) (node (node (lf 7895918115861830975622) (lf 139653010358296) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 864792845495992472) (lf 90170355925028) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 123709958095064) (lf 8707908119275567382548) (lf 123709958095064) (lf 123709958095064)) (lf 3178821))) (node (node (node (lf 2483134469) (lf 774708756708950046) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 1008906384169156660) (lf 1351717) (lf 1351717)) (node (lf 5436416009) (lf 1130538762238869612) (lf 5436416009) (lf 5436416009)) (node (lf 9298226494919463764140) (lf 747687702794911780) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9887797121270128132100) (lf 138548666826776) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 90673421238059478307651620) (lf 85221278220296) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14295916691) (lf 1044909887320539144) (lf 14295916691) (lf 14295916691)) (node (lf 974953) (lf 1107986671322316856) (lf 974953) (lf 974953))) (node (node (lf 46731190542357) (lf 139652204986452) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702591025317) (lf 85222083837972) (lf 134702591025317) (lf 134702591025317)) (node (lf 680011) (lf 972855590743752718) (lf 680011) (lf 680011)) (lf 3359007)) (node (node (lf 31338296188949) (lf 123158188490780) (lf 31338296188949) (lf 31338296188949)) (node (lf 1400987) (lf 936839992360697894) (lf 1400987) (lf 1400987)) (node (lf 1892515) (lf 7969732112650693017622) (lf 1892515) (lf 1892515)) (lf 3408215))) (node (node (node (lf 4764803079) (lf 918828892922937388) (lf 4764803079) (lf 4764803079)) (node (lf 10846928735012479320070) (lf 139654889635892) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1925323) (lf 666607516339306504) (lf 1925323) (lf 1925323)) (node (lf 7449747505) (lf 936838887815823396) (lf 7449747505) (lf 7449747505))) (node (node (lf 112711552966797) (lf 900806796556959774) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941189316623) (lf 1044920334828765192) (lf 26941189316623) (lf 26941189316623)) (node (lf 1098997070630109332) (lf 9003074032256896827400) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2072827) (lf 1107999865461932102) (lf 2072827) (lf 2072827))) (node (node (lf 117108257235077) (lf 7527046284777389129752) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104730989123407855638) (lf 792718756635082774) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1663131) (lf 936830091722489876) (lf 1663131) (lf 1663131)) (lf 3260711)) (node (node (lf 119307280490633) (lf 7379508364282998194206) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564735) (lf 1062946279485440048) (lf 1564735) (lf 1564735)) (node (lf 15906709733) (lf 8560262110191096102934) (lf 15906709733) (lf 15906709733)) (lf 3383707))) (node (node (node (lf 1188963496369373188) (lf 963877534855512118) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12416508041) (lf 123158994092108) (lf 12416508041) (lf 12416508041)) (node (lf 8707854109071898132620) (lf 74771488571400) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577880243) (lf 8560081975002093977638) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745239183) (lf 123156980432942) (lf 11745239183) (lf 11745239183)) (node (lf 8781505959783715651726) (lf 792718755963994124) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 9076798002144061571222) (lf 8560027917512914272268) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3219847) (lf 9076870055333542608976) (lf 3219847) (lf 3219847))) (node (node (lf 47832447000599) (lf 954868684320047128) (lf 47832447000599) (lf 47832447000599)) (node (lf 1515577) (lf 91269867290656) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 8707655917696434176020) (lf 1826911) (lf 1826911)) (lf 3391797)) (node (node (lf 85837127663781805736280084) (lf 1135023664933797918) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 869299194305118384) (lf 1130534360702631992) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040927463) (lf 1107976775717404704) (lf 16040927463) (lf 16040927463)) (lf 112163273441356)))) (node (node (node (node (lf 1204363) (lf 774708756574732316) (lf 1204363) (lf 1204363)) (node (lf 8191210140077751713934) (lf 139653010522156) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 5436416071) (lf 1044953871208480856) (lf 5436416071) (lf 5436416071)) (node (lf 7315497005) (lf 1062963868517138464) (lf 7315497005) (lf 7315497005))) (node (node (lf 1138699) (lf 17047486627) (lf 1138699) (lf 1138699)) (node (lf 3154485291) (lf 139654889832524) (lf 3154485291) (lf 3154485291)) (node (lf 14027432081) (lf 792708305905909768) (lf 14027432081) (lf 14027432081)) (node (lf 140204310323383) (lf 9076734929752535203888) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1204243) (lf 16913006736) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 1130531059349127182) (lf 12282388627) (lf 12282388627)) (node (lf 123709622493337) (lf 1107963581577822222) (lf 123709622493337) (lf 123709622493337)) (lf 3195157)) (node (node (lf 7896026205551422750854) (lf 7527046286976412385308) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564861) (lf 972867689868099620) (lf 1564861) (lf 1564861)) (node (lf 843877) (lf 792716001010778134) (lf 843877) (lf 843877)) (lf 3162439))) (node (node (node (lf 303109) (lf 900809546275553310) (lf 303109) (lf 303109)) (node (lf 10773348927598900822020) (lf 138551351476276) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57730333810761) (lf 5460875831733246869512) (lf 57730333810761) (lf 57730333810761)) (node (lf 17114718439) (lf 6789194542823244169252) (lf 17114718439) (lf 17114718439))) (node (node (lf 112709673787531) (lf 783712106733486108) (lf 112709673787531) (lf 112709673787531)) (node (lf 130303739125901) (lf 1130494775062216712) (lf 130303739125901) (lf 130303739125901)) (node (lf 1744981) (lf 1107960283043250184) (lf 1744981) (lf 1744981)) (node (lf 7986815033) (lf 8560262128882793775160) (lf 7986815033) (lf 7986815033))) (node (node (lf 83418980840616371656237074) (lf 16913268880) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 9002857885867424759972) (lf 1044920335634071572) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810643) (lf 8560262105793049591822) (lf 1810643) (lf 1810643)) (lf 3178785)) (node (node (lf 31338296188937) (lf 1008916278163341340) (lf 31338296188937) (lf 31338296188937)) (node (lf 4094074909) (lf 1062940781927301158) (lf 4094074909) (lf 4094074909)) (node (lf 1990851) (lf 8560081966206000955414) (lf 1990851) (lf 1990851)) (lf 3359067))) (node (node (node (lf 2617434119) (lf 139649520787500) (lf 2617434119) (lf 2617434119)) (node (lf 11745419399) (lf 138551351492662) (lf 11745419399) (lf 11745419399)) (node (lf 7315529805) (lf 8781316786604770230280) (lf 7315529805) (lf 7315529805)) (node (lf 893009) (lf 1098968476817080356) (lf 893009) (lf 893009))) (node (node (lf 7527046286980976582794) (lf 783720902826508332) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 61026049777679) (lf 1071941932593037320) (lf 61026049777679) (lf 61026049777679)) (node (lf 65426915254343) (lf 6051198665889813790732) (lf 65426915254343) (lf 65426915254343)) (node (lf 1139548161054703836) (lf 1062977062656868422) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 117110136348821) (lf 1008901984243531800) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802102669479) (lf 85222218055702) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241820701) (lf 1107966880112705556) (lf 6241820701) (lf 6241820701)) (lf 3391789)) (node (node (lf 972878684850667656) (lf 1008906382692761630) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953575607) (lf 1107982275759226928) (lf 12953575607) (lf 12953575607)) (node (lf 15906676901) (lf 9076870023447705403414) (lf 15906676901) (lf 15906676901)) (lf 107212853870620))) (node (node (node (lf 1188989885655097350) (lf 112163273834572) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 11879620745) (lf 138552693751892) (lf 11879620745) (lf 11879620745)) (node (lf 14027415695) (lf 1107960283042938888) (lf 14027415695) (lf 14027415695)) (node (lf 13724904574675183108148) (lf 8781587019075087368230) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 11745353871) (lf 900818891184865332) (lf 11745353871) (lf 11745353871)) (node (lf 167129056133164) (lf 936833944040112140) (lf 167129056133164) (lf 167129056133164)) (node (lf 1777753) (lf 828739301948194828) (lf 1777753) (lf 1777753)) (node (lf 3449251) (lf 9076843038133824847960) (lf 3449251) (lf 3449251))) (node (node (lf 87421443301523) (lf 7822320290746845429784) (lf 87421443301523) (lf 87421443301523)) (node (lf 3825639449) (lf 10402447392) (lf 3825639449) (lf 3825639449)) (node (lf 17114603743) (lf 8560117993903508357140) (lf 17114603743) (lf 17114603743)) (lf 3408183)) (node (node (lf 121506572181645) (lf 139654889455646) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115624272048) (lf 138002668585030) (lf 106115624272048) (lf 106115624272048)) (node (lf 16040911015) (lf 1044931877552914464) (lf 16040911015) (lf 16040911015)) (lf 16913031312))))) (node (node (node (node (node (lf 155659) (lf 878296495538143256) (lf 155659) (lf 155659)) (node (lf 1302559) (lf 1008906383632285740) (lf 1302559) (lf 1302559)) (node (lf 1459212463857270788) (lf 129752774836294) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 15638257865) (lf 936849882931986464) (lf 15638257865) (lf 15638257865))) (node (node (lf 13490004103) (lf 16913031360) (lf 13490004103) (lf 13490004103)) (node (lf 12416589961) (lf 17047486656) (lf 12416589961) (lf 12416589961)) (node (lf 16040845455) (lf 7969732104954111623176) (lf 16040845455) (lf 16040845455)) (node (lf 139104664330421) (lf 8781478938181588418608) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 97316511015049) (lf 139650057502772) (lf 97316511015049) (lf 97316511015049)) (node (lf 11879702673) (lf 1071941932861472780) (lf 11879702673) (lf 11879702673)) (node (lf 5973401625) (lf 1062926485121712140) (lf 5973401625) (lf 5973401625)) (node (lf 3211529) (lf 9003083094431732973676) (lf 3211529) (lf 3211529))) (node (node (lf 100615582834823) (lf 1135019266484568088) (lf 100615582834823) (lf 100615582834823)) (node (lf 12953526455) (lf 138004279394336) (lf 12953526455) (lf 12953526455)) (node (lf 2089183) (lf 1062930883168223252) (lf 2089183) (lf 2089183)) (lf 3277113))) (node (node (node (lf 7158066364012550996100) (lf 107215269888028) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 158331889221656) (lf 1135007173332877358) (lf 158331889221656) (lf 158331889221656)) (node (lf 57729796874311) (lf 1130534363923857512) (lf 57729796874311) (lf 57729796874311)) (node (lf 139104127590573) (lf 1099005860212703264) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13624254603) (lf 774702708455473176) (lf 13624254603) (lf 13624254603)) (node (lf 15772016811) (lf 129752774959212) (lf 15772016811) (lf 15772016811)) (node (lf 123709085556881) (lf 9002803816279254106120) (lf 123709085556881) (lf 123709085556881)) (node (lf 1112522164304265398) (lf 9003074054247129382960) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14161207443) (lf 138551888052296) (lf 14161207443) (lf 14161207443)) (node (lf 31339638464533) (lf 1130485979774369812) (lf 31339638464533) (lf 31339638464533)) (node (lf 977398781112287384) (lf 7674584203072756809742) (lf 977398781112287384) (lf 977398781112287384)) (lf 3424537)) (node (node (lf 18143619768329) (lf 7379508363183486566428) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564851) (lf 1098968479434702884) (lf 1564851) (lf 1564851)) (node (lf 1925349) (lf 1062931982679539734) (lf 1925349) (lf 1925349)) (lf 3391821))) (node (node (node (lf 11074117765) (lf 139648916766750) (lf 11074117765) (lf 11074117765)) (node (lf 12148056197) (lf 1135017069340327988) (lf 12148056197) (lf 12148056197)) (node (lf 128107668906121) (lf 8781289765007005958152) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449976913) (lf 8781442902787499622436) (lf 7449976913) (lf 7449976913))) (node (node (lf 112709673787525) (lf 123155772473372) (lf 112709673787525) (lf 112709673787525)) (node (lf 130303739076749) (lf 828747552714588168) (lf 130303739076749) (lf 130303739076749)) (node (lf 134704738771155) (lf 9002947931467330224136) (lf 134704738771155) (lf 134704738771155)) (node (lf 7852597337) (lf 9003074058645175894072) (lf 7852597337) (lf 7852597337))) (node (node (lf 117108257235091) (lf 7379400274593406222360) (lf 117108257235091) (lf 117108257235091)) (node (lf 1499191) (lf 1130537656821645332) (lf 1499191) (lf 1499191)) (node (lf 1827019) (lf 8707538824106122330132) (lf 1827019) (lf 1827019)) (lf 3227941)) (node (node (lf 84122774184073) (lf 1144030864054321180) (lf 84122774184073) (lf 84122774184073)) (node (lf 16980123837) (lf 96767425691696) (lf 16980123837) (lf 16980123837)) (node (lf 860261) (lf 936831191234428950) (lf 860261) (lf 860261)) (lf 3482023))) (node (node (node (lf 11208302727) (lf 139649655005230) (lf 11208302727) (lf 11208302727)) (node (lf 11879637157) (lf 1008923976489680950) (lf 11879637157) (lf 11879637157)) (node (lf 114912724082829) (lf 675614715594063880) (lf 114912724082829) (lf 114912724082829)) (node (lf 7047094321) (lf 9002947946860493013028) (lf 7047094321) (lf 7047094321))) (node (node (lf 9961448981879698046982) (lf 123156846215212) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 131403384971431) (lf 1130538755527983112) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804250415315) (lf 1044912086343483404) (lf 135804250415315) (lf 135804250415315)) (node (lf 1148555360443678942) (lf 8560262142076933308496) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 7822230218758660702340) (lf 1135006072344838168) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135801968320663) (lf 1130531059885998102) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101304989) (lf 7674584206371291693076) (lf 15101304989) (lf 15101304989)) (lf 3457327)) (node (node (lf 1286299) (lf 138551351296030) (lf 1286299) (lf 1286299)) (node (lf 12819292319) (lf 1130517868027969592) (lf 12819292319) (lf 12819292319)) (node (lf 7047274535) (lf 936838887815544864) (lf 7047274535) (lf 7047274535)) (lf 95668451541038)))) (node (node (node (node (lf 1204357) (lf 900809545872900120) (lf 1204357) (lf 1204357)) (node (lf 86441664369572614550798358) (lf 1135017068803457068) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 56630687899719) (lf 134150821412934) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906726091) (lf 1107986671322202144) (lf 15906726091) (lf 15906726091))) (node (node (lf 10268778629) (lf 138551888470088) (lf 10268778629) (lf 10268778629)) (node (lf 828759099600830600) (lf 1144030867007111240) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1071978771065159822) (lf 6494001586253917896712) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1103514964915290292) (lf 1062946276331012144) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 114908697043081) (lf 138550680092726) (lf 114908697043081) (lf 114908697043081)) (node (lf 106114751766673) (lf 738675560569667598) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709622509781) (lf 9076842996352382992396) (lf 123709622509781) (lf 123709622509781)) (lf 3326217)) (node (node (lf 118208171532423) (lf 1008923974476415000) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288703129) (lf 747687708499165220) (lf 106115288703129) (lf 106115288703129)) (node (lf 123709890961617) (lf 8707800032884510294036) (lf 123709890961617) (lf 123709890961617)) (lf 3473723))) (node (node (node (lf 2483101701) (lf 138549405122588) (lf 2483101701) (lf 2483101701)) (node (lf 1368227) (lf 138553498910766) (lf 1368227) (lf 1368227)) (node (lf 57729259986953) (lf 1071986464089030764) (lf 57729259986953) (lf 57729259986953)) (node (lf 1135037413930598572) (lf 1108019656671526944) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 24740957888523) (lf 900803498022076440) (lf 24740957888523) (lf 24740957888523)) (node (lf 59926672416805) (lf 698139315229851656) (lf 59926672416805) (lf 59926672416805)) (node (lf 5839167571) (lf 8707691939896383438856) (lf 5839167571) (lf 5839167571)) (node (lf 7986913385) (lf 972878680487936056) (lf 7986913385) (lf 7986913385))) (node (node (lf 46731190509587) (lf 139651668115532) (lf 46731190509587) (lf 46731190509587)) (node (lf 93091568025198314593337380) (lf 792718756500865044) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 761939) (lf 9076536752677232869390) (lf 761939) (lf 761939)) (lf 3473693)) (node (node (lf 48929945346057) (lf 864791194482688028) (lf 48929945346057) (lf 48929945346057)) (node (lf 1466539) (lf 1130504672680280102) (lf 1466539) (lf 1466539)) (node (lf 1925351) (lf 6789140491931134230550) (lf 1925351) (lf 1925351)) (lf 3424597))) (node (node (node (lf 1006706695) (lf 107215270019116) (lf 1006706695) (lf 1006706695)) (node (lf 125905692565637) (lf 1135023666410192948) (lf 125905692565637) (lf 125905692565637)) (node (lf 127557845983368) (lf 6124985639985762959368) (lf 127557845983368) (lf 127557845983368)) (node (lf 7449944113) (lf 7674674287159932289060) (lf 7449944113) (lf 7449944113))) (node (node (lf 95118293049477) (lf 783713206245113886) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488486540) (lf 936833943771676680) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 134704738771093) (lf 8707908112678497615880) (lf 134704738771093) (lf 134704738771093)) (node (lf 860217) (lf 1062963868517138502) (lf 860217) (lf 860217))) (node (node (lf 99516339658901) (lf 1008893188150378520) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424633159703) (lf 738675561106538518) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056403) (lf 792714901499150356) (lf 2056403) (lf 2056403)) (lf 3162407)) (node (node (lf 119307280507017) (lf 1008900885134540830) (lf 119307280507017) (lf 119307280507017)) (node (lf 12684992669) (lf 1130522265537675312) (lf 12684992669) (lf 12684992669)) (node (lf 958565) (lf 8560226081394077073430) (lf 958565) (lf 958565)) (lf 3187075))) (node (node (node (lf 747680011046158471) (lf 138550546030644) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 12416589991) (lf 123158725656648) (lf 12416589991) (lf 12416589991)) (node (lf 1062970472298815690) (lf 9002686722688942260232) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16443662547) (lf 8781695104366632828964) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731956875) (lf 900815592649981998) (lf 9731956875) (lf 9731956875)) (node (lf 7010555477762724118670) (lf 85221546655756) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 135804250415255) (lf 738667309400621068) (lf 135804250415255) (lf 135804250415255)) (node (lf 3162371) (lf 9003074071839315427408) (lf 3162371) (lf 3162371))) (node (node (lf 47830433718291) (lf 1008906382290108440) (lf 47830433718291) (lf 47830433718291)) (node (lf 9076626847213796245654) (lf 1107970730551590934) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16980353229) (lf 792714902975676436) (lf 16980353229) (lf 16980353229)) (lf 3244337)) (node (node (lf 1286173) (lf 1135017067863932958) (lf 1286173) (lf 1286173)) (node (lf 17114325151) (lf 1062950677531951160) (lf 17114325151) (lf 17114325151)) (node (lf 7986798663) (lf 1107975676205760544) (lf 7986798663) (lf 7986798663)) (lf 13087801488)))) (node (node (node (node (lf 1204359) (lf 138551552573464) (lf 1204359) (lf 1204359)) (node (lf 999886538786652302) (lf 1135023665873322028) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12027736550504451858438) (lf 1044949473161969744) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 9224444023324234301610) (lf 134148203790368) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13490069641) (lf 123159530725460) (lf 13490069641) (lf 13490069641)) (node (lf 1044936280432230536) (lf 139653010751560) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 5436448841) (lf 8707610875103090622472) (lf 5436448841) (lf 5436448841)) (node (lf 140204310421719) (lf 8560226095687728234544) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 936828446616682632) (lf 116561118625876) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12282405043) (lf 85221681184782) (lf 12282405043) (lf 12282405043)) (node (lf 123709622509721) (lf 6051207674188580175886) (lf 123709622509721) (lf 123709622509721)) (lf 3293453)) (node (node (lf 7896026205551489900690) (lf 139654889406488) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 499763) (lf 137999715713060) (lf 499763) (lf 499763)) (node (lf 123709958095056) (lf 9003056024455457079316) (lf 123709958095056) (lf 123709958095056)) (lf 3195205))) (node (node (node (lf 106501) (lf 878296495940796446) (lf 106501) (lf 106501)) (node (lf 55528894341157) (lf 1135007173735530548) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047159881) (lf 1130538762373087342) (lf 7047159881) (lf 7047159881)) (node (lf 1135037413527748780) (lf 7674593222366639472676) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 81000834017453136196747268) (lf 139648178454552) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 90673421238059478307651596) (lf 738675560167014408) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16309215443) (lf 1062924286098456584) (lf 16309215443) (lf 16309215443)) (node (lf 974937) (lf 8560226100085774745656) (lf 974937) (lf 974937))) (node (node (lf 46732801155093) (lf 123159664787542) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702591025301) (lf 137998641971220) (lf 134702591025301) (lf 134702591025301)) (node (lf 1007699) (lf 1044913185855422478) (lf 1007699) (lf 1007699)) (lf 3408159)) (node (node (lf 48930482233365) (lf 138551351279644) (lf 48930482233365) (lf 48930482233365)) (node (lf 2056363) (lf 1130522264866586662) (lf 2056363) (lf 2056363)) (node (lf 1990891) (lf 8560027923010472411158) (lf 1990891) (lf 1990891)) (lf 3424599))) (node (node (node (lf 1543626759) (lf 918841537910636588) (lf 1543626759) (lf 1543626759)) (node (lf 10847144907794593103878) (lf 954868686333313078) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663115) (lf 7674512142180183867400) (lf 1663115) (lf 1663115)) (node (lf 893033) (lf 972867685371658276) (lf 893033) (lf 893033))) (node (node (lf 6346382602072256233604) (lf 963857191340261406) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 61026184060967) (lf 1130531058946473992) (lf 61026184060967) (lf 61026184060967)) (node (lf 1098999269653364884) (lf 9076861008551869251592) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2089211) (lf 1044953867785797702) (lf 2089211) (lf 2089211))) (node (node (lf 117110136316053) (lf 1008900884731887640) (lf 117110136316053) (lf 117110136316053)) (node (lf 101717107957911) (lf 792716006044074006) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956932425629850) (lf 1044916484389994516) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3309863)) (node (node (lf 119309428007061) (lf 1008905283181117470) (lf 119309428007061) (lf 119309428007061)) (node (lf 4228309039) (lf 1071953478740197424) (lf 4228309039) (lf 4228309039)) (node (lf 16443580645) (lf 9076770944255903072278) (lf 16443580645) (lf 16443580645)) (lf 89620399390744))) (node (node (node (lf 9740205143286557491204) (lf 139650191876150) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15637880999) (lf 138552156880972) (lf 15637880999) (lf 15637880999)) (node (lf 1062970472097464460) (lf 936823494652723208) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9224480056519836713138) (lf 936839987327451174) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671480971) (lf 138550143221806) (lf 10671480971) (lf 10671480971)) (node (lf 8781505959783715618958) (lf 828747552983023628) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1108004270019068054) (lf 8707601870102859120652) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3227907) (lf 8707908156658962727000) (lf 3227907) (lf 3227907))) (node (node (lf 47830836371475) (lf 123158188458008) (lf 47830836371475) (lf 47830836371475)) (node (lf 31339772813337) (lf 96767425511456) (lf 31339772813337) (lf 31339772813337)) (node (lf 6376054815) (lf 9002803822876323872788) (lf 6376054815) (lf 6376054815)) (lf 3424565)) (node (node (lf 85837127663781805736280076) (lf 1008923974879068190) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 869299194305118384) (lf 1130537659237564472) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16577798375) (lf 828759092217905184) (lf 16577798375) (lf 16577798375)) (lf 15033720976)))) (node (node (node (node (lf 1335435) (lf 878296495806578716) (lf 1335435) (lf 1335435)) (node (lf 18144022470681) (lf 139654889570348) (lf 18144022470681) (lf 18144022470681)) (node (lf 5973286983) (lf 1130531064315183192) (lf 5973286983) (lf 5973286983)) (node (lf 139104127639757) (lf 1107999865461932064) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1006739467) (lf 17047716003) (lf 1006739467) (lf 1006739467)) (node (lf 11745468587) (lf 1008923978502946900) (lf 11745468587) (lf 11745468587)) (node (lf 15101206729) (lf 7674638242969750470664) (lf 15101206729) (lf 15101206729)) (node (lf 140204310192311) (lf 8560262124484747264048) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1543675923) (lf 17047224464) (lf 1543675923) (lf 1543675923)) (node (lf 16308953267) (lf 1062934733740933134) (lf 16308953267) (lf 16308953267)) (node (lf 119311307448473) (lf 6125057700878335901710) (lf 119311307448473) (lf 119311307448473)) (lf 3277077)) (node (node (lf 1253401) (lf 1008900885000323100) (lf 1253401) (lf 1253401)) (node (lf 1548467) (lf 1044925283906158628) (lf 1548467) (lf 1548467)) (node (lf 942183) (lf 82468069965846) (lf 942183) (lf 942183)) (lf 3211591))) (node (node (node (lf 9463472261) (lf 900827138461597726) (lf 9463472261) (lf 9463472261)) (node (lf 88255274414894044026257412) (lf 139650863104052) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729796874249) (lf 5534662808028219293704) (lf 57729796874249) (lf 57729796874249)) (node (lf 17114718383) (lf 792723699068698660) (lf 17114718383) (lf 17114718383))) (node (node (lf 95118293049483) (lf 810733704497758236) (lf 95118293049483) (lf 95118293049483)) (node (lf 97318390243469) (lf 792708304429342728) (lf 97318390243469) (lf 97318390243469)) (node (lf 7852466261) (lf 7969930263337716285448) (lf 7852466261) (lf 7852466261)) (node (lf 7986683961) (lf 8707836081472738623544) (lf 7986683961) (lf 7986683961))) (node (node (lf 83418980840614172431630340) (lf 17047486608) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857885867424759956) (lf 1130531059751780372) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810635) (lf 9076842997451894620174) (lf 1810635) (lf 1810635)) (lf 3211553)) (node (node (lf 48930482233353) (lf 1135017067729715228) (lf 48930482233353) (lf 48930482233353)) (node (lf 4094009373) (lf 1071947981182058534) (lf 4094009373) (lf 4094009373)) (node (lf 1990819) (lf 9076590800270807924758) (lf 1990819) (lf 1990819)) (lf 3318163))) (node (node (node (lf 4764917767) (lf 139651064365100) (lf 4764917767) (lf 4764917767)) (node (lf 12282290311) (lf 139650863120438) (lf 12282290311) (lf 12282290311)) (node (lf 5436448781) (lf 9002677715489687502856) (lf 5436448781) (lf 5436448781)) (node (lf 892977) (lf 7969930278730879074340) (lf 892977) (lf 892977))) (node (node (lf 7527046286980775231620) (lf 810742500590780460) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 91276186993368266130636814) (lf 1130534357481406472) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 48934106488855) (lf 8707529812508821061644) (lf 48934106488855) (lf 48934106488855)) (node (lf 1139548161054703804) (lf 1108013059601662022) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 117110136283269) (lf 1135002773809905688) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802102669463) (lf 137998776188950) (lf 135802102669463) (lf 135802102669463)) (node (lf 6241755165) (lf 6125057704176870785044) (lf 6241755165) (lf 6241755165)) (lf 3440941)) (node (node (lf 972878684850651272) (lf 1135007172259135518) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953575599) (lf 1130538758212337712) (lf 12953575599) (lf 12953575599)) (node (lf 16443547813) (lf 747687700647411744) (lf 16443547813) (lf 16443547813)) (lf 89620802043934))) (node (node (node (lf 1188989885655097348) (lf 116561320345684) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 15637815461) (lf 139652205379668) (lf 15637815461) (lf 15637815461)) (node (lf 16040845521) (lf 6125057697579801018376) (lf 16040845521) (lf 16040845521)) (node (lf 139104664576213) (lf 8560262118987189125158) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 6420178585566483398790) (lf 918833289694380084) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11879702701) (lf 1044920335097200652) (lf 11879702701) (lf 11879702701)) (node (lf 5973401685) (lf 8707691942095406694412) (lf 5973401685) (lf 5973401685)) (node (lf 3514795) (lf 9003074076237361938520) (lf 3514795) (lf 3514795))) (node (node (lf 100615582834835) (lf 1008916277894905880) (lf 100615582834835) (lf 100615582834835)) (node (lf 1405154423445291032) (lf 16844898336) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 15101321375) (lf 8707691946493453205524) (lf 15101321375) (lf 15101321375)) (lf 3424567)) (node (node (lf 846763051944411276) (lf 7527082324569524437036) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115490054320) (lf 118757658394694) (lf 106115490054320) (lf 106115490054320)) (node (lf 16577781927) (lf 1062946276330831904) (lf 16577781927) (lf 16577781927)) (lf 17046986896))))))
set_option maxRecDepth 524288 in
private def p26353 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x410e72a859d205541062a38596a07f3e5403b503da05e393a81dc01d01bd3eb6115805300ff17c47d6407d8c1a18c2000c07d000201fa80ec03108153d562ea860a84cb398480e8e5504ca393c13b8e370f1300c43b8c5f31f61099602a803100f21c3c3c887a5204601543688e5f006201e438687bf0ee21e2438387d10f2e175411785f91eaa0d1c132827305a6390417e82ab08121164318860d1ccb194c7324f559eaa40a635c8e689eab00c481d9029033e06b40dc8db31ace13bc7aa503b80620d9c6d981ad205140e61448e40a06f03d408c50358e561cda7cacf950f2d40ce0fd8168a06300c425f502f8da2397a816c2091bcd40767318e61203a3952815c0311f6140a63628e6706fe175c3368323203e1a3a813c5ef1f61409611585f304b1407602a803100f21c3c3c887a5203a408e7d38e36a0431b14733501f897a102a80ec2730cbe390280dc03100f13e7611581ad06923e7403e5019837a379a80bc2d504ad405611585f304b2105c1a384db0d4d404e3d18ff904ad404603e900f8e1e40363c887a51f4d402e26f8412a01317bc26e841685870fbc2c5821885730b0c15c83b8a00f1ee43cf50058d82399a7f9cff30eb1400e00580172003133c7ffc33702cd3ff635a8e689ff71a9435385fb1ed13fe63df87569fef1bc43ca44ed8b6e1902274c4ed09d2155a7fac2d704ad12fe2e784bf08153fce3c887a5082913e6195813e89ef13dc2a284f889eb144c25884f49fe313042054fef8352379a0bdc05102f6000c03d4fed834e379a7efc34f1fbd3fae2f784e3082d3fa603d83718f7e1c321b7c36f074e0dc27bbc2291eed3f7e1158fde81cf08ac16a825701ce3f9e3a98fe58f961c6a7f1c00f0016064a7f0c00b03293f7e2f3805d04b11f16115811f034a0d2412c872182f61d541a2c7c50e410d06123815f068a0e7c1a04fdd8ac23f6e2bc85929e8b15ec2cb419b87da3d120cbc19b002e065a348c45309151a3609081608c6f1a442d4868c8c6718dc2d386328ec31f1c3b04fd9853a0b827ebc60d0c813f5605180d69fa70e8c1ce821b8afe086a7e8c0f7004d3f3e1f283689f9b16fc0134fcb824206527e4c3e107f108ee1148035056608ea7e3c12102cd3f1605180fe9f8716042ab46a98146036a352c6a50b621aa27e0c3e107f53c9e0f48f270aad3efe1178fbd8bfe09927ddc53b0a7e12227dcc3a10752166e18583fa8b33166c29d85988eff1f343bf49718d2a25c207ec3eb01f908160f382049f6f028c06c4fb583da079c06c4fb3896619da150c2310542009a7d8c0551f253ebe788839302c13eb61a582589f570f7c1fa4fa980aa00bc7c9479d8e0a1bc6378879d08293e9e2f984149f4b018420b47c980a6018465d467d8ba208fc33e87490f8a1f227d1c1d702c53e861d183b505913e7e11785fd0b813e7612c8f9b8f861c127ccc9050cf624ca7cbc0790e8b1d147cac7d10e0d1dbe3e5876e9f2710547c8c0791f1f1e743e787048f5f1f343d74f8d8c7e03fc2454f8b84523cec11f4f898f9e1e727c3c5430aaa11c27c2c22904753e0e032809a9f03018c2454b25964a2ac40d08aae964b06cc0d38b249eff17d4305466f8db219ba7bec5c7086610227bdc45308e13de62bd85928cdf19bc2ab4f77864e172401c823c9eeb0a7c05480fe9ee71a1c3704f718242058a070c58b07de1baa06ec0dd001a03820c1c3e703053dbe36b85830d3e1ba27b6c1e507b205c41074f6b8d0619fc2e0421983d20862371c6d707c615f437485fb078e1594371860d02d53da62be8f678dae0f8c37546fd89ca1bf439c46f58ade1b8a1ffc4550db6161c31d86eb0752185a0b5c6d50dc21b8c33685db0b8105960b2800f02d50ff61ff839d07f9119e00486f50de5029e053846701b53cb61808f2c8e4f1f343934f6587da1bb27b1c5c904753d8626785249ebf0d9c3a64f5d8cda0d7c3534f5b863e0ee27acc31706d53d5e15583129eab04840cc46ed8dae1bb23c3c7c50f0d3d4e2b4855696471f4438e4b2196462c842ab47998f7e1e627a8c7d10e891d3633686a68df71bec3a647bb8f8a1eea7a7c56308a6126c2384f4d845e09927a5c12503253d2609081928e63159c398415582b6052c0134147828e055401342038ada080a7a3c56909a503f62c481e901fa086a79fc1e71e7d3d1636b85870c7e1baa7a1c3c507f51c563e587149e830f1c1fd4f3d83ce3cf238fc7c50e3d1de633686888e031c043bc47c18daa1b8a3dcc7d10f2d1ece3ea87b28ebb1f4c3ae47b78f821ee237ec6fd0f6d3cde0f38f369e7f15c479ec3c504093cee3cc87bf0e9503562b880d49e731ddc3e6872c9e6f15cc1e982049e6b18343174f2b860a3caa799c5f70c153cc62d286a29e5f17ec3514f2d87860fd2795c39307e93ca6118823307711cae3e9872a9e4f049c10c47758fa61dd2792c4010806155a3f8c7f30fe2009a791c4ff095e1312790c4af09c93c7e1e5814f1e191c0e38187b309c93c7610282010796059a78dc31506a9060e0f4818304313c663a187c38f9e1d3a2d1c6f10f86168a3b3c7c70ecd1d963ea87649e2f04840134f1583d2086a39ac7d50e691cee3e0873a9e270e7c1b54f11871a0f041fa4f0f87920b2a06ac1e701aa1cc61e782048dff1bfc398420383ce05441014f0d83ce080a0efc09903bd) (q (ReplayFast.packedGroup 6 0x1e443d2809d0bca10524b5c6cd01391f4626f84168f8b08ac7fa47978bce405a3c1c6cf01391dae31f8f648e9f1d3480247139cd21ad404e45478992155a27cc05d0f89124620d81ff8bae182a04ece610e263214146809c83bb0824076409d9caa02743898c8500ce38dc2f980651b6601347308e4f20d21d643c887a503ba17dc82141dd9c9e39840ff81dd0836182c730448d891a151c248409d9caa13e404e47198f9e1c6227cce61051a13e2390c1d120b11c6e1a784e30e42409204ed03d1caa398404e871305163212389ce5508460772386c74f0f9e1c1403a44eb8836182a04ec96b1c6e17cc030822b1cc239048108c8509d639942d585ad0baa398c3898d2705aa095c3a8874f0ea61f443e787cb0f2e1dac38d87830e1a359c0908041004e0274075470d8b861c3401d840c8f07187417e47139cc239942ea8e630b5a16ac4b59021190a13ac0e78e371c9e39040ee841b0f06048402090631bce009c0808751013a33c43e880370562118438980b49ccb39040ee841b1cc2182c2fa8e649bcf0184827478392d6408464284eb1c9e077420d8e612052073c2fb84ef0a4e14a42b087830cda19cc26b47838d421c762be859689d725ac8108c851c6e393c720806103ba106c7308db3069241a43a8874f0ea61f443e787cb0f2e1c743c1871b205e170c2eb85d51cce398c2758d6720c6379c69382d5205a03b26f3c1011bce33c40d4803708c20dfc33d840c89d7175c73381a50e1a00ec275502f92d638dc0308e4f1b6641a43ac87910f4a17cc81790439cd240e62718418a05f077420d8f331cc14086038828e8f171f543c5839a92d7398413c84f983ba108c64244eb823e13e20ffc5d7204107760ff8e6103ba0a34275495b87c60fea1f5c94d07d6256a275ce6103fe077464284eb1c6e39542f9896b207201a4693804d202e408e3a787cf0e0a406a80bc22b202d25ae6428db31fda25aa80cd04b082d25ae6428031009a01ec38787910f4a25aa7f7c66d0d412e6625e852692d7013472a84eb20451c362eb904289d709dc0ee43eb87d608520eec1dd1c9e40bc042806700c601946d98e4f088e3fbc71b8e4f1b660d24693896b0516390416a906512b5077672a8c8503ba40f4727804d09d601b471b80312032403a275c0311c9e01346d9870d09d638da386c1ad0e1913ae7278db3035a00c4026800b002e01ac6938de7041201dc383870909d61f443e587970e822e640b181ef044140462ea807c9733413480f432b8656130c09f44eb8bf20134383870f0fa21e443cb87a51fd639a427584db173212f4205859d082913ae38787910f4a104a0eece55009a07740368e37190a067c80841dd9caa13ac0ee4b999ace2e64733900b8b9e130c2054b998bae19b434786890d4e0c5c1e6833a89d736cc0cf8c851c9e01340058017002a13ac0008e370e1e01ac139825f0f221e947f58e691732402c72f4b99990a067c00087090f961d0438387d10f2e349c30380310a32147c353866d0cea399c2e7840b0812130c22c8d671bce0464104822103de03640b48cf1067a02c41e083c911c107760ee8e548e1b01ec7cd906889d717cc7ce41dd83ba01347278db3033e3214018807b0e1a1efc3ab90691c6e01ac69382730e1e1e443d28feb1cd22e646f39067023213ac104821711a941a61a49024a0cf379c6d98b9900d609cc12f8d2702321a9410488d50b16085a831c1d520af010404d44d98d4e0d1c132c06104ca409226ac4d50a7a1362806c06120ad0996806875883ff09946428e61051a07fa10dc57f0b2d07fe72a81ff1c9e09e41458e371c82086c2238e5f0382379a82fc5f300c20dec28388fda04a3fe420b421b833e393c5cc88fd01163fbc82f8db30436379c0da81c11ace397c82681210a563dc42b38f1c91fb067c04d837b06fa010447e890aa0bf01840cf8fef1b66086c6788de7036a07046b38e5f0242417c827d02500fe0d1c8278e68a0bf17cc03087510eb21f443c887970f4a105c26d8527006e407a10dc5f300c208ac0cf8b990202379c69381b503820b546b38e5f04ae04843ac87910f4a105c26d85291f9606641f3821aa0bb03ac7f287a083ff3954831905f03fe36ca379c56d040107fe7278279051638dc82e8cf117321bcc45781c71ace379c0f888c312260f140ff46f39c82393c04580930de6349c4b99067074e0e7410983dd12d63d241bc833b12c5419e6f3897307ea3c441e289470d1a07c46b346f38be6018411582d5013e095c07387510eb2081c3e887910de61e9420b84db1f9606546b3811d0066002247ec8fd12260c5c1e0833aa0cb3f3c1f283af05dd417e72a805f02da393c13c828b1c6e08ac2f9834904b21d643c887a5082e137c72f844720ca242c82f8912a0cb024c4b5905f12e5418e13c8e4f20ba0a2c831809307fa244a831ce411c6e22bc4b981011a4e0b544ad83df07ea41861d082eea0bf0f741b4839f07e94176223902ea0b70d2412c504d899e413282cc4ef06be065a19bc337099e1a3a82bd0091ff201fa807d00f00f54156229848e80ff08ac03f505389b61a922dac5b30b6a009a828c34f1fd640947fccff90f45413e2778198a087130c73342e38bd61052132d04304c90aee17182bb01520aa2826c5cf1ccd412e7c78000a093015420a504780aa4022822c59d1f61) (ReplayFast.packedGroup 6 0x37926dac34904c9337648581791245148e04e8cdd03aa02747ee848d204a38dc6da84d71e8a148a6dac5f503fd36be72184251c7d359614684269ac7401c20b4d158afe085a678c7d311a92e6672684251ca12e5e6da84251b6125ae5ca8b970aad1f566db82091bd51f4e2c48216845736ac1048dde836f36bc1048de2823b117c204403380660472076c0651ec500ce0db80ed006506de0328033001e027466e81cf032a06641f38cf11e2904760328033001e3d8a076c1cf01121f52072c05901d23f943a982591f4e179c72c40338066039404e828b04f20a347198d231c7a393402c841d1ff900ce0728065013a06dc0e7809b1ec6047409087d3006603b413a8e530cce38f2076c4fd013a08ac07686671a551e5e02c87968fe3179c12b40ed9ffe199c71d85f301da3fcc132422b973238fa019c28704e204346918d631c6633b41158059013e00cc726896b1cd11f4e072809d0fa6027420e8ffe8fa70a1c2198e52836f03947f387d3013a109c03290431ec604840db8de304ea40ba0dbcd150fe209d472881b71ac5345672b81b71ac91fc604e84271cc634540dbc1b70fe1410e04989249fcf03943e9809d084e019414382711ca2378c7198e4d04ca24941a3809303321fc409081b71ac503b602c82d504ae3f9c07650219ff23e9a670c45f1ef90396072902119c240f61458279205d398e7318d291c863ff471c502f9a3637946ef8de12053016c7fe4d699ad239a2670d02101ca019404e9029039e026c670902d9bd6199c6f04ce180ca09c40868d1b1ec637946ef8ce100b60474090822b1cd2027c6a6879f0066119a814c0e51bd21b4c6f55021a042073c7fa50258a8a1534245502181ca027480ccde9084a379280ac28b084d357e05c80269a2b398c6b08d151ffa357a809c3e7200b15fc78a443d887a34a2800c5670401379e0758fe704ad109e6f38e57084e39aa7fece690be63dce16a8d698f4a1d6412b4cdd8862107472b40e581ca3dcc66e8d6900ca09e47b18121013a3ff4800500387fa25ca800cfff0cd22e667218d611a42391402d85e5082a1e7c3dc85c700762e642054fff9c7e199c72c4ffd9fba02726b4cd691feb149c29485611e893c762bd86909ad30dd478e4cdd81ca019404d8f63024202741458271021a0c447ee8973036a357c68a8d691aca337402c85e71cd2027c3d087a51fca1d6407482591fe7081c1a381969fdb16241f78f149fbb10cc20e8e589ee7070427e87d3131e140c4bf4f63832a06641f38db38b123c523f8c4fd013a1f4c6f3897e81cb0dd404e81cf012603946d9443d9c8638e416a80591cae17cc12b87570f46107420a40e581ca024c0e78065013a0a2c138843d1a5239ac71c80590bce3d8c12c8347033a162472b848b084e115c3f84f638bce01643ab87a31cae109c20a443d813a1f4c21e8425124910f604e87d31cb210f449240e58126073c1ba809d01ca36ce6d98e431e3a09e43338e6a9e3b390c04e8291091a17d43308f551cd9379e21e84251cb136ce3e989370a062492072c17d023a024c0e381cf013a0a2c13880e51ad210cc3ea40e5813a36cc7358e391a5208ac02c85e7086600ec46a8e571cd23fcc3cf825701ca119a6d9c09d1b6610943ea4db38da639623eac9250fa73de42bd8db28f9f018480a40e780b2039a33ec2290cf91f360f38f1c8f9717ac6f3471b80c21c6a3e3c50b20bd1efe0eb90008f7b014c80b47a980c241423d3c06120d11e4e1148f628f231b547b946e38dc63da20fac1e303e908360f2820c847f08a411f4239845208e211ec229047907de0f181f683f3078c0fc41f383c607ca108c1e50421083e0f2820e84ab08ac12a42578456095a399c7930e651c3e3c8870e8df31efc37c47a38f7e1e8a38bc7bf0e2d1e3e3e387a88eef1f343bb46f78fa61bda3c6c7d30f4d14e63ea85388ef71f543bd47418f961d02377c7cf0ddd14e63de853887371e3c1cd46f78f1a0e6a004c6f700111bbe37780088df31be400446f383ce1bca171c05b05c53ef60eb90029f67143c7ee4fa780c240927b7c42d208d3cb636c8fb28477173411d4e6980c23e9a37ac6d50de9399e1ef8f2c8e63079c398412983d604a233bc6d90ced0aa611882a88dcf1b5c37346e98dae1ba2375c6d70dd508060f3820084a308b412846178db6185a370c6d50dc11b7e36a86de8dbb1b5436e432184660c8225dc4030975085e0f48216843b07a410e421583d20852372c6d50dc91dae2c3876a857708c415d4e6587d23dba070c6d701c1398e02d80611a3d39861d783a906d5397e25884f085a304847ff42cd859a0e841684e55820e03fa727c09f01d53906306862c9c6f14ec6d9c53f091533c62bf8528990b0c8c0b347598f221d625cdc53d09e11e0e1a384db033118462298474813b1e0c30882871c82199404e496b88ce1e7a3d6c45309111846642809d087618423a7c7d30f591846308896b1cbd096611582588e2708ac2f3905a8c230274389861109de3ff2308cdb3190a395438984db1fda1d3a15dc61105751d3e04e85e5190a015480c47138e261e0c678835f0e9e1e0c390835f0d4a162c1f78b9b0dd5379e11582e305ba404a678ce551b6632147f68cf1190a01546b3c03100f51d3e04e85fb0e9d349e036822f06ce3ef23c1c7831c9d33c664280550e1e))) (q (ReplayFast.packedGroup 6 0x39ca4a9c27919e9253602c81b08f0b33d46908d2a8f070774715473f806a0ab47c244739a2a19a475442d180760c9c11e422789b61062112c05d069209620d8c09f087906ae0d58d251ce5015e2588fc28013027c156803500ae08a408f81f1001106ae0d88093044a376c78081ab1de2347c11341ab844a376c11a81b11e023454754810f1a260b3471582ad0356025c3c18952844f3c0421882251bb606c468a8227020235047158209012e2532113c495046a3aa468982cd08e60ab422f8954844b06c4780806505a233b4689810f1c563bc42188d2f1d9207045cc873f0f0a089c11281ef040e36c46cd81c71b5d36c601e85d31fe20c9c3cd86fb047936be3468f4906460d1c1bf4b99807a174c3dc8f511fe2102c11e8d9b097a0c8c5cc8fc69a5f3bc468a8ea90cce345e1468f04844f07041134ced9a2a3aa4168803d0ba606c478082ad1f0a1d1c3a587150f321e0c7f8840b0812366c25e845f038e3dc477881ef021202cc04f8d408f0733b478042d1811606c67808d151d523b946928e73036200a4020803f1b36344c20f84c1055a348a0d8cf011dca107c78081b11dca349473985d305a23c147398d2f0f06048401e8d9b1fe21e6c37d823d064e345a697c2d11e0a39cc1918d2e9acb01842f987c49a5f09e4741803d047a08ac3a1478380ca35943a8879f007a34bc3cd86fb047a2e6413c8e8300c217cc7d38783082d2e660e381cd173135963dc8d2f807a102c25e84c11b36071c0b34b999d920c9c6cd42d19ce634bc1688b989a5f34547548029008200fc6cd8d1309820ab467842d1839a10ac2f28d151d5209d474180610d8e3c2c69784bd09820b446cd4d2f807a1724678840b0f2a1f0c17d82569a4b34947804cf1886e348a0d8cee51bb606c46a08f0119e2015c68a8ea90be63dcc26f841f082d06c66ed8f011a5e06c4678ce8304ea09e467841b181323b941298d151d5206c41468f050c9e3c2433184831de134be7808ddb0da23b241468f051dca13dc215892389be248a696c4df084a105a695c2791d053496140828519e1348e2e98f851e76102a690c5f31dc9347e0d58e2a9a37248c457817311a9345e1468ec8801302cc38a80089a2b0a1c764828b19eb1b3c782496d84e63c120d8c4fd02da13dc26f8e831d920dbc0d8834912d933c65cc8f0499df162410c4ced883e3b92670c71f0e9132163678ec89743192c7844b998da63b2223cc03d081608f425e8c8488e711cc29f8478972f17cc03082d71ad11f4629d84888a8f0bb42fe8f4c899b13342a3442780be1f42072c5ff1ebd00ce01980e5013a09e413884271a5527ae02d82e305b241723eac31f1e591e8615385c08067039413a80330f42378c3ea84470da237a23eacde30d9e37aa3d0c09d01ca00cc13c8271012e02644f586671ca61f543d086b91ce127ae72286cf1c7922962a5855509151f564528db68f430d9c69380fd032d1cf62d7862c814b02941544713878a0f0434641dd80ae0772365c3e11b65184e2b286dc86af0d5c0cc44d980ba1c4a072c03308360394223828b0c0e0a3426c8e330da238e226cc6131a4634a469286cb0d7e34b4697866d09b1184e02c86131cae3ff47214613857240a43688e4c85731b4471e40e58066106c07282b91a5638ec72290291cb1148e2b084d2884f199c69040e58066106c14380e5057238ec7298db51cb1039604e80e50cc634aa115cf891cd1039604e8b97050e00cc0438099012e024420d80e505722e845cf8e591c76394c02d8e690f961cf413287a51cde0d1c1a587590332065c7388257003a049409385fb04550ae6331809c84570b4c71b85890d22155c06d861305720fbc32041b78ac611ba072c2870066026420d81b70d9e393471980e519d906de72c8e3b19ea039602c809f1cd209943d083471fca065c10380e8806706dc291842701ca00cc68b827504e2348c68d81a9200506de0728279013a00cc291842701ca06dc13a8271013a08ac3ea902d0352199c72947d5929a0824816422b9bc208ac71e43eb806e3382115c209173106de6db82710cce36b2072c1b701ca349468f80331a2e109c1468e62836f03940db80330a46109c14683eb0faa27ac1468e33207a08ac5ccc1a9129927ae02d8ffd1b6a38f21f5c28d1c6a38fc72682d5172a36c46f2820903520faa0dbc28b01cb03940db8d2b1a420856333809c836f039401984271a2e347c69282871cc5039621385230066039404e8e51205e08247ff894d0fa627ac0ba82651c76199c71840e5884e148c019809d050e2e5c0db8215021a03924a6c97f1a2a2532072c7d3129a27ac0ba80e51c6606a46ef40e584ca039404f8cee842b08546788f62972f198c6db44278a463fd421348a5835208243e988a48e7b179c2f98e58887b0b546f34427813a109c21e8d29084a3492213c279084d10f621e8d65013910f604e803317322e5c80c8fdd1b5e1cf4212843c8e7b08240d480571c6a08941a482d50e7a1f0c12a4fdda02a0272731cdb51a45148e2918e62842b36c46f28e4d1c6a08241a488d5042a242a678c20919e1398e0498e629ec7378c6da8dde9cc738dc7a289249b570f1478647d580b61f546d54e519b5601646d887d59ffa36b20dbc1b704560d243ea421587ce08523eac7d50456179c02c82590eae1e8c7348db10412) (q (ReplayFast.packedGroup 6 0x3a0e2b289729ce315e428b859492e715ec2ca48af92e639c418788ae9ce325cc1e1895b130525ce0cf821f1ce23a0c75489729ce70f741fd497392e639cc2b38a6e9d530c3c754895b152d3aa6187895b1382032461a4e8392260c2c0cf8e711d06244a571cae3034e2db2741c95b125139ce738897319ae244a738c3c3079e25ce4d88973043e278a737c57f0305398e337868e9caf04cc0fa4e5386860ebc1654e5182ba3c3271ac3df07f5131e26385569c57159c6d54ddf82ea0d526edc3150f1534962bc8d249b730eec2ad80b11b5f04e40fc4d9b8ac216526a0c3931a5f0c441fe411187c6159c1e2820502220fea692c50f0b29344e69e8e210412375266bc0c9040930d62b38f3c92a7159c10248fd87ba0e241fc405d91fa0174030805f18c5017647e8c9100ba319a47ec05100a601546dc45c980a610b42f9807b1f1e105a243c1c71f9501d6027807483fb06e41688745000106ae0348f16814b06ac66b803103fa254c0528ee50356335c2418ef1085223f403c41fd92a6029477281ab19ae120c7788429090a121c47e85c9186a30cc38387050f723d447c48e69082a3a0c2ce822f00d609cc13682771d5239cc764873f005e3e1411e8d1305560c9c0518d9b008a102422c80df03fa3c942ab8123004d345e2f9825692db3e5c39f48fd8356377c66b45c98356335c6ef8ee50356335c01881ab19ae3c1421785e51a2d151e03585468737172401787070e0a3d443e18793047a1fc41dd829d07351e1e0178f971c651d9e2c282188737179c02987f104b20c54170c3d705c21d9c1cd47538be63ea225fd03f097d19c6023811a8c2b136c1a388fc88e70c8c11e41ef8b6e1a3a052c1ab19ae11cc6a0804f006201e43828f89014a07bc74144918f161d6c15b43658646075c0b242eb805a10e47f84239864e08e2110c42300f107be7348ee4814b38d478280a51a5d072e2e8832d00ea1d1411e40a5814a06ac66b8d41009e0884739802f1a4a1c1c38487b91ea21d046958f0b05d6376c0d6836506460c9c2e98d9b03de072c0b242eb8356335c3c38e351e0a06ac66b896d1d520884739802f1a82013c69287071ea234ac78585d70f7202944a985fd06ca0c9c6cd81210c16106c1758d1308f3174c39f42eb808a0b9e2e98478846f161478a42219c6a09b478240a59c6a3c140d58cd71a82013c0528f0b1a5e06ac66b80311a4a1c1c7a88d2b1b5d02960cf8e351e0a35041368e7306ca06ac66b80311a82013c4b68ea9033e254c2fe8e351e0a124403b87071ea209b473985d30e7e344c71a8f051ca60c8c0d58cd700623504027819f12a617f471a8f05092201dc38487410e0e3d443dc840b081212f422c82211e023fc46cd804504da39cc7c282ab014a40ec0b442219c6a3c142eb896d12a617f40d5860b04da11047398f850556029408c80dc83df06ac66b8031097a133c3a9840a814b02946ed819f1a82072e0f78e2b04120882052c19f1c6a3c140d58cd71a8225b475489530bfa013c61a8c3300da09dc76480a51e9a09b416982eb05ce39cc01780750e0e1c243dc8f510ede34ac785836506460c9c6cd81cb02423c0417e8237055a344c21c840b097a38ec1dc86710641029671a8f05033e35040528daf06cb06ac66b804f005e01d43838f510ba608f2052c36106ca06ac66b896d1d5238d4782819f1a82254c0278c35186639441dc82e704da39cc01780750e0e3d442e981ab19ae00bc4a986151f0a1cfc15580a51a2539460d58cd71c6a3c1413b8ec9033e35040278e51006201d438387b91cae366c1938dae9caf06ac66b803103963c0421c840b1ca7174c6d74e519c6a3c140d58cd71a8225b4754804f097a0c8c0bf81ab19ae09dc764819f006201d43838f5104da39cc19385d31b361cfc6898e3b808a40ca71acee50bca06ac66b842f205538ce2e4873e990b1854154496d990a25b26f5c5871bd532161378c849bd70fa43744de78b6e169c3474de58056378e02780789bbf0154772413f827e08f26dbc371000136ce22c84089743068c03d495392a62e8478245e38bc63ec2354c5d308123e1422c82ab0d51254e0d58cd71dca108c7848ee512a63aa46d98b971d0536ce7848ee50bd606ac66b826d1f5239ca6d7c26d1ce534be13b8ec88f8b17b43e24d2b86523452692c1ab19ae01e42118ee488e711cc7724d2188b2347e2e984089a2f06ac7c98cd69a2b174411e411d8ba6047267ac5eb19c300ac7d8413f99c204fa676c4c11a45254e1448ec912a609cc74181ab19ae014c13f8e73005e3b94239900e973308ac38249538356335c3c3c1bd1c551e162b287c08f0701e47cd82568ea710e478044738356108c66b41ab83563b2468b8d150cca3aa21bfc1cf1f0507761ee8f10835706ac2398ef08357345475489531d061e140d5806500c6376c6a0822505aa1d4c7f287828357345475489531d0606ac67a84470f0a077425190631b361b141428f0b1ce6175c2e9860b05a217d43a18ee51e121f0c03087c483bb345475489531d0606ac67a84470f0a0dfc6a0805905aa405c3a987571fca1e8c0ee852909b6106477241dd8356073c71581dd1bb50dfe68a8ea912a63a0c0d58cf5088e1e14084848320c63b947848d9b00c20b5c12b87550eae1e1c3d1841909b614a40cf81cf1bb60d241bf8327050a) (ReplayFast.packedGroup 6 0x255428f84d29403130c1968a008edb3d443b6485386b63f8a301c47507460ed416786030c92214a42fc0530f8921560f681e9212d214e8468ba50b9a2c1c11d874b0f322c1c014855503ce150c23b8461133a1024206884b15ba01040478b45026a2552425c4231815180e23a83a3076a0b3c2aa81e70a86012423b8649160e2d1423082b1133a07c45c5447583d607b423a884b045a180c013885310aa0ac484e48558a86155423b83b503ce0eac5818c2f10aa0bc45de82d710ca02c4411485584da193c611485387460ed4167884b03da07ac11680270b5609441d58f11109d212e23a83a3076a0b3c0f5854b075607b4429909f211a212c178822f004e1bac42f484ba11a07ac0f68849214221546178ba305ae00d45de822f1096009a850cb03213b1924583508da13a4234581509f8aaa150c23b509d855a0ac45d14b2196420b6416a8bbe964315542a585430aa22c4416b8b20a11f07b40f4908e90a70e8c1da82cf0aaa150c5ea885315e9423e24e80fe88eb0e8c1da82cf0aaa150c23a8bd515ea180c429c47717220acc42a460395ea2f542aa81eb0a8607b4116802708ee11842e58037178e1fd4301888d0812025c3cd8ac10e1e423a301c42108462f441428ac088eb0e8c1da82cf0aaa150c429860308ea427c23b909d15e62ba457d80591ffa10842118aff050a2aa284fc3ab07460ed4167885308ea0bbc30185550a86427c158847710a9427e5798ae915e20b541578848a13b0ac442ac46110a911d630183a3076a0b3c2aa8543090611d4241909f05624272378c41b0de1427e241866115f9427684d885490af3e6c03c485583d607b442a8857004d426e22e846115f9180e1d183b5059e214c0f581ed0c06009c1d183b5059e2ef41168ba316060ab42aa854308f211dc3a188550f86117c60c8c070be6018484d460387460ed41678853177a2c0c2aa854308ee301c01b85f300c2180c5d182ad0ba6215c7c2845f0e8630643e1909ba02e120c58f4603977a301c2f980370b5609443018c23050a2b6484cc4231f61180e5de8c0700c217cc210860321321e8c20a509980c217cc0f681e90eae1e5c12b8667163e0b4c60c9097821203fa301cc070842180c5de8061006e2b6414b8333066a01e45a08c310e0e42563dc900a90a707ac0f6822f004e197c5818c07006e214c5d1826b04da2b646119093887642462f28fb090a700dc156884b90a6308c2e98037180e09e456c84231095214e3f28c0708421e4c429874b012e0dc456c908f80aa01e2425c05512d921260f581ed10962124013508d855e2bc23c8c56b079a1e420fbc0b103ed422e2ed84d0815715b405580a30aae0e9410250899e6e011482e418f831a063c01344f789ee13ec258852aa0e30ce48385087854a0bd2842c40108dd420e34086850b8142061f385850322086283fc5b10b4a1a3a83ec585030a085a83dc585030a086283cccc108463b3283bc4e70aad3f762578501098919ce3398fdd14dd41762b9905ca0eb161c37450738ae60f4c37050258ae64092838c5df04a1053e2b9814ea0df19e4262506d8b02124a17bc63f05e70bdc1d482f29fbb19cc7ee506b8ace165a1b6c69f06d941a62ec8250a0cf159c78f414f829e4172832c0cb1e6d417e2b2871ca0bb0f4c786505b87a63cdc23686f4a0b319ec546505187c640fa827c3151ec541363bd8772856b08d415a5043897204a2339d0430ce62492795c3df1e5519ce8218673209a249c785c3c70aca1b847c9904b0a2e3c2a826d0431251412e1e388fc8b27126c2c95047878e1f02821cd410ce540fe1e0838f07f140ce17d829d0c3a02c415b436d83160db27afc51d1ebd270633c86e0937f0f8c1fc48af8dc21f04407c5db03df07bc3184673901e22bc33944ed8b6213b2339c3c503ce26fc2b38c351e1a011481e89290dae0f8c2be871d0b2a1ba40538557099a139c091c1230ce612ea088c56702221c724dfc92513c62a541e285730dc21f047e7903292ff0d6c0368f4890571594754480f907a25fc407821f105320ac41489c10dc626fa408c3c107f1203e407881113061b8c4c0503d8ace3aa2819ca971e7f161c7b3497f92fe087c4de47698e761da2692c5611a4920f641e89ee93db0f141fc49e381963cfa41fc30507f520f64f689e3107a20fc37189f0a05f1864816c29d05f60ada812c3d30f814066229846ea02b0f4c101475f86621ddc3af500f895e13fc27250078af2165a7e7c5db00f92356267852684c7098c7e748af915e27c445789e307c60f0c46a9003861e0fea7ffc38707e93fce18583fc9fcf0e3c1fe4f0987fa0f0c78448af915e3f965378fdd922629c42b28a730afa128c2cb4f3d8aca0f442be83e90f821ba437586211e791ec606287b086070a7c18180f50c7e0fb417a4fc38bf2182a3d8c0bb004d1c0638087b09f53159c4b94f738ace3dca7c9c57d0b293dce3988f0d008a02fc0a180269ec70f642bb81790d2a08441aa877f8efe1ce27afc57d1b35335e1e78cd69e7b17ec0b54e838afa164a399c7330f61335e2b38cd6915f3a0c457830f1e2f0e4c1fe4e83915e0f0c49289270aca1b8447e8e830a2e24a4785cf6907c615f437485fb0e993c2679b8573058a1f02782c24106793c061e183011c693bc625884f29dcb032479b4ec989461662754c4a31e89)))) (q (q (ReplayFast.packedGroup 6 0x6ee0f781bb0d9a2f420f7c1bb17a223fc0dd8bd10c06171c0148bcd15ea15540f3854303de010c020808d17222cbc5e5847107d6117c3cd86fb047a3ddc5e181d906ca04cc04889b886cb02444bd41ef83762f4430185c703de00a45e68ac111ca01e43678bc30e0e3d443dc80290d6a2f74478836500922cbc8058bd90cda0cd434743658052079c5c8804b06ca08f2478c7b90052407a472c055178d07be30180290022004c5e681bb17a202240f681e90b8617742ed8b9117b22394560804b087623c425e814708161e6c38786fb1a562f0c03c805300a207ba478cbd1158210ec5608b9103ce07a414c829303ae25fc0b28b55064608f43a583710002069c5bb48e597b22e441d18543076215440208b2f09ae0d0c261832d01162402301cbcd03d607b447880270b562f345e3860303762f44210808d158201542f285c715ea00dc47284bd1fee102a472cbcd0c0606ec5e8871715ea23945ec8bc7179a10840468ac100aa00dc0f581e700f21c1c3dc900b0d922cbc7d18bc291e3180c0dd8bd111e223fe2108bc691e308b41178293011b07a4221808c91cb2f445e3842115ea1a3c0968443158223943678bc291cb0c8c21085c7006e07ac0f483350f7e2e44597823d0e961ad41b88bdd00021c840d18b548e2f07ac0f685bd1f99180e5e581bb0cc62f420ddcaf50aaa07ac2a181ed0376180c0138bc70e2e2f2c238845f083a22344728bcd088e046c3fa48e589fa152c2a1859111251c5e57a81ed03d606ec3018027006e2f1c2dc85bd05d602242ea83b5074611d45e6841f11ca0b245c886310ba6116420487950f361f0c7c4870f11e22b047b7871717ba2f0c13b87cf175523c60f4844501191c5e02a871691cb2f1c5e6841f006e16f4305844515820154141826d17862eac38b900d0e0a2f743e18f890f9d1c5e0e1807a8c0706ec17580890c062f3423a83a3076a08b416485bb011217542aa85430e2311c4318460395ea08b45c8803507460ed416485bb03760bac04485d51eaa18c422c841b045a2e445e385d30c061e542044603845e2eac03085f303d607a43e18f89084e105c5aa84db033a16d61a38fa685d707ac0f685b4847f16bc31a41bb805202242ea83b5074608fc5e681bb0c1a0bac560804300820b245c88b2f0c62174c2608459081a1e6c37d828d05a22f0a175c1bb0bea02242ea8011002618342e0823f179a10e45e382eb0477015421c87070e0a1ee47c4903120122f643368bdc83df2d544bf8baa837708fc5e6823b158210e401480890baa0ed41d181bb00920b245c885d305d61c1c3dc8f5120621024205823d17b2116425e832303dd0bae5e68001037e2dda0ddc23f179a08ec560843900522cbc0dd80010e0e1ee4175859d21322f1a11dc23f179a150c2a88041165e134c260823b04f22f5c1da83ab17560bc442a8b1305ba022c478423b8082010c11d8af4847f00a457a83b5075608fc2f085f50bf22f5c5d582f1178e426456080430082180c11dcbcb1f0e117c11d460380822cbc0f3885516ee2c4c0f882dd011622f211fc08915ea0ed41d1823f0082012456082c90e22180c5eb451f8836147a388c5d50aaa150c3068f550c621104238423f8112175411f860d1eaa11042238f870096090c318423f81122bd45eb823f00862b04301c475179610d428fccf5178d11d62ea84410c1508fe04485d50096111c305423b97222cbc1d183b101160a345e1833b064e23fa110cfa70eae1e8c20c412d83d202363398b768113022457a8bd508ea172c230808d05662e440218ac1005202cc20487950f361f0c3878049165e010c56081e90002067c0d181b916aa2f0c7f18269068e2eac7d38bc6811b150c2aa847701122bd45ea846108ea0e8c1da82cf011a010c0248ac1025a091c4ff412d965e147c0598a0c811b150c2aa847701122bd45ea846108ea00a41d183b5059e02345608b9108c2172c11d874b0f321024059c423178d02360f3899d00822cbc0f88b76811311d401483a3076a0b3c2aa85430c062c0c23b822115b2010c020908d17462d04044808d016630642228443184630842608cf08167117c4724089980e022458f80b31832117c20e8a0c81670ed41d5810910aa120c17888e3084209e46114089980e010c5d185d3045201045a0802903ce027c02d8b8903e222ec05980890e221c5c4a186ef0e9604b411f4a098ce62e22110c60308ea00a45818221184610ec5048fb1180d28262f28c06844308844aac423180d08861108ba312aa1c147c48c071cd209b45de495580f20154603422188f21d2c1b88c0700aa088205ac09f0169180e50883a3076a0b3c23a860312aa0ac42aa854308c211dc1d183ab07f62822500cb7d08422e124aac5550746150c1d88aa90086010423b908d0cb62bfc5008aeb2136023c146895515ee0cec1be89fe95d717d422281fe94032bac57883a30a860ec42a88b090686135c5004a1194222bec508860308ea428457484230052196c57f805500f21c1c3828f510f86427c1368af30be6405a84fcaf10b9a427a850c0290cb62bfc2418afd0852015403c8fb10e0e16742f98f5115e609b484fd08d1f0a2bc284ec4610876102284bc43f1805284e21c8bfe94230ac41d183b5059e15542a1847708c20e8c2a187c11425147e0f3899d0a86154409c81331422) (q (ReplayFast.packedGroup 6 0x193c5c54849843e22ea416caff08422bea411c0890bb60e8c1da80af0362010c16485430dc218ca3fac7f5084210dc5ff47f5905a300a0d8c1eb03da06c42d585ad004d06c604480af076a07ac1d181ed1116009c2dc81b1050a2c620d8c88d03da07ac4458027011202bc0bb81bb07460eac0d8807d0fea09d413583f7109e21441568b9f084221ea3fac3b503ce0eac17888551642208c42480b110c906c644681ed03d6222c01380af02ee06ec1da83a3059209ac14088631772300c2f980610fea120c0d88b1a8feb15541da854b07561fd2431c3b50756230c17888551642218c210897e9187120c461842117622c5c2f3894c91870e8c1d583f510f522360f681eb1116009c2dc8089015e0ed41d181e915f618c4164828515fe10847cd488b81120ed41d1822d0b762c6243ec3fb118120b620f8c1c8feb0bc442a849282ef02bc0bb822f0fea022447f860d0aaa150c23881bb076a07ac1d181ed04ea09ac164882d10fa009c2d5863090fb02745f283a3076201040458b3906760c9c46f47f5815e05dc0dd87f504f209ac3338b9f1806117c01b82ad0ba63e1420e88379e7610223fac0af02ee06ec13c87f4906b10845fd482d95fa0ab404e417782ee23fa301c83515dd05de0dd81770c0620b441b48518aaa152c2a1855115f60ab44b548378cce300a409cb8f05aa2c3a388c08b11b9180e38883a3076a180c1648177015e06ec04485550a86204c47f882d08e210740f388370122022c420c921118602c4471483783d607b4013883710820ab404b87e29083199c5cf483783d219cc4288835855a2dca416c08907460ed430182c91115204e5798f87083a2e5c58390110feb199c57f471187460ed430182c9011215542a185ab0b721c42301c5550a96122c0bb81ed03d615542a18471045a02bc02180270c0607a43fa8af3083a204c57780970ce5204e2f9806103da07a407f82d31ad11fd60f681eb045a010c013845f083a1fd404b888c8c0702bc1d181e7075607a457d845f105a21045be81f1043e2cd4409887d03a60fd20bbcbfb02ee02bc5c0883503d2180a41acafd015e06ec1da81eb0746079c0f681e905920274156881f8116024c41a8027106e207c10f8806906b079c0f48835103a087c4024b19859218c2301c285012e305c126c4210ce505de5da80af03da07a40bb80ff05a609342f9806104ae1d5c14287a3182e1084734424d8be6018457e81bb013a095c5c9875082ef2ed457e80af03760ed40f583a3075607b41778b1905aa1fa43f3802700860b2404e82ad11b902be0bb824d159e2fec02a803103762bf430180af0aaa152c24490090ee22ed41368ff7013940260bb81bb0c0602bc0448f95883629062ea8f7e937301e438387b9208a1022445cf872021093633481ba825f09b45d840af8aaa07ac0f3854303da2bfc56a8c17180600ac214805508be09341568b9f045a11c422689b911162234057802700922cf40978a0d8e0e01e2097c7b908ce04bc203424d95fe2b5460b8c0308be0154214802b0aaa07ac0f3854303da40245cf822d08e211344dc8a0d111a009c024824d167a2904099813900ee3e54203500980aa10a40158ff7a08a25b2575c43515d53e6e3398aee9f2301e47cd87c48e1b014c38687c495d711e479d811c82ef180c5758aff02ee309460185eb15aa00ac84c4aeb82ee06ec04483b503d60e8c1d581ed0baa2bac164822d1f222aa456e8ff71596090c136802715760bc416b84eb11ca218c8048aaa9fef090c1754f919f223fda588caf3177e2ec44728b109f230e8c1da8aeb059202242ea8f910836090c80fc2eb0c153e461d183b515d60b240bb83ab03d23e44339900904da0bc27c8c17716fa00c402a8f9117162df42f5904895d705dc0448aeb093217541da83ab203e3f0c178507188462df280fc17715d6423c7e6c5550a96124a57bc8ed05f62382575c1ed03d602242ea86310b7216ec013802915d605dc0dd83b507563f3420d84411fee4024178826d04ee2bdc84d901f20e1426e5d28b95211b17ac7d8507180f2000402a81c317fd407e80f8653160d407e3838b939ea211e257bcaf717c22e4c02a85d312d940260f681e9094203fa7fbc54b02ee15542494fcd8112175431885af0c152bae0dd81770ca62b720bbc08902ee3f345754a138846284a578c02f00562bc27e6c5d500fa17d424c860a95d702240bb860303762bfc56a802b15d62e7c2e98b0912da01546014b098846300a575c5dd15d61774584807c9eef01248384b0983d212643b741778112180c0dd83b507460b245848f7715fe0aac2ee8aeb02ed1dbe3398b848b4301547c88f6e82ef300c0158177204e30aa0bbcc0300aa00ac03c81770e120b4c3b782fc82ef00ac02a80790e0a1c647c4870709062c6c7d884131cd2027c07485a11772119c693817716c93e8e1da83ab0c82120c1774f778bea02241d183b5059217740f681eb045a0eac30582830486009c25083f70fdd2c26301808907460ed41648ad516122b441418f558da22b1a678c1e912852c262fa847495d7106c5758f7f15a92bae20d84231efe300a508c43b13d71084565499da12225fe3278c0a87d71c1c3dc83ea92f716dc31a49438ce62ad247fc5550a961222478c4a10ce5239604f89ea8c0719940dd436580aa105a0f7c60d1f3d) (ReplayFast.packedGroup 6 0x2e8c5c4820903d60e8c0f383b1013e00245a081d502c60584267833d0512039c5ea40098412022460c81e703d200240f88bd5022622e2050cc070142308c0f48421141104761da83a303ce07b406c80dd008e0b2a086c423082902d60f381ed01ae127406f40a1980e07a450480a108462b62050c08918320ed41d181e703da0a1414580370596043c01f80d6811302d45d185d3007a12542a1855508de047458f822901122c0c55381e103ce07b41b9810d15b210d4027807906521c1c38482ab0f723d443a080df081608f402283bb16820c9409b81390262119c050811917120be4248820b044504361da83a303ce07b401f810d0596037a1b9c4950a861554237811d163e02d45d1808916060dcc7da82ab007e2b6421a804f0653174c01e8f971f0904760448b03023a2f540818495065201ac5de8c07092a04745ea80891606040c194806315b210a405a875317450ca62aa854b03da07a407f82e50911047605a8ba301122c0c24a83b507460be4165837302022b645c4811d03d607b40f48c07085219cc1948bbd045e01ac0138045089a2d042e981fd04ee2fba194c089160612541da80b507460be4165832906e715540f3854308de0372194c0b517460224581810115b200bc2148770823b079c2a181ed0026421406f40b581122c0c24a85550a86011c05a8bbd023a11bc7da8c0706e604043c48ad8816b02d408ec41d180d02d624a85550a96122c0448b03008e12542a1855508de3ed40f48101171219cc136844c811302b421e8b1f023a180c05a8bbd00d6099c04440b5823a0ca456c843d163e1254056839b184602d413f8088816b014c1298069050602d21cdc32915b200ac02983eb00f104761948ad9005610f455381e117460474611843f0c462ef4029864d00f21e1c1cd462386522b6408e8c23087e10f458f80ad00d602245c4826f17de06f41f58000823b04745d14603865210d456c411d86522b64015843515d604745ea879b04e61c3c5de805300f10ca621e8b1f015a018c194808905ca30bc326828b184510f60718373892a2292194c1ed03d2018c72a8088847310a484b41bb91b2087c46341b197a210bc5e341af88422c5a0bbc50502e62d8205acbbd16d2301c5f78c190be610a47ce40af958202bc55580b515b205dc2418ad90cc22b3a0bbcac10c922b7205ac177006e02bc5558acb00d62aec2f9806915622b0402683b5075617540d78add05e20b5c32a80b5159e17dc305847508362b443e28ff9084d06be30681770bea175401b80af155601a4558806b15762b2c00c801b076a0e8c2a181af05060b24317860b08361ea40b58ae4835f01a4558806b15762b2c56383491f2a09920bbcac10cca2b5205acab115762b2c2a583ab07621544572837309f6138c1a78a24815f2b2c07185550a96122c0578ac102ee0b6456e80b515a22aa404f81af04d209b456386cf15a906be2fe803700da2ac45548ac1009a002c2aa83b50746150c1d882c9156e0ab401a81af155e06c45638299088207fc5208ae1067a2b6423b832908c227fa0d8c1eb03ce075c13b816315aa12f44f58d22835f00d41568229023e1bbc3a18e3304722b5413b8ac682ef00dc057825d006e02bc0368ab101c607a408a8ab50412233a05ac0e3006e045455a80b500da02be0578aba816b13f42a5855103d22ac4279820909be235a057c037158217cc554809f009a10f2048c1af09be172201bc0af006e026404b809103760ed40f583a303ce07b40f480b5004e08b43ef87db0fae0b2410f86030fc502d60bb80af006e110c04c8097083606ec1da83a303ce07a43ec87dd0fc2087c5778b7d170602d4164884901621f9205ac1e70fba07a43f0821f04d60a045ba87c716f100de04480af02ee0ed41d183ab036200dc16482450486188c116828105d61c5c2e083f5016900de0d88089015e05dc0f581ed006e08b42ee804304a2009c1d58f11016b12743f74037836202bc0bb81bb0746079c1d58711006e02d4156849d103e010459681f110f9207e0f4867303760ab4416881f015d20b6057817703760ed41d5885509060bc44288279109d207e0f486730aaa152c2a18551161e207c5ce841f12d5207e0f381e920c60dfc5968b4f03e2082445c40b583d6079c0f681e9103e07ac0f381ed03d21f8c46688bb0fca009c10f808f114d00de0dd80af02ee06c4388886308b20ed41d5803716e60ab423c87470e2a02d4416486388b221265b98837807a174c41b8478905b2c3442a848305e209e4500471195de07a4339882d0e2205dc24e81b0905b02bc1da83ab109220b41784849815e05dc1da83ab09060bbc416c27910591c46057817703760e8c1d5885515d21c4416a8af304ea208e1fa8af68e2307ac0f381ed03d21fa445e88cf0fce087c013808f115106c604480af02ee06ec1da83a303ce07a40d880430082022c04782c9104601f4388886310aa21245838ae905b222a445e821f119d21260f381e910ca0ab44668849114d21960f38ba5161e2cb416c81f11179218e0f487110ce602241d183b5015e06c402182c9104601f404581bb07560bc413c8275105a0fd447082ad10a2213e2108b9e8e2305dc04483a3076a02bc0d880430592208c03e81bb07562bbc5c5871105e209e4427471180862dcc1568855161a0b64388484f970a))) (q (q (ReplayFast.packedGroup 6 0x122c23a8a13001203a430185f90a961554005803701a60bb400985d5091611b403e80c507360aac31c8047008a00a416c832917290b6600480791f621c1c2ce85ef0f723d447c282d91659180e301800b006e011c014800901d20ed40f383ab171e2ec402a84230dde17d406982ef01ea01e4194870705561ee469080dc8ddf2ec421180290c4742345df4603801603a4004825300a6180c50986230dde0b4459087110e0a1f0c3e282570be6302a388c02900f11bbe00580370c1a17d47d1863f01a5188e3018a13001203a42ea80710c46112c7bf460380a6094c00580370052002407486030c4617d406982d30dde1c2460985f10f051c262f98d688ddf002407482530c06188c2fa80110baa004c30685c1001600dc02280290cda014c03c87710e0e2cd484a8c0e8c4700a402980790e0a1f0c7c487c51cd2302a2f6c00b0aaa152c2f64603801615542a583330bdb11d42fa85e385a2124a199c423086a2fea168c3b507560bc401b81ed03d223fc08280fe81a7004400985d50746150c30686410bda18b4069862e83fb174c0fe41b18ba60b42075c0eb115604d445f40eb827204dc45140e981d210ec58480e98362178c5dc8c0301d217cc07540e98362178c5dc805301d200c40388009092201e45cf87070bba0b1c12887b9052e0ccc19a8b3d201630a22f1c1b101d201c400481e703da07a460185e3173e0b1c02380df08da11343b745e380aa12440228b3d0ba60154018800903d201e40fe87070e0a2fac3dc8f511f12102c8058ff1047a12f46148c1d0646176c347866d18563fac5b281d110a512462e9803103ce07b403c83290e0e0aac3dc843f9b66037a1adc32917210b668058ba517522e9c306866d0bb63e7a0d8c0e9036200c41ad82d9212200240f381ed17f611b41b9810501be2c5c15582c7009e2e5403c87450f250d6e16c843f0e0e01e4000805500a6013c0288b1717622d742a38b7d06b606f45f0443f801215540f3854b0a8615440f687b91ea23df422c80df05560b1c24842d98012183400585e305b21164063843f0f72188a2f1c047001615542a585430aa20aac062843f1ea212463c9909112d510fe506839b83da07a402a8053009e2ec458b82ed01fd0b66023804503d20b643838079000201540298051033e2cd45ca8bb116ba171c0fe885317c10b663dc800921222cd48058c0f0bb618c20d8c1b1006226720d8c031036108e68158bc681d700a47d840e9806e03a403580eb092208e45798bb119ea2efa11cc03701d201ac0758491047200c42f38037009a01e438287c30fe20b6416b8fb1178d0b662f38fb1181508e601b804d17a22bfc5dc8c2500563e42075c0e9090600dc074806b047203ac6018aff177200ac3b840eb847200dc0269023047203ac2f2902a81d703a411c80090c1a00dc034806b009a006400d85550a96150c2a88bc715f62ec45ae87871fbe25ac60985dd0bf603ac2e042398472305c2178bfa81d7300c57d8bb116ba2fec015843f00f21c143e18fdf18261b043368c0e81d300dc026801b0012178c2ee839b18062f1c58b8afb013e10ec6f287050f861c643cb8bb100da2d7407480eb05a60b64605860d0bfa3e7c12f860d009a15542a5855109da122c35d86030c5a13ec24e849919b91aee3068019003619361d185430bdb05ac2a583ab0dd10e6e01b804d0bda10bc2f2864d00da33842f2842f15d21e741cd464d885e00dc026909300562bd45748ffd15e5188e2e384088bdb00dc0268bd115fe2c6c015842300f21c143e185ed16ca01b45dc85f30f7917b60048bd116362bfc01b842311ca3094306804d005601e438287191f12027c2f185dd0032006c03883a30a8605b47f5806f185617f47cf85ed05a605ac301c60d0aaa152c320862d0916126434c8697093a337407445ed8846013401580790e0a1c6472745e3806e0134578849100f21c1c7a885e318062f1c42887931729178e5788491212200dc0268af1092201e43838f5117a22e7c23c8afe8923108c21d8c0285c72c3c1718ba4836306c45e38bd10bc62f5a239c5ed0f8a095c16e8b12873700046f2839a887b1264245442796222eaa1f5c8f115690e6e57781a715d90c961928c1686e711b47da41078202041c01b4325883a300a111c5d50c6107861d185430c6618c42ed86e0826315542a58f80811315542a58f81006d002600480891832088c56c8c07088a308c2f284431842106c0f581e902621e547c484270d762da461986d300ca2fbc1af81cd032504c600480891832088c56c84451846110c61081e11746174c01e841b03d6079c2058ff1097a2d04020816303a604c2111c1e1174600f4004841b01123064603822308824244611422383c22e8c2e9803d0012106c11187070f72102c25e87051f123d4460380711842113c8188f6f186230cc2eb866d08e61a3a111cc0700aa07845d1803d0012082e20d807883c3002420d808918320784611844508822b646108c07006201541418bef04da070c03d8b991779078600480891832078456c844318420a0409841e1980e1794004813f883640aa098c6d317dd02862e8832d027d00260f48a090012255456c40098142002c031806700ca2c7c5de8c070be6108420f8c2318420a145b4808918322ef41da83a303ce07b40048b03021e035c14582ca8013) (ReplayFast.packedGroup 6 0xb8a046c0e91f6a00240f681e701ae18a43054089809e07a4044812d011a27ac4a1408d825a02240f480e9011a02cc073867316ee04c40738037001215542a5848b01ea0e6c10a413183d215542a581ed0916041c07f40e7886620d2059c131011b03a40968089016600241da83ab047200dc033806305de06bc0738bc708420232073c06500ce09345d88afb16fa2d742f380e6835f018c0f481af0ce62c32126c067049a28045ba82d5010223ba126c1e9049904b6059804f00122f4456a8c0301d204b411c8b85006e2bfc033806300ca2ee458d8b650be6039e04f820901cd04b6059808903d20c943b74089816615542a5841b025a110c074808917a2300c1ad82d91772122c2aa854b020e0bb424442d986b607b40f4806120522c6c08382d901fd0d6e0338063177240a458d40e9801600fc01b408986b603a4044439b83ce07b41cd40e9810603a401b40898012079c0f6808907370b1c06b435b8112106c074823b042b079c0f680d908b2035c15585c705c60852199c5550a96150c2a8896b171e0ca6030870885c700f42d0423b972200f411d42d180c21f2a074c5550a9603a2096c0b3009e2b540278665158103a6080848a8167013c059844708822b3c3348ac0816700242ea8fc30012290402783b507560bc4074812d00160134059806316420b441718081076a0e8c46e828505910b8e1d183ab05560204146882285a30024096800b009e03a402680b311fe08e608783728167013c00481e703da02bc56e8abb0f8a02cc3a8846d1ea2037c15582c703fb2adc097c03d0ba63e12096c04f001203a401b812d007e17b4059412d8012175480f40e98aaa152c56085e3016b15542a58063092502ce5658acf15ba2aec20e8b96809f002402780e9016617e40fe40b3801203a4027841b1482013c50980b3009e212c09680e903d6079c01884231762014c3e2870d0ea2067c7a89071036606f459a8be10f7e05841418c0f064634545ca404f81660b8c01880b5025a013c01b804d00f21c143e1812f00d62ec43e28483181504be2a580b50a8615542a8800901d202cc171804f15f604b40188037009a01e43838f5108f225ac38287c30472302c239812e809f00240f381ed08da0dcc08280df162e0b1c02782d085c704b405a866917f50b462488b9484730d6c52040b580620154059800903ce07b416880b5047211b41b9810501be0aac16380790e0a3e2419482e2847323fc05ac00901d2175430680b50c5a116411c42ed83da07a4176806b01fd08e602a89b8816b02cc168800901d217d4199839b00aa01e43838f510f7208e42ea855503ce152c0f687711f6216742f780b50916417c21f80090c1a0e8c1d582ab058e3e145c78ba91f3e151c1ae851e816b00240f480b48737015403c87071ea2002430685550a9607a432080f51f62122c2ce80b5816a128415582c70ce63e145b9433383ce07b406c862b01ad08e62fa860d0b7a16fc38b8427148208e4250837285a3002407480370036006416883330c1a17d41ad806b0736109c7d18238884f1834326439b801203a4168833306b61754306862d09063e1a1adc0370baa17d43068555076a152c1d5835b05de190424584990d7618b21adc5550a9609b47d0843d20210cce02a80790e0a3e243e1812d01d20ccc1ad8fb10b3a17ac583896d04da0b8a199c03700d60cca168c00901d229040f4867300aa01e438287c3025a17541688fc306b7109c5908d1685a3015403c87050f8600dc03582d086671dc431142d197161f145ba42398aaa152c1688640825b08e4096423b8012079c0f680d901ae116415582c71722174c2d04239978e108c0748031047217dc1ad4239866603a4018823b178e108c2aa854b073608e42448019003600242ea83a30a8618342e0816b0cda18b43178bd908b20aac16385cf172216862048f3b1f0908e61cd8031047602cc5e3842300aa15542a5871700f21c143e18f890f9e2eac24581ed03d602cc1178027178e108c07485a117ae17ac11c45a187460eac2a181ed03d20bb413b80ff1d52147e1fb888287372f1c211803106b7409c5ee433381d200c411d8bcb00122f1c21180550baa15541da83a30a8600dc57a84710036006403c851f08be1c1c3828bd70f721f0c30685f5202210242e082c90b9e0a0c1368bd917862eac336807f17b90b4607d848a847700240598bc70846015407481e703da04b4220823b08da037c15582c706b508ee5e68031178e01542a58551006e01e42d0870504762f743e18f890bee1f3c5d5825f00da13cc353412d978e108c09641fd8baa13aa059c1fd016607f45e3800b006e01140fe8b2f008e2e44014800901d201543778bc304ee2eac16885f501a60b66169870885a32eac5eb82d10f962c4a0fec00b006e011c022802901d2002430182d906660e6c13b81fd00aa1c4438c81b900f61bbc3828f8905c51c660058037008a00a48468b448e2342345f946ef836206e47f4874a83fb2cd45ca81fd17c10e6e0f3800b006e011416c800901d2180c199839b0dde15542a581e9091211b406e82ab008e00a41d183ab0e2219cc24f83fb12351c465c18b2919da2dca377c5550a960414244439b801203a430182d90aaa152c24485f908e90cce2fc8a1308ea0cca16cc0e90c0617e40058037001215542a580d305da)) (q (ReplayFast.packedGroup 6 0x2a464248558a122a7a429c57303ce40943e3860d01c121463368f310d11213e34a8dde897312e42ab42df8e6a1d9410682df02da094c1b447398e72212e39381c48f0b15dc280878490930a4414c80671e990ade2d082b6906b0f8c408482d9f8a002c7ea482388a6124240fc5890305204e3cb8f3e8fe31a5425784ff02f213923f4c3db13f51f9e2c58f248ec317d43b047e5897213ca3f1c695095e088e2bb82228f9f0a7c17f82ca8f2f18ec3cb42638aba098a3e5cfc500163eda131c13503e9061e0c382628f8f1b540bb80e10b1617ec2fe47a5826a3f723d0c013004a058a3cec5870dd61ba431d84268f2f18f4841479387921a1431386de8f0f0e9c1fc4785895e088a3c1c42119611dc618b83688edf08640348f148ed701940c947618bee1bb23acc58109111d3601f809a8e8317dc3514719801a03fa38bc4bb0aad188e27686228e231dec394470d80ca0662384c5fb09da1a8a37ec37b12ed1bbe0348f748d8f0c2c78846bb80ce3efa33bc5011e4119360b883548c531a7c37646238bf61aaa30bc3a90dd9180e22a863b0c2d17f6792816a8bdb1a4c3b5414182a60cea09ec1d10431000e0a08003027913ae11984ea8bc71b6c15183b881f303e47e845d1833628aa2d0c7610e5d164e2c581828aa3161c37541598292056401344918ad211ba1dac3af07420ed4248454b931e05e44a7454784323c9c0cc451f92de299c0b989dc86370c6c33b44eb8632009a213c69d084d121e78684870409124679487a10771121e02280da88e716a42d286a6887f1004244443d8b0e1b9a154c0a90551109e34c85c0849b15b412642eb87960baa212c1790aee083a1f5c3cb1e19072e01c81ca81a7108406940ab83ce02aa027c5d1009d043602a810c86db0fa41b6439b877a395a1b9c3c91e090d5e092835686cb016480b435d877e07da1adc57b04710cfe01e8d1e8667018468b4325878e26fa176c065090d0bae2b68e5085cf15947c940e589de0392171c3e12009080e1e2820281cf177407342d9878e1e12137c3e120f507de2af81f6849b3c3410280a302a9055e1e681570d0e0cfa11dc3cf1ee508e62b1859284471bf4107421587520e7418682ca83fb15dc0b9820e83f716240d7c0f31e2905de2c583ef0dd104c61d7839f04820b2a096c06b1f7d042e24d8596820f15c4102410587c6244a074c62b0de9039e02382c704a1034e01885c70bca034c03d87070e0a1ee47c4840b09fe0d92069c5e50062171c28485071ac6102a05ac04503f640ec71d40b38f723d4417340af807a174c205408d8ad2114c02b408980ca04840e38198809f0cb411e4033809e2b74019864b15a9013e565804f0836022455d8e69001218343cf8f51006600a4004844d0932078415582c103f902260198ad500521b3c1378ac6809f00cc56a89eb19e100ce00485d5011217d427580290012022413f8ab70c1a2b2c0278abb1cd200cc3cf4089809e2b2c01485550a96124c044828915ca2aec2f9806103d60eac1d881e9158e0dac03f87570f46106426d84e3156201a40ce40898aaa152c24980290912042c0278abb159600242ea81ed03d217dc04480ff00d22ac4305841b051236d456340898bee2b2c0278abb00c200242ea82d309d61c22027c273005100ce01e87b91ea2347c09784590556088a014c03300522292019c04f00662b2c0278033011a2b540448ad103d210ac2278942811b00a41da83ab011a0bbc027803301122b4413b8f54811b00a4044804f00662b44057800903d202cc04685f91f9a034c5658373083e0faa046c0291f9a013c0198ad501660234057800908da0224568854b075618342fe86411e9a1b1c57085db00fa0b1c14c835d0dd102ce027803301122b440148aab157601645658ac1083e3ff2046c04f00660224568808d083e2b2a046c033009e02bc004800b06e62ad40f488f08053013c01980af001200a4005808d020a0dca046c04f006600a4565808915a201a4558806b157617cc2a5855109e601345608acf084a2e5c69687a915ba1e9457287590bf63e9c1a3874d0d862b82014c089009e00cc56880af03d202347e282d300522b3c0598abb1596109419440b38052023417688fe80530234044804f00662b44057800903ce11b41b980dd005201140238acb05562abc55b841f19d90236044804f00662b4405781e9020a2b3c55a8431089619ca043c393051d00ce019808700c6041a043c03301d200242aa854b010200dc11c848a806703a40048087006e08e4019827901cd00ce07481ed03ce021c01b80d7055600247da8459073600cc20d81e9011a3f1416980b306650236043803701d200241cd8033083608ec0f683b503d60eac177808d10261f9c3f48026811b00cc20d80e9010e04b401b4087810e00ce044854b0aa200cc01b806509e6023405a8bc716aa2f343fa8922816b022401980370756019c1da806305de02d4046854b0aa2019427981e90fea04c40428d1a82632d4416a8b0a816b152c2a8806509e607a447788f3119e02140bb88a8811b00cc01b8009148202d2019c0e9011200242a5855104720e6c04682eb00c601942798033025a1fd42fa8fcc825b07b40f380d705563ed422c80b2811b00240748239011a039e7da800903da079c06b82ab08b20e6c04487f5047608545cf80b38ba6) (ReplayFast.packedGroup 6 0xa0413e840b162a1f0c5d68bc509b22d6436b86bd17be1b4c5e784ef179216d4352440b850209f414286d50f2a2c845e98bc50d922f6c2ef86bd17be1b4c5e787790b8e12f420584cf00762cc2590c28104fa09ac14283ad07662c545f68bbb180a01845908693201a1ea41a5807f06d6307c5b38757039e1e8c57f84db01122cfc5f683a5075a0fd45c38b2d836a25a2590c28504d60a0458a8c0516420ca45dd4b21850a30b4602826b17761b6436b82d7184e09941a38f2e962b2c843678be3175e199c5f3848320522c522f3c5e50bce2eca590c64f0d9e2fd258fcc0508462b5a58dc5f306ca3c640974b19878e1b8258bc2af1f092c4e1578cf29623058c81f8168961f1874496405f80be40e2586c13505d2098a585c57f07c20862583c4531ea52bd62e98af49607018c04d4aff8be63e9257ec41f1d592bee39581f894a30f0452883f695eb3e2c20648a9802e22a2579c3c114a20fe2578c49f1ef12bbe31e858709112bb631286830dc92b3e21d8ace8fe315dc3f840d380aa034a108c3d904212bae1e28fc8809f00e402748af8aca22ba354c03d0d512ba61e5815909d60d0a572c0f302312b8600a800b01bd01b60368fca95b31604279499d8a8a2672568c0150016035a567c4231d19272651089c9199129ae65084211939294e1e686e494a30e9c1ce833c93f308b44fc4a4d8ae61b92520c5490aa6122251ac3c11f5528be0ac8f0c944310ec2118ed693f308c416549f7887627262108cb292f704d40e247718b5225ea063c0c7004d132e2d685bb0c6908fe2d2823e898f132c263417f82fe076a1e4c3c91ca501ae034806b0ee127062d885a50d11041e0658106935333e41598e42933b1534249496586f6242246ec5bd0b661a9a436c30d01260454241811a884b40d4212484b81e641f239dc3db03ca2b42108c57702f20842326c5bd0b561a3a2cdc56b0b0e0ffc36e87c11ed60e7431e86ea8ab303cc7f641f7816218740fb435187c60d4215bc13302e6141c1ed82b6872f0f6c0fe43518786400a14dd0731f9e4092106c20d07c60a6c1888f4306a20dd41fe4351853606bc1888d41041a161c1f186e90d263d9c31e863b03360d44436886b13ae259451089a9043e0f6c2ac8a3502e229441e3816b0ad6293409a83558a12071439187250ef61cac1aa839704c5156673983c714a10d4614d81af06223504106858707c61ba40cd88dd1e820d42299c67b13ed0d4634989f9139229ac4c98a2f07ae087c32683510f0214b439d8f6c86a3267432642db8a0e05cc15bc73903f90a6e10685871ece18f431d819b11ea240c3fb83e30dd21b5c14d83c50bfa24f214dc7f90fee231c2cd83bd11ce0a7417d893d078e05ac2b7856b125624c4058861d056e36e2106ca53159e27041c38393127e06bc106829b03ce278c1e283fb075a2a942b99073204a417479b8ee50bb6290405c86310d4a065c28f8f610b6e16e42dd868f02aa02040788119094219cc53688b918e210e46eb429b932a27ec10f89ca841b2b3c4e08375070e0e4c49f81af13f629b418a820d1396079c1e283fb075a2a942b99073204a3b945208aa311721dfa106ca6d062a2aa40f2899502e20ef455283c70ab21cd43bd8f6d041a0d44299878b05360b6c51883df109506be2c483e1035d156639487730ab1270656783fc8ab30ef4099839b066215644e04ad18e6a1dec3c5820d05b60d42567c311127d17f60f385fc8a970f147ff451f8a96147a2fec5730bf92b2e1f18810958f0f8c83a488b8bbe1a2a190c387071a0c8238cc0630e32026a2a5c88b0a95214e1f781e70dae0f4c794885286c70d7c1ca412586c60492472c8e51475007600e801701fd1b36148828f0132182a33ace430d9a3912092c1250cea0c823bfc3d90efd0bce1c983f881f703ec1794ac1877a15746d74abb87263fca408c38d10212ade0368f4a955f0f846774a418bb61604520868f0b6e19bc2298630914f229c3a64aa987b229b2553c3c51f81193618a83770c99299e2219062909316942ee88489483015c0468a1388aa18c2506c37706610036006801d02cd28261ee838707f123c679a860d11e127fe1e883b8824f049c2ab49f7877a22f446649eb87d2161c4aa863b0dd91f1e1f786d703d23ca43e387c08b370f0c2cd49b986ee0d523e3c6210f8d26763be872b073525fe25986a691df0f8c477496f87ae376a4b5c3c30616256a4aac5870b82109c31e86ec929f01140b0494d94760de452d4943863e0daa197c315065d248e00e800f01b1248600e80d887630ec479640e987a203a245ec139117923fe1e1830b1ce523ce01f80d891e3169432048ef87860fea472c37d12ed238e2b586e0907f0f7c41f462987d218a22d0c1390cf60cc20fbd02d0b4207da46fc3c707f1212e1ec877b0e6a0d44106825301c60bba174c84b0e590b96172831281530ba405448dd870e0ff246bc30507f90b7e1ed82de919b0ef42ae813903e9230e0208160884b0f6421248bf8b4a1a2a3bfc1790aee0d543bf820e917b3ce419848bb803e004406c48b98d2a2a8a455c60f092522a60058162914f005400580da848f008400980d68283091c0a048a5879a1a1c2b586e48dfb1bf452d48a388360cfa446c3c107020fe2445c17502e227da43ec5b70b5e1a9a432c45500ad218e2ee862e8153))))) (q (q (q (ReplayFast.packedGroup 6 0x136c044402d80aa00b40dc807a80f33e24086405f887610845664047837622ca015c05f008e00ac1368227159a10ec602405f80be011c5fe802b04ce2f241368c050db61b6436a865b0c9e302460685dd0c5a07bc24e84990fe5017e015826d008e301413386671791011e0238227005609b456b82690d9e2b22023c02b04da089c0238b1f005609b402380550062017c015826d00f1017e02a87051f12017c61685ef0829017e02a805f09b6104a023c02b04d2099c02386651789011e360802b04ce011c3328bda808f015401586d90daa177c048833901a605ec38387b90d1212f402340d381a606e40d68b3b164e039435e8b4881231b6436a888a80bf1b6436b85ff0d41011e2e3843b203900ae015805f008e09ec33286c117b5017e36c86d5066a222a023c04700560a0c1138ad717761e24602404780560a0c1138b1e8057024416b802b1776089c6028b1f06520d12015c2f105ae02445dd8053044e0a5c160805f0dae17842d985a5068a17ec60281c30d4a0d1c12c875706e2011c580802b00f3089c58f8078808f309c6028227008e0afc1288103163a2c7c1684103857e011c1d28541045a01a40518103145e3f520e1c4db09de307c0e180310b910d1616b809105821ae461640918582089c13f80910bee181c1a283a5075a0fdc36a8a70868b1ae43d44091845a176413f82f10582017c11386db0db217040488031069613cc1a286b918290d1636c86d706890d2e36c86d7069a1a8435184ef03160d2c600434d9766014c60a88571f590246211834d0d722f7c5e08091172e30da1a6c4230db21b5c35086a309b613bc0c5834706922edc1a5c1c310350d268108afe85e30b5c160805f044e2b5c13f8349157a2b141db83ad0dae0ecc2fb85f506d62b9c178834b15bd0d265668abd0db21b5c35c8ae7065213cc1a2c4ef0d410ca62f980610db21b5c35086150d450b5e36782c1844e0b0414b8bed05ae195c5f842c1844e2b245f18423175e09fc5e283290bea0b02194cbc5175e0244160cb9717e9024636d86d70c820b4c194405f875a0ecc1b4805f04fe02445f682c117f21b6436b82d71e5e0d245f842c1844e02445648baf00a62d6c02f827f17da3f7c3ab8371058210ec3578bf71eee2ccc0168ba08583017c13f809117da2ebc5ad8fdf0ea21ee41138ac905820afc5f8834515f10d263218bf4868b00ac2e2909c81231ae404842d78db61b54160886282f710ec6b3409180be09fc1d983ad06d2089c0bd82d7163e10ec113809115990b5e02e86d90dae0b5c3518ae685af0d241a282d686931b6436b86a316e10d160d683450f4e136460243458eae0dc46b342d78db21b5c58a417b844e017402f827f07660eb41b486d70bc205ec5dd8abd16a62ecc5e0842f05ae1c147c49053082d0b5e0d6842f000105ee113805f04fe05ec2fd8c2d15ce2dc460a842f09b206b46db875682f7089c02e805f04fe0ecc1d683690dae18040bd834915662d9c3528b5f085e16942f086d90daa136c20b879f0f721b245b68689097a171c80e417b8bc209fc11382590eaa1d5c1a283710f4616d426d82d7180a2d7c56681ad087605ea16bc227082e02442178b1e8123089c2108ad680bf0ecc1d68369044e0edc2a486d50a9e0a5c20580910bc217d417884fb00be2fe45e08bdf16e230dc1a482d7144d017e02e83ad07660da427c805f076e0eb417886d717922ecc606834b86960b5c514405f876e0eb417886d700be2d4c1a684e314d1017e36b807f06961d5c3d1805f16d628a416b8b5889f30edc1d682f107660da45e28baf16b62f8c5fa834f09c62892048c22d07660eb41b48227052e176420586db0db2170414b809107660eb41b485e709f21ad43a087a995ce108c60a47418dae21e41a5834f16b51ad655e84231765179e1d983ad06d20e9420d84410bce0fdc35a8b5317820d3443946b58dae1ad41a588788d6b2f7c3348c1a8bcf2ebc5ad8be30f522fe2048c3b3075a0da42f38ac9175e2d6c5f4809117c5179e2a4854f09f6179c5a98bb3176e2f0426e834d10e9179e27985e716422dc22f3c6d7069221e2048c031012113e636b889089e713cc5698423180113ce20f84391599102e36c86d70e81089e13582810816089c59686b509f20ecc1d683690a921b5c2a784f30d4913e621085e707660eb41b486d90daa1b5c5f18bb316be16d426d84f9166e1b243518c110b4a133c3444a2585ae289259ac977165f279410f89b48d6b0a0411386cf0d6a2fe2596c22708160a0413e826b00862cbc032841b074a0eb41d98b311672073c1bf84ef166a0dac1fa8f4908422f8c5d98c15166e2dfc1a58b2c965f106c02183ad07662cbc1b58b31039e0dfc0cb8b35167310cc2108bfc966b15241d681091e292cc6210843718012cbe2108bc9165e17ec3278c0c965f1b6436b86a08b6b1b5c352422788160a0413e826b050a1b5c5f68bbb17a6301403085f3165e16d41a3834b185a2cc42fd8c270f8a1d5c3d182270d492cc636c86d716621aaa2dac3a5075a1b542da8c05075a0ecc1b58b350bf6309c3298bd2966b1b6436b86a1166313bc20f8c1e965f0a141358bbb04fa0a045f683ad07660da45b38349074a0eb436a85b587ea2972205c2850b6a30142da8285081609ac1158bba96432d8c8068b5e962b1a8c5e045b584d6) (q (ReplayFast.packedGroup 6 0xf1441f82d91d520f1478681e704a201f400d840100420b442bd8493093e3c9407f888f20c62bac553828900bd07862bd8470839b0e941fd41b7895e116c29c407d80fa15220c1c5870d2101f60f0807d039a060c2e5849520be06dc32e8669110e0c446ff41e180fa0fbc0fd827b0ff907360c1849500fa17742a4905f039a0fbc0fd87fc839b125482f82fd039a20c424a905f108a125482f821f102d073624a905f036e0bc42908673092e22520dbc5b90b5618643168563081600a40e6418380fa17742f081e109b2060c0db85490dae16cc2d582fd0afa0b5c1fa85210c1619cc1a285630b1e100c76784211dd50d16009802108ee165c06b84a701bd06de26c85e100fa177400984010042152417e82d70c86035c06f84a7036d0b5e2b2834507461f020c1c549030601f41f785c70bc21774009802105fa07ec13d82d70c85060e03e83ef0b8e162c26c85e10bba004c010854905fa07ec2b0827b0306158c2c780d90f42100c68485b51b1d13662f085b90b5618bc318854900fa091e24d905e83c3152412381e10bde01f41f185e10bba16e42d5802500260084588882b0c5e3aa42b1858f01be100c6848d8f0c2a190a123c1e10bde178403e85dd0b7216ac123854905b219143184247848e13642a486438b7216ac31786d70afa11dc2b1858f0806387223bc5b90b5618bc200847689b316e42d5862f048e1b5c20085490afa190c26c84779e4a11dc201800889b3163c26c464387c6004c0128b110b7216ac31785c70ac6163c2018d091b1e18560f888308807216c30e889483c318542f785e10c8615242ee807d0dae100c2b590470b7207847548645848e3d3a321c7fd0c8615842a446439d52152230ac58700f917be03e82fd0a91179e83984cf20b917862a485e100fa128c1a8905f110d178603e896b0fdd0d162b281cc80fb16cc2dc864100fa100440080f5068a122a2efc02b05950d162bd854880fb16cc2dc86410bba16ac23f85df0a92163c24d87fd0daa3c941d183450f820bfc03e44c1970e10845bf44038802100c26684c70981017e02f8b1e8bbf128c2a441f7877e07da2eec2510a910afe15f8e110842386a2e5c49509b3161c00d840100423e34244418382ee060c26c45c783d2171a2e4c1330389171e36b87e68b8b157433d8f228a93220c10687f909f30c44279c38d07f913662d985bd0d4e1a8c1f7907a898315ac26b4499862a0de434a877e890315ac26944718daa079c2b98f2488d704c41b94469862e0e041ee836887eb0fd441d440b8b7216ac200846f08e20b1431743f5901a087c413427b8aca1b54200840304f50d1600d80131f6a00da19cc5651d050bf60f385670399035606a862e84f707a419c426b9d8e3c0c3698efe84a3166402d849f09461fca02dc05b083e094211bc3e1046d094613d846900b60d1420d85ab0036004c21b840b0136044c084810f1c2a3a3469b8d0504d639e416a82fd1cb20a0475881c1101a20247338a3504a10bf615682fd08f109ae6828e8d1c2a09d41358eb11cb20704156880d100e0f0c1fa83a90591102e02d8437081611ac758440b80b610dc1a281d31b0a13041a281d3072621fc205888288d71b4402d446980b611a420f843708623b32234c34500b610c414686d115f910fe2b385948817100c291405b8932016c13d840a80b709ec02d4225855e04ba100c2af1635016e24c842108d210fc27987f5040212641a285b3004a006c2de8d3d1dee016c2e584811d3e0a1c13e82711d7a39ac73f803d0be611ac7c287430f863e241128fa700fe10646ea83471dfa136c0ce8fed0d5511ae01e85cb00261004201802105560acc68580db08b211ac2ab847f1df20b7419987510f723d44206823d1a5612f4191864d1df51206100865f1ded11a61008345021e127425184f91dee342c2308892887f13e421f84831df110fe27c82010c8a3bda19cc57f0aad08061a2841b0402043c2368338840310fc24e8401087e11a4201861909b20d1427c85490aae12042c4827b0402344c3f042019a16004c20d801b068a026c0e38e211b2208042dac1f10fb915262dc85ab0daa0e941db802b183e18bc14582c889f3108424c443f887e106c19c44f39662307a26cc3450fea0a2c014443f89320d1426c843f1bd210841428e20887f0d1424c811309b210fc2dc85ab0c5a18c4772810907a213cc1648d29053e10847358fb904f2218416a8e3889e70d140498499004a004c1408285048205842108ebd1a1636440f881b5100510fe7218285087d13662dc85ab0c620d14089862d07a208d416485b90b5618c47dc84a311050ce619c84aa85fb1db417e44998c0a09ec76b443f8816044c2108e9e882b0ab4686440b883a10847734345868a09ec1d9c43914410d3601e8af4868b16ac2d9841b068a27dc3058cc8868b16ac2d9841b083e0d121a5c43719690d1621b860b19690ce62dc85ab12e61594316433589063332194cdb51c1d0bc62b1908485af158c06c42d18af610fa160c57b0aad0afe20e84331c2909ee20d85b30b56182a133c43b0f05089e18481dc83df128404b844a839b1b5c2be8f248387130c206400383e206d400141bb8b4a16bc318407b80a200bc0d6807a82f70734386410d959e29aa081c45f106d03962e68b1681a7159458c40918a9215042cb4089868e) (ReplayFast.packedGroup 6 0x132e36a85fc88e30f1c457446f879611c2201c3e9080511262ea884887ab0dec4274035806a25b21abc3dd0a950d261e887c682830e440a0434587d20d5a177c3b706890ab62c185cb0dd108ce2c18231878e0f8c116c5c11ecd074e11882330dae0f8c1dc41cd8daa27fa0c9c4a90a421662074c0d701d222041e3889d07c6043e18883fa81d320ac06bc7ed0fee035c3ef83c703261f6c36a822f01d2043c3ff8f0b064a16d417383e30fae0a243908f29043e28045a58b7516fa05c40b983488327192c3f683e30ffd043e118822d078e0b2400840d783d21b5435540878a2a166201bc1790c21008e2848b0c8033112c1468448802313cc00883e307c2211c00883e3113e006404387fe803300441f183df10ce217414e8871077600dc17d83e307ba21dc40c837702e2008c00c83e103260c540f283d516ae1e2c3b98d9d0662087c095905d1065021e0498086806f00dc008867901a60e7433c886b0cf6238c44b403780220f8c44f401f8a362bc2008c1cd002208c400c8233003e035c1e3864b077200a401b86190dea037a06bc5ad0b7e0ab426583fd10b2035c1e083c51e2e1a2c0e9810f051a2054177886f026620ba177c6bf1aed043e0e988150c8608b4437882f113604cc2b082ef043e1fec42182e30afe04242cb40d789960ab430c801104620064119801f0772150c0f38555006e035c06f810f08dd074e008802303a60582265c2ad07f60ff41e283c10b5a004401185bf010e0e1c7d7868b045a132c2dd86450bde38041578dec8bdf08b431a85ef191918d61578ca70bdf06cc40a45bb8cbe35da265c019004608b442c881510de20bc33d813311320bbc10f889b108634940cc8b0a85df353c1578d4c855b00a479482ef010e0f1441783c11136008c1e2801102c21ac4265886f10b2205435781330022007c6ba87fb0d7a0ab436444cb804600440b085bb0b5a08b400f8815043e132c41c87eb109a17bc31a80df10d202c467b44cb845a04cc6b587fb0d7a132a177c3fd051a00a479483c1078a1ac41fe87fb0022008c0498faf05de2094405821f035e20e2177c5ad0b7608b442c82ef102a20bc35e81330c6a35aa177c5bb0b5a004400f82ef102a0cb435a82ad105e1af431a86c981be337a35ec21f113617bc42146b58d8235ca177c5ad0b7e1a2c2dd82ef0c5e3a9a177c5ad0b7e1a2c1178231055a1ad408082ef0d7e1af440a46bf8cca365a35ec13305f6208235ac5bb0b5a18bc68846b18d620f141fe882f078a0f040088023051a0e4c7d7886f102a04cc6a786651aad1ac61e283c1045e0044011822d051e021c7d7882f102a21bc2dd85ad026618bc6ac4087845e08b404346af8b7616b431740d78022006400f81e701ae00da355c3e1078e3ca2085c5630215193633c833081d3004400f80d701d222ea325c1e70daa0f4c7944645909a2014099881c8c8721bc33d889886d30e741b4462d862a26e22d9c69b0b650aee15d8ebf0d623b1a15dc6b30d7e3bfa06ccb0f11d1005600a800b01b100861f0857f0ede2c2c17181e90daa0f1c16c8f4107f20aec010461582f20de434a83d91e35184627f87e28bdf15fc23b45e1893a18422efc5d70ef117761ef83051e21170625786e8821715ec0854589878a159c4a985c11e1909362c48f150ede09322e5c69b0d2e071a2e3c70d001e0dfa2e0cb0b09820b8a2dec5890d2116e67f6848301c116d62be83e30dd116ce2c186e6802715fc8028013043116ae2b28594841f1ce4107459b8afa159437484af0dd515262b38f928a7312a42cc44eb82e61e1226cc63d0c76071a260c0a3008a004a257c5fb0f8218340b544778ac6129c2cb41ab8b0e115431d848e8027004c0d54471802628ba22dc01315d1109e00984ea82b3004c0ac440b8026166a201c01312a9100600989ea87eb004c3cb43b58026204a1abc0130f3903e600980f8868b004c1da43378026109a126c013049908ee009823a831f004c0c741478026051a17ec01321050556009815485e3004c3d842d780263cf2150c01305410b460098f6a857f004c371416b802605aa0e3c0130b81009e009802680f301e438240b38242071c02080b284f7292c30e8a02805700ac55c82af15b5094613a82ee844317cc030822083e7043c3a641e1808201940e3809a81ff416452340d58962143c26840c7826a07ca05ec013017a031a061c0130186357a03ec00f1fc1016e3598eee802703fc009807d03c221ec02d85490a2e0354009888883c303fc2a4852104a103562be80d481ff03fc00987ee827b15f437340ff802603fc43d854904a216cc07f85ab0c1604f426082bf1402163c2c68f24827b152412880ff0026078413d83f508e2163409e41e18026221a09ec2510026159413d859707ea15e482e88d520e503fe2a4807d09520b4206ac6eb0dce0fa446e405f87d21baa019c13d1f91004e0098548804b0efc131402186ae0ee200dc3b70bbd004e03e82510802004c2c787d0802701f4168805f05b2186406983c704f61b54010825100fa16ac2de858d1e4a0eac01483f905120cdc0098b8b0c962e12009c251004a006c00985210a2a12a4221819501aa2c94401401380520a2400d80130ce600cc08981d9013500ce0198a11161103563ec821f0fc1017e03e8f69114100862dc85ab0042078406a862c8043))) (q (q (ReplayFast.packedGroup 6 0x19ca17ec17502e6276a0dbc1e3036d0bde0ba817311a1096e07a830704b60bda17ac3111ce5098618b83e907060dcc142869d04c23d62177c37d11f50a9e3ea82fc84931f54194401187ce004211bc31106ad05660ba817313c1020e0788083023102261e983ed0b063d9417a90870d2e1a6c04483af054e0bbc0ac8285049106ee2b9902503761dfa0c6c3090a9102a61f185830432063411b81e90dae0f1c1928f670dd202a434b8321077108ce2b9823288930e342244081810204623c5c61d12b11e261888f10849f08ec35582cf059a0a8c150824f01651e164c18405131917261be85c88dc70c442c5432b80760caa156c2ad1e7d173e1de86e2895f153425745bb8db216ea1b0c361156d035e2b380d68387173c0e14783871a18da050c03901410cfe1e9833e8eff0f3414286e08ef302c4470424984920d0a3acc1351471115614286de876b12843ac40b99e6e02e4772857303ce409483985db0c62115431d86db1bce0ed4078906c852316043a98e6280870a4414b80430135072e02881a303951b6e36d88648e83250c73087408ee717cc20c42ad87c60ab23b7c3c31ce51db61e18fb905951d5633d89f48ea71b542b580568e831aac167448189621202314c5830c511cf62d48f308e7312c439e873901351cf602084d28e73019477841478b02051a322c2450c891cc62c08219031a03e2388c5a50e791bd6320899c8dc70c540998a0c8da718f42d946c981c205dc34b845a8d7f3f8c7b84645854602ca25cc1eb097103ae07588c5116204cc48044af8b061912121c4af12d20df4519418984ce41e2067c0cf04860b320c0c18903011abe05f86ae830306040134167802e002c0b346bd90aa263a35ad073101e4092358d05b0b311abe06780268d57189c31080b28d530f441c1831706e6178c3428681065114ce18a83790a65193e36c8f5a80230f3c008462d8d4a22e40164549878a38d2091ce2b0ace079c36b857d1ed216d438e854908f618b409185568c9741742368f368b170f8c7a04033927624dc49c8103123100862bf83e1078e008401985aa855b18ec156431b893a415210ec4b70635051e2898146831f12c42c584fa828f15a40a340d18b0a063c10e40c18182034401345558bae17542aa456d896215b4343815d09ad191634f84fa846315cc2c382308c87161c116463589060b8a316c58d0ace36ac0f386d71ed2184623d84cc8bfb159c7a245ef87ba22322e5c30f03b9171e2bc859a8b8b1d8430541eda0b6417a0a3c45300ae12c40f6814703123bc20a3c14709a517062b383cf0e6211b478642638e66098a2dfc49f010d166e2b285968b131ecc3d544d987a610020aac56d02aa135a265c39b0e2218b2260c49b1e3912be1bd837912c1058e022892102c508b61f183c70ade08b2237c57b09361eb212ac25508de251c09c897c88df04cc09b89ba84ab269c4b181351485093630688aa80b30b5402c825480230044126422d802208b2118c011046108ce0088232855b0044156446d8022130222dc01109b1102e00885ca8807004425740138022004a200c0110b350fd600885888187004406140bd802202f21dac01108dd0d16008845a82b300440ac433f8022132a19bc01108150ca6008840285fb004420042f180220fd216bc01107690b46008834481f3004407c42bf80220cda0c7c011031d051e0088146850b004417e41558022055211dc01105e1074e00882d6838f004411d416b80220b42081c011057d03a6008816a816700440e34027804e004608180b300220f0c4fc86190052074c074889e84db1584754422f81c63d8a115c5610a4d040e074888481f70f3434740b381d202cc188888481af148457840b381ae1fea057c2450f9d022612e80fa80f714547ed402d805a38a403d84211c3101ee0168e291c32179403d902b18f901ee03d8df5005a38a413a80b280f701ec6f7827d1c06386404490291a3902260168e2900f637bc13e8e030c9e38b404484831c3d022601686671c5101ee0168e290112380c14380b2806b073c2e3402d806a31f4016822b1be900d60168df5006a01ec057870480f700b46fa8053006a406a016c27918fa00b401ac4231c3100b60168d5d04da37bc2e9827918fa00c413b8e0f04e6380c1178e1900aa00d4675807b0e0e1ee47a8833f01ca04bc22c80a505560a1203dc0311bc601ec0814285a0224234716402d84f231f413b8e0f04da37bc0d8874b06e23864211802c84570a2c1428e03011237ba081cda909823472059c6cf1c1d02be1158e188113386404480af084631f2057c089083602cc2f98061007a174c20e8e1f051a383c05787511ea21cfc072812f1a5633ac05282ab1c5e11b40dd81fe815f1f141b28e2d09063472044c0b30ea631f40578e1f088a0ca4044828d1c1d02ce3328e28815f40a468e810319d600fc11581010e861e543544089811235740d88db10e861d2c7128f890f322bfc05784db097a073c29340898be6018405987510f3e09640448afe8653386414683291b5116ee2598b068b5b417483984cf05cd15561e98a4c8a97175c2ea86dc897f00c421c84be8333003c0058198806f0f6401b40c78aba031a2a3c1390b89070e01d81c284cf10cc133401f8ac2007a06ac56101a90ea62b78aec85df0ea4177401b874a006a279c76f0a8d) (ReplayFast.packedGroup 6 0x27944bb80cb079a03440c5817914562a044da83db03fa1cdc395802503be29ea0c1ca7502f208bc4da417981960f342b98178819709140fc80cb041a25dc4f281330306034451541838ade1b541ed858708a612741be82db01d3060c54040cb841a07e42b789b5019603a20fcc1f9046b083450541f987d607e41228235041a279453a8a5b0abe07dc1ec8171099617b45154245841a28ea11ac20d14ea08be0fb825b145507e60fc822f0536409483985db0c62409430790730bb615cc0f385870dce0a4443e422f83f208462b983d302f107e610689b483bf229434383a903020a9a0edc49d0ade3dea079c0f3093a16f2062c5470e0203120d5c6ed030212420bfc58102fd062e2c1856f0daa114c24e8183830612e407881448307160c0bfc49d0d21051605e8f7a828308443b48fd880d70f3418b814101260e141f4811500d603bc013814502fd05ae1d485870ade41540d5863d0806116c0b583b10b7503462c380f501a101de20d8076825b15bc201812c8303187c31282be82f31b843e085db05a104b61d483e70491045624e818281d312747bd40d18c7e0c6a05dc45701a1020e53a8a850222077c543818b1dca26d42af80bb0546161c52d8ee5136a0f44049808306ea0e4451d831501d204b4056826114f615ac37286830cfe05ac22d86ed042a0a0c134860081d30c5477289b506ea0a8c2ac89e501d202b4130833714f503a618682cd022a0914071840b1ec62a02041c093061a0c0c0748a3b048211ac342808281d3024c18682a30ab22794181858714b63b944da83d1077a0c541bc80e9025a02b41308a7b0ad61b9433c86830106097c11a8a81065e413430a412d861a161c167886d0c2d03a652d8379062a0ef4049830d060628ac2ac89e507b61a4c0748253025a349c1a9811503b61df4056812b15f503a61bc8315061a15644f28297051e17dc122860b08161284540822f023102ee08881df01762a1a062c3bd0b4102ee313830303160c3404980bb0722090404140bb81260c3431086190ab227942c38a5b1dca26d42af83d11476253418a81f9015a031405d82c704c229ec2b580e902f22a040c084f482f30c542bb81790d2a3d8c30a80e30efa1e0408c878d0f6e1254250846314de14d428184e481070a64041828e81d303a42ff85f7052509861de8ac10cf622f20fcc315061a024c31386210ab227942c3811510da038c7b18a8108161b9a0c5c18b0c320a8c130818b0c3207e451d42bd9cca2a020fcc3d105460af453d8ee5136a0c740fc80ad049e2a0215ec56b087d093e56087330a8d07e6314863d049d062e1f4818b03f2002435441f98c4209820c5cee5136a0f4451d81f9015a0af41d78ac10e5a1ebc202854714de2a04250818b095e2bbc12742bd87d20f443108627058a0af419441f987a207e418e43af94f615ac37283e705470a8c301431d8b0e0fa4186886d059e0b341d786ec83f3189c16841df950a2a1c0cd8a870a262a1c505861d1456154424089b50abe122c1df902d0ec61bfc0fc812b0eb61ecc3bd8a5b0a922a0418e8a7b1b72101451d8a6f0a320e440ef45498c2a1fc42a44551941628ac17d861d07d2164c1b78e6513ca26d42458a8107b6157c1df81f70aee40b42c382d10aa21d6c3b186e90b4e18e43b287b30dfe1a4c7ec81f9041204ac8078a7b0ad60f9c26b84d5095a13f427245138ab22792240ca5b1e6e417480a814f015a04ac53d8a3b129a19ec1dd83150ebe40b2041c5f901063d320a9c79305a1020e30584a1010505160a28153004d0dbe2b98f1f202a1ad21b6c9b5141607dc2e8431d8a26120212fc5131cbd093e34f818b07160db41b7831d04be08ec34f83e907a20c341c5874106da097c18f824e8a9329ec3c88a3a884b27ec5368a1d084a0d72245ca0b016226d221fc3e70dc90ca6014864f065104461f5843f0102044203dc49f00f5092e2bc86d50aca166c34b85aa83973da42da848309de1662088c699116901ee7dd807a8103152421f83eb022206bc415808106a2265a040c82b130e20ac31984a30b1620ac3c584a31f6615e418889970b6a021c156871d12b60ff42cc86730a7e0e7c1e08721092e059431b80812086122c6c78dd11dde03bc013824b011602740e58cc28b173ecc2b3812300f61e122a4c43f07d615241a8882b132d152621f81af02220fac21f882b130e40f4415894b1322265c4ac89510f1602c41df8f690b6a066c2bb86390d2609b44af898b07b60bec816875b0eca1ecc7ec8209201d13b60798e36897713b425d443f915a10fc1f544c7898e1a0c5094401879a100221fc82b12f10206078808087d722cc4bb89950dc6264a0a4c3a1054a121a061c3cb07d60524061820482231524459854902221a6c4c2877f129210fc4ab830f0b16265221fc43f13291dfe2a481110d3608c44ca469b92ee1526088869b0a911c0e7a2869d8d2e165234dc82b0d33040c45b469788fa13a2322c3d10c4e175c3724139928a25d409c89608a93044441588ac822304444c9443f83ee066c4ae411192f2265c4c381111169048e2da857d1ed21b5c0f38567024610fc38e847b20ed0446088894b06a225640fb819b12bd14be0b982e985d20e6a1f6c52f0e050f9e33f868306510ebe34c869d0c89088e1ec8695044506de0db872885d304cc1744373880a)) (q (ReplayFast.packedGroup 6 0x3ef40c3414d9c56050c0a683df04060b6406989ed1e02203c3df86b082c3035c48d83c51e5504f60cd80d782d6058483380d7120a042c09e416b82c2419c06b88fa82c3035c481814f1279055e46c80371219035e06b815702d605840858aa482c315c46d581430406136c0f386d502c224fa0b5c3c507c60bca0abc91d01ae15c426d81e70daa055c80a905d02862a1c0b0c4530af6126c2ab84bb0911055e0f6891a81af035c0ab80d70646083409ed05d028642248398573040625cc3df8f0908e1035e48e891b0646405409e8a7f14f2035c2028a72827b405483990250bb615cc0f3857d20be41fc6f3868f067e19bc23d813c82af2504091893c82a72b443a6414780ca065209cc1390eb205160998137136505062ae87a48263128c572412d89661a2a08bc2bb0149045608a89a905622c4a08ace6d082a3a82083c309206d031618a8379018903ce12e829481df27241d9841f069503a61e683ff08a903462d888be819b0a2c1fe40cb8d2a2442061c3e1102102060118a8480d732bc70581b31afd008e011806b010206bc04080838ab22a1a040c08309f22a1c011808301021e4c186824107a21f0436f8131042a14ec2a186810bc61bac37485fb01650206040819f0046020c0658ee5166a1e4431080c3019a0a14369819f166a065c0688a7a8187008c18680830482032c040819f07a2188431380cd0186065c35f8583081608741a186ab074e0c641b087610ed60a4a061c081033e030c29280d11b46141c54f40c380461884040819f018503460cf85251b46140435e40cd82da008c0658081033e030c28f40cb8106008c2e58a870106054c0114083841a020a05cc00b02c1020e54380830606008a041ca87010628ac53a80b90102008c52d89b50abe067c1ca80cb0ab22cba065ca3b136a04cc1de831507ae0ddc1e881f50a661ca43968a7b0ef61ddc2b583d50b9e2a1c540867909621b9431086270816032c0c7816d09a213f417440cb93ca05c45bd873a81871604313840b09ee160427d854d096e116c1da4083950e28ac2898a3b0102067c472820707b602e44da8b3502660b6c15e4081804601ac040808300460c3c7f3820c80d70334315806a81733b9401140ad873e0da2046c133038a030c174406b8ade1782011c02309f20834011c06b011a008a035c023033e020c0798023033e020c0358639150e161c229849d091101ae4f2806b14b6282c51580b90046067c0418a8701260f5c17d9065136a0efc0c58a81015a038c0a040ad893a0f34056816b14f502b62b787f10f6a161c229849d0eba123c08b82f1015a40bc529406b817201ac01140b98046067c04180f3150e279451d8023033e020c05c8a3b14b615bc36a858708a612744a680e9062a3d8c0718690817339940118a8107d2067c0419065136a161c229849d017229ec08a81ab01e2127422985870ade1b5431d812d0746155c25a81448173093c05681da80472a1c2ac802281130efc8194023950e066c0658a0b004625dc59783d3020e28ac05c86fd053a27944bb8a5b02e20f6459783d3020e29d40f28a81032e15dc283808914760bac53d852506e6370c250801881130eec18a8088819725dc0118211165d022634a81750a0e0f543be87810dee1edc29b84e48047008c0d7808881870fb43914089950e1564011c0891416008c061838f064a2872061c2350113030c044802313ca0e3c19289fa8187008c0448d41033e020c24e83cd072201ac52d8a8703162a0401b8a7b0d0e0d040b5815701de03c4213406b833e020c0358a868113008c04489e5078e030c79589d281870f1c4eb82fb07260c446fb8e7306f22772046ca87033e03440414089804608340cf86d5010628ec83289b5011a296c0448a86811b14cc24c8a7b028e2a02044c19f01060fa42c3856f011206043744089893a4062011c089143a008c04489fa8047032c061830902f202240bf86d5132a29b40b8837b031a278c4e583bf00462a84452861900520234316418d94da0dec1848a9b0c3a00a40c689cb077e0d74212855f0162008c3978aa315421e3c2b588a509621b6c3a9863108a2422c2318511092e2a5a061c089019605fc0bc8995155228c4536817106f6030c4f189cb077e008c3c88aa081870dec0b88a9b03ee272c2b982eb20ba030c550812b01e21424107857503760934812417f819605e411380cb02f20e0418b83dd078e02244ca8a3105f60a743f4823713960efc0fb8a9b02fe1ca43ad802515421a1c452833d0c320ad20bfca310e6a0b7c0fe80e302fe2a8a0c1c6b71c9505e610680cb950e022606580891416273c4ab823107c6267c3c88a15026a05e450383d902e200dc50d85830dd21a4c1bd835482f30f3417a4089819602240bc8183079a0b5c0cd82ad0dbe0c4422441838112190c044817901960f8c1e685871e7e0b5c374863b0dbe11cc318408982f2032c4f28183145602240688a7481130db44bb8a5b0dfa077c540863f01ea0c1c04441df8ae605c41ec8507006e0b6c1118a7b025612b434384d6830727944bb817914b605c406586d50b0e060c0c58a81032e141c01b822314f612b45a58b06830725dc52d817107b229d40fb89b50dfa060c540856d14f6156c284905d0256083c0e285310e4a1d3c8379072830700dc3c88a7a82f3032c1e682f50306) (ReplayFast.packedGroup 6 0x8be2f7905102ad080e0a18202845b050c019422b9a4a0852082c105039b073454a4105a07a041454c81231225041681e822b020a1362115d03d1251089e085811084473494548421b945a29c407a8926843304ac7158254842b29cc10a8213152608644c1850704362a5c1138a4902660ef41be822313e205cc16d85c907321c9454c87750c9a034a113c21b0bde055a10dc219152e19cc49484a3043608ac2cc421994e6088c339821884472a5c10ec021153108660ab904b1531085610a867302f229ca10ac15714e60f145044213936220a44de420f94c6242c4158a60839b008c49241578d4a00b4549869514c9011e0ab891b008e231c49e893f0b0608b4495820f039a239a107c91b12d624fa103c20d1235055e49f891b02ae08341ba88351235055e48d8033008e081c1078903127a1e4449885ef02ad083e019893d008e231c10388d912360f1c24c890d11fa083c15b88b2808f081c48d8047127e0f8c81f820c841f23d40c98e34840f246c101c203071a0832101c3e111be24f20fdc29d05f60b820e6c1f7033623d20e3c56720023c343a680631fa505fe103819f02fe011a0c2cd730cb235d20acc15912e1022e0458670820f02940e386490c8e3a7207ac4a307be0c241fd83a107fa03d41288106828b05140d381a31aa505166cf81b31a8504f6073821f0cf6271209ccd49034e317a092c1a718b5045e0b284cd1b3503460688fee81fb159401140e9843e14ba05dc56308a60b02054c6d5040501ee2848a8e809702a4025821315b214f44b9404b80961cc402585850176124a02bc139028a2692025c0a9043a07ec84080fd00ae04941d0839f015206140f4804b02c20f341e981cd15ee0c4c074404b8152049403d81fb00ae0614237804b044605e41e083c302ca095431980dd030e210466f404ba102083c0f480a9024a0e942c28219200a11f410a80e100f607ec02b818508de088c0bc83c10786037431981650c6e04f430585d90e7a012c146811684470384544420f83d202a409283a50b0a0864802847d042a03840fd8057030a083c1118226822f036408b422380f614f42b3856509e217dc54483c1124e04f60b2813c841f07a40548125074a161410c900508fa0854070908100ae083c29e856510a213c2107c0a9024a0e941174057824a0e9405481e900ae401423e8fb2824b038407bc0a90ece03dc1db9005024a02a45448565044d06461c6833a824b02a409281e901ee0edc3b3900508fa085407e81910b0a3ee4107413d81d63e6409e420f855216dc2d786a30421015e2b08056824b1d9c07b83b7091a3eec11340f7815211bc2c281250aa6290424980a901ee128c36a86d7030a161410c8a891a4a088c1fd83f9061618cc1c68165030e03ac5a141258152161410c820f03d20ee4118853f1f7608541fc8211071a0492118c0a9045f40142c28219044f02a42c281e90e05088e2b385c1090d083e070820f151108767dd8f44842b163c274421197361652107c585043202a4802856503d21a742e380a881d30594121839501d635b2054c08312360834108820f043a03a4054821081d3084410e82150da603a210ec0831279085631386c8842324fc0d78a86830b09bc0c285170421061610a818515b214f4738421584de0846425891a841f156448d42038dae2a220fec1a11b8907e626e84df1bb107d62b286448313099c0c441ed9b4e31ec0d18d5883cb20ac5444189831210d420e8cb483bf14fc82041db8b1219da046c08d0a5a0ba2041c1af0105050e0a180231529071e75586611de906ee23e84f2836f267c4cd89a3020626820d5c3db09d5064e182831111ea0c4418288f706220c1408188f8831f126c0a6418d9b9e3adc0d28d8c8317287c30e8a9c830f036416c892b0c3a239a0c0cb2516522ad40d18b4a82ff24f4118893e82f30f8467781af07ea1b2c325893c80d701ac0bc8c7b036a316a0bcc1b9037a3562089c11303c105ae287835a82c307a40108b0b04960b8a063c57d018e1662080c0a3020223ca0a7c0ab123905362b19018828715fc25184ed0b2d031e29385610b2d02ae0558a71150a09b40858a7d080a29da055c14d028625e454284a91506053c28d8a7d02a2279c0b9816114ee05ac05589b71152087c7e58b4d018e3682055ca85095202aa0b5c14312f22a0c0a78a850a3629f40a889e702c229dc254816b015626da0b5c21f026a355459580c682c32a14544857d08ed05462ac8a88818f15742bb81b708be031a0a7c5391509053654284a9010d02ae54280ab0afa2a22055d06b1509004e2bf90050156004a063c21f018d05262ea8e408287064c542413d9b2636242158d9681e720ac01140e78eaa276206bc5790a2e16aa060c3cf05421abc16440858ace01bc738803280df02140379067127902160a7806f81ae05840378085029a048c52a4085827a28fc037c16101ae01bc1e283df1c560fe40eb8fa880df05842b3806f02a214742ca854509a501be0a4813d02c2035c07e8a891e6e41cc812907f01ce41740a190731e6e01bc1b786b1018214847de81ff03aa03ca037d073204a176c82e81c705fe021412e86cd06ea072403780e314be413c4f4414981ae05840a4813d151105261f2856703ce0f4c80a905d211241cc81281430bb61a3c18f864f053e0a940a480270d62)))) (q (q (ReplayFast.packedGroup 6 0x1e433a80791c86141c10d84ff09b601c40288e3f09ba137c7258dad0bee02544c481110ad201da04ac095004901c603c8e43043602cc03c8071190211142cc40b380f2390c283835b0221014608480791c86141c27f84db025626240888569016617dc0288dad00ef04fc15c4051825601e472185070222116410d84ff190200c411c879b0e1e014403b413f9eba0d7c4bf84d0825701c46404121837e3782038ce3f00f2390c0388214800301541198f8f0001042603c86748167392c03c86b71c8501c603c8e43030601e4038844f0bee02040188055033e390c30484bf00ee3924382870b0cda3e243dd80b3021208d412085eb097a391c2ef860d0aca03ea084c0791c86136c26f86a71b5a0e2c1b386cc80f3042472281210256110c6408e3f00aa00c42f280788257027408486631c8904860848e45019638fa084ce3f027e32042238109040e0272084c08103aa042424d8110821304fc640828d1c7a07540408de1088e06a40da8dad1ac20194090804103c207cc084812b0a1e072c7b841d5827e32040ea8d61039e36b408f81d91c7a067c2238e3f04f238c43d3871b0ea2392c59185f7065607fc724413f9c7e04fc04e8441042104fe71f8055042600c40408521027e16742f98e3104ee38f413482370f361c3c133807684d311640888267837a378209fce3f027e084a03cc0790415099681e80808217042c0404261843e07da0fdc315077607ea12fcec9010109764168f4e84b703cc4fa424784b62454123802484b7009482f8255893e00da129c3c311f909462a58f32849f093c70a820f1c41093e11780cb1c25092e2cc8080849339ac1078e58848b3a341078e9e8483106c28642398836101a11bc41b081108d620d84168003106c00042338836104a010c439004108c621d8020845f10dc010422d8a160082115c4350041088e219802080e701cc010421d8a0a008210dc503004108662178020842b10b4010421388520082108c4230041083e20f8020840f10740104203882200820c3c40f004105fe302802082d705fc0b5415b8c32061a009c15b002506461e0819081ef100407b41f981de294a0e6c35b0101072e2b3900100821f3205cc0170171071603e868c831310c401040fb8f8203ec36e417f83f237542718efc82f3127c71b8af082e30a7c1e183df077105ae6e58ed709c23b7a0abc1e703d20556469821f1181050e0da81a91a8904ae032870d20260652086c6690ca23a1a082c6610caa3b1207fc497004103f632c865b1bf503de011802481df03f42b2802481af043401040cb88420082040c0250102083406583e30f120092065c02500462a9202bc19f00ad031e0658032818712d40aa408d83323e0a03dc9651159012e22681890041011e0778020806f10140104025923600941ee82070702011c1e583f8804b24f449f80470ae62434103891b02f23c7c3c8823311b222cc498803302fe00da010cfe5004a00841018672804b008433981610286249a010c1cd018e0b8c01280210a1e3ecc241804a80430734063857f00f608e427e8161045a2c2c0b68021020a084c4c080c3148e0df404686930b6a2a62061c0c3018d01ee0e680c702c20f8403d8021020a084c0888a8b0abe0d741cd8a0f0d8e291a012c0d7039a031c0b083e100f60084082821313022a3401286c7141d035e0e680c702c2008408286370432059406b40c7818e0734081892901ee031e07f807b020a084c063839b0abe2a2c4668a8d06fa04cc41e81cd04360f6c0b582db1521031e52384f9039a249c081892880f70734063810300f605844f8407b839a031c069867902061cb43d787290e6a0084082821302561e444c18a8f00f604d42ae84c50a623db40b8412b839a031c081812b149103de41581cc818f031c07f87290e6a03dc0ab81cd13de066c5168397044505c62f7820e82af03dc11581cc81ef031c07f812b0e5a1c9c54c83e3148e2a341e085ef0a120fe41078375020a084c4f78a8d02e225ea063c0ff0e5a1c9c0e6857f018e03dc2cb85990ac2055a07bc1cd01fe031c396872701ee08ac0abc4fd039a2c2c0b68021020a084c2939081041e0dec0e28135151d03de0e680c7042a07342bf8211039a42042bf85950ac208e425183e110a2055c1e18f010e1203da0abc1051082037467286c319d1031e1718b0b03963da40108635018d04ae095872d0e4e07340ab81030429055e0e68021020a084c4c08a910a0e17240b68173161627ba095c1cd020a084c1de872d0eee00840ab820f062a0de4299822f043a173c198897d0256143c2588f46843b073408282130a660872117c20f0042041410981110b9e087633c80d31a4a2a320abc1cd0af20c8c010810502ae08640b2821d08ee04441be83871aa10876732892882af34940e640ff839a008411340d781fe356a062c923129d00860e6802101ae03148288a98818b00841378673039a145c06b8d250c6e03fc71186d107263832010c215039a0314737867307120ff4825834700420c8c7af863701fe383470b86cf1c4e09cc1328df2818b00840e681050426083c0ab8f5f020603142998a8c818b040c08282130ce608b40628a8c82af07340ab821d0ce500860108673045e08c48258a468463291401089d50ce607341078157006e3d7c5214021839a0f84010903f148d) (q (ReplayFast.packedGroup 6 0xd1c2f9836500c21f147c480c300e6136c01185290a4e15ec02e8c4715be2b7423e84cc80bb120c23d8aad15561332011c3351889005600880af04ee0a342ec85d50bae1824011803b002a0a1465d8c9919aa039410087c90e8631243e187c509063362011cc55189e313462d8061007a03941008743187a1f0c3e2848318b9005600880af04ee0a342ec8609098601741078015033e0e2c01180c3192a31fc0e880a1023e318a011c39100220a342ec86090e861e5402781c3190e116401184ab0a3a163c2a58f98818717cc03087c31f123e9c3e2836500e6136c23980c30906333466d81d1069e31b2061cc45189607441a7813e80bb130c01d8011015e09dc14685d90baa320c6488cb7009e0cb415787430f86192465c848318860d942cf867c802b130c01d8011015e09dc14685d90b86005420687950f361f0c37d804f18fe01842f983650f8a31042418c8a802b116408880c3009e00543a187c31f1209dc146805d002202bc2ea8609024a0abc05f8b1b1f4e1f14039817518da120c09f40c3815e0a342ec85d50183197c644401588b2004430480230956083c0578277051a17642ea804f0e861f0c7c480c10426325415780610f8a0cd400a40c1802202bc13b828d0baa175c30485a70b4a163c060852709ae12d405f83331f4e0b4c1a3819908e6065c0bb80f90de9030626d8073017f197c64b407380c21dca008c0c10c12054414680af0bb2027405f80730bae02540f985d5053603943a587990422360400881c2818302fc03985d902a20a3404e80af0baa175c6618cc718ae0abc19684c300220d3205fc151051a182405f40118046004401240bf817e00841088eca817f32c41078cbe80e717640a8828d03e6027405785d50c12170c0eb80bf053603943a5879900e612f4060840d00460092060c1d7017e01cc25e85d902a20274057828d03e618242ea829b01ca1d2c3cc85c300221032039c5d902a20274057828d03e618242ea829b01ca1d0c7c481110a4e136c13b828d02a218240398cb119260184136407389b618242ea8151051a02bc13b807304da197c76740bf8baa208c2ea81d70c12053429540af85120a340a8860901921764144828d0baa182400d80810936128c3b6815b19460844747401b810217542eb8613029d00566228c95190e2c6c659401182a2008c3048459051a175414d84610526004406e855501b100463048151051a0a242ea829b08c20a4c2eb80950bb2008c22c81f50022159c2b0801502be3e62008c60902a20a3413b85d9013a0aac09787430f860a24064816903ea008c2ea845905361184149811d006e175c2d385a5017e00541e780af0596190409180110792057448b4011810a04440648169003602542bd8f99072a035400883470066087414c8cb11d960a5c24286ef099a371c0d18d80817f18240a8828d0bb20a240fa85d50536118414985d7012a008c06280cf018202fc1a280c31f3103163048151051a09dc2ec809d055604bc3a187c3051203240b481f50baa006c011845905361184149811d0bae02542d385a50b52248c0af80c5064205c438e864082bf248c1c883c91e1e058c0af82a0818b3e640628cb11926083c7d38cbf068e14741ca40c588c20a4c22c802104223b2c28e80c504b624120b4c1691962324c6b28cc482d30844120885f1ced032664f82111d11008e011838d0bae17540fc80aa804702042ec815103da02740118609006e0a342ea85d70af2035414d809508c21874149828f04b601140798a17019205940b4851703921f92147c0f3149d096e12d832d0422315a011c5d50bae0a3c309802285373b3c1088cc2853308447d38c92852f34cc74480591ced0a4e61c82111a010a4663b82111c210a3e0a78081072606bc1c381970b52169435384590222182413b8289051a05442ec85d50bae16d407a85a90b4a1a9c2d385c30c82128c04a809d020e08a4335828f0c3a186c09787430b4617c42f48e7c851f374470e81a719850a1672e8211191909ce330864704e509e613786610c8e08ac6524273840e3a420a8c0810baa175c30986090cba1254040814d01fe19a449681eb207a054413989c313e6044410f8dfe84e7024c1374151835e0542137c207045632da136c4190be6084464942699aaa19a46a74267a0d2012a12dcd81065a3b4a122c22b1b9d0906108822b1da108e61368080846b03cc05542339b9608446344095812a3b4c1088cc6842b08c465e41eb81e607aa109c213196e083c66542138042084476c41ff842233420f9c03d01390256115809483db128c04041eb862202aa092c1ed024a06cc0d08c6a824b04946a34133938a04cc09aca4f026a26aa0eac03704b6087c4d941cb8ace02020dfce05019638220c1c0cb1951049e117820f1db9020e0418024817b089c0404069894e158c08c811b00d202f42bd845303d6049a09fcd19042230fa095c2271329048612280cb045e3a2a084c39d20c102ce0598d35019634f2059c20f045e34da03cc0791a16083c6824079845e032c681406f80de00ca00cc01900f1025665d8207198d01e663c80cb18e901c670b80cb1c4d014610780cb1df9006611882111c29000600c8c8100f2390c0908019190238fc0288000803301e403880771c86006415c407780e21114084407180f2390c1078e3e80a3) (ReplayFast.packedGroup 6 0x42602e80cb0429017676f81ff1dbe01740f682ce80bb3b7c1168efd033e081c15681c3005a04246ec806503c21d346cc81d71a1e06d40f88ec311820e341c3805d01d504261168efd005a05b40d081a91b323b0c533828704ea018c7528e811a7e1f4c16a8209119e234c084883e859f081c77642cb9b9a07846c5415787560e8c1fc815682f317d423a82c5090605e2157c1ed03d60abc74b42c9836a06a46c182ed1b910b1e76e8211199d043e0878d56858b17d400442798b4a16c42d980fb1511043e0658d528063155c0878013874a004a015c2790056028413c8030858306d462b42bf8366068463742af81963a22156ced501963bb2107c20f055906266e480cb1ba902060c4808082ab0554456418b831617d40b4810f01de17dc157418b86160a2c2fb8ac70bea05a414982970e22062c10942bd94120f74789426b8c6e3e6413542bb82fe111412542b185623642107c0cb041e3af2156c2ad1d610ae673f8ef905ba34f200dc09902fe072412f8297061618cc06c801a856f05fc0e642af887a2a22156c22f1d5d06261568189055d0ad66c180cb1b210ac6107822f1b090abe1078ecc855b08bc04042a98392036c278408181023b2c0658ee68103081c1118ed680bb017404042a78a46020212ec25d010101a60348080854b3e4c040417982f2020208bc117010102ee05d8080838f071c04040f581ea02020b0c16101010a8e803808083bf077c04042a189b202020f2c1e501010a7e7388080853716fc04042998b360202091c12301010a5e2d58080810f021c040429388de0202147c4c101010a162d68080803f007c040426f88ee0202136c3390101096e578808084ab38ac04040d381a60202120d05f0101089e16c8080844b1c74040420d986a02020e9c1d3010108166928080840325cc04041f985ce02020fac471010107ce66b808083af400404041d19ff60202081c103010107262bc80808387163404041a38a1e02020ccc51d0101063e28d808082ff145c04041718a2a02020b4c57b0101058e2b0808082bf1484040415d8afa02020a8c57f0101052e24f8080828f126c040411f8b2e0202087c595010103f62c88080815f163c04040a98ac60202042c0f30e21015e6ff80fd1bf901160408453093615ec0c788f10911004e1d6801305e602a2009c6d702560204009850f0152126c04083ad07f607ac36c86d50dae28241858ffb018e02fa009c013008a059404283ad01d6043c02b408581021b5431b8b4709463e62022c3ad102202a2009c081010a004c8338045017902161d681eb1e8602a2022c6d50dae2a240098085008a0eb41fc83fb050e0a240bf8b8716ce069c56b408581021b5436b84a5015e2a22022c0810026419c2a08f0d040a0eb436a86d708da40140228515032e17bc54440458a82081478680450daa1b5c1bf8a89075a0542009c0810a823c341d6854f03da021408f80130296143c28d80bd02ba051c054815187f20fec144817f02a20844602415d8102047c28d81ed0a1e00cc2a08f0d075a153c00986d50dae24741fc83fb050e0a244fe8173156608c45b3411f810215041028f0d008a07b40428fc702ce299c04082270daa18dc7cc811e82a32b340658ad681230244040414d9e8a020209fc5fd010104c60658dc8824f03fc0124047889e011a08fcae3171904761088eb08013002430540f9922e00dc01240db80123cca012c025122a24bc081892c81ab032447040cf80121712066c3ef01ed03264748025020623aa058c92d119202c4474405d80ca0172062c1550221030e65480cb195903066cf80cb1b4902fe0ad8633014902be0128e2b02ba048c49a892f0ace09547a240a184de0a6a041c08303d604c203ac075037a06d46284075993606cc6b640738196319a02ec561013606642878738809f07ac08d4021805e082a00dc1271dee032c76c4015804a1b14010851d1f310026004801b0c1201cc02780cd0029013e00d804f0bae1764004805d004a126c03a405d83d6128c02e4073809e006c00480810936128c362807300eb0ff4185815a80e7006c00485d50c12033465782111d65016662982111af1013e00481510baa013c02c865f1d7101662eb85d502a2013c32f805880bb294410640598d8a3bba027c1510012182401185d702a2013c14585d70c121b1404a404f8d8a3a6a010cebf004232ba018c649019100ae1208cc480473a14756828b042232aa00ac5d50bae3b8c1088cd48023073c03e837e801b00f420640098c12005410882770baa002473d865f015d00263048015042202bc2ea80090ca6197c77040098022120c01587510eae3d441b88023002a00c43048211002202bc2ec85d50bae170c040865f00123b8c69c8c091cb601d423c804f025e08f40cf8d071b0e0aac191800c805700440118609002a084405785d50bae0204241802b00ba11ec23f858f0cbe002469c8c090aae0164273834708e5017632f80a4805717c43de86ad1a75008e30480af0baa0a3432f8212802b0a3400a80af0baa197c65b40158c12083c00a8023015e0a3413b85d5017d005600a80af051a17642ea874301820044057828d0baa170c01e812f044a08f439f82ab0056002466583231876075c040800d808a128c24d857b014e036c266800c8047182414680af0022083c00a87c31f4e))) (q (q (ReplayFast.packedGroup 6 0x5340e581690532016c06e8633010d025604582bf0271021e0a6816304960e340104085826a04ca02dc14d0396040478087cb01e208ec0f583fb07ba05340b181cb0a8614f400d811102d2077c048829900361e0c1c681170252065c02ac087012a022c02d4001800207ac012400194ee000401283fd051a2a7401183510c6500060128001153a027402a400194ee006c01281ef04722a740b888ef12b618cc1e08000808b22a482b402b84be0026038815f013200241628293008a07ac0f680850055026604c81ed00890266038804a808b066400d8045122e091c0a74093843600ca038c09300e2066404c801b021603e204ec0db058a10f2038c201013202a40b1801b01f101863628070808b247c00dc15b0726350404e815f0332006c0ae83e320a2033c4df86371f320f0c02281470c66036478186cf1d8d011608f80a9024e18cc06c8eee803705ac129801b02d6056c1c98d4101ea02740af83fd02fe09c402280608037056c07a8185008a061404e801b02be05ac0ad83931a82049406c8015039e02b20c2c25302d7056c6a080f50036031c3528abb008a18cc06c80a482b70e4c6a080f5013a066400d80d302b61a0436a80ef02c20f1c1fc83ab030a034c11385db07fa0c2c0b54185803a05a410a814c82d705a4085824d0c61056e1c980d3044e176c04e83fd0332379c185810b0c6103d61ef809d033203d4780903f021607d207ac10b01ea02740af8f010c66036400a81d911ad05161cf8786813b027478b801b02d6097c1c98169039a0a5c0a28f3f158e0a9482889bf0c760a2c2398163078618bc0ad826a828b05a414b81cd013a006c12f8f170d4a031c18580be813b006c12f80331e2e01bc82581cd013a0c2c31980dd02b602c4686409d8436051404e417f87ba0dac1cf88fc82d7011c78b824b0296062c00441518296036a00dc17f00360544154853d053d054600d82bb02fe052c225401b87260ff40a882b7003505460bf8046828b058c12d413f838e01040f08b030fa503b60a88b030136085c00b80ec826312dc259852680a31a94028816b02b204c209ec52704bd00060008526826f07b415140f381de03cc3e04135834e0684630413398e206cc6a54125847e1dc435041158ef22302083cdfd019637e206ac2cd01a90146028816d045e3b7a06ac11501a9041612f80f880b7016c14840fb99c6032c67340f3873a41d2061c0c3028a039c0d08c5481cf372c1188c668187138c065823280eb06fc087807512f101ce11980c3037a01ca061cdc10432319202cc0591af101d60d280c080b3032c6be4039803201640d981b5018500be0d680748047008c331865d0071008e011802e815b0ff413880ac81cb0f840cb40ad815a282202cc059003206f462c80cb18a90286050813481c736343328d7081430c8c09b8132813b13fc499408b81ce04f410f89aa80eb08c4122406b9196087c46d406983d21b2c23e803080c318cc06c801480af07ac02b82ae80b7081c1158c7480af081c1118e8c80a707b408f404f83da072c08f4021804207b40258001004207b40f582c50055008600081ed0042013c017828d01b6002475c80a520fe016a027c021009e198c01c404f804200040f5828d01b60b1400480a520fe013c1038e8e809f195408286b31e0d00e60f586691d4500be0f681eb1d32199477540218cba000407986370042008e32f81ed03d6195c74b402183da07ac14680db058a041c13980210c92008c3598e9a80433aec3598ef28003025c034815f031e013c010805303d607b405e8001193e027462b802f00d600e413b80e51962324c3a185f300c21bc2000c1eb03da046407186610c8e1964639800118a22b0c55f8ca100ea173401c8277191e327422e88a30f2a1e6c3e186fb1f4e0ccc7c281fb0479014e0f581ed017a022c0298057009501ae32d86611981015e0f681eb050600bc330807518e500be65582c118ed00860af80bd009e063c0f681eb0042022c029802f00aa0a0c33080a080ab07b4025405383da05940f98266805f00840af80bd03da07ac0178d4f037237dc1418056805f00840af80bd03da07ac0d980751ae20a0c0c2402182be02f402781eb0042000403485cd005e07ac07d805504161c1c3dc8f511f0a187411b402180d2057c05e804f024a06cc0f686610cb601ac04e8e1b004209dc02980551be104960f68661013a008402a8d8081f737e40d98d6e804300bc0728745004102860358d7b037a3552035c1b30372381a027c18f02be07b4027813f02c901a60af818f04ca0592027c0a1012e07b402780fb00d203cc04b815f00d604941ca836306b241d45444069812e05c40af81ed03d606bc12a8119024a024403480a3032e1dbc06f40fb812e05c40af808300fa0492050c15f0179005605081ff042602bc0f681a303320824162800901b610f42d885a5123e03ec1c983fd138209fc1088af30029068e10980af041207b40d182c50a4e002406d82790b62169405282270d121ab4108c2111dc5068e0d182c50012036c2fc80a5087a031c48f8387057908260ff820901b60a2405286b9195d085623e87168413328c32982c519a507fe1638231019632da084cec101963aca02ec05d005a088c156402d821201740f6802d019607fc75a82870cca3a520ffc1a9036a0b2a0b6c0511db5) (ReplayFast.packedGroup 6 0x29644ed8a5705fa15dc00289af009e01ea007c0bd06f62972001c6d10d721b3c004815d029e09b400186e701e605e477e4003801203bc007825b0005003e077825b04a100360ae86d10d8a1b3c6f5805f001a00540cd800f0012004c00b80fd02c602a431b8efb1dd2052432e8efe802f054477d8637003e000a009c02b001237ac07781d306262bdc74f825b01b5003e0cd8015002600341f48deb0d9e003c0e982a103f2005c0aa831315ee09046fe844101b5005e077815d00a5005600683e901ee053a009c00d002603340a74013903e00342ac801306fa22b2009c00d0ab223ea008c2630281003e05e837d1479003600d80bd02060df42f7800b80b60082003c1e5123d00160ed8140800702040f68033049e011c0028007008e000c17c808103da067c009821d041e0ad40d0818900ca026c007817b043a0ad4023819f03420624032874d00f207c40eb8013041e0a041c180eb1196035426a82a703f2176c0964007808e000c17c808103da01c40f0800500660874003813f031205cc17b835711a5001e0238071010207b482b88a902c602e43c88007054a2a22003c0810006011c03881ed20ae019c0028033043a078417c8aaf08d20e341e083f707c60142002c0710179000e04081ed001600340238033050e083c001807120ae018c13e8005043a0262002c1ed008e0a1c10781130d9e011c038905700c602cc033804d04923b5c6ea8e7f0452174c01e87a70ea21d5c3dc8f51025e08f4155832302ce12f420684590222229c0b78079013e1be2001c015010207b40088033001a011c00586cf0562001476b8203030e001c124832703621d0c3a387490f861c5438f82711cfe005c03f87a704b20b4c0b68dd5068e0194046806f011e093c0018d0b003205f4491801d051d00661698027033a028c7f686230571005e76b83331cfd001e13e8046800b02040f68092800700ec0f681f1000604ec01b8005000e095c05b82d31ead0056006804700160a1c00a820e80230034023800b003602f4143820f002200561278013838206d415a4011801a002c040804700360a1c10780bd02262abc12781c10352375406582c8801b002c04081ed0012149c006830b00260064143827d0022299c267803f002e2bcc0f388c28023004c04081ed00320a1c0df814504e209f400480bd021e06440d280c1006a004415e85b902c203440304013810200241858013038602bc01c828707e20e341c38015005a06ec365402d801202f404080af0a4e07b40cb802d0a9a135c02090750109010633681d0805b002404080bd0082004c0e180af03da155c019813101860744016404183d2065c0c04015801202f40408013038602bc29381ed0066005426684f303ce071402e8ab101ce08641194015810207b40048527099e034c02c801508a6036201cc081001202f40e180af0a4e010401c84c900861b3c024405988ca18ca024c2310305010e021811d1959010e04080bd035201cc02180490e260fe450480e480870a54034806c808302040f68009017a055c185852704fa00fc0208043002205840a380d90c6604240da8d948087050c0fe805880830c2c13e80cb001202040f68527017a055c01f825502a61b3c02c8cfd1c9a06840f88dc1036e004415981611d66051c319403f8026070c00481ed14ce010426784cd15e6029c10680b8801b00242938081001600fc00c800d029e02bc00481ed0bce05540708fed06920b9201fc08103da02bc004800b008601d409f80ed007e03ec085809480eb02040f68287008606fc01980090a4e004403a80c1017a00240f68173034a279c08787910172299a03ac1bf0026070c00481e705d6179c1218a8900ea184402f40438012149c0f6804302aa179c0a740438b7200360f6891e801702040f6812101ae00242938107001a0ff4005874d20ae010c3798155123e0b0c0bb83670069002e040812103da00341fe8033020e002429380d700160194076807d02aa179c05e817313cd00360908009017a035c006807700ca01f66dd80cb1b7901de00680810242035c03e80771b7901f600680810242035c03b80cb1b7501de00481ed013600d403e838706be05dc48f400d81020484083800901ae07b40d0800d20ae35bc0658d72801b048408381a10012149c00680cb1ade133c3608e92801b035c031804d010204841408077045209d40048527097a07b46988e8d1cea174c01e803302ea05bc7d387510f723d44233800d025e027c22c82ab114e33ea04cc28f022101760b9805d02ea040c4ef4095804a045448f8349029d017600486a502b20172040c08100123fd2045c239027902160638084810f00cc06382f70ca2377202dc1ed120900860108163044a2952010c08b003605944b380a11356016c48286371ab60084043405b8036016c4b3408b8246295202dc21f13b206bc482402183da07ac00d8967149e1424010816500b60284134402183d6278c0f9863304f6280c01082fb1d41021e511819b14a9016e04581af1f3101560a681cb00b601541cf83a707f607ac06e8f010f95016e69783fd01ba0c043e54055829a072c0808163003604440b482990146016c1e083f3078602d431b8ae101be003c04380550329021e0b48299029a058c31b81cb0036044404a8269029a058c0e5801b022205a414c80a080b7)) (q (ReplayFast.packedGroup 5 0x25040b0810b000a009414b820502e200dc49a4003800e002447f80070012048c08180010216037431980d90162000c1c38cfe80130004003812302060f8c08580250012032406c863301ba066c46488f7121e02c40f183bf01120a74582875b12de2044005400992d6001e000891f029e001c000814f048e245c00f8791033623b40858111045a0bbc102803300120a1412085b9018900260008247122e1e4447d810b004a0034460855f01d207dc469800911c100360008247122e1e4447d88530542234c1f484991211001600080c7000900260778348800b0024000800505ee00040194009800205a400686a50036065c5b88b6f000a00240a58147045a375c293830b017e089c26380d28013042c352801b032e374c00486631bb10036007810b0019003e00d81970d4a052c6df800f058a194c6ee400f8cca3762006c01b032e1a946df8dd30012199c6ec40098d4a006c0cb8dd30002049c30380010036065c00286a5010e19a432e8dbf014a0c147eb4001801a07b40078241001207ac000811902360154055400f801a07b400481eb0002046408d805503c900360b4826e8013002404b808280130034162800903da3eec08f400d83da00040254009805607240454001805602f404b825f03da07ac00680230c3200a4004823909f2077c04885270392013c14c826f022e000407f80a101c5002604b800d0012015c0ae804f005602f404b81ed0cca19a42ac823904de090470d81d514ed003600181ed03d60a34162810d1d0a194c75d4009951203bc0158097026e022a002c01b0179000e1ba80031a5e08d2001c003040a0012003c00903f100160028009039a001400d800900060a6c0824005817a000c0028e650da21b3c1bd837d001a040c00382d3001e048c56386d703920dd4125817109de139c04e802f155e004405d86910e322b52008c127009601140c6400f958e0f8c79f8e6509b60dd40a5809d08f6003c76b8221008e1aec73f400f8392139c05783f9074600c2003c007146d003600180051cca01ea003c5dd144d0016002800706ea006c697812b06f62442002c00306ea001c697908111b6001c1ba83dd13da006c095837d0006420469788cb120e23fc0ee85dd11d6064c130892f04ba0a3a001c0050006001a002c0030d8a1ae41ba801b1a5e02f41bd837d12220f744f6800502c217bc52a4005803602f40358033000a26b44cc89cd03ba1e440c981ab138d001647f800d143e28144e887910aee05cc0028a18801b0efc0088941126a1e444834003801a000c00d80bd02060dec1be8acb146d000e00680030486003c3c880cd02ba1b1435c80bd06f6) (ReplayFast.packedGroup 0 0x10006001c4a083c7141205a40008003000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26353 : (runProg 6 (evenMask 217) (s26353,get4 s26353 0) p26353).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 53] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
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
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h34 h56 h60 h64 h80 h84 h99 h103 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u98 := (R u34 Z1712 34)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u60 (R u56 Z3269 56) 60) 64)
  have u62 := (R u64 (R u60 (R u56 Z3275 56) 60) 64)
  have u48 := (R u64 (R u60 (R u56 Z3281 56) 60) 64)
  have u32 := (R u64 (R u60 (R u56 Z3282 56) 60) 64)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s26353 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4048 u8 8) u63 63),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z719 u80 80),Z5436,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6576 u99 99),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2626 u99 99),(R Z7431 u80 80),(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨(R u84 Z173 84),(R (R Z4534 u32 32) u48 48),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1029 84),(R (R Z5738 u32 32) u48 48),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u103 Z2012 103),Z6794,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2979,Z7621,Z2979,Z2979⟩⟩,⟨⟨Z380,(R Z4831 u8 8),Z380,Z380⟩,⟨Z1229,Z6080,Z1229,Z1229⟩,⟨Z2246,(R Z7001 u99 99),Z2246,Z2246⟩,⟨Z3339,Z7825,Z3339,Z3339⟩⟩,⟨⟨Z542,(R Z5019 u62 62),Z542,Z542⟩,⟨Z1440,(R Z6318 u80 80),Z1440,Z1440⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7257 u99 99),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4134,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z798 u8 8) u32 32),(R Z5516 u48 48),(R (R Z798 u8 8) u32 32),(R (R Z798 u8 8) u32 32)⟩,⟨(R u34 Z1821 34),Z6634,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2769,(R Z7468 u80 80),Z2769,Z2769⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4732 u62 62) u63 63),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1076 93),(R (R Z5846 u48 48) u63 63),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2063 103),Z6823,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R Z3046 u124 124),Z7668,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4859 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1304,Z6154,Z1304,Z1304⟩,⟨Z2286,Z7083,Z2286,Z2286⟩,Z3427⟩,⟨⟨Z566,(R Z5100 u62 62),Z566,Z566⟩,⟨(R u93 Z1486 93),Z6380,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2498 49),(R Z7299 u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4220,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z920 84),Z5608,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1861,Z6734,Z1861,Z1861⟩,⟨(R Z2835 u120 120),Z7504,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z282,(R (R Z4757 u8 8) u32 32),Z282,Z282⟩,⟨Z1134,Z5982,Z1134,Z1134⟩,⟨(R u34 Z2151 34),Z6857,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨(R u64 (R u60 Z3063 60) 64),Z7718,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨Z485,(R (R (R Z4903 u8 8) u62 62) u63 63),Z485,Z485⟩,⟨Z1357,Z6214,Z1357,Z1357⟩,⟨(R u109 Z2316 109),Z7165,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3471⟩,⟨⟨Z584,(R Z5156 u63 63),Z584,Z584⟩,⟨(R u93 Z1527 93),Z6444,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2521 113),(R Z7344 u99 99),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4380 u32 32),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z971 84),(R Z5667 u48 48),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u34 Z1943 34),Z6762,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R u56 Z2856 56),Z7540,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z299,(R (R Z4802 u8 8) u32 32),Z299,Z299⟩,⟨Z1172,Z6018,Z1172,Z1172⟩,⟨Z2199,(R Z6932 u80 80),Z2199,Z2199⟩,⟨(R Z3207 u128 128),(R Z7787 u99 99),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z506,(R Z4980 u32 32),Z506,Z506⟩,⟨Z1400,Z6266,Z1400,Z1400⟩,⟨(R u109 Z2356 109),Z7203,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3531⟩,⟨⟨Z618,(R Z5257 u63 63),Z618,Z618⟩,⟨(R u93 Z1582 93),(R Z6498 u99 99),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2575,(R Z7399 u80 80),Z2575,Z2575⟩,(R Z3984 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z4068,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z729,(R Z5455 u32 32),Z729,Z729⟩,⟨(R u34 (R Z1735 u33 33) 34),(R Z6584 u99 99),(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u84 Z2670 84),(R Z7438 u80 80),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z178,(R (R Z4552 u32 32) u63 63),Z178,Z178⟩,⟨(R u84 Z1033 84),(R (R (R Z5752 u32 32) u62 62) u63 63),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u103 (R Z2024 u99 99) 103),Z6801,(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨(R Z2993 u124 124),(R Z7652 u99 99),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z386,(R (R Z4838 u8 8) u32 32),Z386,Z386⟩,⟨Z1235,Z6090,Z1235,Z1235⟩,⟨(R u60 Z2258 60),Z7011,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3353,Z7844,Z3353,Z3353⟩⟩,⟨⟨Z547,(R Z5037 u48 48),Z547,Z547⟩,⟨Z1445,(R Z6330 u80 80),Z1445,Z1445⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z7262 u99 99),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3586⟩⟩,⟨⟨⟨Z35,Z4150,Z35,Z35⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5531 u63 63),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1825,Z6662,Z1825,Z1825⟩,⟨Z2779,(R Z7477 u80 80),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z232 65),(R Z4737 u8 8),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1091,Z5954,Z1091,Z1091⟩,⟨Z2074,(R Z6830 u99 99),Z2074,Z2074⟩,⟨(R Z3050 u124 124),Z7680,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z455,(R (R Z4867 u8 8) u63 63),Z455,Z455⟩,⟨Z1322,(R Z6174 u80 80),Z1322,Z1322⟩,⟨(R Z2293 u124 124),Z7088,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3451⟩,⟨⟨Z571,(R Z5122 u48 48),Z571,Z571⟩,⟨(R u93 Z1490 93),Z6394,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2508 113),(R Z7305 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4314,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z924 84),(R Z5616 u63 63),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R (R Z1865 u98 98) u99 99),Z6745,(R (R Z1865 u98 98) u99 99),(R (R Z1865 u98 98) u99 99)⟩,⟨(R u56 Z2844 56),Z7509,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z287,(R (R Z4766 u8 8) u62 62),Z287,Z287⟩,⟨Z1142,Z5988,Z1142,Z1142⟩,⟨Z2166,Z6863,Z2166,Z2166⟩,⟨(R u60 Z3067 60),Z7725,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z491,(R Z4916 u48 48),Z491,Z491⟩,⟨Z1368,Z6228,Z1368,Z1368⟩,⟨(R u109 Z2320 109),Z7185,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3493⟩,⟨⟨Z594,(R (R Z5185 u48 48) u62 62),Z594,Z594⟩,⟨(R u93 Z1531 93),(R Z6460 u99 99),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2526 49),(R Z7363 u99 99),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4434,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1017 84),(R Z5697 u63 63),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1964,Z6773,Z1964,Z1964⟩,⟨(R u64 (R u56 Z2860 56) 64),Z7544,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z4811 u8 8) u62 62),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1190,Z6030,Z1190,Z1190⟩,⟨Z2219,(R Z6943 u80 80),Z2219,Z2219⟩,⟨(R Z3260 u128 128),Z7800,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z510,(R Z4991 u32 32),Z510,Z510⟩,⟨Z1407,Z6274,Z1407,Z1407⟩,⟨(R u109 Z2360 109),Z7209,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3542⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5267 u32 32) u63 63),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1592 93),Z6508,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2586 49),(R Z7404 u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,(R Z3996 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4084,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z750,Z5474,Z750,Z750⟩,⟨Z1774,(R Z6592 u99 99),Z1774,Z1774⟩,⟨(R u113 Z2714 113),(R (R Z7453 u80 80) u99 99),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u84 Z183 84),(R Z4588 u63 63),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1037 84),(R Z5777 u62 62),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u103 (R Z2028 u99 99) 103),(R Z6809 u99 99),(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨(R Z2998 u124 124),(R Z7656 u99 99),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z395,(R (R Z4848 u8 8) u63 63),Z395,Z395⟩,⟨(R u84 Z1244 84),Z6118,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2270,Z7028,Z2270,Z2270⟩,Z3372⟩,⟨⟨Z557,(R Z5045 u62 62),Z557,Z557⟩,⟨(R u84 Z1453 84),Z6354,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R Z2482 u128 128),Z7272,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3613⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R Z4184 u62 62),(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5580 u48 48) u63 63),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u34 Z1829 34),Z6678,(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨(R Z2783 u120 120),Z7489,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z267,(R Z4744 u8 8),Z267,Z267⟩,⟨Z1111,Z5966,Z1111,Z1111⟩,⟨(R u109 Z2110 109),(R Z6848 u99 99),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z3055 60),(R Z7699 u99 99),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z469,(R (R Z4884 u8 8) u48 48),Z469,Z469⟩,⟨Z1330,Z6188,Z1330,Z1330⟩,⟨(R u45 Z2302 45),Z7112,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3456⟩,⟨⟨Z575,(R Z5138 u32 32),Z575,Z575⟩,⟨(R u93 Z1494 93),(R Z6414 u99 99),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2512 113),(R Z7311 u99 99),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4330,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z934,(R (R Z5645 u48 48) u62 62),Z934,Z934⟩,⟨Z1871,Z6752,Z1871,Z1871⟩,⟨(R u64 (R u56 Z2848 56) 64),Z7515,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨Z291,(R Z4772 u8 8),Z291,Z291⟩,⟨Z1147,Z6002,Z1147,Z1147⟩,⟨(R Z2183 u98 98),Z6872,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u64 (R u60 Z3071 60) 64),(R Z7772 u99 99),(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨Z498,(R Z4935 u62 62),Z498,Z498⟩,⟨Z1381,Z6242,Z1381,Z1381⟩,⟨(R u109 Z2324 109),(R Z7191 u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3500⟩,⟨⟨Z601,(R Z5221 u63 63),Z601,Z601⟩,⟨(R u93 Z1535 93),Z6470,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2531 49),Z7372,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3868⟩⟩,⟨⟨⟨Z141,(R Z4466 u63 63),Z141,Z141⟩,⟨(R u84 Z1021 84),(R (R Z5715 u32 32) u62 62),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1972 u98 98),Z6777,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u113 Z2928 113),Z7555,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u103 Z333 103),(R Z4819 u8 8),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1196,Z6046,Z1196,Z1196⟩,⟨(R Z2236 u99 99),Z6951,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3318,Z7810,Z3318,Z3318⟩⟩,⟨⟨Z518,(R Z5001 u63 63),Z518,Z518⟩,⟨Z1411,Z6288,Z1411,Z1411⟩,⟨(R u109 Z2364 109),Z7230,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3550⟩,⟨⟨Z682,(R Z5276 u63 63),Z682,Z682⟩,⟨Z1637,Z6516,Z1637,Z1637⟩,⟨(R u49 Z2590 49),(R (R Z7414 u80 80) u99 99),(R u49 Z2590 49),(R u49 Z2590 49)⟩,(R Z4010 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4118 u63 63),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z773 u80 80),(R Z5493 u63 63),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1791 u33 33) u39 39),Z6610,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨Z2734,(R (R Z7459 u80 80) u99 99),Z2734,Z2734⟩⟩,⟨⟨(R u84 Z187 84),(R Z4666 u62 62),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1041 84),(R (R Z5788 u62 62) u63 63),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u103 Z2057 103),Z6815,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z3038,Z7662,Z3038,Z3038⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z4853 u8 8) u32 32),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u93 Z1286 93),Z6138,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2277,(R Z7059 u99 99),Z2277,Z2277⟩,Z3382⟩,⟨⟨Z562,(R Z5072 u63 63),Z562,Z562⟩,⟨(R u29 Z1473 29),Z6370,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2486 u80 80) u128 128),Z7281,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4202,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z904 u20 20),(R Z5601 u32 32),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u34 Z1833 34),Z6723,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨Z2787,Z7494,Z2787,Z2787⟩⟩,⟨⟨Z275,(R Z4751 u8 8),Z275,Z275⟩,⟨Z1124,Z5976,Z1124,Z1124⟩,⟨(R u109 Z2122 109),(R Z6852 u99 99),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u64 (R u60 Z3059 60) 64),Z7707,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨Z478,(R (R Z4892 u8 8) u62 62),Z478,Z478⟩,⟨Z1353,Z6202,Z1353,Z1353⟩,⟨(R u45 Z2312 45),(R Z7140 u99 99),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3463⟩,⟨⟨Z579,Z5148,Z579,Z579⟩,⟨(R u93 Z1499 93),Z6426,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2516 113),(R Z7323 u99 99),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4362 u62 62),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z960 u20 20),(R Z5657 u32 32),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1924,Z6758,Z1924,Z1924⟩,⟨(R u56 Z2852 56),(R Z7533 u99 99),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z295,(R (R Z4779 u8 8) u48 48),Z295,Z295⟩,⟨Z1158,Z6010,Z1158,Z1158⟩,⟨(R Z2188 u98 98),Z6878,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7777 u99 99),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z502,(R Z4964 u62 62),Z502,Z502⟩,⟨Z1392,Z6248,Z1392,Z1392⟩,⟨Z2329,(R Z7197 u80 80),Z2329,Z2329⟩,Z3506⟩,⟨⟨Z611,(R Z5245 u62 62),Z611,Z611⟩,⟨(R u29 Z1565 29),Z6482,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2552 113),Z7386,(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R Z3976 u8 8)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4512 u63 63),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u84 Z1025 84),(R (R Z5724 u32 32) u63 63),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1976 u98 98),(R Z6787 u80 80),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2946,(R Z7599 u99 99),Z2946,Z2946⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4825 u8 8) u63 63),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1201,Z6060,Z1201,Z1201⟩,⟨(R Z2240 u99 99),Z6975,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3325,Z7819,Z3325,Z3325⟩⟩,⟨⟨Z531,(R (R Z5010 u32 32) u62 62),Z531,Z531⟩,⟨(R u60 Z1417 60),(R Z6306 u80 80),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2409 109),(R Z7239 u99 99),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3570⟩,⟨⟨Z696,(R (R Z5305 u48 48) u62 62),Z696,Z696⟩,⟨(R (R Z1655 u80 80) u128 128),Z6528,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2605 113),(R (R Z7425 u80 80) u99 99),(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R (R Z4032 u8 8) u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4052,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z720 u80 80),(R Z5441 u62 62),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6578 u99 99),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2628,(R Z7432 u80 80),Z2628,Z2628⟩⟩,⟨⟨Z174,(R (R Z4536 u32 32) u48 48),Z174,Z174⟩,⟨(R u84 Z1030 84),(R (R Z5741 u32 32) u62 62),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u103 Z2013 103),(R Z6797 u99 99),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2989,Z7625,Z2989,Z2989⟩⟩,⟨⟨Z382,(R (R Z4833 u8 8) u48 48),Z382,Z382⟩,⟨Z1230,Z6082,Z1230,Z1230⟩,⟨(R u60 Z2250 60),(R Z7002 u99 99),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3341,Z7834,Z3341,Z3341⟩⟩,⟨⟨Z544,(R Z5020 u63 63),Z544,Z544⟩,⟨(R u84 Z1441 84),(R Z6322 u80 80),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2420 109),(R Z7258 u99 99),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4136,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z799 u8 8) u48 48),(R Z5519 u62 62),(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,⟨(R u34 Z1822 34),Z6654,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2770,(R Z7471 u80 80),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z221 65),(R Z4733 u8 8),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1077 93),(R (R Z5856 u48 48) u63 63),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2065 103),Z6824,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R Z3047 u124 124),Z7673,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4862 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1307,Z6156,Z1307,Z1307⟩,⟨(R Z2289 u124 124),Z7084,(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3432⟩,⟨⟨Z567,(R Z5101 u63 63),Z567,Z567⟩,⟨(R u93 Z1487 93),Z6382,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 (R Z2505 u33 33) 49),(R Z7300 u80 80),(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4246 u62 62),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z921 84),Z5610,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1862,(R Z6739 u99 99),Z1862,Z1862⟩,⟨(R u56 Z2841 56),Z7505,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z284,(R Z4758 u8 8),Z284,Z284⟩,⟨Z1135,Z5983,Z1135,Z1135⟩,⟨(R u34 Z2156 34),Z6858,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R u64 (R u60 Z3064 60) 64),Z7721,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨Z486,Z4906,Z486,Z486⟩,⟨Z1358,Z6216,Z1358,Z1358⟩,⟨(R u109 Z2317 109),(R Z7179 u99 99),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3488⟩,⟨⟨Z585,(R Z5163 u62 62),Z585,Z585⟩,⟨(R u93 Z1528 93),Z6450,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2522,Z7346,Z2522,Z2522⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4384,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z979,(R Z5670 u62 62),Z979,Z979⟩,⟨Z1948,Z6766,Z1948,Z1948⟩,⟨(R u64 (R u56 Z2857 56) 64),Z7541,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z300,(R Z4803 u8 8),Z300,Z300⟩,⟨Z1177,Z6020,Z1177,Z1177⟩,⟨Z2209,(R (R Z6937 u80 80) u99 99),Z2209,Z2209⟩,⟨(R Z3208 u128 128),(R Z7788 u99 99),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z507,Z4981,Z507,Z507⟩,⟨Z1402,Z6268,Z1402,Z1402⟩,⟨(R u109 Z2357 109),Z7204,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3533⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5258 u32 32),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1583 93),(R Z6500 u99 99),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2576 49),(R Z7400 u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R Z3990 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4070,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z732,(R (R Z5459 u32 32) u48 48),Z732,Z732⟩,⟨(R u34 (R Z1736 u33 33) 34),(R Z6586 u99 99),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7439 u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u84 Z179 84),Z4553,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1034 84),(R Z5759 u62 62),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u103 (R Z2025 u99 99) 103),Z6802,(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨(R Z2994 u124 124),(R Z7653 u99 99),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z389,(R Z4839 u8 8),Z389,Z389⟩,⟨(R u84 Z1238 84),Z6106,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u60 Z2262 60),Z7016,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3355,Z7846,Z3355,Z3355⟩⟩,⟨⟨Z548,(R Z5040 u62 62),Z548,Z548⟩,⟨(R u84 Z1447 84),(R Z6334 u80 80),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2424 109),(R Z7263 u99 99),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4152,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5537 u32 32) u48 48),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1826,Z6666,Z1826,Z1826⟩,⟨Z2780,(R Z7481 u80 80),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z233 65),(R Z4738 u8 8),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1095,Z5958,Z1095,Z1095⟩,⟨(R Z2082 u120 120),Z6831,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3051,Z7683,Z3051,Z3051⟩⟩,⟨⟨Z459,(R (R Z4871 u8 8) u48 48),Z459,Z459⟩,⟨Z1323,(R Z6175 u80 80),Z1323,Z1323⟩,⟨(R Z2294 u124 124),Z7089,(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3452⟩,⟨⟨Z572,(R Z5125 u62 62),Z572,Z572⟩,⟨(R u93 Z1491 93),Z6402,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2509 113),Z7307,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3707⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4316,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u84 Z925 84),(R Z5623 u62 62),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R (R Z1866 u98 98) u99 99),Z6746,(R (R Z1866 u98 98) u99 99),(R (R Z1866 u98 98) u99 99)⟩,⟨(R u64 (R u56 Z2845 56) 64),Z7510,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨Z288,(R (R Z4767 u8 8) u63 63),Z288,Z288⟩,⟨Z1143,(R Z5994 u99 99),Z1143,Z1143⟩,⟨Z2174,Z6864,Z2174,Z2174⟩,⟨(R u60 Z3068 60),(R Z7769 u99 99),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z492,(R Z4919 u62 62),Z492,Z492⟩,⟨Z1369,(R Z6234 u80 80),Z1369,Z1369⟩,⟨(R u109 Z2321 109),Z7186,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3495⟩,⟨⟨Z595,(R (R Z5186 u48 48) u63 63),Z595,Z595⟩,⟨(R u93 Z1532 93),Z6462,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 (R u34 Z2528 34) 49),(R Z7364 u99 99),(R u49 (R u34 Z2528 34) 49),(R u49 (R u34 Z2528 34) 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4450 u48 48),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1018 84),(R (R Z5700 u48 48) u62 62),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1965,Z6774,Z1965,Z1965⟩,⟨(R u49 Z2895 49),Z7546,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4812 u8 8) u63 63),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1192,Z6034,Z1192,Z1192⟩,⟨Z2221,(R Z6944 u80 80),Z2221,Z2221⟩,⟨(R Z3261 u128 128),Z7803,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z511,Z4992,Z511,Z511⟩,⟨Z1408,Z6280,Z1408,Z1408⟩,⟨(R u109 Z2361 109),Z7210,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3545⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5271,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1593 93),Z6510,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2587 49),(R Z7405 u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,(R Z3998 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4088,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z767,(R Z5479 u62 62),Z767,Z767⟩,⟨(R (R Z1787 u33 33) u39 39),(R Z6594 u99 99),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u113 Z2719 113),(R (R Z7454 u80 80) u99 99),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u84 Z184 84),(R Z4604 u48 48),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1038 84),(R Z5778 u63 63),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u103 (R Z2029 u99 99) 103),Z6810,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2999,(R Z7657 u99 99),Z2999,Z2999⟩⟩,⟨⟨Z398,(R (R Z4849 u8 8) u32 32),Z398,Z398⟩,⟨(R Z1251 u120 120),Z6122,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2272,Z7029,Z2272,Z2272⟩,Z3373⟩,⟨⟨Z559,(R (R Z5049 u48 48) u62 62),Z559,Z559⟩,⟨(R u84 Z1456 84),Z6358,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R Z2483 u80 80),Z7275,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4186 u63 63),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5587 u32 32),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u34 Z1830 34),Z6682,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R Z2784 u120 120),Z7490,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4746 u8 8) u48 48),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1114,Z5968,Z1114,Z1114⟩,⟨(R u109 Z2115 109),(R Z6849 u99 99),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z3056 60),(R Z7700 u99 99),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z471,(R (R Z4887 u8 8) u62 62),Z471,Z471⟩,⟨Z1347,Z6192,Z1347,Z1347⟩,⟨(R u45 Z2304 45),(R Z7137 u99 99),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3458⟩,⟨⟨Z576,(R Z5141 u32 32),Z576,Z576⟩,⟨(R u93 Z1495 93),(R Z6416 u99 99),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2513 113),Z7312,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4332,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z936,(R (R Z5646 u48 48) u63 63),Z936,Z936⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6753,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u64 (R u56 Z2849 56) 64),Z7516,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨Z292,(R (R Z4773 u8 8) u32 32),Z292,Z292⟩,⟨Z1148,Z6004,Z1148,Z1148⟩,⟨(R Z2184 u98 98),Z6874,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u60 Z3072 60),(R Z7773 u99 99),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z499,Z4956,Z499,Z499⟩,⟨Z1382,Z6244,Z1382,Z1382⟩,⟨(R u109 Z2325 109),(R (R Z7193 u80 80) u99 99),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3501⟩,⟨⟨Z605,(R Z5230 u48 48),Z605,Z605⟩,⟨(R u93 Z1536 93),Z6472,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 (R u34 Z2532 34) 49),Z7375,(R u49 (R u34 Z2532 34) 49),(R u49 (R u34 Z2532 34) 49)⟩,Z3875⟩⟩,⟨⟨⟨Z150,(R Z4472 u32 32),Z150,Z150⟩,⟨(R u84 Z1022 84),(R (R Z5716 u32 32) u63 63),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1973 u98 98),(R Z6781 u80 80),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u113 Z2933 113),Z7559,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u103 Z335 103),(R Z4820 u8 8),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1197,Z6050,Z1197,Z1197⟩,⟨(R Z2237 u99 99),Z6952,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3319,Z7812,Z3319,Z3319⟩⟩,⟨⟨Z519,(R Z5002 u32 32),Z519,Z519⟩,⟨Z1412,(R Z6294 u80 80),Z1412,Z1412⟩,⟨(R u109 Z2365 109),Z7232,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3563⟩,⟨⟨Z693,(R Z5283 u62 62),Z693,Z693⟩,⟨Z1643,Z6518,Z1643,Z1643⟩,⟨(R u49 Z2591 49),(R Z7420 u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R Z4012 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4120 u63 63),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z774 u80 80),(R Z5494 u48 48),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1818,Z6624,Z1818,Z1818⟩,⟨(R u56 Z2737 56),(R Z7462 u80 80),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z189,(R (R Z4702 u48 48) u62 62),Z189,Z189⟩,⟨Z1042,(R (R Z5810 u48 48) u63 63),Z1042,Z1042⟩,⟨(R u103 Z2058 103),Z6818,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z3042,Z7664,Z3042,Z3042⟩⟩,⟨⟨(R Z405 u80 80),(R (R (R Z4854 u8 8) u32 32) u48 48),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u93 Z1287 93),Z6146,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2279,(R Z7068 u80 80),Z2279,Z2279⟩,Z3385⟩,⟨⟨Z563,(R Z5091 u32 32),Z563,Z563⟩,⟨(R u29 Z1483 29),Z6372,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2487 u80 80) u128 128),Z7285,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,Z3641⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R Z4212 u32 32),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R Z906 u20 20),(R (R Z5603 u32 32) u48 48),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u34 Z1834 34),Z6726,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u103 Z2827 103),Z7495,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z276,(R Z4753 u8 8),Z276,Z276⟩,⟨Z1125,Z5978,Z1125,Z1125⟩,⟨Z2133,(R Z6853 u99 99),Z2133,Z2133⟩,⟨(R u60 Z3060 60),Z7708,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z480,(R (R Z4893 u8 8) u63 63),Z480,Z480⟩,⟨Z1354,Z6208,Z1354,Z1354⟩,⟨(R u109 Z2313 109),(R Z7142 u99 99),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3465⟩,⟨⟨Z580,Z5150,Z580,Z580⟩,⟨(R u29 Z1505 29),Z6428,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2517 113),(R Z7334 u99 99),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4364 u62 62),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z967 84),(R (R Z5658 u32 32) u48 48),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u34 Z1925 34),Z6759,(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R u56 Z2853 56),(R Z7534 u99 99),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z296,(R (R Z4783 u8 8) u63 63),Z296,Z296⟩,⟨Z1160,Z6012,Z1160,Z1160⟩,⟨Z2189,Z6879,Z2189,Z2189⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7780 u99 99),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z503,Z4969,Z503,Z503⟩,⟨Z1394,Z6252,Z1394,Z1394⟩,⟨(R u45 Z2334 45),(R Z7199 u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3527⟩,⟨⟨(R Z612 u80 80),(R Z5247 u32 32),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1567 29),Z6484,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2553 113),Z7390,(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R Z3978 u8 8)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4516 u32 32),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1026 84),(R (R Z5733 u32 32) u48 48),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u103 Z2006 103),(R Z6788 u80 80),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u60 Z2962 60),(R Z7600 u99 99),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4827 u8 8) u32 32),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u56 Z1205 56),(R Z6066 u99 99),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R Z2241 u99 99),Z6976,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3328,Z7820,Z3328,Z3328⟩⟩,⟨⟨Z536,Z5012,Z536,Z536⟩,⟨(R u60 Z1423 60),(R Z6307 u80 80),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7240,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3572⟩,⟨⟨Z714,(R (R Z5306 u48 48) u63 63),Z714,Z714⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z6570 u99 99),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2612 113),(R Z7426 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R (R Z4042 u8 8) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4062,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z721 u80 80),(R Z5442 u63 63),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u34 Z1723 34),(R Z6580 u99 99),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R Z7435 u80 80) u99 99),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z4546 u32 32) u62 62),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z1031 84),(R (R (R Z5745 u32 32) u48 48) u62 62),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u103 Z2019 103),Z6798,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2990,Z7635,Z2990,Z2990⟩⟩,⟨⟨Z383,(R (R Z4836 u8 8) u62 62),Z383,Z383⟩,⟨(R u84 Z1232 84),Z6083,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2251,(R Z7003 u99 99),Z2251,Z2251⟩,⟨Z3351,Z7835,Z3351,Z3351⟩⟩,⟨⟨Z545,(R Z5024 u48 48),Z545,Z545⟩,⟨Z1442,(R Z6326 u80 80),Z1442,Z1442⟩,⟨(R u109 Z2421 109),(R Z7259 u99 99),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4138,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z802 u8 8) u32 32) u48 48),Z5526,(R (R (R Z802 u8 8) u32 32) u48 48),(R (R (R Z802 u8 8) u32 32) u48 48)⟩,⟨Z1823,Z6658,Z1823,Z1823⟩,⟨Z2777,(R Z7472 u80 80),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z226 65),(R Z4734 u8 8),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1082 93),(R (R (R Z5868 u48 48) u62 62) u63 63),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2067,Z6825,Z2067,Z2067⟩,⟨(R Z3048 u124 124),Z7676,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4863 u8 8) u48 48),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1315,Z6170,Z1315,Z1315⟩,⟨(R Z2291 u124 124),(R Z7086 u99 99),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3433⟩,⟨⟨Z568,(R Z5116 u32 32),Z568,Z568⟩,⟨(R u93 Z1488 93),Z6386,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2506 113),(R Z7301 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4248 u62 62),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z922 84),Z5611,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1863,Z6741,Z1863,Z1863⟩,⟨(R u64 (R u56 Z2842 56) 64),Z7506,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨Z285,(R Z4761 u8 8),Z285,Z285⟩,⟨Z1137,Z5984,Z1137,Z1137⟩,⟨Z2159,Z6859,Z2159,Z2159⟩,⟨(R u64 (R u60 Z3065 60) 64),Z7723,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨Z488,(R Z4910 u32 32),Z488,Z488⟩,⟨Z1359,Z6218,Z1359,Z1359⟩,⟨(R u109 Z2318 109),Z7182,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3489⟩,⟨⟨Z588,(R Z5176 u62 62),Z588,Z588⟩,⟨(R u93 Z1529 93),Z6452,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2523 49),Z7347,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4388,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z988,(R Z5671 u63 63),Z988,Z988⟩,⟨Z1953,Z6768,Z1953,Z1953⟩,⟨(R u64 (R u56 Z2858 56) 64),Z7542,(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z314,(R Z4804 u8 8),Z314,Z314⟩,⟨Z1184,Z6022,Z1184,Z1184⟩,⟨Z2212,(R Z6939 u80 80),Z2212,Z2212⟩,⟨Z3209,(R Z7789 u99 99),Z3209,Z3209⟩⟩,⟨⟨Z508,(R Z4986 u48 48),Z508,Z508⟩,⟨Z1403,Z6270,Z1403,Z1403⟩,⟨(R u109 Z2358 109),(R Z7206 u99 99),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3536⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5263 u32 32) u48 48),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1590 93),Z6502,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2578 49),(R (R Z7402 u80 80) u99 99),(R u49 Z2578 49),(R u49 Z2578 49)⟩,(R Z3992 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4080 u32 32),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z745,Z5464,Z745,Z745⟩,⟨(R u34 (R Z1737 u33 33) 34),(R Z6588 u99 99),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u113 Z2708 113),(R Z7441 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z180,Z4556,Z180,Z180⟩,⟨(R u84 Z1035 84),(R Z5772 u62 62),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u103 (R Z2026 u99 99) 103),Z6803,(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨(R Z2995 u124 124),(R Z7654 u99 99),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z391,(R (R Z4844 u8 8) u48 48),Z391,Z391⟩,⟨(R u84 Z1239 84),(R Z6110 u80 80),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R Z2264 u48 48),Z7017,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3357⟩,⟨⟨Z551,(R Z5041 u63 63),Z551,Z551⟩,⟨(R u84 Z1450 84),(R Z6340 u80 80),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2466,Z7266,Z2466,Z2466⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4156,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5549 u62 62),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1827,Z6668,Z1827,Z1827⟩,⟨(R Z2781 u120 120),(R Z7484 u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z247,(R (R Z4740 u8 8) u32 32),Z247,Z247⟩,⟨Z1107,Z5960,Z1107,Z1107⟩,⟨Z2083,Z6833,Z2083,Z2083⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z7697 u99 99),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨Z462,(R (R Z4874 u8 8) u62 62),Z462,Z462⟩,⟨Z1327,Z6178,Z1327,Z1327⟩,⟨(R u45 Z2297 45),Z7092,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3454⟩,⟨⟨Z573,(R Z5126 u63 63),Z573,Z573⟩,⟨(R u93 Z1492 93),Z6404,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2510 113),Z7308,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3708⟩⟩,⟨⟨⟨Z88,Z4318,Z88,Z88⟩,⟨Z926,(R Z5633 u48 48),Z926,Z926⟩,⟨(R (R Z1867 u98 98) u99 99),Z6750,(R (R Z1867 u98 98) u99 99),(R (R Z1867 u98 98) u99 99)⟩,⟨(R u56 Z2846 56),(R Z7513 u99 99),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z289,(R Z4769 u8 8),Z289,Z289⟩,⟨Z1144,(R Z5996 u99 99),Z1144,Z1144⟩,⟨Z2175,Z6865,Z2175,Z2175⟩,⟨(R u64 (R u60 Z3069 60) 64),(R Z7770 u99 99),(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨Z496,Z4927,Z496,Z496⟩,⟨Z1370,(R Z6235 u80 80),Z1370,Z1370⟩,⟨(R u109 Z2322 109),(R Z7188 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3496⟩,⟨⟨Z599,(R (R Z5192 u62 62) u63 63),Z599,Z599⟩,⟨(R u93 Z1533 93),Z6466,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2529 49),(R Z7368 u99 99),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4452 u48 48),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1019 84),(R (R Z5701 u48 48) u63 63),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1966,Z6775,Z1966,Z1966⟩,⟨(R u113 Z2921 113),Z7547,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R (R Z4815 u8 8) u32 32),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1193,Z6038,Z1193,Z1193⟩,⟨Z2222,Z6948,Z2222,Z2222⟩,⟨Z3263,Z7806,Z3263,Z3263⟩⟩,⟨⟨Z512,Z4996,Z512,Z512⟩,⟨Z1409,Z6284,Z1409,Z1409⟩,⟨(R u109 Z2362 109),Z7227,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3546⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5272 u48 48),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1594 93),Z6512,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2588 49),(R Z7408 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R (R Z4006 u8 8) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4114 u62 62),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z771 u80 80),(R Z5489 u48 48),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z6596 u99 99),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u113 Z2720 113),(R (R Z7455 u80 80) u99 99),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z185,(R Z4616 u62 62),Z185,Z185⟩,⟨(R u84 Z1039 84),(R (R Z5781 u48 48) u62 62),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z2030,Z6811,Z2030,Z2030⟩,⟨(R u60 Z3009 60),(R Z7658 u99 99),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4850 u8 8) u32 32),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u29 Z1255 29),Z6128,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2273,Z7039,Z2273,Z2273⟩,Z3375⟩,⟨⟨Z560,(R (R Z5050 u48 48) u63 63),Z560,Z560⟩,⟨(R Z1462 u124 124),(R Z6366 u99 99),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R (R Z2484 u80 80) u128 128),Z7278,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4194,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z883,(R Z5593 u48 48),Z883,Z883⟩,⟨(R u34 Z1831 34),Z6684,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨Z2785,(R Z7492 u99 99),Z2785,Z2785⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4749 u8 8) u62 62),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1117,(R Z5970 u80 80),Z1117,Z1117⟩,⟨(R u109 Z2116 109),(R Z6850 u99 99),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u64 (R u60 Z3057 60) 64),(R Z7703 u99 99),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨Z472,(R (R Z4888 u8 8) u63 63),Z472,Z472⟩,⟨Z1348,(R Z6198 u99 99),Z1348,Z1348⟩,⟨(R u45 Z2306 45),(R Z7138 u99 99),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3460⟩,⟨⟨Z577,(R (R Z5143 u32 32) u48 48),Z577,Z577⟩,⟨(R u93 Z1496 93),Z6418,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2514 113),Z7313,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4334,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z957 u20 20),(R (R Z5652 u62 62) u63 63),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6755 u99 99),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u56 Z2850 56),(R Z7531 u99 99),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z293,(R Z4774 u8 8),Z293,Z293⟩,⟨Z1154,Z6006,Z1154,Z1154⟩,⟨(R Z2186 u98 98),Z6875,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7774 u99 99),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z500,Z4957,Z500,Z500⟩,⟨Z1383,Z6246,Z1383,Z1383⟩,⟨(R u109 Z2326 109),(R Z7194 u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3503⟩,⟨⟨Z606,Z5237,Z606,Z606⟩,⟨Z1553,Z6474,Z1553,Z1553⟩,⟨(R u113 Z2549 113),Z7377,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z4492,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u84 Z1023 84),(R (R Z5720 u32 32) u48 48),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1974,(R (R Z6784 u80 80) u99 99),Z1974,Z1974⟩,⟨(R u113 Z2934 113),Z7572,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4821 u8 8) u48 48),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1198,Z6054,Z1198,Z1198⟩,⟨Z2238,Z6953,Z2238,Z2238⟩,⟨Z3320,Z7813,Z3320,Z3320⟩⟩,⟨⟨Z522,(R Z5005 u32 32),Z522,Z522⟩,⟨Z1413,(R Z6298 u80 80),Z1413,Z1413⟩,⟨Z2382,Z7233,Z2382,Z2382⟩,Z3564⟩,⟨⟨Z694,(R Z5296 u62 62),Z694,Z694⟩,⟨(R Z1653 u80 80),Z6520,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2602 113),(R Z7421 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R Z4016 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4130,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z776,(R (R Z5502 u48 48) u63 63),Z776,Z776⟩,⟨(R u34 Z1819 34),Z6630,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u56 Z2750 56),(R Z7463 u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z194,(R (R Z4706 u48 48) u63 63),Z194,Z194⟩,⟨(R u29 Z1044 29),(R (R Z5816 u62 62) u63 63),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2060 103),(R Z6820 u99 99),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z3043,Z7665,Z3043,Z3043⟩⟩,⟨⟨Z406,(R (R (R Z4857 u8 8) u32 32) u62 62),Z406,Z406⟩,⟨(R u93 Z1292 93),Z6148,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2281,(R Z7080 u80 80),Z2281,Z2281⟩,Z3413⟩,⟨⟨Z564,Z5093,Z564,Z564⟩,⟨(R u93 Z1484 93),Z6374,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2490 49),(R Z7295 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z4214,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R Z907 u20 20),(R (R Z5606 u32 32) u62 62),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1835,Z6731,Z1835,Z1835⟩,⟨(R u103 Z2830 103),Z7501,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z277,(R Z4754 u8 8),Z277,Z277⟩,⟨Z1131,Z5980,Z1131,Z1131⟩,⟨Z2136,(R Z6854 u99 99),Z2136,Z2136⟩,⟨(R u60 Z3061 60),Z7712,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z482,(R (R (R Z4896 u8 8) u48 48) u62 62),Z482,Z482⟩,⟨Z1355,Z6210,Z1355,Z1355⟩,⟨(R u109 Z2314 109),Z7152,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3469⟩,⟨⟨Z582,(R Z5152 u48 48),Z582,Z582⟩,⟨(R u29 Z1506 29),Z6430,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2518 113),Z7337,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4366 u63 63),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z968 84),(R (R Z5661 u32 32) u62 62),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u34 Z1936 34),Z6760,(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨(R u64 (R u56 Z2854 56) 64),(R Z7536 u99 99),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z297,(R Z4799 u8 8),Z297,Z297⟩,⟨Z1167,Z6014,Z1167,Z1167⟩,⟨Z2197,Z6903,Z2197,Z2197⟩,⟨(R Z3205 u128 128),(R Z7782 u99 99),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z504,(R Z4974 u48 48),Z504,Z504⟩,⟨Z1395,(R Z6258 u99 99),Z1395,Z1395⟩,⟨(R u45 Z2336 45),(R Z7200 u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3528⟩,⟨⟨(R Z616 u80 80),(R Z5253 u48 48),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1580 93),Z6486,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2555 113),Z7393,(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R Z3980 u8 8)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R Z4520 u32 32),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R u84 Z1027 84),(R (R Z5736 u32 32) u62 62),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u103 Z2007 103),(R Z6791 u80 80),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R Z2971 u62 62),Z7608,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4828 u8 8),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R (R (R Z1222 u8 8) u20 20) u32 32),Z6070,(R (R (R Z1222 u8 8) u20 20) u32 32),(R (R (R Z1222 u8 8) u20 20) u32 32)⟩,⟨Z2242,(R Z6983 u99 99),Z2242,Z2242⟩,⟨Z3333,Z7821,Z3333,Z3333⟩⟩,⟨⟨Z539,Z5014,Z539,Z539⟩,⟨(R u60 Z1429 60),(R (R Z6314 u80 80) u99 99),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2411 109),Z7242,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3574⟩,⟨⟨Z715,(R (R Z5312 u62 62) u63 63),Z715,Z715⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z6572 u99 99),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2614 113),(R Z7428 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R (R Z4044 u8 8) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4064,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z724,(R Z5449 u48 48),Z724,Z724⟩,⟨(R u34 (R Z1734 u33 33) 34),(R Z6582 u99 99),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u84 Z2664 84),(R Z7436 u80 80),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u84 Z177 84),(R (R Z4548 u32 32) u62 62),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1032 84),(R (R (R Z5746 u32 32) u48 48) u63 63),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u103 Z2023 103),Z6799,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2991,Z7639,Z2991,Z2991⟩⟩,⟨⟨Z385,(R (R Z4837 u8 8) u63 63),Z385,Z385⟩,⟨(R u84 Z1233 84),Z6086,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R u60 Z2252 60),(R Z7004 u99 99),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3352,Z7843,Z3352,Z3352⟩⟩,⟨⟨Z546,(R Z5027 u62 62),Z546,Z546⟩,⟨(R u84 Z1444 84),(R Z6328 u80 80),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z7260 u99 99),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4148 u32 32),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z803 u8 8) u32 32) u48 48),(R Z5530 u62 62),(R (R (R Z803 u8 8) u32 32) u48 48),(R (R (R Z803 u8 8) u32 32) u48 48)⟩,⟨Z1824,Z6660,Z1824,Z1824⟩,⟨Z2778,(R Z7476 u80 80),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z227 65),(R Z4736 u8 8),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1083 93),Z5935,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2071,Z6826,Z2071,Z2071⟩,⟨(R Z3049 u124 124),Z7679,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4866 u8 8) u62 62),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1321,Z6172,Z1321,Z1321⟩,⟨(R Z2292 u124 124),Z7087,(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3434⟩,⟨⟨Z570,Z5117,Z570,Z570⟩,⟨(R u93 Z1489 93),Z6390,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2507 113),(R Z7302 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4250 u63 63),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z923 84),(R Z5615 u62 62),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1864,Z6744,Z1864,Z1864⟩,⟨(R u56 Z2843 56),Z7508,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z286,(R (R Z4763 u8 8) u48 48),Z286,Z286⟩,⟨Z1140,Z5986,Z1140,Z1140⟩,⟨Z2165,Z6860,Z2165,Z2165⟩,⟨(R u60 Z3066 60),Z7724,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z489,Z4911,Z489,Z489⟩,⟨Z1360,Z6224,Z1360,Z1360⟩,⟨(R u109 Z2319 109),Z7183,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3491⟩,⟨⟨Z593,(R Z5177 u63 63),Z593,Z593⟩,⟨(R u93 Z1530 93),(R Z6458 u99 99),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 (R u34 Z2525 34) 49),(R Z7362 u99 99),(R u49 (R u34 Z2525 34) 49),(R u49 (R u34 Z2525 34) 49)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4418 u63 63),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1016 84),(R Z5693 u48 48),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1954,(R Z6770 u99 99),Z1954,Z1954⟩,⟨(R u56 Z2859 56),Z7543,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4808 u8 8) u48 48),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1187,Z6024,Z1187,Z1187⟩,⟨Z2218,(R Z6940 u80 80),Z2218,Z2218⟩,⟨(R Z3258 u128 128),Z7797,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z509,(R Z4989 u62 62),Z509,Z509⟩,⟨Z1406,Z6272,Z1406,Z1406⟩,⟨(R u109 Z2359 109),Z7207,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3540⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5266 u32 32) u62 62),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1591 93),Z6504,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2579 49),(R Z7403 u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R Z3994 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4082,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z747,(R Z5471 u62 62),Z747,Z747⟩,⟨Z1773,(R Z6590 u99 99),Z1773,Z1773⟩,⟨(R u113 Z2713 113),(R Z7442 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4584 u62 62),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1036 84),(R Z5773 u63 63),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u103 Z2027 103),Z6806,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z2996 u124 124),(R Z7655 u99 99),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z392,(R (R Z4847 u8 8) u62 62),Z392,Z392⟩,⟨Z1241,Z6114,Z1241,Z1241⟩,⟨Z2269,Z7025,Z2269,Z2269⟩,Z3359⟩,⟨⟨Z556,(R Z5042 u48 48),Z556,Z556⟩,⟨Z1451,Z6350,Z1451,Z1451⟩,⟨Z2472,Z7267,Z2472,Z2472⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4182 u62 62),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5579 u48 48) u62 62),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1828,Z6674,Z1828,Z1828⟩,⟨(R Z2782 u120 120),(R Z7486 u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z255,(R Z4741 u8 8),Z255,Z255⟩,⟨Z1108,Z5962,Z1108,Z1108⟩,⟨(R u45 Z2084 45),Z6834,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z3054 60),(R Z7698 u99 99),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z466,(R (R Z4875 u8 8) u63 63),Z466,Z466⟩,⟨Z1329,Z6186,Z1329,Z1329⟩,⟨(R u45 Z2298 45),Z7093,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3455⟩,⟨⟨Z574,(R Z5127 u32 32),Z574,Z574⟩,⟨(R u93 Z1493 93),Z6408,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2511 113),Z7309,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4328 u32 32),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z928,(R Z5636 u62 62),Z928,Z928⟩,⟨(R (R Z1868 u98 98) u99 99),Z6751,(R (R Z1868 u98 98) u99 99),(R (R Z1868 u98 98) u99 99)⟩,⟨(R u56 Z2847 56),Z7514,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z290,(R Z4770 u8 8),Z290,Z290⟩,⟨Z1145,Z5998,Z1145,Z1145⟩,⟨Z2178,Z6869,Z2178,Z2178⟩,⟨(R u64 (R u60 Z3070 60) 64),(R Z7771 u99 99),(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨Z497,(R Z4932 u48 48),Z497,Z497⟩,⟨Z1380,Z6238,Z1380,Z1380⟩,⟨(R u109 Z2323 109),(R Z7190 u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3498⟩,⟨⟨Z600,(R Z5217 u48 48),Z600,Z600⟩,⟨(R u93 Z1534 93),Z6468,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 (R u34 Z2530 34) 49),Z7371,(R u49 (R u34 Z2530 34) 49),(R u49 (R u34 Z2530 34) 49)⟩,Z3866⟩⟩,⟨⟨⟨(R Z139 u99 99),(R Z4462 u62 62),(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u84 Z1020 84),(R (R Z5712 u32 32) u48 48),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1971 u98 98),Z6776,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u113 Z2927 113),Z7553,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u103 Z330 103),(R Z4816 u8 8),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1195,(R Z6042 u80 80),Z1195,Z1195⟩,⟨Z2225,(R Z6950 u99 99),Z2225,Z2225⟩,⟨Z3317,Z7809,Z3317,Z3317⟩⟩,⟨⟨Z516,(R Z4997 u48 48),Z516,Z516⟩,⟨Z1410,Z6286,Z1410,Z1410⟩,⟨(R u109 Z2363 109),(R Z7229 u99 99),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3547⟩,⟨⟨Z671,(R Z5275 u62 62),Z671,Z671⟩,⟨(R u93 Z1595 93),Z6514,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2589 49),(R Z7409 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,(R (R Z4008 u8 8) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4116 u62 62),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z772 u80 80),(R Z5492 u62 62),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1789 u33 33),Z6606,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2731,(R (R Z7458 u80 80) u99 99),Z2731,Z2731⟩⟩,⟨⟨(R u84 Z186 84),(R Z4654 u48 48),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1040 84),(R (R Z5782 u48 48) u63 63),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u56 Z2042 56),Z6813,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3037,Z7661,Z3037,Z3037⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4852 u8 8) u32 32),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1281 93),(R Z6134 u99 99),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2275,Z7054,Z2275,Z2275⟩,Z3378⟩,⟨⟨Z561,(R (R Z5056 u62 62) u63 63),Z561,Z561⟩,⟨(R u29 Z1469 29),(R Z6368 u99 99),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2485 u80 80) u128 128),Z7280,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z3633⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z4196,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z901,(R Z5596 u62 62),Z901,Z901⟩,⟨(R u34 Z1832 34),Z6696,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R Z2786 u120 120),Z7493,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z272,(R (R Z4750 u8 8) u63 63),Z272,Z272⟩,⟨Z1119,Z5974,Z1119,Z1119⟩,⟨(R u109 Z2121 109),(R Z6851 u99 99),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u64 (R u60 Z3058 60) 64),Z7706,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨Z475,(R (R Z4889 u8 8) u48 48),Z475,Z475⟩,⟨Z1349,(R Z6200 u99 99),Z1349,Z1349⟩,⟨(R u45 Z2307 45),(R Z7139 u99 99),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3462⟩,⟨⟨Z578,(R (R Z5146 u32 32) u62 62),Z578,Z578⟩,⟨(R u93 Z1497 93),Z6424,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2515 113),Z7314,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4336,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z959 u20 20),(R Z5656 u32 32),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6756,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u64 (R u56 Z2851 56) 64),(R Z7532 u99 99),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨Z294,(R Z4778 u8 8),Z294,Z294⟩,⟨Z1155,Z6008,Z1155,Z1155⟩,⟨(R Z2187 u98 98),Z6876,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7776 u99 99),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z501,(R Z4961 u48 48),Z501,Z501⟩,⟨Z1389,Z6247,Z1389,Z1389⟩,⟨(R u109 Z2328 109),(R Z7196 u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3505⟩,⟨⟨Z607,(R Z5242 u48 48),Z607,Z607⟩,⟨(R u29 Z1564 29),Z6478,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2550 113),Z7381,(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R Z3974 u8 8)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4510 u63 63),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u84 Z1024 84),(R (R Z5723 u32 32) u62 62),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1975 u98 98),(R Z6785 u80 80),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2942,(R Z7597 u99 99),Z2942,Z2942⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4824 u8 8) u62 62),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1199,Z6058,Z1199,Z1199⟩,⟨(R Z2239 u99 99),Z6954,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3321,Z7818,Z3321,Z3321⟩⟩,⟨⟨Z525,(R (R Z5007 u32 32) u48 48),Z525,Z525⟩,⟨Z1416,(R Z6302 u80 80),Z1416,Z1416⟩,⟨(R u45 Z2395 45),Z7235,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3566⟩,⟨⟨Z695,(R Z5298 u48 48),Z695,Z695⟩,⟨(R Z1654 u128 128),Z6524,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2603 113),(R Z7423 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R (R Z4030 u8 8) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4132,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z778,(R (R Z5508 u62 62) u63 63),Z778,Z778⟩,⟨(R u34 Z1820 34),Z6632,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨Z2768,(R Z7466 u80 80),Z2768,Z2768⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4730 u62 62) u63 63),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1070 93),(R Z5838 u48 48),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2061 103),Z6821,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z3044,Z7667,Z3044,Z3044⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4858 u8 8) u32 32) u63 63),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1293 93),Z6150,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2283,Z7082,Z2283,Z2283⟩,Z3417⟩,⟨⟨Z565,(R Z5097 u48 48),Z565,Z565⟩,⟨(R u93 Z1485 93),Z6378,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2496 49),(R (R Z7298 u80 80) u99 99),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4216,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z908,(R (R Z5607 u32 32) u63 63),Z908,Z908⟩,⟨Z1837,Z6732,Z1837,Z1837⟩,⟨(R u103 Z2833 103),(R Z7503 u99 99),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z281,(R Z4755 u8 8),Z281,Z281⟩,⟨Z1133,Z5981,Z1133,Z1133⟩,⟨(R u34 Z2150 34),Z6856,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨(R u60 Z3062 60),Z7713,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z483,(R (R (R Z4897 u8 8) u48 48) u63 63),Z483,Z483⟩,⟨Z1356,Z6212,Z1356,Z1356⟩,⟨(R u109 Z2315 109),Z7161,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3470⟩,⟨⟨Z583,(R Z5155 u62 62),Z583,Z583⟩,⟨(R u29 Z1508 29),Z6434,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2519 113),Z7341,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4368 u63 63),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z970 84),(R (R Z5662 u32 32) u63 63),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u34 Z1937 34),Z6761,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R u64 (R u56 Z2855 56) 64),Z7539,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z298,(R Z4800 u8 8),Z298,Z298⟩,⟨Z1169,Z6016,Z1169,Z1169⟩,⟨Z2198,Z6912,Z2198,Z2198⟩,⟨(R Z3206 u128 128),(R Z7785 u99 99),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z505,(R Z4977 u62 62),Z505,Z505⟩,⟨Z1396,(R Z6260 u99 99),Z1396,Z1396⟩,⟨(R u45 Z2338 45),Z7202,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3530⟩,⟨⟨(R Z617 u80 80),(R Z5256 u62 62),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1581 93),Z6488,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2557 113),(R Z7398 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R Z3982 u8 8)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(R Z4528 u32 32),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R u84 Z1028 84),(R (R Z5737 u32 32) u63 63),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u103 Z2011 103),Z6793,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2978,Z7612,Z2978,Z2978⟩⟩,⟨⟨Z347,(R Z4829 u8 8),Z347,Z347⟩,⟨(R u84 Z1228 84),Z6078,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u60 Z2245 60),Z6987,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3337,Z7824,Z3337,Z3337⟩⟩,⟨⟨Z541,(R Z5016 u48 48),Z541,Z541⟩,⟨(R (R Z1434 u20 20) u32 32),(R (R Z6316 u80 80) u99 99),(R (R Z1434 u20 20) u32 32),(R (R Z1434 u20 20) u32 32)⟩,⟨(R u109 Z2412 109),Z7243,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3575⟩,⟨⟨(R Z718 u80 80),Z5434,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z6574 u99 99),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2616 113),(R Z7429 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R (R Z4046 u8 8) u63 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26353 ok26353)
