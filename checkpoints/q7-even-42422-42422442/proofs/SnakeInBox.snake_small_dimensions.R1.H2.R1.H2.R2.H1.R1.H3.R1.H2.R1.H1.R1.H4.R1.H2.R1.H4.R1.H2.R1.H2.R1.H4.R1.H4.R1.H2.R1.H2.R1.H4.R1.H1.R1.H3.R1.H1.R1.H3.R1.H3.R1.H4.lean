import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s19772 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 918820093407363100) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068532865973856010252) (lf 82472901722126) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 8389402717) (lf 3408241)) (node (node (lf 15944059559947) (lf 774711502401011752) (lf 15944059559947) (lf 15944059559947)) (node (lf 1107986125593821334) (lf 15973679214) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 7584161893) (lf 878297596123529256)) (node (node (lf 1237015) (lf 918828890305691692) (lf 1237015) (lf 1237015)) (lf 57729259986953) (lf 8389566517) (lf 13087244400)) (node (node (lf 99517145063557) (lf 100063880544310) (lf 99517145063557) (lf 99517145063557)) (lf 53331750395977) (lf 3490079) (lf 109957605818384))) (node (node (node (lf 1409392645) (lf 756691605259616286) (lf 1409392645) (lf 1409392645)) (node (lf 96218744414351) (lf 1044953870738718740) (lf 96218744414351) (lf 96218744414351)) (lf 1585320401457348688) (lf 3539325)) (node (node (lf 774704907278172292) (lf 810740300225347624) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 516139) (lf 8560181070686570725444) (lf 516139) (lf 516139)) (lf 16040943787) (lf 107213927350316)) (node (node (lf 963870385950048390) (lf 7527091332868290822190) (lf 963870385950048390) (lf 963870385950048390)) (lf 119311039013001) (lf 135805189939383) (lf 810734797835190288)) (node (node (lf 96218610196615) (lf 117656066457686) (lf 96218610196615) (lf 96218610196615)) (lf 14430134419) (lf 3391797) (lf 6198817663272125448220))) (node (node (node (lf 9597689991) (lf 783713203023888414) (lf 9597689991) (lf 9597689991)) (node (lf 1482805) (lf 114360215797796) (lf 1482805) (lf 1482805)) (lf 7315726437) (lf 13087146000)) (node (node (lf 11745222791) (lf 92366493614120) (lf 11745222791) (lf 11745222791)) (lf 565315) (lf 130307833036972) (lf 98964368547892)) (node (node (lf 1286173) (lf 95665028595758) (lf 1286173) (lf 1286173)) (lf 59928551710789) (lf 2015470) (lf 92366493253648)) (node (node (lf 57728185999399) (lf 7674521149379438624776) (lf 57728185999399) (lf 57728185999399)) (lf 119311441748119) (lf 3342663) (lf 6420241642551826022428))) (node (node (node (lf 110512261111943) (lf 900806795214782494) (lf 110512261111943) (lf 110512261111943)) (node (lf 30239992635415) (lf 1769528) (lf 30239992635415) (lf 30239992635415)) (lf 7047274567) (lf 107212853477404)) (node (node (lf 12013723795) (lf 7527082324569524437036) (lf 12013723795) (lf 12013723795)) (lf 1026930679425286276) (lf 1657386792662171752) (lf 6443139139)) (node (node (lf 1302685) (lf 963869282746941492) (lf 1302685) (lf 1302685)) (lf 8707854109071898083468) (lf 3375377) (lf 95663954444304)) (node (node (lf 1400875) (lf 972885280778911752) (lf 1400875) (lf 1400875)) (lf 761939) (lf 3391835) (lf 7527082315773431414812)))) (node (node (node (node (lf 1597573) (lf 85770229153820) (lf 1597573) (lf 1597573)) (node (lf 95119165653132) (lf 14496677902) (lf 95119165653132) (lf 95119165653132)) (lf 6241820701) (lf 3375481)) (node (node (lf 24740957921293) (lf 7527055300772736909352) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825655849) (lf 130857722298476) (lf 3825655849) (lf 3825655849)) (lf 108807456308923179341512744) (lf 107213658685480)) (node (node (lf 5838921751) (lf 94566322176044) (lf 5838921751) (lf 5838921751)) (lf 57729796874249) (lf 134706416615604) (lf 783712100156669968)) (node (node (lf 125905692565637) (lf 112156629172300) (lf 125905692565637) (lf 125905692565637)) (lf 53331750395921) (lf 3326245) (lf 112157702848528))) (node (node (node (lf 9463472261) (lf 6641602572536254922782) (lf 9463472261) (lf 9463472261)) (node (lf 130853629149350) (lf 108861718052886) (lf 130853629149350) (lf 130853629149350)) (lf 1892581) (lf 86865915133968)) (node (node (lf 918828892453707908) (lf 819747497601056808) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1466539) (lf 972891882009526342) (lf 1466539) (lf 1466539)) (lf 62129722712141) (lf 95663149309998)) (node (node (lf 3825393673) (lf 819750797209681966) (lf 3825393673) (lf 3825393673)) (lf 7969930299079227113608) (lf 7852597305) (lf 963857187447488528)) (node (node (lf 127004935774343) (lf 10403037198) (lf 127004935774343) (lf 127004935774343)) (lf 12544200348022960848916) (lf 3424567) (lf 711654508668895260))) (node (node (node (lf 10134610055) (lf 7527082316872943042590) (lf 10134610055) (lf 10134610055)) (node (lf 93091568025198314593222676) (lf 11140530214) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 7852564549) (lf 878296495806578716)) (node (node (lf 44531361898509) (lf 92366493712424) (lf 44531361898509) (lf 44531361898509)) (lf 1614019) (lf 62129856897071) (lf 100063880175670)) (node (node (lf 10478164998020038606860) (lf 7896026217641687826484) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 100344827939109294114947140) (lf 3219847) (lf 819749693805658128)) (node (node (lf 57727112224777) (lf 107761266884616) (lf 57727112224777) (lf 57727112224777)) (lf 118211661586583) (lf 3457357) (lf 774704903452196892))) (node (node (node (lf 900812293645844612) (lf 918821193724297246) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 93694038668630720082395158) (lf 16375513144) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 6912794663) (lf 107212853706780)) (node (node (lf 1946329107) (lf 810742499248603180) (lf 1946329107) (lf 1946329107)) (lf 98531217821732469624815622) (lf 7986913395) (lf 8322187331)) (node (node (lf 1351843) (lf 98964368785460) (lf 1351843) (lf 1351843)) (lf 16040730823) (lf 3522833) (lf 98961684070416)) (node (node (lf 11745468587) (lf 8560181037701221892104) (lf 11745468587) (lf 11745468587)) (lf 778267) (lf 3408225) (lf 810733703155580956)))) (node (node (node (node (lf 1597575) (lf 85769423945756) (lf 1597575) (lf 1597575)) (node (lf 129753983254668) (lf 134149948997646) (lf 129753983254668) (lf 129753983254668)) (lf 14832738461) (lf 3187075)) (node (node (lf 81000834017446539126980612) (lf 783718701655769128) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 466997) (lf 118761215098936) (lf 466997) (lf 466997)) (lf 128108541542568) (lf 900827139401121836)) (node (node (lf 118209782145171) (lf 94566322274348) (lf 118209782145171) (lf 118209782145171)) (lf 119311039013063) (lf 7986798647) (lf 85767544340496)) (node (node (lf 1368103) (lf 112157703012428) (lf 1368103) (lf 1368103)) (lf 62127843385361) (lf 3375405) (lf 7516880912))) (node (node (node (lf 11074117765) (lf 774706002963824670) (lf 11074117765) (lf 11074117765)) (node (lf 3691421747) (lf 130851950936086) (lf 3691421747) (lf 3691421747)) (lf 1925351) (lf 112163272884240)) (node (node (lf 25840603766799) (lf 900812290893873192) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094074909) (lf 1044953874765250640) (lf 4094074909) (lf 4094074909)) (lf 68727060930637) (lf 918833285130780707)) (node (node (lf 153935386148872) (lf 918829989012013102) (lf 153935386148872) (lf 153935386148872)) (lf 12175328511995280900106) (lf 206715971502136) (lf 783718697226534928)) (node (node (lf 8486285992611741450374) (lf 1769595) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12544308438262509764628) (lf 3522875) (lf 6641584557038233780252))) (node (node (node (lf 13356032135) (lf 810734801861902366) (lf 13356032135) (lf 13356032135)) (node (lf 134152566751396) (lf 129753513033766) (lf 134152566751396) (lf 134152566751396)) (lf 15638241477) (lf 819740898585133084)) (node (node (lf 10035389073414974177288) (lf 6715398563727063498796) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 1613893) (lf 1958119) (lf 109964250021960)) (node (node (lf 990878240020267148) (lf 900818887963639860) (lf 990878240020267148) (lf 990878240020267148)) (lf 114912724033677) (lf 3416479) (lf 94564442800144)) (node (node (lf 92919941079177) (lf 130851011411976) (lf 92919941079177) (lf 92919941079177)) (lf 972895731106496662) (lf 3424597) (lf 774704906136551452))) (node (node (node (lf 80396297311661228071944203) (lf 963857189192777758) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 100617327796375) (lf 14497218640) (lf 100617327796375) (lf 100617327796375)) (lf 15638257831) (lf 86867056287774)) (node (node (lf 5704687637) (lf 819749696624312364) (lf 5704687637) (lf 5704687637)) (lf 14430036103) (lf 16577880243) (lf 117660831416406)) (node (node (lf 1351717) (lf 100062001266742) (lf 1351717) (lf 1351717)) (lf 16040681615) (lf 3440925) (lf 98964368424976)) (node (node (lf 15772016811) (lf 78074720927756) (lf 15772016811) (lf 15772016811)) (lf 1810643) (lf 3514795) (lf 819740901605031964)))) (node (node (node (node (lf 1597587) (lf 7379454321087469649950) (lf 1597587) (lf 1597587)) (node (lf 11142328850567594852390) (lf 14496727060) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 6376054815) (lf 3416479)) (node (node (lf 95118293049477) (lf 810740297540993064) (lf 95118293049477) (lf 95118293049477)) (node (lf 499755) (lf 134154915053624) (lf 499755) (lf 499755)) (lf 128108407095464) (lf 107213927120940)) (node (node (lf 118209782145159) (lf 7896017207143898185774) (lf 118209782145159) (lf 118209782145159)) (lf 128106595147913) (lf 135805995245751) (lf 85770228695056)) (node (node (lf 88859811084653856798556166) (lf 7516979284) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1728595) (lf 3359023) (lf 117656066375696))) (node (node (node (lf 13221798021) (lf 774706005648179230) (lf 13221798021) (lf 13221798021)) (node (lf 12282388627) (lf 972891878788300822) (lf 12282388627) (lf 12282388627)) (lf 1990891) (lf 117660831105040)) (node (node (lf 10671480971) (lf 918826690477129768) (lf 10671480971) (lf 10671480971)) (lf 8389107741) (lf 130307900154029) (lf 107214463991860)) (node (node (lf 1286299) (lf 95665833803822) (lf 1286299) (lf 1286299)) (lf 1925323) (lf 14020088513050675216444) (lf 918826688060915728)) (node (node (lf 31338833174565) (lf 78074452492296) (lf 31338833174565) (lf 31338833174565)) (lf 12617996332616565440534) (lf 3293509) (lf 7895963154052764991516))) (node (node (node (lf 2751602697) (lf 819742000042917918) (lf 2751602697) (lf 2751602697)) (node (lf 1499191) (lf 9002947947960004640806) (lf 1499191) (lf 1499191)) (lf 15906676901) (lf 107212853379100)) (node (node (lf 1543675923) (lf 783720899605282860) (lf 1543675923) (lf 1543675923)) (lf 97926681115943859833552900) (lf 62129856946257) (lf 112163273048140)) (node (node (lf 10551960982613777399830) (lf 918833288352202804) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 8117504253868195217548) (lf 3547567) (lf 819750793317302288)) (node (node (lf 127554691580068) (lf 1098953083654176776) (lf 127554691580068) (lf 127554691580068)) (lf 1777878) (lf 3424599) (lf 783712103512260636))) (node (node (node (lf 11476787339) (lf 86869741010974) (lf 11476787339) (lf 11476787339)) (node (lf 100617260679318) (lf 134154378182736) (lf 100617260679318) (lf 100617260679318)) (lf 16577781927) (lf 107212987826206)) (node (node (lf 85771907383428) (lf 918828887621337132) (lf 85771907383428) (lf 85771907383428)) (lf 57729259987013) (lf 8389566579) (lf 10939760736)) (node (node (lf 88255274414894044026257412) (lf 963870383332311094) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 130855844003982) (lf 3359007) (lf 100062001020944)) (node (node (lf 11068316684945203691532) (lf 114358605185036) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 120960373571738) (lf 3309923) (lf 900805695703154716))))) (node (node (node (node (node (lf 1106053) (lf 918820094212669468) (lf 1106053) (lf 1106053)) (node (lf 95119232770189) (lf 91268994875406) (lf 95119232770189) (lf 95119232770189)) (lf 6510321693) (lf 3457393)) (node (node (lf 24740152582155) (lf 774711503206318120) (lf 24740152582155) (lf 24740152582155)) (node (lf 3825655861) (lf 16510550134) (lf 3825655861) (lf 3825655861)) (lf 7584161865) (lf 918826688060915747)) (node (node (lf 3691175955) (lf 963864884029325356) (lf 3691175955) (lf 3691175955)) (lf 57729796874309) (lf 7852433461) (lf 711654505045000208)) (node (node (lf 125906229469349) (lf 918844282663174216) (lf 125906229469349) (lf 125906229469349)) (lf 62127843418185) (lf 3522847) (lf 109958679560208))) (node (node (node (lf 2483134469) (lf 756691606333358110) (lf 2483134469) (lf 2483134469)) (node (lf 131403384971431) (lf 9003074038853966594068) (lf 131403384971431) (lf 131403384971431)) (lf 193520556818512) (lf 3383707)) (node (node (lf 918820095354028164) (lf 7527091329569755938856) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1007679) (lf 8560226106682844512324) (lf 1007679) (lf 1007679)) (lf 1071986469458493610) (lf 94566321848355)) (node (node (lf 963870386419851398) (lf 819750795330633774) (lf 963870386419851398) (lf 963870386419851398)) (lf 128107132035209) (lf 1112522164304265398) (lf 819741997224149008)) (node (node (lf 127005338443943) (lf 117656066588758) (lf 127005338443943) (lf 127005338443943)) (lf 1089988771729391762) (lf 3424565) (lf 6346391615862070296604))) (node (node (node (lf 10134560903) (lf 783713204097630238) (lf 10134560903) (lf 10134560903)) (node (lf 93089501971846011145191444) (lf 14496858148) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 7047258181) (lf 8322048016)) (node (node (lf 11745353871) (lf 92367298920488) (lf 11745353871) (lf 11745353871)) (lf 581699) (lf 130307430383788) (lf 107214464319540)) (node (node (lf 10478020865789331144716) (lf 95665833902126) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 42336231399437) (lf 3162371) (lf 92367298560016)) (node (node (lf 57727112241161) (lf 90169080578056) (lf 57727112241161) (lf 57727112241161)) (lf 119311441649815) (lf 3457353) (lf 6641602571436743295004))) (node (node (node (lf 110512261111941) (lf 918821191039942686) (lf 110512261111941) (lf 110512261111941)) (node (lf 65424633258023) (lf 15570108472) (lf 65424633258023) (lf 65424633258023)) (lf 7047274535) (lf 85769423708188)) (node (node (lf 14161207443) (lf 810742496564248620) (lf 14161207443) (lf 14161207443)) (lf 1026932878448541828) (lf 1657386792662171728) (lf 13087014996)) (node (node (lf 1294492) (lf 963869283820683316) (lf 1294492) (lf 1294492)) (lf 14027415751) (lf 3408145) (lf 95665028186128)) (node (node (lf 3154485291) (lf 8560172030501967134728) (lf 3154485291) (lf 3154485291)) (lf 778323) (lf 3440987) (lf 7896017197248293535772)))) (node (node (node (node (lf 1138823) (lf 963856088607408156) (lf 1138823) (lf 1138823)) (node (lf 129753983303844) (lf 127552879132686) (lf 129753983303844) (lf 129753983303844)) (lf 8389369933) (lf 3424633)) (node (node (lf 42333143965709) (lf 783718699776720936) (lf 42333143965709) (lf 42333143965709)) (node (lf 466999) (lf 134156257230956) (lf 466999) (lf 466999)) (lf 128108608430249) (lf 92369916264488)) (node (node (lf 47832447049751) (lf 963864884700430380) (lf 47832447049751) (lf 47832447049751)) (lf 12101424440460528091144) (lf 16443654324) (lf 810733698323546128)) (node (node (lf 8412490009117514285188) (lf 112157702914124) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 62127843418129) (lf 3309863) (lf 112158508154896))) (node (node (node (lf 10000343173) (lf 6715389548831227346974) (lf 10000343173) (lf 10000343173)) (node (lf 130853629149326) (lf 14496743446) (lf 130853629149326) (lf 130853629149326)) (lf 1925349) (lf 107213658325008)) (node (node (lf 1171471) (lf 819747498674798632) (lf 1171471) (lf 1171471)) (node (lf 1466523) (lf 8560226107782356140102) (lf 1466523) (lf 1466523)) (lf 68727060930661) (lf 107214061338670)) (node (node (lf 3825377289) (lf 819750798014988334) (lf 3825377289) (lf 3825377289)) (lf 8560226109437932765320) (lf 206716105818216) (lf 86867861291024)) (node (node (lf 100617059360903) (lf 458779) (lf 100617059360903) (lf 100617059360903)) (lf 12544308438262509879316) (lf 3359035) (lf 711654509474201628))) (node (node (node (lf 11208351879) (lf 810734799982854174) (lf 11208351879) (lf 11208351879)) (node (lf 99517816152213) (lf 114360350015526) (lf 99517816152213) (lf 99517816152213)) (lf 6778560549) (lf 810733698323603484)) (node (node (lf 44531361898505) (lf 92367299018792) (lf 44531361898505) (lf 44531361898505)) (lf 1630403) (lf 1958123) (lf 109956800512067)) (node (node (lf 10537312397) (lf 819754094670823476) (lf 10537312397) (lf 10537312397)) (lf 100344237589254090412032012) (lf 3293443) (lf 918828887084204048)) (node (node (lf 57728185999369) (lf 114358336749576) (lf 57728185999369) (lf 57728185999369)) (lf 135804116164759) (lf 3490125) (lf 7895981168451274506268))) (node (node (node (lf 900812293645844612) (lf 86867861733406) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 93696104730989123407855638) (lf 16509747256) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16040927463) (lf 810734797835231262)) (node (node (lf 1946329093) (lf 7527091331768779194412) (lf 1946329093) (lf 1946329093)) (lf 14430052551) (lf 16577896691) (lf 13087244372)) (node (node (lf 1368227) (lf 98964368916532) (lf 1368227) (lf 1368227)) (lf 14027382927) (lf 3424537) (lf 963869282075574288)) (node (node (lf 11611234443) (lf 972891877848776712) (lf 11611234443) (lf 11611234443)) (lf 680011) (lf 3440993) (lf 7527091322972686172188)))) (node (node (node (node (lf 1204363) (lf 85770229252124) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 135249460641806) (lf 1433647) (lf 1433647)) (lf 14832730268) (lf 3219847)) (node (node (lf 95118293049483) (lf 783718702461075496) (lf 95118293049483) (lf 95118293049483)) (node (lf 466985) (lf 1098992666072973368) (lf 466985) (lf 466985)) (lf 1049465172316979368) (lf 918828887084204067)) (node (node (lf 100615985488007) (lf 94566322405420) (lf 100615985488007) (lf 100615985488007)) (lf 114912455614601) (lf 7986667575) (lf 963856087935844368)) (node (node (lf 30239724216359) (lf 112158508318796) (lf 30239724216359) (lf 30239724216359)) (lf 62128917192721) (lf 3391789) (lf 8322187280))) (node (node (node (lf 13221601413) (lf 7895981169550786134046) (lf 13221601413) (lf 13221601413)) (node (lf 12282405043) (lf 936831191234314262) (lf 12282405043) (lf 12282405043)) (lf 1990887) (lf 5637693456)) (node (node (lf 25840603750411) (lf 900812291967615016) (lf 25840603750411) (lf 25840603750411)) (node (lf 8389107765) (lf 1108004269548552272) (lf 8389107765) (lf 8389107765)) (lf 68727060930605) (lf 918841538447507508)) (node (node (lf 237595) (lf 918829989817319470) (lf 237595) (lf 237595)) (lf 1679563) (lf 1024123) (lf 810740295393411088)) (node (node (lf 8486322021408760414342) (lf 15570526312) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1761367) (lf 3350935) (lf 6715371533333206204444))) (node (node (node (lf 7305658333200028598407) (lf 810734802667208734) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134152566751380) (lf 134151559610406) (lf 134152566751380) (lf 134152566751380)) (lf 15638241445) (lf 900827138327379996)) (node (node (lf 1225023080250851340) (lf 7527055302971760164908) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 46734412161093) (lf 16040911023) (lf 112155823800387)) (node (node (lf 1302559) (lf 900818889842688052) (lf 1302559) (lf 1302559)) (lf 130306960662733) (lf 3449251) (lf 94565516541968)) (node (node (lf 128104447402149) (lf 134149546344456) (lf 128104447402149) (lf 128104447402149)) (lf 1108004270019068054) (lf 3539285) (lf 6641611578635998052380))) (node (node (node (lf 9597722763) (lf 963857189998084126) (lf 9597722763) (lf 9597722763)) (node (lf 135801968418983) (lf 127557308317776) (lf 135801968418983) (lf 135801968418983)) (lf 16577847527) (lf 107212987596830)) (node (node (lf 46732801187861) (lf 819749697698054188) (lf 46732801187861) (lf 46732801187861)) (lf 8486466154191170060422) (lf 16309182643) (lf 10939662432)) (node (node (lf 88255274414894044227608610) (lf 100063075008566) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 16040648847) (lf 3473693) (lf 918834384642424848)) (node (node (lf 8633859947400709554314) (lf 91268860657676) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1810635) (lf 3539297) (lf 819740902410338332)))) (node (node (node (node (lf 7158066364012550996100) (lf 7527028273677414498334) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11142328842320922066958) (lf 129752305074196) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 1585320401457348688) (lf 3441021)) (node (node (lf 112710479093893) (lf 7896017203845363302440) (lf 112710479093893) (lf 112710479093893)) (node (lf 499739) (lf 1099008059235991608) (lf 499739) (lf 499739)) (lf 16040960235) (lf 94564442800163)) (node (node (lf 819742003734659206) (lf 810743596881182766) (lf 819742003734659206) (lf 819742003734659206)) (lf 119311039013061) (lf 16577781975) (lf 756691601501437968)) (node (node (lf 88859811120682653817520134) (lf 8322285652) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 5839167571) (lf 3408175) (lf 7516979216))) (node (node (node (lf 4764803079) (lf 6641611579735509680158) (lf 4764803079) (lf 4764803079)) (node (lf 16308953267) (lf 1044953870872936470) (lf 16308953267) (lf 16308953267)) (lf 1925315) (lf 6442999824)) (node (node (lf 11745222795) (lf 918826691282436136) (lf 11745222795) (lf 11745222795)) (lf 4228309039) (lf 130307497500845) (lf 98962489499700)) (node (node (lf 1302683) (lf 963865984212058158) (lf 1302683) (lf 1302683)) (lf 1663115) (lf 14020088513050138345532) (lf 92364614205456)) (node (node (lf 22542605918217) (lf 7674512142180183867400) (lf 22542605918217) (lf 22542605918217)) (lf 12618104422856248672278) (lf 3342661) (lf 756690505747988508))) (node (node (node (lf 4899086345) (lf 819742001116659742) (lf 4899086345) (lf 4899086345)) (node (lf 31339772698647) (lf 13153894456) (lf 31339772698647) (lf 31339772698647)) (lf 16443547845) (lf 85768349704220)) (node (node (lf 10134659219) (lf 783720900679024684) (lf 10134659219) (lf 10134659219)) (lf 125907840344261) (lf 62129856913489) (lf 112163273179212)) (node (node (lf 10551960982613777399822) (lf 963869282075836468) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 8707800064226900869260) (lf 3383707) (lf 918829986595848208)) (node (node (lf 1044928033423917192) (lf 1107960283043135496) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 14564376776) (lf 3490135) (lf 783712104586002460))) (node (node (node (lf 13624270987) (lf 6641602578033813061672) (lf 13624270987) (lf 13624270987)) (node (lf 135252212596902) (lf 135253889826896) (lf 135252212596902) (lf 135252212596902)) (lf 15503777959) (lf 86869740642334)) (node (node (lf 98966516703378) (lf 7896125292435443646508) (lf 98966516703378) (lf 98966516703378)) (lf 40136939708425) (lf 7852679253) (lf 8322285635)) (node (node (lf 99517413531813) (lf 963870384137617462) (lf 99517413531813) (lf 99517413531813)) (lf 130855843971214) (lf 3408159) (lf 100063074762768)) (node (node (lf 11068532865973856059428) (lf 14496661516) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 1810525) (lf 3342691) (lf 918820091528314908))))) (node (node (node (node (node (lf 1138821) (lf 85768350105628) (lf 1138821) (lf 1138821)) (node (lf 130303739125925) (lf 9529917454) (lf 130303739125925) (lf 130303739125925)) (lf 6241820749) (lf 3482023)) (node (node (lf 15944059559941) (lf 6715398561528040243240) (lf 15944059559941) (lf 15944059559941)) (node (lf 3825655861) (lf 129757942218856) (lf 3825655861) (lf 3825655861)) (lf 7584161833) (lf 918841537642201128)) (node (node (lf 3691241495) (lf 94564443127852) (lf 3691241495) (lf 3691241495)) (lf 44535120437257) (lf 68727329169461) (lf 756690501989793808)) (node (node (lf 99517413499013) (lf 109959484964936) (lf 99517413499013) (lf 99517413499013)) (lf 44535388905489) (lf 3178789) (lf 109959484866576))) (node (node (node (lf 4630683653) (lf 756691607138664478) (lf 4630683653) (lf 4630683653)) (node (lf 131403384938639) (lf 91269531746326) (lf 131403384938639) (lf 131403384938639)) (lf 193520556802128) (lf 85766403489808)) (node (node (lf 918828891447050372) (lf 819747496795750440) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 417835) (lf 9002947964452679057476) (lf 417835) (lf 417835)) (lf 1941613) (lf 107213927448620)) (node (node (lf 1543675913) (lf 7896026214343152943150) (lf 1543675913) (lf 1543675913)) (lf 128107668906121) (lf 7986913385) (lf 918821190502694928)) (node (node (lf 100616656707719) (lf 8322416736) (lf 100616656707719) (lf 100616656707719)) (lf 64327135043605) (lf 3522869) (lf 6641539521041959993372))) (node (node (node (lf 11208302727) (lf 783713204902936606) (lf 11208302727) (lf 11208302727)) (node (lf 93091568025198314593337364) (lf 127554355527716) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 7852630117) (lf 13087244304)) (node (node (lf 783713206178758790) (lf 963862686750916648) (lf 783713206178758790) (lf 783713206178758790)) (lf 614467) (lf 1957999) (lf 100061195821110)) (node (node (lf 10478164980977407000588) (lf 95665834033198) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 59928820162573) (lf 3187075) (lf 783720896249823248)) (node (node (lf 31338833158153) (lf 91268592222216) (lf 31338833158153) (lf 31338833158153)) (lf 135804250415255) (lf 3293515) (lf 6715389547731715719196))) (node (node (node (lf 92368171745412) (lf 918821191845249054) (lf 92368171745412) (lf 92368171745412)) (node (lf 65424633258007) (lf 15838576696) (lf 65424633258007) (lf 65424633258007)) (lf 7449927719) (lf 107212853608476)) (node (node (lf 7748434236364146507923) (lf 810742497369554988) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1630279) (lf 1657386792662138960) (lf 7516880963)) (node (node (lf 303139) (lf 963869284625989684) (lf 303139) (lf 303139)) (lf 16040730827) (lf 3457297) (lf 95665833492496)) (node (node (lf 3154468875) (lf 7674737322161552801800) (lf 3154468875) (lf 3154468875)) (lf 778315) (lf 3318163) (lf 810733701276532764)))) (node (node (node (node (lf 1204359) (lf 963856089681149980) (lf 1204359) (lf 1204359)) (node (lf 129753983303820) (lf 129751902421006) (lf 129753983303820) (lf 129753983303820)) (lf 6241755165) (lf 3449251)) (node (node (lf 42334217707533) (lf 7895990182247599030312) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825639465) (lf 135255768875116) (lf 3825639465) (lf 3825639465)) (lf 128108474212521) (lf 107213658783784)) (node (node (lf 100615985488019) (lf 963864886579478572) (lf 100615985488019) (lf 100615985488019)) (lf 12101532530700077023240) (lf 16443539636) (lf 819740897712504848)) (node (node (lf 8412526037914533249156) (lf 112158508220492) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 62128917192777) (lf 3326247) (lf 117653516222480))) (node (node (node (lf 11074084997) (lf 7379472335485979164702) (lf 11074084997) (lf 11074084997)) (node (lf 130853629116558) (lf 127553416003606) (lf 130853629116558) (lf 130853629116558)) (lf 1990885) (lf 107213926793232)) (node (node (lf 25839664226315) (lf 819747499480105000) (lf 25839664226315) (lf 25839664226315)) (node (lf 11946770586) (lf 9002947965552190685254) (lf 11946770586) (lf 11946770586)) (lf 62129722662989) (lf 95665833664558)) (node (node (lf 153935386165268) (lf 900815589428756526) (lf 153935386165268) (lf 153935386165268)) (lf 8560262138234951729288) (lf 206716105818168) (lf 86868935032848)) (node (node (lf 6715398561535624495238) (lf 1269816) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 12544308434414017740820) (lf 3391803) (lf 711654510547943452))) (node (node (node (lf 11208417415) (lf 7896017198347805163550) (lf 11208417415) (lf 11208417415)) (node (lf 134702322573461) (lf 14496874534) (lf 134702322573461) (lf 134702322573461)) (lf 15906709733) (lf 810733699330375708)) (node (node (lf 44531361882121) (lf 92367299149864) (lf 44531361882121) (lf 44531361882121)) (lf 1663171) (lf 16040943791) (lf 109964249694280)) (node (node (lf 14832345237) (lf 819754095744565300) (lf 14832345237) (lf 14832345237)) (lf 100344827939109294114947084) (lf 3326211) (lf 94563637493776)) (node (node (lf 10920940896786378440712) (lf 14496628744) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 135804116066455) (lf 3375445) (lf 774704904257503260))) (node (node (node (lf 109962438189190) (lf 86868935475230) (lf 109962438189190) (lf 109962438189190)) (node (lf 93696104703966975552176150) (lf 14497120324) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 16577798375) (lf 878300893987373086)) (node (node (lf 3557007381) (lf 819749695819005996) (lf 3557007381) (lf 3557007381)) (lf 118210990497927) (lf 16443662547) (lf 117660831318102)) (node (node (lf 1400995) (lf 918834387058524214) (lf 1400995) (lf 1400995)) (lf 16040730767) (lf 3375389) (lf 98962489376784)) (node (node (lf 15772000427) (lf 8560226073697495678984) (lf 15772000427) (lf 15772000427)) (lf 679963) (lf 3473761) (lf 819740899725983772)))) (node (node (node (node (lf 1335435) (lf 85770229383196) (lf 1335435) (lf 1335435)) (node (lf 61026049777679) (lf 7674521155976508391444) (lf 61026049777679) (lf 61026049777679)) (lf 6510338135) (lf 3375485)) (node (node (lf 112710479093899) (lf 6715425583125804515368) (lf 112710479093899) (lf 112710479093899)) (node (lf 516157) (lf 127557845188664) (lf 516157) (lf 516157)) (lf 1049465172316979368) (lf 918841537910636588)) (node (node (lf 118208171532423) (lf 7527082325669036064814) (lf 118208171532423) (lf 118208171532423)) (lf 128107668906183) (lf 16577880279) (lf 85768349646864)) (node (node (lf 30239724199943) (lf 112158508449868) (lf 30239724199943) (lf 30239724199943)) (lf 14027432137) (lf 3457325) (lf 117654187327504))) (node (node (node (lf 11074183301) (lf 774706003769131038) (lf 11074183301) (lf 11074183301)) (node (lf 12148170899) (lf 118757322588182) (lf 12148170899) (lf 12148170899)) (lf 1892547) (lf 13086916624)) (node (node (lf 25840603750407) (lf 900812292772921384) (lf 25840603750407) (lf 25840603750407)) (node (lf 4094009373) (lf 1099008065946943596) (lf 4094009373) (lf 4094009373)) (lf 62129722466349) (lf 98961684070435)) (node (node (lf 253979) (lf 95663954755630) (lf 253979) (lf 253979)) (lf 15772262603) (lf 14020088513050675347548) (lf 819747494782369808)) (node (node (lf 8486322024707295297670) (lf 936856485035114564) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 65426780905495) (lf 3547567) (lf 7527028272577902870556))) (node (node (node (lf 1122313) (lf 7527091324072197799966) (lf 1122313) (lf 1122313)) (node (lf 1098977826827436180) (lf 7674737338654227218470) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 16443613413) (lf 918841536836894748)) (node (node (lf 1225023080250851336) (lf 783720898799976492) (lf 1225023080250851336) (lf 1225023080250851336)) (lf 97926681079912863791333380) (lf 1958063) (lf 112163272949836)) (node (node (lf 10551816850382935736334) (lf 918833286473154612) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 130306960629957) (lf 3482023) (lf 94566321848336)) (node (node (lf 128104447402121) (lf 936823494652919816) (lf 128104447402121) (lf 128104447402121)) (lf 1108004270018969750) (lf 3359063) (lf 6715398554930970476572))) (node (node (node (lf 11476770955) (lf 86868935573534) (lf 11476770955) (lf 11476770955)) (node (lf 135801968418967) (lf 129756331606096) (lf 135801968418967) (lf 135801968418967)) (lf 16040911015) (lf 86867861594142)) (node (node (lf 99516339626131) (lf 819749698503360556) (lf 99516339626131) (lf 99516339626131)) (lf 1646665) (lf 1108019665060905138) (lf 13087146080)) (node (node (lf 88255274378863047984037892) (lf 100063880314934) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 130855844004038) (lf 3490077) (lf 100061195714576)) (node (node (lf 1417261) (lf 8707610877302113878028) (lf 1417261) (lf 1417261)) (lf 1728715) (lf 3162467) (lf 7896107269240841109532)))) (node (node (node (node (lf 2483101701) (lf 756691604454309918) (lf 2483101701) (lf 2483101701)) (node (lf 11142328850567594852366) (lf 134150351650836) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1585320401457348688) (lf 3473789)) (node (node (lf 112711552835717) (lf 810740298346299432) (lf 112711552835717) (lf 112711552835717)) (node (lf 1007677) (lf 7674737355146901635140) (lf 1007677) (lf 1007677)) (lf 15906726091) (lf 94564442988588)) (node (node (lf 963857191810515078) (lf 810743597954924590) (lf 963857191810515078) (lf 963857191810515078)) (lf 128107668906181) (lf 16577781943) (lf 774706000279355408)) (node (node (lf 88859811120685952352403462) (lf 8322416724) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 5704933395) (lf 3457327) (lf 8322285584))) (node (node (node (lf 1543626759) (lf 783713202218582046) (lf 1543626759) (lf 1543626759)) (node (lf 16308920467) (lf 91270471270436) (lf 16308920467) (lf 16308920467)) (lf 1990851) (lf 13087014928)) (node (node (lf 96217938911367) (lf 963862685006069800) (lf 96217938911367) (lf 96217938911367)) (lf 4228309023) (lf 130307833233612) (lf 107214464090164)) (node (node (lf 1269907) (lf 963865985285799982) (lf 1269907) (lf 1269907)) (lf 15772246155) (lf 114852565098911132447113276) (lf 963862685005709328)) (node (node (lf 57727112241189) (lf 82472499068936) (lf 57727112241189) (lf 57727112241189)) (lf 12618104422856248573974) (lf 3211591) (lf 756690506821730332))) (node (node (node (lf 40134926016521) (lf 819742001921966110) (lf 40134926016521) (lf 40134926016521)) (node (lf 65424767508519) (lf 13288128568) (lf 65424767508519) (lf 65424767508519)) (lf 16443547813) (lf 89620667432988)) (node (node (lf 12013707411) (lf 783720901484331052) (lf 12013707411) (lf 12013707411)) (lf 112713432342661) (lf 62129722695761) (lf 112163273277516)) (node (node (lf 10671546511) (lf 98962489638964) (lf 10671546511) (lf 10671546511)) (lf 8707854109071898132620) (lf 3358987) (lf 95663149137936)) (node (node (lf 127554691580040) (lf 7305793433487435923464) (lf 127554691580040) (lf 127554691580040)) (lf 1777864) (lf 3539287) (lf 783712105391308828))) (node (node (node (lf 7453250302387237781643) (lf 7895981175048344272936) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135252212596886) (lf 15571026024) (lf 135252212596886) (lf 135252212596886)) (lf 1908841) (lf 107212987924510)) (node (node (lf 98966046916740) (lf 918828888426643500) (lf 98966046916740) (lf 98966046916740)) (lf 57729796874311) (lf 8389566565) (lf 13087244384)) (node (node (lf 95119098552453) (lf 100063075106870) (lf 95119098552453) (lf 95119098552453)) (lf 130855441318030) (lf 3440927) (lf 100063880069136)) (node (node (lf 11068532857727317475340) (lf 129751768203276) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 6510321749) (lf 3211625) (lf 7896125283639350624284))))) (node (node (node (node (node (lf 1204357) (lf 85769423847452) (lf 1204357) (lf 1204357)) (node (lf 130303739076749) (lf 114358739402766) (lf 130303739076749) (lf 130303739076749)) (lf 8389369941) (lf 3506545)) (node (node (lf 24740152582149) (lf 7379481348182792060968) (lf 24740152582149) (lf 24740152582149)) (node (lf 3825655849) (lf 130857453863016) (lf 3825655849) (lf 3825655849)) (lf 7047028777) (lf 92364614426664)) (node (node (lf 5838725143) (lf 94565516869676) (lf 5838725143) (lf 5838725143)) (lf 57729259970569) (lf 16443654372) (lf 774704900767711248)) (node (node (lf 125906229502117) (lf 109959485063240) (lf 125906229502117) (lf 125906229502117)) (lf 62128917192781) (lf 3309861) (lf 112155823800336))) (node (node (node (lf 4630814725) (lf 6420241643651337650206) (lf 4630814725) (lf 4630814725)) (node (lf 96218677297294) (lf 10066788374) (lf 96218677297294) (lf 96218677297294)) (lf 106994141370981130044981282) (lf 107212852920336)) (node (node (lf 918828892453707914) (lf 7896026211044618059816) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 94905178124558540946620442) (lf 1044953873959944260) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 68727060930667) (lf 918841538044854318)) (node (node (lf 3825393685) (lf 819750796135940142) (lf 3825393685) (lf 3825393685)) (lf 8560262142083443769540) (lf 7986815033) (lf 86867055984656)) (node (node (lf 127005875314855) (lf 10402988040) (lf 127005875314855) (lf 127005875314855)) (lf 12544308438262509879364) (lf 3359031) (lf 6715326497336932417564))) (node (node (node (lf 13355786375) (lf 7379508364282998194206) (lf 13355786375) (lf 13355786375)) (node (lf 93091568007182266614972436) (lf 134151425392676) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 7315693605) (lf 878294296783290396)) (node (node (lf 9346855575561) (lf 963862687556223016) (lf 9346855575561) (lf 9346855575561)) (lf 680003) (lf 62129856929839) (lf 107214598307894)) (node (node (lf 10478164998020038606868) (lf 7527091336166825705524) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 59928551661581) (lf 3195139) (lf 810742494416699408)) (node (node (lf 57728185999397) (lf 9127264264) (lf 57728185999397) (lf 57728185999397)) (lf 135804116164807) (lf 3391821) (lf 7527046286976412385308))) (node (node (node (lf 109960357789828) (lf 918821192918990878) (lf 109960357789828) (lf 109960357789828)) (node (lf 65424633159703) (lf 15972810808) (lf 65424633159703) (lf 65424633159703)) (lf 7986798663) (lf 85770229014556)) (node (node (lf 1220629) (lf 810742498443296812) (lf 1220629) (lf 1220629)) (lf 12027736542807803314182) (lf 1657386792527921232) (lf 13087146068)) (node (node (lf 319523) (lf 98963563479092) (lf 319523) (lf 319523)) (lf 14027415695) (lf 3490065) (lf 918833285130780688)) (node (node (lf 7181033515) (lf 972886380290555912) (lf 7181033515) (lf 7181033515)) (lf 1007711) (lf 3375457) (lf 810733702350274588)))) (node (node (node (node (lf 1335431) (lf 963856090486456348) (lf 1335431) (lf 1335431)) (node (lf 1062944631225090188) (lf 130851414065166) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 8389369885) (lf 3506553)) (node (node (lf 42334217805837) (lf 783718700582027304) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825639465) (lf 936856480001851448) (lf 3825639465) (lf 3825639465)) (lf 128108541542600) (lf 107213659013160)) (node (node (lf 118208171532435) (lf 94565516967980) (lf 118208171532435) (lf 118208171532435)) (lf 12101532530700077006856) (lf 2023543) (lf 918820090991050768)) (node (node (lf 8412526040113556504708) (lf 963882478765523020) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 53331750363153) (lf 3457321) (lf 6443139088))) (node (node (node (lf 10000375941) (lf 7527046288075924013086) (lf 10000375941) (lf 10000375941)) (node (lf 1466419) (lf 129752439291926) (lf 1466419) (lf 1466419)) (lf 1876163) (lf 109964249595920)) (node (node (lf 25839664226311) (lf 7527172394363048755240) (lf 25839664226311) (lf 25839664226311)) (node (lf 4094074925) (lf 1044953874094161990) (lf 4094074925) (lf 4094074925)) (lf 62129722662957) (lf 107214061666350)) (node (node (lf 153935386165256) (lf 918829987938271278) (lf 153935386165256) (lf 153935386165256)) (lf 1663051) (lf 206716105719864) (lf 86869740339216)) (node (node (lf 8486322024707362447522) (lf 1007672) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 102762974726246480931749908) (lf 3506491) (lf 711654511353249820))) (node (node (node (lf 13355901063) (lf 810734800788160542) (lf 13355901063) (lf 13355901063)) (node (lf 99517749035156) (lf 127554489745446) (lf 99517749035156) (lf 99517749035156)) (lf 16443580645) (lf 878300893853155356)) (node (node (lf 1224988445433233416) (lf 6641611587432091074604) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 1728707) (lf 16040943791) (lf 109964249923656)) (node (node (lf 14832345229) (lf 819754096549871668) (lf 14832345229) (lf 14832345229)) (lf 130305886871749) (lf 3350935) (lf 963864884028997648)) (node (node (lf 10920940896786378424328) (lf 127552476479496) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 1108004270019068102) (lf 3391829) (lf 774704905331245084))) (node (node (node (lf 109962438189188) (lf 86869740781598) (lf 109962438189188) (lf 109962438189188)) (node (lf 93696104730989123407757334) (lf 129755660517446) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 15638257863) (lf 918841536971112478)) (node (node (lf 5704491029) (lf 7896026213243641315372) (lf 5704491029) (lf 5704491029)) (lf 15503909063) (lf 16577880275) (lf 117656066375747)) (node (node (lf 1466531) (lf 918834387863830582) (lf 1466531) (lf 1466531)) (lf 16040681671) (lf 3391773) (lf 98963563118608)) (node (node (lf 11745452171) (lf 1044953869933412360) (lf 11745452171) (lf 11745452171)) (lf 104576584825608356753915930) (lf 3490145) (lf 819740900531290140)))) (node (node (node (node (lf 1597579) (lf 6715371534432717832222) (lf 1597579) (lf 1597579)) (node (lf 11142112669538808283150) (lf 9932570644) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 6510338079) (lf 3391869)) (node (node (lf 112711552835723) (lf 7527082322370501181480) (lf 112711552835723) (lf 112711552835723)) (node (lf 499763) (lf 129756868476984) (lf 499763) (lf 499763)) (lf 128108541313192) (lf 94563637682220)) (node (node (lf 118209782210711) (lf 810743596075876398) (lf 118209782210711) (lf 118209782210711)) (lf 119310502125705) (lf 16577880247) (lf 85769423388688)) (node (node (lf 56628540203047) (lf 117655261069396) (lf 56628540203047) (lf 56628540203047)) (lf 14027423944) (lf 3506477) (lf 117655261069328))) (node (node (node (lf 13221666949) (lf 774706004842872862) (lf 13221666949) (lf 13221666949)) (node (lf 16308936883) (lf 1098960780235571222) (lf 16308936883) (lf 16308936883)) (lf 1892515) (lf 117653515821072)) (node (node (lf 96217938911371) (lf 918826689403387944) (lf 96217938911371) (lf 96217938911371)) (lf 8389107757) (lf 68726792233005) (lf 98961684193332)) (node (node (lf 221195) (lf 95665028497454) (lf 221195) (lf 221195)) (lf 13758980235) (lf 14020088513050675347516) (lf 900812289282998288)) (node (node (lf 1384489) (lf 76974940848136) (lf 1384489) (lf 1384489)) (lf 12618104422856248672326) (lf 3195205) (lf 756690504942682140))) (node (node (node (lf 1140924423) (lf 819741999237611550) (lf 1140924423) (lf 1140924423)) (node (lf 134152566636692) (lf 972891879862042662) (lf 134152566636692) (lf 134152566636692)) (lf 15906676933) (lf 85767544659996)) (node (node (lf 1225023080250834952) (lf 7895990184446622285868) (lf 1225023080250834952) (lf 1225023080250834952)) (lf 97926681115941660810297348) (lf 62129856946281) (lf 112161125564492)) (node (node (lf 10551960965571011592206) (lf 918833287546896436) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 130306960629901) (lf 3514795) (lf 810743593928343568)) (node (node (lf 92919873962120) (lf 1044909887320424456) (lf 92919873962120) (lf 92919873962120)) (lf 1108003719927611542) (lf 3408215) (lf 783712102706954268))) (node (node (node (lf 13624254603) (lf 86869740879902) (lf 13624254603) (lf 13624254603)) (node (lf 135801968320663) (lf 130855843250256) (lf 135801968320663) (lf 135801968320663)) (lf 16577781959) (lf 86868935335966)) (node (node (lf 99516339626117) (lf 900814491796176940) (lf 99516339626117) (lf 99516339626117)) (lf 44535120453701) (lf 2007157) (lf 8322285603)) (node (node (lf 88255274414891845003001860) (lf 963870382258569270) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 114362766901390) (lf 3522845) (lf 963870381587218448)) (node (node (lf 59926403915789) (lf 9395699724) (lf 59926403915789) (lf 59926403915789)) (lf 1728667) (lf 3195235) (lf 900805693824106524)))) (node (node (node (node (lf 4630585349) (lf 7895963155152276619294) (lf 4630585349) (lf 4630585349)) (node (lf 11142328850567594819598) (lf 936830091722686484) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 193520556818524) (lf 3506557)) (node (node (lf 112711552966797) (lf 810740299420041256) (lf 112711552966797) (lf 112711552966797)) (node (lf 516147) (lf 972886384317087812) (lf 516147) (lf 516147)) (lf 15906726059) (lf 107213927219244)) (node (node (lf 963870386419851410) (lf 810743598760230958) (lf 963870386419851410) (lf 963870386419851410)) (lf 128107668971721) (lf 16577650871) (lf 783713199668314128)) (node (node (lf 100617059377319) (lf 117655261151318) (lf 100617059377319) (lf 100617059377319)) (lf 16309215443) (lf 3506479) (lf 8322416656))) (node (node (node (lf 4765048839) (lf 7895990176750040891422) (lf 4765048839) (lf 4765048839)) (node (lf 8929043885775664726162) (lf 11006312484) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 8929278100447367282850) (lf 7516741648)) (node (node (lf 10671480967) (lf 92365419872296) (lf 10671480967) (lf 10671480967)) (lf 4228243487) (lf 130307833233580) (lf 98964368424995)) (node (node (lf 1269899) (lf 963865986091106350) (lf 1269899) (lf 1269899)) (lf 1679437) (lf 2023663) (lf 92365419511824)) (node (node (lf 31338833174537) (lf 675614714654539784) (lf 31338833174537) (lf 31338833174537)) (lf 135804250415315) (lf 3293511) (lf 756690507627036700))) (node (node (node (lf 4899282953) (lf 900806793335734302) (lf 4899282953) (lf 4899282953)) (node (lf 65424767508503) (lf 13959299128) (lf 65424767508503) (lf 65424767508503)) (lf 15369543845) (lf 85768349966364)) (node (node (lf 14161191059) (lf 6715425585324827770924) (lf 14161191059) (lf 14161191059)) (lf 125907571875973) (lf 13577312605488510992464) (lf 117653516222531)) (node (node (lf 87421510402190) (lf 98963563380788) (lf 87421510402190) (lf 87421510402190)) (lf 8707854107422429315212) (lf 3178765) (lf 963865983540641808)) (node (node (lf 127554691563656) (lf 7674728314962298044424) (lf 127554691563656) (lf 127554691563656)) (lf 778333) (lf 3359067) (lf 7379508363183486566428))) (node (node (node (lf 1155085) (lf 774711501327269928) (lf 1155085) (lf 1155085)) (node (lf 135252212498582) (lf 15839461484) (lf 135252212498582) (lf 135252212498582)) (lf 7584161895) (lf 878296496611885096)) (node (node (lf 98966516703364) (lf 918828889500385324) (lf 98966516703364) (lf 98966516703364)) (lf 44535120453641) (lf 8389566549) (lf 8322416707)) (node (node (lf 125905692598437) (lf 100063880413238) (lf 125905692598437) (lf 125905692598437)) (lf 1712209) (lf 3473695) (lf 918844280247222288)) (node (node (lf 11068532865973856059404) (lf 134149814779916) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 6510321741) (lf 3375473) (lf 918820092333621276))))))
set_option maxRecDepth 524288 in
private def p19772 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x181652281c11479180623a81b085e711bc17945fb87e60dda2fcc403083d17c629986008bdf0adc5ad45e580722d222f1c04916290f2602483c88bc305ac58945df856e2b4229ec04d171d0ba601f82e888a314cc590431d88a20c720a3c133028d055609a815482b704d40ad41738a6614f20b2c16502e505de0b28176829304cc0a441438266050a0a2c13302890b6616082d882b304d40ac4157826a055a0cec167033906660b381988b9714cc56745b58a662bb229cc5330a7114ee299853a8b0716d42c145778b6a15da2b4c5b50ad117262f885ee8b6717c42e5454d8b661532198c5e50661152e2f2854a8b8f18142e445c38c0a170a2c7c6050b1d159630285648b4718342d145438c32150a153c619054d171630c85c68abb188c2ae40718c4601c22d3c6230b4d00063088000884f17ec21345ad8bf2109a1f7c5e307dd15762ef83ee8a8717841f743318b8a0cc2153c5ad054d01c62ae80708003150c000454b8a9600022a6c54d00012d7e22a8b5e9727010c5b7419b807e066a011c44700452cf601f8b3c892711c42494b1f80962c7a072c13d01c907ce0b681f2836305ac0d841af82d606ba0a8c13902a1063e0b4818e831b05a40c6418b82d2062a0d6c16b03590b8e16482e285e70b2c179423f82de08fa1d1c2cf0745057e09d815e95870ae45614b11809a2c425bbc47716ed2be60288af897230aa413d45af803610d40d845758aea0a9c2f885ae971f036c5c7458d8b6616325c7c27702412e360158b2697170ccc1ae4b898082019a588c16b04ee2c425c3c3f507ad2e161998374970717a42e7c6190b9d2e0619c84bc836b01340b5827703692dfe22a85a496fb02ec00d4b7b80ee0fe25b4cb690b9d2de626a854096ef0b2c02783cd05e52dd619983f88b57188c2d582a6824705ac0914b738056019a170c2c905c12dc6015806496df00a40324b658052019a309c3f5079d17de1998378886f10d421b801a85d30b0c13382e9033616fe5b285be84e709cc15642d78c2617dc21341b382d606ca00fc2c1003e0b5a5b6c44d091d2d765ae84bc96d707c4156419b82ce11a40cd4b698c3217a420e4b67829600bc05440f9801a03e22dbc5b70b792d962f2858a96c70f041fc4b61829603e25afc4bf16bb10e428345f587ba0bac1ec4467859217d2174c467076a0ba257ac0070006046a286c0030239142e17583ce8247014457a411f8246003408f44c386660dda260c50d085a142a215c4c3085613025adc5330816023459084b703fe2d6630e85958c0a16525abc37b06ea01ec0624b5583c608725a9c073014105d606d811c8047059401181f702e92d4606d80fc969f01cc0624b4d80e6006a53bca7514ee135c5394b4b82d606d623c81b48b630a9c2da85b08b5318342d44b498592117c1714b47841608440f580a2968b01cc0514b43827e04e40514a7994f229ca541ca8314f92d060b681eb00352cfe007843e967b11a4173c2c305cd2cee161803f05d12ce611982ac966f05ac23a843e966b010403c4b3396661dc427f8768966714042818792966307a41134b2f874e29ee30d85d18c1a174253cca790a4a29ea596c4d5018a0dda18ec31d091d185e235849082f305942c381788aa3185c2a885e9083d182e30d852d0aa7154c3054b2b880214d216ac2c105a92ca60b281748a6f14cc29b4b278086019a29ac5330a692c9627683f880f307a403c80c48153036c07c40a7814e00140544b23826a0af4082815896430adc25b853a8c03102c258860081ff106409a810702ae03ee1dd85d90af901be07d800701fd01b6037800300d915261d0836b07a1151e00085490a8d15ae306856a950729842938a828927114c0e984928b1309dc2c44b1f80f208840624b1d84760ab258dc23304f50f260ae83c901892c6601b80fc962f2a44558852715650f26009811c86c70d8c1e483f88b7317942dc4b1582ba046c00980c48b1313ac291454f8a9e162203ec13f00f92c160be801a8af32c142bc455b8af2156c2f38420962706d423a84790a812c4623c81b2961f05ac0da4b0d81c2046a585c0db02352c260f48b0789aa030c1154b058c46179a581c4390a112c060f4822a95ff145428d843e95fb2bc42104afb872a0de257cc16b08f606d257bc16110cd169627585068ab315642d245b78c2616da57ac47b0365175631185d495e7159c2f445938c32164a578cabf0bd1176e2f885da8bb3154c2ec45878b7217942c34aef8b6e184c2fe425d8a6209742954aed8a020acc29c4aeb893612fa574c5a30c1a186a573c1e904512b96236848e893307a425d817f0415125e24b842909312b8e55c861e8c0701fc2528ade8aab15543014acf856a2b3a2b7c2b10add2b860b6816f05592b7e0f4820c95bb12142724ac38a662b0a56dc55b0b4e09aa2b7c533081e140429c45678c3215ba2abc5570acd2b660bd82088b4318642d04ad7859a0b3c1fc4ad587360eaa569c39b07752b4625981fe959f103c259853a959b08cc565c1e905592b26099840f028d2b1e1cc83f8958b156c2ea83ba9587103c29c45f588b60b822a2c5450bea109a2cec6050b39166631185989583036c00d460189c614ec3008abf8c32185a55ec6230af116062f88580957701fc1064ab98aae15d2212c56f0c32158a211c42507be108a55bc33906e9) (ReplayFast.packedGroup 6 0x16aa674c2bf02b52df60608b7c99cf04f411a8aca99cb103c15c8cdb028d16062cf858102a902de05e80b699c7147c13e4bb189fe2ec260ec0f7183933865028c051491337e0ec804503bd33760b8824e98ef02c415f8c7699b72b8c5614cd98b2a15ca66bc0990035335604689fc99a7141c1284cd18a0e330a632c20318c9333e02681b0999b141c1294ccb81ea03dc00d4cc9855208a2663c2a904960822662c1a51681330e1288253030e053456b843e998302c443a4cbf896629921d1c3a307f132f605c801a836b06d42f08cbb8096057a65cc2250bc232de026815e996b04240964cb383c20ab2658c2a904a102de05b801a995f13dc29b85390966101c4824cad944e2c544e34cab84a2094c01a818a8de71bcc37a843e995312cc47e4ca781862c02652c2350035328e5658ae1046e10fa650c21704c2055264fc4eb16f13276208815099370ab419a83f8993313dc12a4c7d8a3a31f2277c3f506e911de1148c9904550cde09c823303e10cd619a833703e50f1e2a083f908ee13bc1e3852283e3147428b8ae103e20ab264cc04b0365325e03c8b4f15b1325611b82ac992710b4214852298d731ac12a4c91855a2b840f6843e991f01342f04c8d916e30f43dd4c8b830e0842644cad71681321e020815e990b01140d64c8388162622640cbbb133131fe269843e98fb145c21f4c69896e31a2251c1ed094531ee1ca835a98f3052c1af4c778832056a63ac395171531ce085841902b12ffe2588bfe98e3060c0ef4c6f881e3062636c4c50431172e2e5840f15c63062635c2a9041d31a604681fe98cf0c844e34c658296093a631c17b03bd31860468c288883118c2204c3587fa0eaa311c3330c452e6e20a8ad2807700ec5cd4bc1883230d209bc2b1178101c609b807086630b141984c47856a30ca60bc2b9188d066601f819897bb101c5ee4bed808605d222dc2b717d90b8e22d82e288cf05442338c16986710346194c5f88060ac420f8af318612f1e15c840f0ace2afc0a38bc71585317620380ef0572051a62dc19f04f131662048c18987b103461e4c578186057a311c62306b1315611a8bc498a710542fc4c51822e057a07dc0fb02b1313e0ad8ba501a9313620c810702b1312e154817b04152f16114822b00e62f12624cbbd04a1311e2078148988b0e2c0694c43829215dc310853a9773034c2b08563157a17145dc815a9883012c5a542e1806e0b8261fc55b02b530f6045814886ab093c07a8b40869f0d3c1aa83f884df115459b426d84de0a7c13642e3806e0b8a5aec45516b92cfe1ca84c285ab112c01382d49653004459f4587872a12f216ac2d50b0e2ca261dc44305a92bf657e853a936730ec4d9448988e21242220c4410386122223dc40f057214ea028c05108f50d0e1a1855c96072c0c25f4b3789362cda61dc1cb135910de0c28208827f04f409f84369873153c2134c37827204ec0b14299882e0a6261ac10702ad30ce04781489863100c5e04c2f821e045400d4c2d87ba0f52615c1ef045530a602c80d6984f100c60c4c2588063064579841e9847100c60c8af3084130862bc8422983f108c06985698ad217ca60ec09b02a10a660ad82018af2107a0fec201053207f260dc0ab06f92e1e5c3837c98330ad40448148982f0ccc1af4aab954627b417d8aaa98070a4c6014c1585e20df2609c4d5045911461ff8afd08a130460cf827e981f114c0c74c0d88f206ba605c4010b6930260f185ee980f0e840724c05809606b25f3cbe70c35300e242853098030cec03e4bc781ce2f1a5ffc40b0a752ff627880dc97f716042cf4bf9869a0f9420d4bf7833e08a25fac53f04f52fce1fe841a97e3039c1d54bef83c607fa5f6c4b7081605ca5f5c40b08a12fa627f852c97cf17441d54be582020eea5f1c1ab04f12f862a585ac97bf18845db4bdd8566141429c4bdb890a2a525ecc17b03ad115e119825285c3115c1704bb3834a09e25d8c4070a5a2ecc29c434997620d22574c2b315d214e25ebc5a90af92f5623a81ae97a706ec52745d38aee174a5e8c20908b206325e7c48509cd2f3615c840f094a14ea5e5c17b04a12f26281852c978f13dc1294bc58096006a5e1c4b10a6917c61c585f0978303b40a34ae995d209125dfcabf0b692ef6154820a9777101c27f853897730f941a64bb789fe2b0a5dac4b71029171e084826a8697171c1a54bb38aa6186a2e3c5c70ae52ec62d9861e975f186c2a98530956b13fc55a4bad8c3a171c1a64bab84122ea60f684bc974f067c1134ba58aca15fa179c31905e52e8e227861695830124560419988d2066206ec0dd047d117e22f82ac844b012c1124601809618025d0c5ab0b2207fa250c0310315117e25081f28073117c01c82e0973f080c1564467806e119a5cec44f091d2e6e17d82e689470cd4251455f846609f223dc47b03610246000855f01212e660168b14972f11ac2474b95864201b21b0c02d00c90d6e1ad83f306c108961128b8f88ea2c3a300c2250c01162623c858896b7107c2a185e8969308cc1274b3d88f206c20f8c1f1087d01d603a81f2964311ac2268490962b010c0324b1388ae0b8a576c4ef07452b4611982508c0b181451f4acf86660d62311c45717150bce02382f28c330cdc03e458b8a96162a308c443091116fe59e819b8b7e066a306c3f506ed)) (q (ReplayFast.packedGroup 6 0x36c0bd81d719fe07640b084cd11622f2c12780f901ce113c27b813b116211f402a817b006e019c18c832502be0ab428380ab03c213ac276854107aa13141b883f907f61384252821100fe1094067880510162ecc2b144e18a6a185430e85990aaa087427082bb12f922c609d816f055208d46258ad902be01040398b4500360d5c56b44cd82f6075c67f81d90086057403383230632123426680a9049d1336625825b86ee130c5c040db84b608cc13c89ad01b6349c44740db84b608cc13c89ad04f600dc45881630d16319406d804913e627444e384cd018e27da4e8c53f13a127ce4e28a03018e27ca06dc233027233f44d48ae1055a036c28c852102222d042178cd081b704740ba80db04a6061c2d2468b846604e467e868d0d1631f428e851718ca061c6428cc293a306fc4dc821513a122c6119827904f604ec0b0815d021a044c4d688b104660a4c4e38a49140a06ec06382ad147e080c4fb4c8588aa0842458c23319fa1a3434587bb18fa0ab467b8c85030e12ec5a0802f0421096e01b825b1a7634e44588d1f1a2a20846a1c1050516350650285e3144d34fe23685409a7b01e45a7820c916322c469dc88f124e346e02c8287138d22c60b08d1b1a7234543dd828b138e281402d80cb1162297c1ca8c849a3705840ae8d1b1a7322a4693c0590526271a68dcd150f760a2c4e38a27024a2f7c45f425b9a363434021804104b6223c4938841050e0414513425b9a3e281412d82931151096e5028a0104b6280a68fcd0b0162345442c4d1b817a343268ac193050e2922686cb7116de01940c2824f0552082267fc17b005600a46934cd7830e113c1284cc588f2012c0d84cbb8082325c0324bdf85722b242bb8bde992f00140624c8d898a3452212cc17084a033a642c2b9028232345718cfe9767173c56a4b7f8c3e2ae462e49ad808626b40324b2184fa11e465d81b0935b061468f49a9830a03dc127428981322eca090c0db0086048205bc029041100de05b803711960a2411989a9135a30dc56649ad90ee250c0588293135a2814504cb1f055926a6144823304f628244d48942941314fc57349a9851208cc13c80b710ee00dc46580b1052613364d68a05055a10de0248078851300dc05b8877086e25fc465828903d21bf44d28485135a298c266847708e208a2266c4cd17462c842c0c187189110de4bf88cb12863434058828919c102f60218c86816f04ec01b80b7159a232c02c86fd052608cc4e380bd04f209f40228b3c817b08cc09d8113021a160205bc03711961bf437c897f00b20a1c4d481e9138e339c05b822b044e11d402281b2816f07a405e80b716de10da4d4cc85138d16065b88cf6806f282401b817b0dfa2dfc0eb819f141208cc5e5817b0dfa00dc5bf81df089e075c0d2819110ee1be44a182bf0162325c4d48cfd055a31f40f0827d042e04042c04b7f82f608cc1278bcb0056058c09c814b01ea0ab41088b7f1989282601b8a089767052c0498ca5049d28260bd8a0903ae077c238897f10ee1bf437c816305162ecc0f481a119ce2b640498cd69767250c58780b11a3528264bf8877141204141458043144d282637e86f902c60a2c50481e919ce2b6401480930035282643b8943192e02c45024037806e1be437e813b046633f40bd824f17962b344d28bb303be113c63e827d022e0f245b383d913f727ec4e680c714112ece09d8233055a1bf45d9817b049e2f2c0158b41021a09e413e81d50a3e14fc5bf8a8187b209be5408a7d09ae29fa01bc037051625fa01bc26f04662ecc0bd824f02c2204c09d81b70dfa1be40fa82ad03d628fc69c801b005e00ac01b89f7138e296c045805b05a934e6119810d04fa147c69bc3d914c134d60548c569a67077c0ec8b4b808a2d2a653c1d9171f01145c7426f827605ec37e8d3303d22b2c1058ad9046e34d4014802f03ae095c1378ca69a6b07a456c8ce70dfa1be426a8bc49a6725fc0da81d703b22924699854114d611ac28982671342289c08a8a61064a34d2699c1b5149207640eb894312fe1bf437c853f08da299c10a8a05017e178c5138109134214546998d3580ce2e7401582569a670bac191848d156e10fa698c47d09c92ece0898bb2990b34346428a48998b331413d4d2f95ea2c52696c099041134ae08b827c9a5304141354d2795b23496154824e9a47016c098434588160d1429d4d21809a2e1a5c5c09f08222e2a64ccac91586039c64c4d1f8056093a06dc23501b6093a686cd0d12fd347628f854098cb04e463282ac99bb266c2b68c58994733740fc44d389a61502266c4d3099a328a68dc04b14093466199835f18ea00e25dcc4ef07a110161c584051771345e24185309a2b143c2a04ca1957a02c465083e702b52f962878be4830306041274d138302095a65cc50f16f106d60da8cb90a8134465ea81b50a81343e0f384c70439343646581931285217e49680b110bd342e44780b1104134264be85cb0fdd341e175837a98ab0aa462a4d0580720fc41fa835e9a0705c412b4d0182de329267fc8c917fe22da621c07f188533f60f682ac994304d455e8599194216aa67dc21509c933e625981e303f533066608940993b027c64e4cf7855a093c0c28b4099eb13dc5e54cf391b231bc3ec4cbd817e32f2678c17b03b133be02081d699db103c29d4ceb845e) (q (ReplayFast.packedGroup 6 0x289c08d804f008601244e384c3140a016c1ca885e8b3723644a1894109660cfc2f7842b03c22994156828b0466249a2c8c4f701ce2b522b9c6d70db2006a2b6c13915ae104436c44a1873a128412744af85a20ec222dc3d915050e76127845d04a507ee03f814b194505ce15b81ff16b205ca0fcc251055a05c40f081fa83cf115457541e584a211646554197856e2eea0a1c0591195040e0ec81df008a2c3a043c3350559020e659845a8003050c40980370f9a0adc3ec80011022020c119825102e233e42ca861d032d020e0a187d9006e1f34409800102c6204432f865b0fde06d414581e505160aec2598533056e078c53489ab140a292427e84f902ba289c0818261054e2e842cd8083010e343c0ca41e5857614cc15b81e31356292410a81e514ce16ac29f826314d5079625985910bfe2eca0cbcbbb100905de1458bb11009050e0998001006e05dc0a181770002065c04481e30ae608cc22d4197800200dc0cb823303f1065e01b890f0d361a7420782b902ee04cc0008a0b05160e741178163036a065c5648c1701d603a404081e70c2a14ec25381e483cf0aec29985ab03ce07965348a4909fa13e40ca4197836a08bc01b828b05761a6c34e82b90a6604cc120856d0aee16ac31081e503ce2b0c27e84f90dee092c25781b7149228fc0cb8c3902c91bde50b80eb01d229240cac197032a2f822efc04902350e7600086f683f3094c07385de8287244450082b503c6116c117814318ca24440f182bb051626bc2d54143856a15b42c88143073a07e222dc2b504a2094c0b880e708b51bde37b82528fef0a4c02c81308def039c01b85df97be24122b9c1e301120ad4099853318de15b42b9859503f2177c0b8897d04a20aec67544af91e2344468a887e88b7284c0a1439d81ce340a0bbc037128633cc2bb8621006e236415b8bbb126901c61198d2a803b0a2c3f74001806e058c501800110261f34408801d102620443e684b316be28345328a7f02ba0a2c1ec8a7b0fdd007627b81e308b61ffc25982b701560ccc29b861d0b2a15542ef80c909ce138c24184c515f61fda000ca0302c62c845c089a516ce337437d86f703c613dc120899b01120ad420480ef18b215cc2b885650b2a174406781ff03f20eac00e805900ae12bc0bb83eb073a1614038800096cf13dc055815f02022d9c4cd4c698722035a632c23312fd2d9e20480ef18b215c42b585d1025a2b545b34c438906139a60dc0ef17bd2f4e149812e9767177c06484e297032e04590445b856e116c5ac8c68970313dc51e4b6793420a2c628897e964313dc01b8b2112212d3627b8b219586187c55c8c5d120929ee28f855e947b336c6374a1399b207e2501c4f7006e280a505cd0911e1281e0e38a4e9407250c3ec8cdb19e528064888089102527ce0498cdf003527c62358d3e93a317142b2834d01a60cbc60d40fb883203ea4dbc409136d26b64d68a4517a6273a4dfc3a107ad26b64d681c3039228f24dbc0ef028d26ce58a8c8700c926b64e181bd1389269e0778ad49163061469648a9851622a2345c08b0289158615c8c3c85130ae456440378ac205ac01b81e90d1622c40bd8ad90342082c0b18289013e10bc21d84bc91631a2c01b816302722b3401b856103d211da405c9b3134d11de26a8b7908f211da345cb09006d158e17c89e48ac300dc276c4d515cd0dce1b983d4899b08cc13c435587e2054213bc05b025d097e15c8c9884b70e2c1a640f984c215d206dccbd02bd00de06d80f902f600dc12d8233034a093c0b181391352052c0a680f519122b6212dc17b15f2097c0ef8471161e012c0b1813904ee2f2c1278cd719fa052c10884bd173a0e5412d427782f6058c1548c4b15b2027c0a58b5d04ad097e0bd816b008a33fc587843502c60a2456c82a906a900de01b80f9099a05ec06d816b0276058433087d904be08cc0d38bcb19fa093c27b80e704ee077c66b843f09d609f45b38805022e0844203880b094a2b54212ca7b0a6909de266816b02f608cc5e581a7032201540ea842518a2057c1ec82771505109609d823319fa058433080ab02ba09f4275843f08aa0844105880500fe078406785610ac6166455f8217052a2eea12fc17b04be077c23888b1161d097e57c817b02d601145c78cff161e10cc214843104be138425e8b4684bf33fc330825f0a0e2f2a12fc2a9046a2d3456c40cd937227c40668a0681f313b406d8163084a03e4119825f009a09f4693868a84bf058c21280f9046626a409c8051036210d423a8c65055a2c7c5a080f502a206be1f9837c81f306440d78c0d035a3014238804d01f2223c493884100b20a1c08289be81f3097c07c80b11a36216212fc8a91a162804670825f142522c60258cb68cbb26e44db80c9139513b606d8d1104662c8406d8d11046604ec026810d036210cc21a8429055a2d040c28cd289c30ccc1be4425808a343207cc9b919c2072c50540db806e036c0bd81d703b210940b1813b099a198432e87d901f208cc13d8bcb19fa11b4275844f087d13360bd82b9099a2f2c12784f701ce2b0c5718ac8899b103c15c82a918962b642528c42884b33fc0bd84cd1796093c227814b01ea2b64283816d03d610cc21e8424899b33fc0b782a9046a312c56c844d013e024c25e843b0862109600d8061091d0c66021811a81f3) (ReplayFast.packedGroup 6 0x180c29d426b81c208fa085c10b083209ac5eb815888f3113c284445d800e00340324431806200bc127433786fa0bac1cb4335893a0df2134c14b094108a624282291775093657a8b26845313fc5d74223896e2642110c0c318ae0ccc26a8b7903cb0de4270839516ed0726229844f04ad00de5d28154803b10e42188522801711e42914001801604e40008037003a08cc0f286f90dfa0ab40f781f902860724665825283f314fc11041c98dfa07220f2c001001604e400e823316d600dc0f2825304a203dc07a8169055a07bc0fc801b03562fd40a141f9885e1a7c37a86e3097e12cc27f8a8a83cb00741198001001604e411181e483e3067c0ec41e5803a0004005803703ca07260f3823316f20cdc1ce80f70391079e0b6816b0451079621e842f0a0d0726119808301ea0e740898507033e13ac13d414383562f8c024822c81072df432d401d803a0004005816109aa25fc43b81050516289c08f8541078a298200ec00109aa002c000808302722b840b08143055208dc115822900962c340e486c712e213fc534801d03cd07261458a69144e13fc082886a8287002c09c81610002020c0a18ae1006e2dac1298251029a052c0e48183097e07e42a08ad715fd072609c82ad03c20adc000803703ca17bc0e441438002058401b84d511e20a2c41a8105120a13fc51b8a99023e0f142a040838002135400581610106050c00082a9045608a40258b0d049a0adc01b8b5f0a82143c0f8897d12e212cc5d88a1b024e28ba0f8c2b705162ec465f89988287020c000800b02722b840b08037055a07840f781f10286141c2758540828710bc0a141f9823e07e442c897d12ee12cc0838a2e83f30f641458cbf051621d40828a3483e317bc5af81e714ca12cc4be887511922644082805907da32b20f3c293115107265bc81f90a1e22dc4c482931761020e000800b02c200dc41a88f1020a0a2c15e8083045e0aa41158229015606440aa8bd704d1020e01b8001001605844788c9f0516020c34f813915c20ab428381ef028707ec1ce845d01ea050c00d4083906a23c408284af010506860e489c682870684677822c8227093c1ce818a8107271c6978a26803b0074154823504562df407b8d12803b04e40fd8b6b04a6094407a818316fa10fc0d1822c8017000401b8113003a08cc0b1813b03ce280440981430016020c27b8335033e2fd2005c1b70015050e000801d0466058c09d81e710261bf40898143134a0a9c2a081f108aa113c540400b8526002a0f3c16302760074119800103ce088e29f82ad0443088c13d41e782c604ec00e823302260004153854103ce09440a18661102207c425983d908b229fa0f3c233000213dc2df8a3d096619840f8845507b229fa0a1c089010502861108278803b000401b8163003a25fc500828b13ee002c26a80a10a6e08ac017802902ba285c4e38125144d002e50089f70286002c4e34177899e31fa00ec113006e282c0bb853f03ce171c408801d096629945348a6b15d614942268a6283cf13dc2df84b30516079c5324177856e150428781770b8f28f42e585fe8a6f2d4c050822a822700dc488853702c600dc48780010f9a08cc2e3825304a200d469a410d8226043400d4537806e2444478828b0cba14dc534465d806e1f345a689108cb708b461581ab003517fe27f89988b8f0ae465789050c3e2ae44db417782ee1fba0c0c02f0062095a050c2a903de028401781808b7f269451e8810866b0cd4465459b8456089c23a81b28a6f13fc482400b96de00a400580a0895f016443f40cd8a82057c1e6837a8197197406680c7019627e2233c47d09cd101605e806687db104460e4335947a1eea153c11719c5087628985c6842f0e841fc41fb81ee06020b9cabd0b32055410b8101032209e207fc57d009f15ac0964001809e000409c816101fe21dc05882bf02e608cc156899b134a00dc4888139043a0a9c4c98411066607ec0a581f916be127c0f28251030612fa153c08d080908764d28139094a12d44c98411066607e40a581fb84a60e74592850683f3104468c8c7508ce09420b9cd4312fd03fe0008161006e013c09c80ff03c60adc2f7821d09660a9c432841102e60aec42c8233055a0cd41f6861b0c3a17442ca81fb03f2054427b8b5f10d6039c1af8407095d0fb65dd886a82e7104415b8533027221ac5dd81730c420e641f685b1045e326a153c4b3056e078c09c80b1057e166c1538615157a16646508155042e04040c884cd12e10a9e09a82b70a6614ec29b83df09ee056c2bd8593054e08bc0fc459b857e04d425982b703c614cc5dd86150c3a2af42d5859502b608bc67c83e302e205cc0a6824e843b0adc02781e30a6621d4660821d0c2a320210ec2bf026a2af465085ab18ee05544be822f0bfe267a07fc00102c200dc0278139106a02c415f859b11fa10442df8233055a078432d857f0b3a087410b84c50322133419983f90732150428783cb01fe242a32dc2bf016231dc0aa890b0bff040467145bf9a8623c22cdc90f067e0e2c258842b14ea2994506839706d60a2c14982f514de23c42df823314122942027c00102c2000401b88d91286250409c859b125e1044259813906660fe41cc804f055a078449a8173856e101c27f8bbb02e6186c03f85d117e20542027c841046608d4493828b020a)))) (q (q (ReplayFast.packedGroup 6 0x39c03f84f7094a18d4637869900ba1a2420d86b880bb1a7c31a83a505ea004400481b700ba01a40db83a505ea10d42178495090e0f744f746b996521ae21a5c34b0ac12a3e008800900cd1a7e1bf869f0dab108c366c5e90ace317235ec2bf15e50d26207834908f50e961d286bc8d3f1a7c31e45878a3e046a1d2cb690846161c1d286cd059217a42b38abf182e11ec03f84a518f5161e2c386d50bd226d62b38abf182e0d1c23d46d596d2108a1d2cb690846161c2f483a50da90d2e045834a8b0f2da435e8ba500fe2da42c38a8f16d20b242c389b50282104c56b4a8f859210bc165843d06b62e1428384a5098a2a9423d84ff0c3a1b9c2aa8a8f0a52137a2c3c58716d21af45d2cc171743159c2f4842297030e54318458796d21af43668587072a18c432082b9081e2d7c5ff84b107ca0d222c3c07f0b0e022c5c045878d9a10ec217858697031b341ca8b690d7a2e040a0841297030b34164835f1702280e501861e97030ae45dd86d496d32da435e4b778ae217441d44b6998361b9c1c986348d7b18f434f86e28c7b18f400086bc868b0ae42b38abf068a305a1d2c567157e0a241d28ac28d9b306c36642d9874a0b6244cc0f101da1eda2c6c89901de1ec2274c2b70966100429d4461890e120c411444394e6071c52f426788c200ea0ccc167033106760b384e904ce109c2c6819c803f110c183801e8f07066c3c14b67808a00b40e8806896bf0e1c2588afc8497092c3cf84b70f11092e25a84b30f15037612580dc809f03bc02789b695e70e4c0588af296770adc2598afc95e7105c2008c3e930703bc144844b95e6314a0bcc44b02f11e0e2348b3a8703260c3c183810f11260e1c78389130505e60bc82d88eff0e341c9877e96b30ff420a8b6915a9157608282bd1389106e0bd8c6a8683103c20d8af115850a6e27f840b0a660e6c20a8bf30bce17a42e78abf074e14e429a829b0682157211bc23702ee31525a9c4e30aaa17b2307c40307fa1c422edc5db0c1d2d362688374967b2f742828be68d170ff420088c2881b10343454b29856230c2590c1e717892bf62008afc847b04f411e4581889e16022d7c2b70a7105ae0b585ae89df11b42774a678162299a571cae317d52c0e026817495772f1c60b82a915751d663ac871e95ff02c467442e385c632c22bcc57908412bee0a68a1295df2c441e74aaf94fa27340e58a60954f184c1be4a9f8026001c05242db86560b2416d843e952317941954a5195f207724f3c13b16710bee5288aa705f62aba4f0ca5113c20be44f34a5186020c1c54f40e59996340407249eb93d628e40948a908c2318445778c3a89df13bc1eb4a2b825228aa525ca510e3906fe52f89cb037e292a574c44f08a60942526ca43149a06ec4e643a3846a08dc1d141699a02094c12881691995055e20b855b02ad080620b820102ad1d663ac84cf0ebd10c621880a29593100420183ff10052a060258a80957310041ff878a9517001400180c49507100420183fd10112a0659e8540949f145c43a45798af205624e2c417040205620e1c415083d07060e08a49149e072c4e241c18386273c0e089c68387070c0df8a6294ff13fc5954a7588020ffc4344a6f95c232941564a6b886610a428343f387e60dd2533c2bf053129465f5872e945f10041ff83fd131903960a8801b07e2039250dc3f506f9284e53089cd02562862505c25309d61be2504ca2b139a049450c4a038b92108a185c05b071e0c2a37cc39d19990e0e1c18c42811f023c25a86f894030afc6264999827626640af49f98572159c55f8c1719da01fc47840ff820e03fc62649ab97ba1e3a464cbfd055915f615e857c916f232445b8968919314044644977963e09ca007c00f12ee10fa4cfc041192e019a4cdc459031d266607082ac8bbf00342ef445f802608e422f4991889a07624c4c17d1a59038613a80e0801b004c00680c492ef2ca400b80c492e308fc15640e181c22446278823e82170af4085490f8162313a10fc0ed043d14de29b8910921700d41044385870a035a2d4c0f115a915f62be85a904620a0c6944379885211640814337866e0de2111c2231326244425a89a48447088c2588ca88447088c487487f82fa21fa00ac04b169d003e00a800f0189241645484cb0a8111fe264847f09c923f6289852c9083135442048f1894a0842464c4ff12b922de281899a915310fc63e84d10a8113b615c84ec90ff027410444f389e60e8411f4875847609ea42fc32103b921060cf8ae6847b08f415648138a0a101c0788ae890230acc5ff469f8bde2b8c5ee42a5854a08bc34f480582fa027410847ff8052028a3f7c23904f9066616181988f9b041c09642458a0609123ddc39b07511be65f78cd91865162e0cf8ba7045a07e615481f8833300fc2c581988deb1bd45d346f782ae04046088c5b0a7e332237ac2a918b5013e02785708daf1404363c2910b7d1a6e534869b14c91a7e13d869d832208622b7c56f0bfd1a6e22a8b028cb7196c531465d89aa2c0210fc0f11009086e10f82a10435196e227849108661422301c453042105ce15f81728adf15dc310856e8bff103c09b45ef85621024079814689430ae42078567157e12822e3c5010b7f1304534453797ba2412257c1e9095d13b62b08ae317fd133e15e8c72895f11dc27644a1982e) (ReplayFast.packedGroup 6 0x2406d42fb801227ca169c00916f90b3e0048cbc859b002463e42cb80122c82164c009166d0a160048c2e838b00245a041b3801210fa00dc0090035063e2038b3c80e701cc0c788e10962239a0c7c4b70966255a039c95911d212d44b5405d91d2238c60d87c2804703bc0a240198012083410580731609005e44c858c8023002422c8b36801f001c28640098012003c0b082fa801f002400782fa801300240b08009001f003c02e801715ce07a45808139086a0064008843d0c4e2de41568ad712ee08fc0e28c4b0365003e02e843b086a10bc16582cd087a003c1be400980ba0b2c166837d050a01740b185bb07f60b2c16680ab06ea0dfc21185e90bda159c55f8565038a063c00480d500b217fa004c01700122d1c0bd80230cd216d43274023802e008c2c3418f80ba0b341658375072a063a0e2c43b085e0d4c25e418f874a121a0c5c5690839055e50184e8814b0ad44db4017874a0a140c7837f084617a455f80170d4a1a4434c84ff03162caa00bc285031e0dfc21183a50bd22afc21d842f097e002400b81c50c8a1b441ca8157014a335436e41c589d20adc5dd86e6837329144e781c514c501ae302806b0372281a0dec401083d063e165805d059a0dd20c5c39502ad05ae17e830913b9046e203839b01e22cf2035ca49037a298a032cba116510176142806500ba046c142806b00c9046e142856300c901ae2bb806a80cb0194193811b00ca10bc21e8507087612fc142853f098a125421185e90ace062c169818f096605aa0c7c6a518b219a20c5ca8d084617b42aa84df0a4e149454d416b804619220abc35b0e021a9425a86dc80cb055c08d8065086a10bc00c80110012005c26a8577031e062c248816b07ba0c844d6867f0c561a143408c090d1d063e03283dd0272005c21d811b09aa07cc156816100ca10bc165801100120b3c190831f0a7e0f641eb8b0d167209c40c781da82af0584313411b868a058403283450aee0a1409c8ad7085e10f4283857309aa0b2c00c8011059e14fc1ec83d70236040416484230bd22afc31686af0cfa191405881568c5b2eec5ee814d052a115c4e2866c85930b2433945ff8c8e008c3474345898a0c9c1a282850046100c21182e90bd217b425285670aaa1394242868f0b0f10bc21e81370d8605ec2838c48868b0a14217843d0cd2100421185e90bda2afc2aa85b50c9e141c1748add094a191c194cc4b17950c9e33280230e010ba65a9842282f3039c03f814480cb0ba40328179064e0ca41ca865286530c9c032817900460e54368408f856a023a193c2e9082630dc56b42e982c20a14032837f085e0b2c00c8011087a0b3c26a85770ae6141c31684170842179c55e82c905d2161c1a242e9872e0dfc14282e91702191414d863885d310ec21784bd050a0c9c17486ed05361b6a193c6f118ee1aba174c2850d7a18c455a42c98dce1aac31a86bd0dd5019616582850592019419485ff14e10196165801100120b240338065064e06dc0ea8627059a0b2c1bb815d050a05e40b0853f05d201ac02ec02300b90ba65598aa914ae0ba451c462d887610bc25e86790cde19f433984b11569158e2b1862c8b0f161c1e846318d4e12c43574563870e158a317c4010ab915ce1fd857302722b5a316c6db07121902313c2cb00220b3400b8b2d06e917fe2ff8641071e1b3a2ffc393071a18ba035c06b0cc90e061c083870efd0c0618089de8ba7041c4e243a585ea0e922ddc13b15ad15e65df85e88aef04e42088ad68ae7100c1ff86548adb0afc48745098bde174c1d543a587ba05e217cc0fd02a10a1631e824105f2198409c8285087610bc21e85090dfa14042b684bd074a288c0a68ad68adb0cfc2b642858dc603c431e410b84620a14289810a8ac70e4c318454f890a14ba24ac6eb00461962243c6d10046194a1adc35b0db612dc350435b896212cc34a42fb8c4e008c32242f980461bf20bcc00905ea004403382c905960d6c17c82fa804f009c0bc43a5887610d4217843d0de61b6425886fc86b70b2416589e105f227ba1a2c2cb059e0f3a169c6410c8a12cc316406b8726189a02fc417057a15e202ec70107261912011c3a505ea10d421782cb068a008c18282f7060601ac24789e880470d1402e805f00460b4c03f8c170aee188415c8bbb0dc50c1e183856285a701741d280190022002416480170dc60b4c2b9835b094a2dfc23d4023836e0b2421185e90ace2afc4da8289182e2b0c23d802100fe1124252835b05b216ec2a78023148217fc359817b0d2a31bc318434580ba0e9417a8435085e0b2c1648345153a2a3c4ef8301091e2a8a1a2c3a505ea0b2c1648487068a2a841848a8f13b9121e1d282fd05fe0bd41648345151e278a1a2c3a505f30bd421a842f091d01ae17a8a8e80bf0e9417a8011001201ac02e83a500be0bd421a842f05960b241a289df13ca0be4243434585ea10d421782cb068a0bdc181849513d10d1617a8435085e0b2c16489dd05fa12544f1405f80ba0e9417a8435085e0b2c164868900be17a4211830505fe0c2424a8aa080bf0e941648567157e0d1460b847b00fe12941ad805f0d091a261d2805f0d190d161d282f5086a10bc16582c9068a26d454e8301090f1254555405d8d3e0174371406995c6311a02ec69f06fe108c2f48567157e0a2460b8ac308f6)) (q (ReplayFast.packedGroup 6 0x36404887948167306c3c640918f3202cc389813901221d7c2008149037215742f48777157e2b342da876a81671e64048875f029212840c9409181221c4c15f8401037227142f38101157a052409c8401164606e43bb85e90bd62afc2a985b50ed62ce42af8233099a07ac0f6850f059a0e74193878d034a2fa4149873c81230afc0a481f50c6e1e5c0de8abd02b6056405a80b30122064e2f481928123159c55f8090837b179c2fc41498f2a105c3cb874f0f3210042a884e881b3105c3ca4091826a0ae4207828902922ffc06c80210121064e21a878c826b0a8c09a8349032504d60de82a3026a15c20c9c2a3069610240de8403058e0b14299813316b6105415c82c105860ebc36f86d30dca08841c985cb0d52019421186970d6e17a42f68567157e170c60b8289158614ec185807f01ce13dc25286cb0836115c28682eb072a1a1c60286c5032629521a5c1bd0546306c3194349881206f41a5863f070e0d221a5c1bd0812100c1c4834a854710240de86430dfe0e4c21185e90b9e0ec43744135837a10242018417026a107c29982a30bce17a44e28abd0ace0404083813716461bbc3608a7b0d9100460088b00876303bc1d844098dc206f416082c7081203bc31d80010d762ddc2f7452385d60ccc284c39506e912561d082ce87730a140af409b8a46057a04ac0950136006a1d8c2c1058e0ff41d441bd8a1206f41d886fa86df147c1b78d1c876314240de83b107fa1ba21d8c3b10a1206f40b0867b0c8604d42ae82a30d920a6412585d686df0dbc1eb43b18762142437781bd877206f424a83b902c219dc1c986710b0618aa038c51f00e10ee631d80010d760ee43704135858e0b1409a841716b5160e5c18422837b105c0de45098cc6189432f8393084617a42e7863d0cad06f609a82c5058e14cc20085430bd206f21dcc4070c690ec61d88657076214241dc45078802141c2da4509820e058433843b98a120b0c1638415077217642f5841f08020ec4374450987621b8224ac1610c510ec61d882c1058e0b0c284865f082a0ff424a85e70bd217542e783b907520e9c08480e701e213dc32884570c99142628481610cea105421a85e90b9e18aa284c1610cf50fbe0c9826c875b03c41d643b1858e0b1409a8419020e0ec428485dd0bb2160c0ac82a307de0ff437d463d8cce18ae16082c70c5518e61788066806f0aec082803686970b04162834a875b140c1d64037816200dc06a463585820b1c5ee8505165d175e05886ac86930b04162834881e7140c07945718ce20ebe20782c1058e317407785710ba213fc1d74509883204d416382c50a12175c1d846318a7e142a316c4b108f50d2625883488c5713fc20383a687630b1c161810707710eb61d683e10761189e0a5890b01f9182e000879c8c0b108c2b48c288bff0ae457e443f97ba063c30f83e30b9210d20fbc5550b1e1594242805918520a4c5e781f7039d071e0e38950866b126c19a416d82da10fa243c16d090d08de0b68236803305b400c400982da002216dc16d05b503960b680e4864f05b4193410d82da0432184c16d06110bf60b682fc81b705b406d42fb82da0bea169c16d05a50b3e0b682ce859b05b4166428582da0a120d9c16d0365006e0b6801a8b770e4c59d459b957a0ed2091c12315dd16360ee802d03b109c613882ac8b0f08e460344a38802140430585b48897080c1394443863e0f6a21dc44b165110be2218a40860f104421740238812008a16cc02505b10c0e181830682df05bc21d445f80562c521d1c2cb0fe1065625c84a282cf059c0ca42fb81320bea152c29f0549079e09e845e8107079c04142ab85560e8a1bcc44d06f10876145821c8b030a2c65a4577856e33e22b9c44d0b010e3e1c783931165158e06b85650bda108a158c2b11879149e2f48c528a470dcc2a0450795e2070a22ac417164506e620b81bc82db05b40b781b88377291c52981bb13a50d8e1b18aa686d308c4409435b86d20f52125c51f16f108de0f4822b02720ab411c823b0022024c04c801a840f05f40eb4177833e2c6a093c24b0e961d4c2588754805f30dc017412588022052018c031138228cc0958a14806300c44dd8129143d00c6093812513a900be0bb8acb15c207a4017820b030e00c411b402f805e05dc103825708aa07a464a850682ef2b3456581e915b208240c2817706b602ec2cd418b831603520e3c0010f0105de0f4820915be116464a8ae102ee2c040258ae6805f07a40178cc7037330dc156402f805e339c5b041a18372148c0e381a08a47270c0e58a3e8a1b0bac59f45098a66101c2a144df871e108a165c16110b625f416588f3082e260420082b7083e17a455f8bbb12e50b2e0b0885b12fa105c3bd89810802107c2f385e9157a2afc57f85b5125225340f48ce7116225cc27f8b2b094a083426a82ca897f15a406a4495882a10d2243c51b0a2a06ca1dac41715fd089e17583d0802307a41138adf002208220f2c33303c90c361da830c81e710240798508887f134426581b2887b0814156443b88da13c40d9443587fa107a217c2dd01360d621d2cb390a4500260048ac0846f002411b4169801205a21bec00919210d6e0048d0081cb00240724345801229ba193c00919950436004810c8613002445442fd80122412041c009010505de004817681b7) (q (ReplayFast.packedGroup 6 0x5740b1405f907a017c4914431855207ac218463b82be058a31cc0cb013a025c31bc3b902c518d65d582108c6705ec6588ad88c5710e411f8cfc8c5307642eec17d00cd06b657c8c0517aa06b46068d20867b07b400d833d0bb91896065814b00610cd622c820d066a12f2311c381006118665a7804905e20f522fcc891031a208a2f9c00d151603f222cc20d08b2082223ccb2508f10f4e1e982ac89e713cc15645dd8036024c03e45d988020ffc49945d7844e18e41e8437d873e13cc1be45ad87260e2449845a582220714138458f81322a2c06543d389e60f3c1e982f1161915661c983891171090e078841d048615642f945898d9a10d22c1c21705a515f608c811108b515e60f681b28ae30bac5dc45478a7e151a2adc3e308691546268816d0a9b1284645454b87260e244004547832a121a2a2c51f04fd026e28f809a8a7b341410844f588a6123a10bc13d042d13c619983750c4605b222dc45b012e006a170c2e1193913b667e848686d31e2c1b4878689af012458544bf882e30fa256c88b103a230c35e88c085c3104404f833305c10a06300828081bb128406e44a98e4e2f743904495892a0f5a140c2330501128625d84b90365116e22d801a86bb10041fe879285c30d64170835c890308cc290837c88e712fc211446789fe0eaa180caab06060c0454e4285822a0a140e2807c85f30fc41d082f888cb2c64015832c887f03c421f435f86660fe41cf83a116320d7c25d84b903660bbc270847307a9116e0e28618888f07a44c4442d873e13d2213c39f0a150ec6600801a8127024c1d84425841208442268ba886d31dcc3b3828385060da2207c40317423062204ca6114be016463383da868f28640958a60861f140c298419d8716120c1c1805b033a0d1c18743b18132006a1d7c50301e230d21d2c08d096a07fa1cec05b13990a3602c828d025d0e16221885e869707ac6004349890212b4273430b898e12a4271427395ce002e13984f100150c261998b7915da0fe217dc22b058d083e2b38aba831b105c2ad83b482cf327404f813901ba083c2168c95006a063206ec139013e327415680dd041d04d609a816685af04d42a642c7826a16b212dc13505ad08ee09a8426845b04d42a2422b826a152a105c1350a8d073e241852e839b12c412d41bd80b60e120cec05b18d100de02d8391006d00f62038c9d1716039c25284250755004601e8011033a06f40b08b09012213540618b790442315c116822b0b1214f41548253039a073c2e584ed11f506f60ce801102c202440de81cd04761b542b7895a839f15bc4b141cd880220340e68393140506f604881cf012208ec36a81bd041613142a0850f084617a42f58567157e154c60b8289158611ec03f80e709ee129422b841b132e135c29782930516229a11dc3931836265a105c091037a1b5421185e90bda159c55f8555182e0a24561847b00fe039c27b84a50836265c56e88bc837b306c0de84230bd2159c6378902839f04ec4068393084617a42f685eb157e15542a984e90f9608ec28782c705f613dc10581cf0f71082e0bd8cb11672082c4f88d3285f714ac26b8b2a858f0ba427284b109061ff43fa82a3872a0f64538423b8a821314272847d08b508d614884a2841732541d2419d802202444d18393033a08d44b28065041508d61c984230bd2159c017890d184e082a0cec0910022268c1c984230bda15542b285e90ace24fc0b0880f080601946138965121a08d44638059052612140ce8cfb01a908d609d817b046a25ec0da828b03b229842218a5e846b05ec1198cfd1796093c1ec80e714e20514206807f131e0844199835309762c94184420b82c2203a0e7c2930a9d07362da87e2833b108c24285ed0b1e0732008c011007b268404880010dae2582008cc37012208d4163803d033a105c200855d04160e4c2dd84210bd22afc0e7841708020e4c21085ed0aca17a455f85bb054607a456682ad04760bec02c80d701aa01fc055801085f716d444d42a385f621f2105c401118a25e402c841f052617a42f58abf0ad616d409787f70546258a0cec417080215740ce83930b7610842f385e9157a2afc16181cf91de16d40178948833b105c2008979083e067c2c585e901562afc10085b5020213344b1403d986e058c09a887101220e4c109820b103e01642118293090a17b42f585650b1e15542b5855301aa073c0e68bcf15ba04bc2978531007a111c23284a70339082e1c9820a858f21cc4d18393058e231c02c8423052612142f6858f0aaa07dc0e684e5121a06442628ae6858f105c21185e7157a2c8c4bd82c3833e162c05586f6846b058c61b8091058608d416381b90bce2af41da888d05f70a4c69b42c7882e10042ae81b90bce17a455e8abf076a16d449e89190b76235c0bd8925058e2ce211ac871107e0e4c105881f00b2108c14984850bda15942c7855501aa073410a8adc8417100421185e90bda2afc2aa84e90b6a20cc426817b058e2b64156820b046a129423382fa858f32c469284f702960b164788534858721cc49f89a305830ed41c98c208547039c080823304a60e742d2855e837b0e4c4cb4193880215e40dc41598abe2c0c58d40b38afa2c8a048c0910e5202cc0b08712829329841ca83da81b32ce41668187196102ce0598798816b2eec57884348123) (ReplayFast.packedGroup 6 0x68402881ad0c1a0d7c22583d680ef01dc22d839680ef005424b807707020e3c32684c280ef005424b8a7314be01dc0e589ca80ef005403b826b94be032c0b1862505160d7c45688ab110a1af440b41cd85160a4444a40778d16032c03f849702be025c5388423078617a41bb85c5065e01dc0198301116622d40e688ae816f221c0c6881880f711840c684831121011e03380470c7230b41cb853f09c1014e0be80b6802b014c03d8041186e09ac4cf800d02c62cd469e8b4f05d62b64104843d002a178c27984ec81a3108c2b480d084d7014c0ae807b04d6036e18e80db04720a9a18ec17d0052082415482a684d701ec029815d044a018c17580db0742175c1eb8321064a14fc6998ab702fe121a112c04100ce05f4014821106f208945a58af9185908962fb864705de2b9461640c5862e1544616407b80a6006403d409b801a17745a7807908662b644b84019986e089400c82750032001c1124019844a30dc1ee809b0032031204dc117013508962f1826b02de058c291833305d60e5404f8411044a14fc5a6835903ba0c741ea416f82de09ae1ee863a80f730dc03d805304d6001c13ac16305d6005600c8a8b0a3e198400a827e8033012421b8b4f1a7a2c7422c8209087a09d417e4007986e045c0b082eb017e001c06d83a10b0e0f5c037851918c615cc2404007822e001c0be81df03ae122c24683d300320b2658e82c91a3909ae61b807b00a6178c309846f02c6080c0bd81d7009609aa101c2eb001a0dd45a7804b0c92075c245848d04060df415684ed92220f5a1bac2f907ae310428d81dd091a0dd2237c07b00a605be2f1816e86eb18d40bd837d07ae2444276416f82c2184c17580db017e0e8413583d107ae05ec0bf8c410a7e01bc0ee8c07063e2adc0b74373862e0dcc02580490c92197c27784f486e70c5c2ee8b5708ea197a03dc3dd00a60e5c31d807b018b0f7431d8d1d0a3e0dca03dcc370c7a01240ae858f018a169403d846f0cbe0dd231dc3170bc60f542a8cc4103ba11b427a40038052000c0be85e10a8f08444c8863486bf04640494313908a302c41d425d800605f42ee81df08e2075a03ec9f109e90016002820715e9014e029825d00fa31442a3809702c632741af802b062615f4330454784ba143422d825c86b7347428f835a88b7025c1ee89fa80fb097402985470aa20c84189806100c6025c03e845b02c232741d08b0b07a115462a3825d06bf0f7404b8c37066618fc31d8c9d08222dcc1af83f9182a0e7c2a8463f964e2e340be887f1a4a1304216454784ba14342a34613800605f4135454784ba0c5c270865f0a7e11d42ee804d1859109e3ee85b50fa50976029825d18a2058c2138397062601840318093066a198408881c4884f0f041cb43d3855207b413e851903650f066288163186e0bac1e0831f03be07740be81a50b4a024c33043c18782123468e851f084e05b21e0c63f03bd097661b8053072e0974190831f03be07741b7cc6302fe0e5c17585e1009a06a41be83d70a7e121c19c833684bb014c1cb82eb05c20974191806100c60c5661b85e103b205ec0bf831504060ab43098b0c862b01f419a82f903da121c1e7425d80a60e5c170825d13f509ae0ef81d709162c3a12ec2eb186e09741b7804d03ae05ec10182ad01c20f4a12ec161036a09740ee81d704d612340bd837c85c30bac1ea82270a7e286a103c2070771014e170831500a50d2e0ef81dd18c605fc2f08547035230dc328431795f211ba18ac50d07b9025e04e809680bf0c5402f42ed84fe09f40e98bbc80bf0c5c528405385c20f741a5805f0126069408c806105da014a02fc2e100be17d431c405f86960b841ee8c370786017c32b82e1186e0d2c02f816307820972320ca9103bd09760518207836a081a02fc3c507860f740b0805f064a018458682ad0406329c1bd405f85ea04040db83b30a8213141b7804d03ba075c23e817b145e017c1c98389059619644c582831329017e2608a2f0846017c2f685eb0aaa154c3208503155a296412e87828c83139432c436f961a1784156820303ad0d2e17083dd186e032c18b806100c60d2c62881630c820dba330c51f07ae157c17c436f86ee18341b74641878a04442d28b91067a083422c84bc86970b841ee80cb062e0d2c31cc37b0c1a18a629f83d686970b841ee80cb00c618a41a586368c53032c0308628812f025c04f86368c53058458581510bf70bac2fd4613933213cc1e7407d8c6e058c0f5807d15b22664309409398a2058c049814b0222161a2bcc17f0af117de0be864716da0842135c43303ba075c236817b186e080c1ea826b0559177658784f488df13d423781dc85c3198c17582f10cc20b842fb86390c822d9457c85dd06f22e5c314466386f60ddc29f861289370de424d84bc8bbb177410844f583ba13d40eb4661870229c232fc1dd03ae114c5cb465985961574428405f884617a455f805f031a212c2da886e8caf14341bb833b0ffd10b6108820909760aa42a3842d02da150232ac53f07a9194e1d081c509e5028e20980a316862dea328c37d07ad193e1c9899487ef0fdc1be464d80a20702324c04b0082077203bc15f022a019c1dc80770195191e0be81d8847b08f40d946458f7a230436a88cc8c8700cc16f86348c8331440b1463f85d614342f2832c8c7b))))) (q (q (q (ReplayFast.packedGroup 6 0x14fc52782fc80632b9413d8b9104fe08e41af8119076100a60028029001a00c40258b1f1a7a2d3c03c8b0f186e2b64219823f087900c60188029000a2cd40208b4f15b234f41bc8c371a7a003431584bc8063075c0bd8031000a00a42ef8a8b186e080c0b14031800a00a41cb8372805300c40238af9171e07440ea8b4b008a040c214802900c604fc1bd81af170e0c841b14029808a019c0148634808f00c4023800502c630dc175806100c602641908323062a0b8204cc2eb00c217ec33180b7064a2c2c586811703b1011e1cb8031000a011c1268638808f00c400282f105de058c03380990bed00c60238031014630dc64782e1063e0dbc0ef40a385d6028a018c0470c2600140eb81dd02fe05ec24583f701960c7c61b816300620b842858b5101c2045e5cf81508197075c0bd80470c26005405b8b5109822ccc4e980c594d204ac50e4047872e011c57c80a38c1a0dec6478628808f197c0d14007849a011a002c0a3022e036c0518117000a001c1ee8397070227aa051c005027605840ae80a3168a0314065820d0412116456c843d097a10e424e823f0826085a065c04100ce0aa40e283a1180e0bac1eb85d700de31041928cf0818b05bc00240a38146018c11240a38c260312001c17d036a000c0eb40058356057c0b08c5102760ab4002863701960cec19b849b189613cc051400580a600120d5c15f021e04540e281eb18a2000c10341a3872e0c5c1bd407980f22d3c10441898a320d7c1eb40dd87aa0f3c57a82f881a306540f480bf1a3a11da05fc1e9093221fc0d1823d05a502e61b8858280ef2cc40d58236802b00545bc851b0a2a197406080ab049612bc26a81e9160e30dc0b1802f055a0374279822f161a24445fe8077044e28bc05c84230bd2168455f80bf06ce0c8418f821703be053c0b88adf094a034420b84bf052a0af429d8975129e0a4412140d181a2214c437829101e2140c12340d18b6a2cac27f884a817f0bac1f98ab702a2121c03f848d01a2015432040b987260e24165855d10cd01de017824b16f207a461b82ad17fa19740608b07161a12bc0b184470a36145406e8067072e188a019c51f163500c617583f10c6206ba00ac03100660dfc00a80ab00b211ca00ac01500ee00c401980b900b20a4c04e80bf06b6147c190831f0abe276c4eb84c10a4a276204ec39505d602741af851f1a3a046419a84d103622e4204ec1ad1a5e027205fc1ad05c20c8418f81c0817330dc1ca8161082606fc1b68367017e02e42a0821707f2006c662851b077e01ec0e08491031229320dfc15f18a204540d6807b013b07044f8849108a60c7c526407b86460d840354033806201dc1ca837f002a06fc018807705d600cc1bf8015017e05840ae84230bd615ac03d805506422dbc5b8836107aa082466282a91a4a09e400b81cd026101ee018837f002a01dc0198161186e0d9c1b6839505d602ac2a0841300f6146c1fc83bf013a0cb2019c07700620e541bf8015037e00c4019801502c226cc0af8c51005a00a40158101041234941bf81ca806701dc018839506fe005401981bf884617a455f868b0bf212b4135818d111206fc449426b903620940dfc4b114fd00ce61b807700620e541bf801502c2057c13581bf02be0454087810118a2058461b82eb00660ee40e2833b066e14fc28584f300f60cb42b98616806700cc19689f1092215cc0e5426b82be0404628816100ee00c41ca837f002a032c0e58185042208245ae8cb08397108c2f5856b039a005c09641bf878a1504209836516c5032e0af810f07720cec14240c9889a180a05bc2eb0c7100c605b803100ee00540b3801500ee00c405b80cb07120e4c175850d0b5a0a4c50280c9016227dc43381610cad032e065816786b201041b08167064a01aa065c2eb0cc60c942178361008618e205bc031002a02dc0208b7101960e4c2ac8c9d0f7a230460d88cc82cf0bac61b80510caa15c2065c031016e02ac02a8472816f005403b850d0ab20bac3318031064a18341bd853f07ae2e4c58a845f066a00b469284c114f101460ae82a68063349c018403d87120e4c4ca84ff131500c600a8c3700620e4c2ac88cd11820ccc27f8c1b0f7a1044563803c806301dc00a8c3700a20bac05b81630062104404f8b8b09e22b3c1cf834e80630bac61b8163054e00c40a585f3198e0ab4065832b13e215cc24840cb8bca0b8a05bc051015601dc175801502c2057405b807b0a460b7429f8494816f0cac4f8809d8922108c22684530bda08442b2807f01a501ee2f2864316262d1a028c07705d60054286837b0c1a032c03d80510c2e11ac5d1857308a614fc1eb8ccf037e06ec1c98389132a14044ab407b80ee0bac1bd84c506ee0cec065850d002a1564211826b0bda05841dc85550c8a00cc698832a80ef01dc0e5836d06fe00540368d1d0a82125c1cb81ad0a1e145428d81c109421a2c04e80b700f6108c2f585530a5614bc27b816302ce104404f81cd1a3232c204ec36b02ba0f742a483d1059e027429e42a79516178c21b8049167234f45a78bd083970054036801500ee0d6424b81cb03820e3a0e5c01500ee0d640e581bf054d0d663008a80854f125c34580b70846016c2f389ed157a118424183b51121072e0ae83dd13d5068646687bd0ac222e203bc01500da01da028c80b0382) (ReplayFast.packedGroup 6 0x34e046810313f9026e14582af046203c4122404781a60e2404d800502ae02740bf808d008e045c30285630c0e165c412805509ce07f423e817103bd05fe002809b01a6055c1c483ff084617a455f809d1072059e0c4853482af0e2441b808d008e21e2069c09b000a1cb41c384230bd22afc525409b882e0ffc0ab8389084217b42aa85650bd21714002803102ce034c018800502ae059c125841707fe0e2421085e7157a2c8c2f48abf013623d429a84ff11d9059e1ff841707121084125807c82af059c1c38417000a0ffc0ab841e82cf105c1ff84210bce2af459185ed0aaa0014018815702ce12d4228877d02df2f3c161874282cf0014093816682af17a455f813e81a7023425a834d01a6138c19780ab098a0cda03ec5e70bd22af42b38b2300f9045e1ff85c90b662fe2081c4b51769023e0998575183101a62b380a4807b04143be40318062001401e88d30eb624c42d684230bd22afc2748932807b00f42008031132a2ae4564816100a30e4c1ef8a7518422bfa01ec031007a0144533806902c221a2034ca67000a01a457b80798726055a028c7890f160144274861f0b9206e40b08724807b00c40028079007a24044018c190ace17a43278422807b0014081808f0bd2108c2a5803d1479040e3e38c1b11f1023e2b38abf183213a440040798e1e1e2c60d878680d30584417403187fe00c41c3838900f207d43cf813f00d2187c38b85c9011e0584396408f882e107a03cc03107120e1c0028752806300c403c808f011a011c4a284b5128a0ffc2118c1f0bd20ba405585c5098a0d341978336808f0ffc023408f80f200c40b7876480f300c400288db11ba12c421185e9157e2cac27f88d48063023c002811702fe0ffc0c6842302c217b42aa8565011a302443c8103013a00c4175807882ff023c08b80050856029c0468c0907fe06342118c1f0bd217b405585670aaa30643d7881502be314401884b5191e08544fa411787fe023c0c6800502fe20e421185e90ace058408b87d082ff05fc0b084230bd22afc1ff818d106e12c4595818989fe20c20bfc4230bd2159c55f85610f9e12c459584ff0f91023e0028127000a0ffc0b3816f0f3e023c211871905d217a42628abf1a3a1df42ae8161149505be5018bea82cf00143aa84230bd22afc59584ff0e9904fe3cf8beb0ea5045e04580231211036e21185e90ace036a081cc09011a06f443040db988e114438c40d190f22fac41b40cb923a2ca43ed40c98aba24aa051c2b9014502f614887e8816f2fac46640a385661e9204ec4b1096a20e204dc4b1096a23d204cc3ff084e019448f862d1239025e019855f01271344667407d8746311c479407b8e2e311c3a94079898a0062036c8430aba24a2035c0050021018622482d880a70a2c47e4051800a1d2a025c291061d011e2288beb096e0f945d64031896a138a00cc5e913a217b200ac1c909210016002802f000a07a400a8b070cba135412580ab15ce03441ae8b33001a00641c3836880330d7421185e9157e006425f8295057a14e43be4007957e001a016c76518161d5a014c72118161cba00cc4a90e5d00363bd855d0e59001e5e6820e800b001c0068015000a0d7400c81ad1a3a147c262860108ea333c05b855f06fe108c2f485ed157e155456e876f0b6a1e7a00cc00d000e0054002801900522e541928167016e2e64035402985d600a405e807b02ce198a014c2eb1976198c04e82e0803307044f8849108a615cc2278b330375003600a80050e621cec1fe8743183610fc382873302c21c6c15f855d138a1cd40808a7a800f005461b8005092e01b41ee8aaf0e6e1d041c6848313de2ac454a812902560e5c148828b000e28ec51087330e6a014407b857c800f1cdc3a187410e761c141c686d4800b00140038029001a30dc13a801902ba036a006c029000e001400c80410062003459a8b4f02c62b6401640318032178c0318523059e0bac29f89be8053001c002802900622a2c5c4801880630064020831d00cd00b63138c9c8053001c01485e3044900a6003831704ba00a40258c410bba04fc238809b18c6057432983d6800f00142868005000e00b40d38c51186e025c0b1833308220fe41cf84a10a7900b6003800515f200b45c784e0805b001c57c8005191e17841a581a9091e025c0644007800a001c02981d703ba05fc0be8ae50afa09fa003c005008e00c40168405000d00c60ec8031173a025c216404783ba13d4018c2ef08d61382014c07d03b9001600280290062011c0258b1f1a7a2d3c61b84590591011e0238041166a2d3c022c4590089014e28f8052808f01e40eb4031805200c4023806300c230dc049809903a2082415485a519c50266030809300c6151c0bf82eb0132148413d8b9104720ec204cc099036607b419a4053972209fc0298b26808f00c40238029072e147c05183dd0cc5028e0ea81a507020e5c051827d0552014c03340a387862c5a04cc51910e9011e014804700f305fc022c0451a39011e0ec89f100f100c60148031008e0bac04c848d03a634740b68425073e062204cc2eb07821902023c0290062069c023849300f3147c2478425089a0d7c1764047805200c40d281a7000a077c0bf817d186e16941e98b1d055a06cc11c833d02c500c601481d703ba05fc0be803103ae05fc1e08d07008b)) (q (ReplayFast.packedGroup 6 0x105420e85e9157e04344f3802900da10c427b80e716b20b14404400b87fe01ac1c48415083a17a400a83ff00d60e2420a841d0bda15542e185650bd22afc2e7800b017a1fa423f819d039a1fe452f8a610622110c190831b003d002e18581f5027612c4408853509c6139c32584fd09f21314264847d0a52120c242822d0a821f7c3d8858502ca297c5308a65147e0c8421e820500160772006c3ff000601ac1c48415083a17b42b285e9157e159c2f385a70032006c0458c3d081a158414a829701ce01f403681b5011a31142b180ab00b2057c006821d030900360bd800c811b08744c0407d87fe01ac1c48415083a17a42b3840d01d203ac1588561011617b42b281570d7e158c09580ac80db04345a44029821a2b4200cc00307fe006c0088389082a10742f48abf0b8a179c2ea802900da034404e807d035213545bc850f003202741ff8389082a10742f48abf08a2059a03ec09d07fe0e2420a841d0bda15542f485c50bce175427184c50a82143c03e8019907202341a6801907d60b941db407d813a0ffc1c48415083a17a455f8c0902cd01b61ff8389082a10742f5856b0bd22afc2c985e7157a31dc2e98107099e0a8414a806d00fa0e945af88f500f60b0c441407d8bd615ac2f685650bd22afc2f38abd00fa0b0c0648c61016d032603d888080db05fc1d28b5f11b900a6014802f0052006c0b183ff00d60e2420a841d0bd2173c03680c910f2072c41280d7023e2174084828b144d035e0de886e8193058c00d802900da0ffc0358389082a10742f685550bd22afc06484b10a6a13dc06c82e909ce13142a0801d192612f42948a64819301ac1c4829b10d901b61ff806b0712105420e85eb0ad617a455f85cf0bce2af463b85d3020e0a5403680c900f6224c0de893880f701645e9406d87fe2d7c29c806d005b13dc06c402982c604e400d802903d22b2c26a827316f100a61ff806b0712105420e85ed0aaa170c2b285e9157e173c0168313005221e44298291039a067403d88608123047c42e8109144d01ee5308a5f08860c44190831b01ad00a61ff806b0712105420e85ed0aaa17a455f8029102212c4185866b0a6a139c1c1847f069213e4294884704b6298452f85bd06220c8418d8a5d035e271a016c3ff00d60e2420a841d0bd22afc2e785e7157a31dc2e98295005a247c0e68938805b2d7c605891c8053302c4284003800600a40b081bb082a0ffc20f85e9157e159c03d838701b61c1c08b87548053000c0dd83ff082a107c2f48abf14960ffc20a841f0bda15542f48abf0bce2af42e98295024e04fc0e8853b070e05bc0c34015957e159c0ab8c0b0fcd000e01480030059003609081d68007006c001816107fe024420a841f0bce2af40068015005e1d6200ac415083e17ac2a9856b0bce169c0618723057616040298513051614bc10e80e709ee1214117825502f61c6a001c1631612006c0b183ff0122105420f85eb0ad617a455f809103a604240da801502f6000c5a38379097a126c00e8540802b077c143812d025e039c02a81c113e200520efc7430e8218b438241d38e1a1df4316877a830b1ecc456862d115500b6014802d037606140b083ff001a0ffc20a841f0bd22afc0c3872110221cba0c3c41507fe174c2ae829516be1df20c2cb0902c5055e4b58b29102900a6014802f02ad05a655f856704bd04360bd89e703d608cc09d8cfd030e0614166810d0a820a040af4157805206ec0ab80d909ee05841ff8415083e17a455f81d10e5a2f0c39740d9846604e415681eb19fa26a406c81690abe013458d41578052055c0dd41cb8526072a0abc23307fe105420f85e9157e006c0e987190e2e0e1c25881570a6a33d438241d387fe105420f85e90b9e159c2f3800703561e4a0e8c41507fe174c06182950eca2d7c3b140cb8fba2d7c3ed402987fe006c01681d100ee02440558415083e179c2f48abd157e2f040b080288133032c1c38098805b07441ff81610036024420a841f0bd22afc01480c30059074600d809107fe105420f85e9157e159c0e8870b0ee218b43b741d19652141c38c41ab82660e6c4db802301de06aa0e6c5030b51072e2f585530bda15542428add037f323429741bd846605ec1278591179506ee00d80908363039c3e6403b96a21fbc07e401f94ba296c53189c7003e00ea0d7c26714b5069e084803081af297452d89c7034e298a056c389188a035c5308a5f015e02b41ed83110636110c16b8a5d14b6298c2e08266835b0a4c20441ab87520a741a141a9904e114442241a784ce007e2db801e8347034c3e8418d85361f220bec20d04220aa40f5817d021a09f20c4c01b002105fe46d8beb128905e60bd863302f2095a0abc293090a297c530844314c5048e27b805281870afc2e9403180b20a1c097401b8062006c00280470186219c41787250726108c2f48abf09d221a2061c0470062048c0ab8393082e001402384230bce2af459180c3049600c20abc04700622ae42ae824b0ee5030e06185bb12dd048e4ca84010aba092c4b6411590021e2461288fe821f06e4066caf109d1030e4178b2311d5018e38781370ecd011e02380310037315c1258b7909aa030c0668337021e04541e683c507960e5c19c833b0036121c03181231825018e16f8063091a0cb208bc62d0ac21d4a081c28b04d9) (q (ReplayFast.packedGroup 6 0x2ce400881e101ee04540088415067e2a0c1ec81c30bce17a42f685670b9e04bc099806902462424351839b01de26dc01189b10a860ea41d582950102035c031412f8fa220541c981f714e21efc1ca87f900b6120c4e681d514f9045603881148257052452f4115846610040e185e9178e2afc2e783d9022a048c3e48393003e29c4073839516922d9c5094115856e01e45dd880681ef133458d815d0a7e0792047c1090a262b142f34089836a0584001808901ee023c1c984230bd204ac2b3805b184e23dc47a83950516297a047ca83024626044ce81e3056a309415d828b009e0f9c5248261011d03de3f9881501530a2c098408982c2000c54180f7183602241c985cb11da0a2c097408998360ae4299812312e6078c51e808905760a2c27b808f149227dc11782610302094c0548a2681ef03dc145811502630e4c097ca5f14c20e541ee41158f9e0454403412b8bd217ac2b3856b184e23d4484828b01de04c207bc7c500f20e8a003c0070f6603dc0294127900e007c40a410b83c61c64388810b0e190496383874d18361d52091c7cf1226306c48341218e0a260c39d41178f3e1c5c2c48790822b078c085c2b7057614cc14580b517622eec1f4850f0c2a18842d885410b32098c63640f789fe1eda07ac17b01260aa462582ab06ae082206dc4230726049420f40d788921324263833109f60b1a069c393081d01a6008841518a630942f480690f2503464b1898312bd032e0778938819315340d940bd816a245a05bc405073902b61fe8938814f01ac3a3409382f6093c5e580e709ee2d62046c4350f25022e1688ace80fb08cc5748491091211b458d40778522285a039c29715b5018e2cc85d5043206442668be5163501465fd8b548063078434e8b9080432c6c2af80930a81007e1cd8466803b14041478a68803304e45654003803e058400f801b0022006402880031592070c2f485eb0ace15ac2a9803100421e2c40181a7003a023445d40218036004400180510032007c01881091592070c2f585530ad6179c2d380210e1e069c289828b0a5e1ed4136812f08fa064402a81dc8043000c02880190036004400f803105162b240e185e9157e2b0c27b847b088a12942b3828901d2039c60b802100fe04242f585530ad6179c2d38415025e018c20d8127022a144c27c852f184a020402b84a704da118c34982fa80c72b240e185eb0ad6042409785e9157e2b0c23d84450ace0a240748c170042154c2f385a700c6069c040805703421a0c16b84a70a2613e4297823b08c609b2031c7890e72144c2a740319592070c2f5856b0bd22afc2b3841512de1fac3b98c25182e0a2423d8ac311d601fc07384a509ee106c45180590062062c055815f020201ea018c39312d9007e00d801100a2000c0b18141003e01dc01884150aba018a00fc07712de215420080c30372080449085e901562afc32e801e80c701dc42a886910c6144c1458ad30bb62fa2018c3e1011629d200fc96f074613a447540198032058400d801100a2000c039801f021601f200cc00300a2006c0088ac9038617a42b380631592070c2f585530ad617a455f85670bce17542d38599082a006462f89470d622564084828b0062144c2c0805308f6305c13b812f04da0ef429780e901d6111427c8081018e015c234820b045606642fe82c70576343c220409981160f842ae4083882e317a03bc109020e2152039c947109218bc4ac405180a2058404c405180a2000c00d818900e621a44338a75038617a42e78abf09d220bc392839310c606f40d6881a80e7000c04c8051031201dc03985e7157a313415f80a7046613545bc8a0b01ee03d404140a7926624c408788d280e7036401784f700e501de0e184230802193c55c40738bce17a455e8abf189a0a5415f85d90a7224ca028c01b0006026400880730802265453a810707c2105455c8051072617642118b790bce143c5624073838617ac2b585e9157e179c55e8415003e041c2e980c317820a54055807312661e2c03d82c3117501ce29d850700e601dc48a401f803e212204ec233021a05a204ccac90006006c00881c30bd2173c55f816301320274053880309d21f1c014806d09ee039c56a87fa814f08cc2e78567178e0074014806d09ee039c56a898c813b08cc4008bc7132902660b18ac90036000c00881c30bd22afc2b38019026e256460b847b00fe12944ab80730ece0e4c0e5889702fa08344fc85170a3a15e2046c12302f1022e15e851301f501f6283896e803f141c434401d920230643c540199006141c3f0401581de1602006c5050b51002e0a18326800700640b0800300160624053842b082a0ffc1c4841d0bd200342e785670bce00542b081ab121100561c4818d034500361c48c2301a5002e00c8b09003205841ff800300d60e2420a841d0bd22afc2b385e70b4e00640058099001a032c00a8295052e08743ea400d987a10342b08295052e039c10e806d1255002e1ff800300d60e2420a841d0bd6154c2b585e90ace179c2d38019003600340058015036a007c00e87f30396014c15d821d0f7e13dc1178bca803b0ffc0358389082a10742f685550bd22afc2f385a709622d7c29a84e3052a0a5c27b84c50a82007464984bd0396087419487b2803f0e8c08481a7051604bc0d0805517b100561ff806b0712) (ReplayFast.packedGroup 6 0x179c2ea85e9157e00cc00a85eb0ad6173c64e80e70072160442b40398802007a00ac831002a20aa019c4e9056e00e2014c3b307b200cc014887910de070c2f485cf007a06f403e882505262f6a01ec029038617a42e785670bda21bc1cd823300060ecc41c80a50f5e04e42088b39010e1cbc1c981f7104a00dc0738c350f7613dc168825103060564166849f18f100de0a886f9087201d2019c415005221bc42e81c30736023a012c2bf0766030c08383e101f6143c0ac401b8022006c19f80468037009400b8007000a006c0b1803302c6001420b80370802299c20f85e9157e00f427485af09fe1e4201ec55d0e9100de00d8411186e0ccc1fc839f008200f41fe802d06ba25d401b8984807b0afc533803d138901062088333042e143429182eb072a1344265816d09e2052c04a81c900820b6a029c8790e5e20e406987ae804b005c0038163003600140198025106e20e438e882b07260a2c21185eb0aa6297c1ca8831105a13fc68b4025800a006c019841102720ccc1fc839900a600a415b853303c60174396886d10b62eec05a84ff05760a2c30a861b0c3e0fa42d58bb10ad617442a985c90a2209941d383ab0a62137c03d80250c21017615b81e3096613a403c861b0c3a187c39385d10b2a172427f81ff08460e9c03f837f0115014e43c872f0152217201cc0b510d900b620083fd133900a620083fd10dd005e00b80071076105c0148919123e10042e98295017900a600b891d000e20ec1d9891f021e01ac4674017800e000c0b1801700d6327420a802901ce107c2f385e9157a173c55f8039099e014c01485d3052a00b456a85391271014e495801f124500e6422801f1079009e0838098802f005c20b8411027200a42ae841f004e179c2f58233157a17542b58087006600446268295007202d4029893680730044083876500f600e2029c417021e02d446a40399272224c5cd850f07f22c6c2af80e3034a0472019c1390466021c59c841107da29ec019851f1a3a046458f8097099613441fc850d073e019c0d98ae918e100a620080ac804f24ac468810f1251005e422871f108601e44134007800e005c3ab891d123e10041c984230bd22afc0b08427176e245a00bc00700ba004420a8161002e00a420081c30bce17a42f585d50ace173c55f856b0072260c04e8c17051211ec561807f01ce129427b841b004d00e63eb839b003e013c073806d0fa900a63ee840318a617a42f585cf0ad624e406589a70b0213dc014892a802f004400b87630eca1d1430780cd0385005e00884150072014c4c1801680bb00140b0805d0eca1c2460d875c80bb00e4029805d0726306c49b405d884617a42b38053184e1b5446a40538fb601e43e04039928a237406987dc804f1d7449181a71115005e61288d4800f001c0298161002e1c2c3b8806b082a16243b4401780a6001c0b0806b000a000c02e85ed0aaa005c4b583930396228401384a5097612e417484e7098a120c2a08953059a0e54538805f1709009e40282a307b610141ce8952802f01ac001805d0bda15542f48abf0ace0cfc20a800500c616241448c1708f62b0c07580e90102129422280270d6a0e4c0e5847f094e13e400b82c7100a16e411589f90546018402b8039080a2722031c40100d6000c02e85ed0aaa17a455f80050fce0e4c0e587b100c6129429a84e70a5204aa031c80505460f6c05b87de80bb070c62984010fd1014e003816100ba014c385405d82c2001c02e806312d6034c3f4406380f21f9c60d895e80a71dc460d8768804f1f9c068896a804707642c6899a800f008c0b080070c1e01ac0e185e90b9e009c036802901ce13dc56a8711013a1e4a013c06b0c1e070c2f385d5082a009c3be80150f25009e035860f038617a455f85670bce17542d38415004e260c1448c17158611ec3ba80e700fe13dc25281090516144c20d83ef0241009e3868711002b0e6c02740078046001409d80030666001c013801504660434036802919fa039c1ec84f7080601ac535805315aa267462983930bd2159c0a2807f14e2084406483531649014e03585cf0a4d0056013800300d600141998c530bd6154c2b585e70b4e00541c981cb00a625d407a88ac80a70aec0298581043a13dc073822f04a500564c080151339009e0b0800300d6105400288150726036c0e587bf02560a2c3f9823301262022003c401004601ac20a841f0bd2159c55f8007013a260c60b8289158611ec03f80850102039c07484f7094a106c22284150802107c2f5856b0bce169c0138393094e072c27c88a50212144c09a8102804f25cc0d388c0800f008c03584150802107c2f48abf0b9e05840018005000e0434036802901ce0f6427b8b2b15aa12942f485cf067e07d40938393042229c45218351004e29b2003c06b02c20014003404f8212144c1dd4007882a100420f85eb0aa617a40018333009e0e4c09581cb0516001c07a87ec809f201c1d184ff00a5008e01181610006018c3aa871903c60ad4034813300e206d43be879305760a2c4db804f135e03e452440638c1e018c0088415038617a42b38593157e02241448ac301ce13dc12b8171024a15dc08b40898e0e13a438b4063866601c40da81250216306c3ba8791051612cc5308d1514ca17d41ee873b06f22bac284402382c204ec001808900e2)))) (q (q (ReplayFast.packedGroup 6 0x20c2b78032816b18542cc803081672af41f1815a815f02940298d15014500de01b84b1009d000e001821e815b000c0e340a9800622da053c0030445029600187788147000c3b0409f8006236204ec0031285026e001879a8133000c4d240978006264a04ac003124d024e001894a8123000c4bf408f80061e3a046c00310d5022e00189348113000c3d5408780062192042c00310b1020e001884e8103000c395407d8006255203dc0030ed901e6001895c80eb000c4b34071800625a2036c0030ea101ae001883480d3000c44e40658006223a031c0031041018600188ca80bf000c3f2405d80061c5202bc003117d014e001873e80a3000c3ce404f800624ba023c0030fb10106001893a806f000c4a04033800621da017c003130d00b600187808053000c4a84025800624b200dc51b09a5005e001853711c9005628f88c88017000c3b6879d031e1e3a004c0030eda26ac3ce40078006182a000c0030001001600185b517ba320a001c003000a2c24002800b0007000c0048007000a005400b840100362de403c8829082e06e42f385eb0aba2af42b588df0586147c43d8011020e01ea00dc007002a005c2008009000a214420b81b90aba179c2f5894d157a15ac161889f00f6041c1258010802f0024002896b10a623a41c98423082e179c2f68abd03ee115445082c3129d0056004876f0e421d1c0878770800f001c001c0050442000a003c007000a002e00a8002800f001c005839300c2005c008800700160e4c002801b1072108c2f485a10496217404d886e80370e4c00282910846179c2f58abd0aa6115400d8b790a1e2f244ba401b8496001200bc00700160e4c030800700160e4c21185eb0aa615ac2f685c30bce2af41d98241000a005c019829103ee019441288610122067c52f838514c1005e1488bc10156041c20a83b3000a289c08f82c30049002e0038003000a005c00d801100160a4465c84a2801700dc005401b8a0e01043c94017800e005c030872e802f018420b80050846179c2f685eb157a15542a984550efa0b0c3a184850051001e0b18005002e001c008801b082e2de4125850f01660b2a00dc06910f1001e003802d0385001e0038107082a00142f385eb00a22af42b582c3051a01a4466401780be1e7a00ac1e90cba2de426a8ae7032a02fc23b8c3712ed001e2838878800b0014003801702c200542b78063087e201a00ac00502c2005c0038015003601bc260880901e2140c50e401b9652159c2f4802f0036267200bc017000a001c21f81610ade1c4200bc005000e058438c801b0f2500160028017002a000c0238401009e299c428839300f2108c41485e90bda01ac2e78555082a11fc0298057193a039c00f884a80af0e4c21185e90ace19ac20087a5014617fc1a08147182e12ac25384f901d603a404082fa80a7015c0578472809f011c390876f00ba043c053404792d61dc41608852800b013c02380050a0e0042023c005002210ec001806d00a60e4c21185e70bd62af42b5804708760ed43ee829103623272029c815128a014c43c406d800a004421d872f0eca1c64029c2bf193a0a4407380fe809f013c029806900c6000c20881391816186c30f85d10b9206e45ba8399075e1c9a034c43f1816187c2e481b910d9017e0c9872c80a7013c029805f0726000c2088139084617a42e7806916ea0e641d7893880d30e4c21185e90b9e179c55e8003082204e41da8b7507320ebc437406580b609dc241830d039d017e001804f082204e4397841716ea0e6404685e90b9e0ebc3c94053928a21e43cf82bf016200b414c404f809e014c02f8063872601865018c0a80bf15bc383810f0e05014e02f83930846019402985e70b361f7202fc72f01061c62027c05f00c2013c26285410a1e08d2027c56f0f9e1eb402787da80c315bc38b405f9226205443c879f082e309202ec7210ee2100406140518bce17a455e8567099e0e8c61388f2809f0ed405882bf00a10136021811c808f21bc020c415086a0ff42818b830b51007e203801e801b101c006403d802e246a00ac241002900e623280fc806720a42838838805f0e4c2114029851e06fc272401b8bde159c2f4855b01e500260048241005e0052005c393071a1e12004c0030036090400a8163186e0fb400580290466162c59c819f02ee13340f78009141500a600d8163082230dc120801500520ccc5bc8b7506120aac06f8a0a8053006c0b183ed082230dc12080150666135401983c709c1002e00d816307da30dc1208015005208cc59c811303de07e400540298036058c1f68411186e090400a833309aa0f1c27080330176030408f82ab005100de26a852280670ccc2c1402984d20392013c48b091a06ca00dc01b000500965bc8b111825006e1208221002b006c00b800700060ecc00a82bf020e030c1f080fb0a1e009c012855f1636003c026811d002604f41a2823307f62a0c64e8036804f005406183fd0802009c4ba4015800610540148401038617a42f585cf157e154c019801504662f1c01c803d0f5a1ea40de84ff18061e8201ec233076604e464e809f01b233f40ac8a6b09d6032201cc23310621e8c00f81390822039c01b8b38802b10040e185e70baa0ecc1ec8003023e005401c885702120a2c51a4039882a0e6c4c1804f0f4d005620a84010386) (q (ReplayFast.packedGroup 5 0xb4125803900aa058450980010be500d60eb81dd006a303a01cc0550071012e0a58a12807f01544fd402d80aa00b401cc347029627ea016c347007e00b4175800102c204e40a5814d09ae03741138bfd07ea0e841cf85f300722b2c23c8b6b0152029c215802700ba2a6a01fc333007e10440008161005a0bac1ca8523060e14fc06e80b90c3100fe286802c805f00fc017400b8016076c16d85e4808f0c8454b4041800e0004044403781c60c62006c00d0079007e00f805e805f066c17a82e680530e44014402d80b600a2012ca77005e29dc26d84dd1511008651589cc801b003404e401f800201c4000807880170cac05f802880130004003c007002202540b080810012002c11981391672147c68e8a7b03f2014426280210232044405181fb038a0afc047806d016a065a003c009000e02540b08081011e002400582330272101c01285cd0c2a007c0738457141629ac58d855f005a065c036402d959a06f46674025820e106455e85d514022b4c65c80a28017023c04a81610102029408282bd00a20094287800b16f2028a005c00b042602540528161010204141458009144e298464783dd015e05ec0ec832503ad002e109809502c202040528105057a0144012850f0a820a2c03a806d056e12cc1148a6500a60de4575400980ea002c008808f017601ec68e851f00a2002426286150c3616642d185530566140c14880f10096204c1248171054a020a005c07b011e0e6c078800a805300b400080290d8e02b2012c28b09fe01cc296401d8236022a006c0770a020acc0518291017a011c050809f003a06dc04d861b0ad6168c2e8800d067e327407382491a460b541d6808a801b01d41488501009e00dc205800d004a120c05b400d80ea028c027838b0816090428082910136186c2e8856b01161304078800d07562a4c0968a9900820e6418881010c52347200ec07504820194242865b0039028603a82910a02090404c409b97ba022a03bc0a3000201da04cc1f509661a6a04ac00302c5020e051847d090a07c4029405f8106058402f4049809205d203ac099012a01d204cc0010135025604c8501052209042df406f8552028202ec291052601a2017ca8509b22a1a014c0290a0200ba001c16100de000c02e809500f3306c03c409580ba000c03780ed0152339203bc095011501be03b800380ba017c001806e80ef017403880ed00df01bc03b405d800201440b0805d1836023a05fc0bf06020c0c0b540bf860202fc18282f713d102fe4f182ff154101ce5d880730c1102f62b78001007902ee02880a500f60a0c04740b7975e14d204ac09d012a0a0c01e40898112) (ReplayFast.packedGroup 4 0x136c0178a2d05e628a200ec19103aa086c26d8a2c802714fc518400f807a007404e4005805a0584007804300ce013411c802100ea00040058139055a0014009819f16d607e4527802700460094190826e8027004c008841900ea00041e4800d03ce07cc058856d141e127c26c8a0c800b0584016804d047204e415681e117da0084008841900ea00040058841193a0034058856d02e60e2c30a807d000a025a016c021002200040058161005a00fc4208035020e26f201fc107009100b60108011020e00040058161007e00b4024c11f137900fe0088107000226f401ac3c9137202c4006402d82c2067c01a81dd03ae303c00783d91411008600881070002058402e802108ba01345134021800201744e3800b805a015401f804b005a01541a3814d0016008201fc02d00aa013c01f8afb001500fe01680550095002e016800b02c200fc0248150809f289c016812914c100e600d8a26805b002c1ec401b85220a2c04940158066046c046400b8012002c05484c11422031c4ff814b0189002e00581610156002402e805900c601a4030805701e2204c5ee818f053e02cc30a400b8072000426080a9005a0f7402a81610272006c062814d05d6092c5bc83bf17fa005428a83f916d62c7c1b38027001500e600084c1015205842f980c4805b))) (q (ReplayFast.packedGroup 3 0x6c0078105001a0014000801b09aa2de4000800b02c204e44e38a2700862bd407083cd1616019c56581510a460fcc21580a7008d0036000800d01623502009c00500ea0004005816102723474262824b001a02c400985450322086c2cf855701aa033c014807f015213041758a110c5217cc1aa4013857e02c468e84c50a3e000408081550af615fc55f85650b3a033c0188b5500fe09c40228016801f000400d80910b8e024a002c161000a047c0088107000200e2002c02d0042002c002800f0dea3044037853f17ed003e12c81b70022041c20c80750002003c63b80b10ada15fc014859d003a09fc51280130992) (q (ReplayFast.packedGroup 2 0x7c148803305661404007800b0109003e001800d0066007c141808c80170104005803300ea347428f84c5013201ac2f889c7010e3274015803a801b054c0b180058002002c0b081390026006c0078105001a00140a78017138e289c01b831916ea2a7a00bcb790002006407080a9098228da002c0130002) (ReplayFast.packedGroup 0 0xe02540008005003e058400180150021000e004800d0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19772 : (runProg 6 (evenMask 217) (s19772,get4 s19772 0) p19772).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h12 h24 h44 h60 h64 h72 h76 h80 h96 h103 h106 h124 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u127 (R u96 (R u93 Z1583 93) 96) 127)
  have u94 := (R u128 (R u96 (R u80 Z1648 80) 96) 128)
  have u92 := (R u128 (R u96 (R u80 Z1651 80) 96) 128)
  have u88 := (R u128 (R u96 (R u80 Z1652 80) 96) 128)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have good : Claims4 f s19772 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5161 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1121 u24 24),(R (R Z7056 u24 24) u88 88),(R Z1121 u24 24),(R Z1121 u24 24)⟩,(R u45 Z2332 45),Z3827⟩,⟨⟨Z249,(R Z5323 u120 120),Z249,Z249⟩,⟨(R Z1412 u95 95),(R (R (R Z7669 u24 24) u44 44) u88 88),(R Z1412 u95 95),(R Z1412 u95 95)⟩,(R u60 Z2639 60),Z4260⟩,⟨⟨Z512,(R Z5479 u126 126),Z512,Z512⟩,Z1828,(R u60 Z2959 60),(R (R Z4716 u120 120) u126 126)⟩,⟨⟨Z923,(R (R Z5703 u120 120) u126 126),Z923,Z923⟩,Z2041,Z3465,(R (R Z4863 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5203 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1186,(R Z7272 u44 44),Z1186,Z1186⟩,(R (R Z2459 u16 16) u64 64),Z3879⟩,⟨⟨(R Z294 u72 72),(R Z5350 u126 126),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u29 Z1474 29),Z7735,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2720 113),(R Z4356 u120 120)⟩,⟨⟨(R Z562 u76 76),Z5523,(R Z562 u76 76),(R Z562 u76 76)⟩,Z1862,Z3045,(R Z4771 u72 72)⟩,⟨⟨Z968,(R (R Z5855 u112 112) u126 126),Z968,Z968⟩,(R u109 Z2122 109),Z3564,Z5057⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5230 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1307,(R (R Z7504 u24 24) u88 88),Z1307,Z1307⟩,(R u49 Z2523 49),(R (R Z4036 u72 72) u120 120)⟩,⟨⟨(R u103 Z345 103),(R (R Z5399 u106 106) u120 120),(R u103 Z345 103),(R u103 Z345 103)⟩,(R u49 (R u1 Z1669 1) 49),(R (R Z2784 u120 120) u126 126),(R Z4463 u126 126)⟩,⟨⟨Z671,(R (R Z5577 u112 112) u120 120),Z671,Z671⟩,Z1930,(R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127),(R (R Z4795 u72 72) u120 120)⟩,⟨⟨Z998,Z6771,Z998,Z998⟩,Z2219,Z3651,Z5088⟩⟩,⟨⟨⟨Z177,(R Z5275 u126 126),Z177,Z177⟩,⟨Z1374,(R (R (R (R Z7636 u24 24) u44 44) u88 88) u92 92),Z1374,Z1374⟩,(R u49 Z2578 49),(R Z4172 u112 112)⟩,⟨⟨(R u65 Z446 65),Z5434,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1762 u106 106),(R (R Z2862 u24 24) u64 64),(R (R Z4655 u106 106) u112 112)⟩,⟨⟨(R u96 (R u80 Z806 80) 96),(R Z5638 u112 112),(R u96 (R u80 Z806 80) 96),(R u96 (R u80 Z806 80) 96)⟩,Z1976,Z3392,(R (R Z4821 u72 72) u112 112)⟩,⟨⟨Z1042,(R Z6841 u44 44),Z1042,Z1042⟩,(R u45 Z2298 45),Z3735,Z5118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5176 u106 106) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1142 u88 88) u94 94),(R (R (R Z7111 u24 24) u44 44) u88 88),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,(R u45 Z2336 45),Z3858⟩,⟨⟨Z261,Z5331,Z261,Z261⟩,⟨(R u60 Z1422 60),(R (R Z7678 u24 24) u88 88),(R u60 Z1422 60),(R u60 Z1422 60)⟩,Z2651,(R Z4288 u106 106)⟩,⟨⟨(R u12 Z522 12),(R (R Z5492 u106 106) u126 126),(R u12 Z522 12),(R u12 Z522 12)⟩,Z1837,(R (R Z2994 u124 124) u126 126),(R Z4754 u72 72)⟩,⟨⟨Z928,(R (R Z5797 u106 106) u112 112),Z928,Z928⟩,Z2045,Z3496,(R (R Z4872 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5209,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1196 u88 88) u95 95),(R (R Z7334 u24 24) u88 88),(R (R Z1196 u88 88) u95 95),(R (R Z1196 u88 88) u95 95)⟩,(R u113 Z2506 113),(R Z3983 u72 72)⟩,⟨⟨(R Z299 u72 72),(R Z5358 u112 112),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1493 93),(R Z7769 u44 44),(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2737,(R Z4395 u106 106)⟩,⟨⟨(R u12 Z573 12),(R Z5528 u120 120),(R u12 Z573 12),(R u12 Z573 12)⟩,Z1866,(R u60 Z3067 60),(R Z4778 u72 72)⟩,⟨⟨Z972,(R (R Z6122 u24 24) u88 88),Z972,Z972⟩,(R Z2158 u44 44),Z3575,(R Z5066 u106 106)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5238,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1333,(R (R (R Z7567 u24 24) u88 88) u92 92),Z1333,Z1333⟩,(R u49 Z2530 49),Z4132⟩,⟨⟨Z357,(R (R Z5408 u112 112) u120 120),Z357,Z357⟩,(R u113 (R u65 Z1695 65) 113),Z2794,(R Z4507 u126 126)⟩,⟨⟨(R Z695 u16 16),Z5592,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1945,Z3320,(R Z4801 u72 72)⟩,⟨⟨Z1005,(R (R Z6819 u24 24) u88 88),Z1005,Z1005⟩,Z2230,Z3675,(R Z5095 u106 106)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z5283 u126 126),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1381,(R (R (R Z7640 u24 24) u88 88) u92 92),Z1381,Z1381⟩,(R u49 Z2591 49),(R Z4184 u126 126)⟩,⟨⟨(R u12 Z460 12),(R Z5441 u126 126),(R u12 Z460 12),(R u12 Z460 12)⟩,Z1789,(R u49 Z2895 49),(R (R Z4667 u106 106) u126 126)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5645 u112 112) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u103 Z2009 103),Z3399,(R (R Z4831 u72 72) u106 106)⟩,⟨⟨(R u93 Z1070 93),Z6850,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u45 Z2305 45),Z3759,(R Z5125 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5183 u112 112) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R Z7115 u24 24) u88 88),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,(R u109 Z2364 109),Z3866⟩,⟨⟨Z270,(R Z5336 u120 120),Z270,Z270⟩,⟨(R u60 (R u12 Z1429 12) 60),(R (R Z7705 u44 44) u92 92),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,(R (R Z2676 u120 120) u124 124),Z4332⟩,⟨⟨Z554,(R (R Z5501 u112 112) u126 126),Z554,Z554⟩,Z1849,(R u60 Z3008 60),(R (R Z4761 u72 72) u106 106)⟩,⟨⟨Z936,(R (R Z5807 u112 112) u120 120),Z936,Z936⟩,Z2049,Z3527,(R (R (R Z4885 u72 72) u106 106) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5215 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1255 29),(R (R Z7339 u24 24) u88 88),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u113 Z2511 113),(R Z4016 u72 72)⟩,⟨⟨Z308,(R Z5377 u112 112),Z308,Z308⟩,⟨(R u29 Z1506 29),(R Z7797 u44 44),(R u29 Z1506 29),(R u29 Z1506 29)⟩,Z2748,Z4433⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R Z5555 u120 120),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,(R Z1894 u39 39),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z4785 u72 72)⟩,⟨⟨Z985,(R (R (R Z6467 u24 24) u44 44) u88 88),Z985,Z985⟩,(R Z2162 u44 44),Z3596,Z5075⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5243 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R Z7573 u24 24) u88 88),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,(R u113 Z2551 113),Z4143⟩,⟨⟨(R Z375 u16 16),Z5419,(R Z375 u16 16),(R Z375 u16 16)⟩,Z1712,(R u127 (R u103 Z2830 103) 127),(R Z4584 u126 126)⟩,⟨⟨(R Z722 u94 94),(R Z5612 u112 112),(R Z722 u94 94),(R Z722 u94 94)⟩,Z1963,Z3331,(R (R Z4808 u72 72) u112 112)⟩,⟨⟨Z1018,(R (R Z6825 u24 24) u88 88),Z1018,Z1018⟩,(R Z2237 u111 111),Z3710,(R Z5100 u126 126)⟩⟩,⟨⟨⟨Z218,(R Z5299 u120 120),Z218,Z218⟩,⟨Z1400,(R (R (R Z7660 u24 24) u44 44) u88 88),Z1400,Z1400⟩,(R u113 Z2605 113),(R Z4227 u106 106)⟩,⟨⟨(R u12 Z475 12),(R Z5449 u112 112),(R u12 Z475 12),(R u12 Z475 12)⟩,(R u103 Z1809 103),(R u113 Z2934 113),(R Z4688 u126 126)⟩,⟨⟨Z883,(R (R Z5688 u106 106) u112 112),Z883,Z883⟩,(R u103 Z2019 103),Z3454,(R (R Z4836 u72 72) u126 126)⟩,⟨⟨(R u93 Z1083 93),(R (R Z6889 u24 24) u88 88),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u109 Z2314 109),Z3763,(R Z5134 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5198,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1170 u24 24),(R (R (R Z7231 u24 24) u44 44) u88 88),(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R u45 Z2395 45),Z3875⟩,⟨⟨Z290,(R Z5345 u106 106),Z290,Z290⟩,⟨(R u29 Z1470 29),(R (R Z7715 u44 44) u92 92),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R (R Z2680 u120 120) u124 124),(R Z4344 u106 106)⟩,⟨⟨Z558,Z5515,Z558,Z558⟩,Z1854,Z3041,(R (R Z4766 u72 72) u126 126)⟩,⟨⟨Z959,(R (R (R Z5843 u106 106) u112 112) u120 120),Z959,Z959⟩,Z2083,Z3536,(R (R Z4892 u72 72) u126 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5220 u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1292 93),(R Z7370 u44 44),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u113 Z2515 113),(R Z4028 u72 72)⟩,⟨⟨(R u103 Z341 103),(R Z5386 u120 120),(R u103 Z341 103),(R u103 Z341 103)⟩,(R u29 Z1510 29),Z2770,(R Z4444 u106 106)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5570 u106 106) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R u109 (R u103 Z1911 103) 109),(R Z3181 u64 64),(R Z4790 u72 72)⟩,⟨⟨Z991,(R (R Z6736 u24 24) u88 88),Z991,Z991⟩,(R Z2211 u44 44),Z3639,Z5082⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z5253 u112 112),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1360,Z7609,Z1360,Z1360⟩,(R u113 Z2555 113),(R Z4164 u106 106)⟩,⟨⟨(R u1 Z408 1),(R Z5426 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1737,Z2843,(R Z4604 u112 112)⟩,⟨⟨(R Z747 u16 16),(R Z5623 u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,Z1972,Z3339,(R Z4814 u72 72)⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R Z6836 u92 92),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,(R (R (R (R Z2291 u76 76) u106 106) u112 112) u124 124),Z3719,(R Z5110 u112 112)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5308 u120 120) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1407 u92 92) u95 95),(R (R Z7664 u24 24) u88 88),(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,(R u113 Z2616 113),(R Z4240 u120 120)⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5474 u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,Z1821,(R u60 Z2947 60),(R (R Z4702 u112 112) u126 126)⟩,⟨⟨Z908,(R Z5694 u120 120),Z908,Z908⟩,(R (R u103 Z2027 103) u111 111),Z3460,(R (R Z4844 u72 72) u112 112)⟩,⟨⟨(R Z1116 u24 24),(R (R Z6974 u24 24) u88 88),(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3773,(R Z5155 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5163 u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1127,(R (R Z7095 u24 24) u88 88),Z1127,Z1127⟩,(R u45 Z2333 45),Z3829⟩,⟨⟨Z250,(R Z5325 u126 126),Z250,Z250⟩,⟨(R u12 Z1416 12),(R (R (R Z7671 u24 24) u44 44) u88 88),(R u12 Z1416 12),(R u12 Z1416 12)⟩,(R u60 Z2645 60),Z4277⟩,⟨⟨(R u12 Z515 12),(R Z5488 u106 106),(R u12 Z515 12),(R u12 Z515 12)⟩,Z1830,(R u60 Z2962 60),(R Z4751 u72 72)⟩,⟨⟨Z924,(R Z5757 u120 120),Z924,Z924⟩,Z2042,Z3467,(R (R Z4864 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5204 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1187,Z7284,Z1187,Z1187⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3881⟩,⟨⟨(R Z295 u72 72),Z5354,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u29 Z1476 29),Z7742,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R Z2731 u125 125),(R Z4361 u126 126)⟩,⟨⟨(R Z563 u76 76),(R Z5525 u106 106),(R Z563 u76 76),(R Z563 u76 76)⟩,Z1863,(R Z3049 u124 124),(R Z4772 u72 72)⟩,⟨⟨Z969,(R (R Z5858 u120 120) u126 126),Z969,Z969⟩,(R Z2133 u106 106),Z3566,Z5058⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5231 u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1328,(R (R (R Z7505 u24 24) u44 44) u88 88),Z1328,Z1328⟩,(R u49 Z2525 49),(R (R Z4043 u72 72) u126 126)⟩,⟨⟨(R u103 Z346 103),(R (R Z5401 u106 106) u126 126),(R u103 Z346 103),(R u103 Z346 103)⟩,(R u49 (R u1 Z1675 1) 49),(R (R Z2786 u120 120) u126 126),(R Z4464 u126 126)⟩,⟨⟨(R Z692 u16 16),(R (R Z5579 u112 112) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,Z1931,Z3317,(R (R Z4797 u72 72) u126 126)⟩,⟨⟨Z999,(R (R Z6794 u24 24) u88 88),Z999,Z999⟩,Z2224,Z3656,Z5089⟩⟩,⟨⟨⟨Z183,(R Z5278 u106 106),Z183,Z183⟩,⟨Z1375,(R (R (R Z7637 u24 24) u88 88) u92 92),Z1375,Z1375⟩,(R u49 Z2579 49),(R Z4175 u120 120)⟩,⟨⟨(R u65 Z447 65),(R Z5436 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1763 u106 106),(R (R Z2864 u24 24) u64 64),(R (R Z4656 u106 106) u112 112)⟩,⟨⟨(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),(R Z5639 u120 120),(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112)⟩,(R u103 Z2004 103),Z3393,(R (R Z4822 u72 72) u120 120)⟩,⟨⟨(R u29 Z1044 29),Z6842,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u45 Z2302 45),Z3737,Z5121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5178 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R Z7112 u24 24) u88 88),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,(R u45 Z2337 45),Z3860⟩,⟨⟨Z262,(R Z5333 u106 106),Z262,Z262⟩,⟨(R u60 (R u12 Z1423 12) 60),(R (R Z7679 u24 24) u88 88),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,Z2664,(R Z4294 u112 112)⟩,⟨⟨Z531,(R Z5494 u112 112),Z531,Z531⟩,(R Z1840 u44 44),(R (R (R Z2995 u106 106) u124 124) u126 126),(R Z4755 u72 72)⟩,⟨⟨Z932,(R (R Z5798 u106 106) u120 120),Z932,Z932⟩,Z2046,Z3505,(R (R Z4874 u72 72) u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5210,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1198 u88 88) u95 95),(R (R (R Z7336 u24 24) u44 44) u88 88),(R (R Z1198 u88 88) u95 95),(R (R Z1198 u88 88) u95 95)⟩,(R u113 Z2507 113),(R Z3988 u72 72)⟩,⟨⟨Z300,(R Z5359 u120 120),Z300,Z300⟩,⟨(R u93 Z1494 93),Z7770,(R u93 Z1494 93),(R u93 Z1494 93)⟩,Z2745,(R Z4396 u106 106)⟩,⟨⟨(R u12 Z579 12),(R Z5530 u126 126),(R u12 Z579 12),(R u12 Z579 12)⟩,Z1867,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R Z4779 u72 72) u112 112)⟩,⟨⟨Z979,(R (R (R Z6449 u24 24) u88 88) u92 92),Z979,Z979⟩,(R Z2159 u44 44),Z3589,(R Z5068 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5240 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1341,(R (R Z7570 u24 24) u88 88),Z1341,Z1341⟩,(R u49 Z2532 49),Z4137⟩,⟨⟨Z360,(R (R Z5410 u112 112) u126 126),Z360,Z360⟩,(R u113 (R u65 Z1701 65) 113),(R u127 (R u103 Z2827 103) 127),(R Z4563 u106 106)⟩,⟨⟨(R u80 Z708 80),(R Z5593 u112 112),(R u80 Z708 80),(R u80 Z708 80)⟩,Z1946,Z3325,(R Z4804 u72 72)⟩,⟨⟨Z1009,(R (R Z6821 u24 24) u88 88),Z1009,Z1009⟩,Z2231,Z3677,Z5096⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z5293 u106 106) u112 112),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1383,(R (R (R Z7641 u24 24) u88 88) u92 92),Z1383,Z1383⟩,(R u113 Z2602 113),Z4201⟩,⟨⟨(R u12 Z470 12),Z5445,(R u12 Z470 12),(R u12 Z470 12)⟩,(R u103 Z1796 103),(R u113 Z2921 113),(R (R Z4668 u106 106) u126 126)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5648 u120 120) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u103 Z2010 103),Z3434,(R Z4832 u72 72)⟩,⟨⟨(R u93 Z1076 93),(R Z6856 u44 44),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u45 Z2306 45),Z3760,Z5129⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5185 u112 112) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1148,(R (R Z7116 u24 24) u88 88),Z1148,Z1148⟩,(R (R (R Z2381 u106 106) u112 112) u126 126),Z3868⟩,⟨⟨Z281,(R Z5338 u126 126),Z281,Z281⟩,⟨(R u60 (R u12 Z1433 12) 60),(R Z7709 u92 92),(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,(R Z2677 u120 120),Z4333⟩,⟨⟨Z555,(R (R Z5504 u120 120) u126 126),Z555,Z555⟩,Z1851,(R u60 Z3009 60),(R Z4762 u72 72)⟩,⟨⟨Z941,(R (R Z5809 u112 112) u126 126),Z941,Z941⟩,Z2050,Z3528,(R (R (R Z4887 u72 72) u106 106) u126 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5216,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1281 93),(R Z7345 u92 92),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u113 Z2512 113),(R (R Z4023 u72 72) u106 106)⟩,⟨⟨Z314,(R Z5378 u120 120),Z314,Z314⟩,⟨(R u29 Z1507 29),(R Z7801 u44 44),(R u29 Z1507 29),(R u29 Z1507 29)⟩,Z2749,Z4436⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5557 u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u109 (R u103 Z1899 103) 109),(R u45 (R u29 Z3115 29) 45),(R Z4786 u72 72)⟩,⟨⟨Z986,(R (R Z6470 u24 24) u88 88),Z986,Z986⟩,Z2189,Z3613,Z5076⟩⟩,⟨⟨⟨Z139,(R Z5245 u126 126),Z139,Z139⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R Z7575 u24 24) u88 88),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,(R u113 Z2552 113),Z4152⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z5422,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,Z1723,(R u127 Z2831 127),(R Z4595 u106 106)⟩,⟨⟨Z724,(R Z5615 u126 126),Z724,Z724⟩,Z1964,Z3333,(R (R Z4809 u72 72) u120 120)⟩,⟨⟨Z1019,(R (R Z6826 u24 24) u88 88),Z1019,Z1019⟩,(R Z2238 u111 111),Z3715,Z5102⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5301 u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1401,(R (R Z7661 u24 24) u88 88),Z1401,Z1401⟩,(R u113 Z2612 113),(R Z4228 u106 106)⟩,⟨⟨Z478,(R Z5450 u120 120),Z478,Z478⟩,Z1815,(R u113 Z2939 113),(R (R Z4694 u112 112) u120 120)⟩,⟨⟨Z905,(R (R Z5689 u106 106) u120 120),Z905,Z905⟩,(R u103 Z2022 103),Z3455,(R Z4840 u72 72)⟩,⟨⟨Z1091,(R (R Z6959 u24 24) u88 88),Z1091,Z1091⟩,(R u109 Z2315 109),Z3764,(R Z5136 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5199,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1171 u24 24),(R (R Z7233 u24 24) u88 88),(R Z1171 u24 24),(R Z1171 u24 24)⟩,(R (R Z2456 u44 44) u64 64),Z3876⟩,⟨⟨Z291,Z5346,Z291,Z291⟩,⟨(R u29 Z1471 29),(R Z7724 u92 92),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u113 Z2708 113),(R Z4349 u112 112)⟩,⟨⟨(R Z559 u76 76),(R Z5516 u112 112),(R Z559 u76 76),(R Z559 u76 76)⟩,Z1855,(R u127 Z3042 127),(R Z4768 u72 72)⟩,⟨⟨Z960,(R (R (R Z5845 u106 106) u112 112) u126 126),Z960,Z960⟩,(R u45 Z2084 45),Z3538,(R (R (R Z4894 u72 72) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5222,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1293 93),(R Z7377 u44 44),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u113 Z2516 113),(R (R Z4031 u72 72) u112 112)⟩,⟨⟨(R u103 Z342 103),(R Z5388 u126 126),(R u103 Z342 103),(R u103 Z342 103)⟩,(R u29 Z1564 29),Z2779,(R Z4451 u112 112)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5572 u112 112),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u109 (R u103 Z1912 103) 109),(R Z3182 u64 64),(R (R Z4792 u72 72) u106 106)⟩,⟨⟨Z992,Z6756,Z992,Z992⟩,(R Z2212 u44 44),Z3641,(R Z5083 u112 112)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z5254 u120 120),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1368,(R (R (R Z7633 u24 24) u88 88) u92 92),Z1368,Z1368⟩,(R u113 Z2556 113),(R Z4169 u112 112)⟩,⟨⟨(R u65 Z434 65),(R Z5427 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1750,Z2846,(R Z4608 u120 120)⟩,⟨⟨(R Z748 u16 16),(R Z5632 u106 106),(R Z748 u16 16),(R Z748 u16 16)⟩,Z1973,Z3341,(R Z4817 u72 72)⟩,⟨⟨(R Z1039 u92 92),(R Z6837 u92 92),(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R (R (R Z2293 u76 76) u112 112) u124 124),Z3722,(R Z5111 u120 120)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5314,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1408 u92 92) u95 95),(R (R Z7665 u24 24) u88 88),(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,(R u113 Z2617 113),(R Z4247 u126 126)⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z5475,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,Z1822,(R u60 Z2949 60),(R (R Z4703 u112 112) u126 126)⟩,⟨⟨Z920,(R Z5696 u126 126),Z920,Z920⟩,(R (R u103 Z2028 103) u111 111),Z3462,(R (R Z4845 u72 72) u120 120)⟩,⟨⟨(R Z1117 u24 24),(R (R (R Z6975 u24 24) u44 44) u88 88),(R Z1117 u24 24),(R Z1117 u24 24)⟩,Z2329,Z3774,(R Z5158 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5173 u106 106) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1128,(R (R (R Z7107 u24 24) u88 88) u92 92),Z1128,Z1128⟩,(R u45 Z2334 45),Z3830⟩,⟨⟨Z258,Z5328,Z258,Z258⟩,⟨(R u60 Z1417 60),(R (R Z7673 u24 24) u88 88),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u60 Z2646 60),Z4280⟩,⟨⟨(R u12 Z518 12),(R (R Z5489 u106 106) u112 112),(R u12 Z518 12),(R u12 Z518 12)⟩,Z1831,Z2965,(R Z4752 u72 72)⟩,⟨⟨Z926,(R (R Z5772 u106 106) u126 126),Z926,Z926⟩,Z2043,Z3488,(R (R Z4866 u72 72) u126 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5206 u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1193,(R (R Z7320 u24 24) u88 88),Z1193,Z1193⟩,(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z3979 u72 72)⟩,⟨⟨(R Z296 u72 72),(R Z5356 u106 106),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u29 Z1477 29),Z7745,(R u29 Z1477 29),(R u29 Z1477 29)⟩,Z2734,(R Z4364 u126 126)⟩,⟨⟨(R u12 Z567 12),Z5526,(R u12 Z567 12),(R u12 Z567 12)⟩,Z1864,(R u60 Z3054 60),(R Z4775 u72 72)⟩,⟨⟨Z970,(R (R (R Z5864 u112 112) u120 120) u126 126),Z970,Z970⟩,Z2156,Z3570,Z5060⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5233 u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1330,(R (R Z7506 u24 24) u88 88),Z1330,Z1330⟩,(R u49 Z2527 49),(R (R Z4044 u72 72) u126 126)⟩,⟨⟨(R Z347 u72 72),(R Z5404 u120 120),(R Z347 u72 72),(R Z347 u72 72)⟩,(R u49 (R u1 Z1678 1) 49),Z2787,(R Z4487 u106 106)⟩,⟨⟨(R Z693 u16 16),(R (R Z5582 u120 120) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,Z1940,Z3318,(R Z4799 u72 72)⟩,⟨⟨Z1003,(R (R Z6806 u24 24) u88 88),Z1003,Z1003⟩,Z2225,Z3668,Z5090⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R Z5280 u112 112),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1376,(R (R (R Z7638 u24 24) u88 88) u92 92),Z1376,Z1376⟩,(R u49 Z2588 49),(R Z4176 u120 120)⟩,⟨⟨Z455,(R Z5438 u112 112),Z455,Z455⟩,Z1765,(R (R Z2865 u24 24) u64 64),(R (R Z4659 u106 106) u120 120)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5641 u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u103 Z2006 103),Z3395,(R (R Z4824 u72 72) u126 126)⟩,⟨⟨(R u29 Z1056 29),Z6848,(R u29 Z1056 29),(R u29 Z1056 29)⟩,(R u45 Z2303 45),Z3756,(R Z5122 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5179 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R Z7113 u24 24) u88 88),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,(R u45 Z2338 45),Z3861⟩,⟨⟨Z263,Z5334,Z263,Z263⟩,⟨(R u12 Z1427 12),(R (R Z7680 u24 24) u88 88),(R u12 Z1427 12),(R u12 Z1427 12)⟩,Z2670,(R Z4296 u112 112)⟩,⟨⟨Z550,(R Z5497 u126 126),Z550,Z550⟩,(R Z1843 u44 44),(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z4756 u72 72)⟩,⟨⟨Z933,(R (R Z5800 u106 106) u126 126),Z933,Z933⟩,Z2047,Z3506,(R (R Z4883 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5212,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1199 u88 88) u95 95),(R (R Z7337 u24 24) u88 88),(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,(R u113 Z2508 113),(R Z3992 u72 72)⟩,⟨⟨Z303,(R Z5361 u126 126),Z303,Z303⟩,⟨(R (R (R (R u93 Z1499 93) u94 94) u95 95) u125 125),Z7773,(R (R (R (R u93 Z1499 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1499 93) u94 94) u95 95) u125 125)⟩,Z2746,(R Z4415 u126 126)⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R Z5546 u112 112),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,Z1868,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R Z4780 u72 72) u120 120)⟩,⟨⟨Z983,(R (R (R Z6450 u24 24) u88 88) u92 92),Z983,Z983⟩,(R Z2160 u44 44),Z3591,(R Z5069 u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5241,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1343,(R (R (R Z7571 u24 24) u44 44) u88 88),Z1343,Z1343⟩,(R u113 Z2549 113),Z4139⟩,⟨⟨Z366,(R (R Z5413 u120 120) u126 126),Z366,Z366⟩,(R u113 (R u65 Z1704 65) 113),(R u127 Z2828 127),(R Z4564 u106 106)⟩,⟨⟨(R u80 Z710 80),(R Z5594 u120 120),(R u80 Z710 80),(R u80 Z710 80)⟩,Z1948,Z3327,(R (R Z4806 u72 72) u106 106)⟩,⟨⟨(R Z1014 u24 24),(R (R (R Z6822 u24 24) u44 44) u88 88),(R Z1014 u24 24),(R Z1014 u24 24)⟩,Z2235,Z3707,(R Z5097 u112 112)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(R (R Z5294 u106 106) u120 120),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1384,(R (R (R Z7645 u24 24) u44 44) u88 88),Z1384,Z1384⟩,(R u113 Z2603 113),Z4204⟩,⟨⟨(R u12 Z471 12),(R Z5447 u106 106),(R u12 Z471 12),(R u12 Z471 12)⟩,Z1800,(R u113 Z2927 113),(R Z4680 u120 120)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5676 u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u103 Z2013 103),Z3451,(R (R Z4833 u72 72) u112 112)⟩,⟨⟨(R u93 Z1077 93),Z6857,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u45 Z2308 45),Z3761,(R Z5131 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5188 u120 120) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1167,Z7180,Z1167,Z1167⟩,(R u45 Z2383 45),Z3873⟩,⟨⟨Z282,Z5340,Z282,Z282⟩,⟨(R u29 Z1468 29),(R (R Z7712 u44 44) u92 92),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R Z2678 u124 124),Z4336⟩,⟨⟨Z556,Z5512,Z556,Z556⟩,Z1852,(R u127 Z3037 127),(R (R Z4763 u72 72) u112 112)⟩,⟨⟨Z953,(R (R Z5812 u120 120) u126 126),Z953,Z953⟩,(R u103 Z2057 103),Z3531,(R (R Z4889 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5217 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1286 93),(R (R Z7346 u44 44) u92 92),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u113 Z2513 113),(R (R Z4024 u72 72) u106 106)⟩,⟨⟨Z317,(R Z5380 u126 126),Z317,Z317⟩,⟨(R u29 Z1508 29),(R Z7824 u44 44),(R u29 Z1508 29),(R u29 Z1508 29)⟩,Z2750,(R Z4441 u106 106)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5567 u106 106) u112 112),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u109 Z1905 109),(R Z3179 u64 64),(R Z4787 u72 72)⟩,⟨⟨Z988,Z6538,Z988,Z988⟩,Z2209,Z3620,Z5079⟩⟩,⟨⟨⟨Z141,Z5249,Z141,Z141⟩,⟨(R Z1358 u94 94),Z7597,(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u113 Z2553 113),Z4156⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z5424 u106 106),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,Z1735,(R u127 (R u103 Z2833 103) 127),(R Z4596 u106 106)⟩,⟨⟨(R Z745 u16 16),(R Z5620 u112 112),(R Z745 u16 16),(R Z745 u16 16)⟩,Z1967,Z3335,(R (R Z4811 u72 72) u126 126)⟩,⟨⟨Z1025,(R Z6831 u92 92),Z1025,Z1025⟩,(R Z2240 u111 111),Z3716,Z5103⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5303 u112 112) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1402,(R (R Z7662 u24 24) u88 88),Z1402,Z1402⟩,(R u113 Z2614 113),(R Z4235 u112 112)⟩,⟨⟨Z491,(R Z5452 u126 126),Z491,Z491⟩,Z1818,(R Z2942 u125 125),(R (R Z4696 u112 112) u120 120)⟩,⟨⟨Z906,(R (R Z5691 u106 106) u126 126),Z906,Z906⟩,(R (R u103 Z2024 103) u111 111),Z3456,(R (R Z4842 u72 72) u106 106)⟩,⟨⟨Z1095,Z6966,Z1095,Z1095⟩,(R u109 Z2322 109),Z3765,Z5151⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5201 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1172 u24 24),(R (R Z7235 u24 24) u88 88),(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R (R Z2457 u16 16) u44 44),Z3877⟩,⟨⟨Z292,(R Z5347 u112 112),Z292,Z292⟩,⟨(R u29 Z1472 29),Z7733,(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u113 Z2713 113),(R Z4351 u112 112)⟩,⟨⟨(R Z560 u76 76),(R Z5517 u120 120),(R Z560 u76 76),(R Z560 u76 76)⟩,Z1858,(R u127 Z3043 127),(R Z4769 u72 72)⟩,⟨⟨Z962,(R (R (R Z5848 u106 106) u120 120) u126 126),Z962,Z962⟩,(R u45 Z2090 45),Z3540,(R (R (R Z4896 u72 72) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5228 u106 106),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1299 93),(R (R Z7489 u24 24) u88 88),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u113 Z2518 113),(R (R Z4032 u72 72) u112 112)⟩,⟨⟨Z343,(R Z5397 u106 106),Z343,Z343⟩,(R u29 Z1565 29),(R (R Z2781 u120 120) u126 126),(R Z4452 u112 112)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5573 u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u109 Z1917 109),Z3183,(R Z4793 u72 72)⟩,⟨⟨Z993,(R (R Z6767 u24 24) u88 88),Z993,Z993⟩,(R Z2214 u44 44),Z3644,(R Z5084 u120 120)⟩⟩,⟨⟨⟨Z160,(R Z5256 u126 126),Z160,Z160⟩,⟨Z1369,(R (R (R Z7634 u24 24) u88 88) u92 92),Z1369,Z1369⟩,(R u113 Z2557 113),(R Z4170 u112 112)⟩,⟨⟨(R u65 Z440 65),(R Z5429 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1751,Z2852,(R Z4616 u126 126)⟩,⟨⟨(R u80 Z755 80),(R (R Z5633 u106 106) u112 112),(R u80 Z755 80),(R u80 Z755 80)⟩,Z1974,Z3361,(R (R Z4819 u72 72) u106 106)⟩,⟨⟨(R (R Z1040 u88 88) u92 92),Z6839,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,(R (R (R (R Z2294 u76 76) u106 106) u112 112) u124 124),Z3724,(R Z5113 u126 126)⟩⟩,⟨⟨⟨Z244,Z5321,Z244,Z244⟩,⟨(R (R Z1409 u92 92) u95 95),(R (R (R Z7667 u24 24) u44 44) u88 88),(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,Z2628,(R Z4248 u126 126)⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z5476 u112 112),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,Z1824,(R u60 Z2957 60),(R (R Z4704 u112 112) u126 126)⟩,⟨⟨Z921,(R (R Z5698 u112 112) u120 120),Z921,Z921⟩,(R (R u103 Z2029 103) u111 111),Z3463,(R (R Z4847 u72 72) u126 126)⟩,⟨⟨(R Z1118 u24 24),(R (R Z6977 u24 24) u88 88),(R Z1118 u24 24),(R Z1118 u24 24)⟩,(R u45 Z2330 45),Z3794,Z5159⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5174 u106 106) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1140,(R (R Z7110 u24 24) u88 88),Z1140,Z1140⟩,(R u45 Z2335 45),Z3831⟩,⟨⟨Z259,Z5330,Z259,Z259⟩,⟨(R u12 Z1421 12),(R (R Z7674 u24 24) u88 88),(R u12 Z1421 12),(R u12 Z1421 12)⟩,(R u60 Z2648 60),(R Z4287 u106 106)⟩,⟨⟨(R u12 Z519 12),(R (R Z5490 u106 106) u120 120),(R u12 Z519 12),(R u12 Z519 12)⟩,Z1834,(R (R (R Z2993 u106 106) u124 124) u126 126),(R Z4753 u72 72)⟩,⟨⟨Z927,(R (R Z5781 u112 112) u126 126),Z927,Z927⟩,Z2044,Z3495,(R (R Z4869 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5208,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1195 u88 88) u95 95),(R (R (R Z7332 u24 24) u88 88) u92 92),(R (R Z1195 u88 88) u95 95),(R (R Z1195 u88 88) u95 95)⟩,(R u49 Z2505 49),(R Z3980 u72 72)⟩,⟨⟨(R Z297 u72 72),Z5357,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u29 Z1483 29),(R Z7748 u44 44),(R u29 Z1483 29),(R u29 Z1483 29)⟩,Z2736,Z4388⟩,⟨⟨(R u12 Z568 12),(R Z5527 u112 112),(R u12 Z568 12),(R u12 Z568 12)⟩,Z1865,(R u60 Z3061 60),(R (R Z4777 u72 72) u106 106)⟩,⟨⟨Z971,(R (R Z5982 u24 24) u88 88),Z971,Z971⟩,(R Z2157 u44 44),Z3572,Z5061⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5237,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1331,(R (R Z7509 u24 24) u88 88),Z1331,Z1331⟩,(R u49 Z2529 49),Z4128⟩,⟨⟨Z354,(R Z5406 u126 126),Z354,Z354⟩,(R u49 (R u1 Z1679 1) 49),Z2791,(R Z4496 u112 112)⟩,⟨⟨(R Z694 u16 16),Z5589,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1943,Z3319,(R Z4800 u72 72)⟩,⟨⟨Z1004,(R (R (R Z6818 u24 24) u88 88) u92 92),Z1004,Z1004⟩,Z2229,Z3672,Z5093⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z5281 u120 120),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1380,(R (R (R Z7639 u24 24) u88 88) u92 92),Z1380,Z1380⟩,(R u49 Z2589 49),(R Z4183 u126 126)⟩,⟨⟨Z459,(R Z5439 u120 120),Z459,Z459⟩,(R Z1788 u39 39),(R (R Z2866 u24 24) u64 64),(R (R Z4660 u106 106) u120 120)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5643 u112 112) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u103 Z2007 103),Z3397,(R Z4829 u72 72)⟩,⟨⟨(R u29 Z1057 29),(R Z6849 u44 44),(R u29 Z1057 29),(R u29 Z1057 29)⟩,(R u45 Z2304 45),Z3758,(R Z5123 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5181 u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1146 u94 94),(R (R Z7114 u24 24) u88 88),(R Z1146 u94 94),(R Z1146 u94 94)⟩,(R u45 Z2339 45),Z3863⟩,⟨⟨Z267,(R Z5335 u112 112),Z267,Z267⟩,⟨(R u60 Z1428 60),(R Z7689 u92 92),(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R (R Z2675 u120 120) u124 124),(R Z4308 u126 126)⟩,⟨⟨Z551,(R (R Z5499 u112 112) u120 120),Z551,Z551⟩,(R Z1844 u44 44),Z2999,(R Z4759 u72 72)⟩,⟨⟨Z934,(R Z5805 u126 126),Z934,Z934⟩,Z2048,Z3512,(R (R (R Z4884 u72 72) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5213,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1254,(R (R Z7338 u24 24) u88 88),Z1254,Z1254⟩,(R u113 Z2509 113),(R Z4012 u72 72)⟩,⟨⟨Z306,Z5373,Z306,Z306⟩,⟨(R u29 Z1505 29),(R Z7776 u44 44),(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2747,(R Z4416 u126 126)⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R Z5554 u112 112),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,Z1871,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R Z4782 u72 72) u126 126)⟩,⟨⟨Z984,(R (R (R Z6451 u24 24) u88 88) u92 92),Z984,Z984⟩,Z2161,Z3595,(R Z5071 u126 126)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5242 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R Z7572 u24 24) u88 88),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,(R u113 Z2550 113),Z4140⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z5418,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,(R u113 (R u65 Z1705 65) 113),(R u103 Z2829 103),(R Z4576 u120 120)⟩,⟨⟨(R u80 Z712 80),(R Z5596 u126 126),(R u80 Z712 80),(R u80 Z712 80)⟩,Z1956,Z3328,(R Z4807 u72 72)⟩,⟨⟨(R Z1015 u24 24),(R (R Z6823 u24 24) u88 88),(R Z1015 u24 24),(R Z1015 u24 24)⟩,(R Z2236 u111 111),Z3708,(R Z5098 u120 120)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),(R (R Z5296 u106 106) u126 126),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1385,(R (R Z7655 u24 24) u88 88),Z1385,Z1385⟩,(R u113 Z2604 113),Z4220⟩,⟨⟨(R u12 Z472 12),Z5448,(R u12 Z472 12),(R u12 Z472 12)⟩,(R u103 Z1808 103),(R u113 Z2933 113),(R Z4687 u126 126)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5678 u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u103 Z2015 103),Z3452,(R (R Z4834 u72 72) u120 120)⟩,⟨⟨(R u93 Z1082 93),(R Z6863 u44 44),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u45 Z2312 45),Z3762,(R Z5133 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5196,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1169 u24 24),(R (R (R Z7227 u24 24) u88 88) u92 92),(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R u45 Z2386 45),Z3874⟩,⟨⟨Z283,Z5343,Z283,Z283⟩,⟨(R u29 Z1469 29),(R (R Z7713 u44 44) u92 92),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R (R Z2679 u120 120) u124 124),(R Z4343 u106 106)⟩,⟨⟨Z557,(R Z5514 u106 106),Z557,Z557⟩,Z1853,(R u127 Z3038 127),(R (R Z4764 u72 72) u120 120)⟩,⟨⟨Z954,(R (R Z5839 u106 106) u120 120),Z954,Z954⟩,(R (R (R Z2082 u72 72) u112 112) u120 120),Z3533,(R (R Z4890 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5218 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1287 93),(R Z7350 u92 92),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u113 Z2514 113),(R Z4025 u72 72)⟩,⟨⟨Z340,(R Z5385 u112 112),Z340,Z340⟩,(R u29 Z1509 29),Z2754,(R Z4443 u106 106)⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z5568 u106 106) u120 120),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,(R u109 Z1906 109),(R Z3180 u64 64),(R Z4789 u72 72)⟩,⟨⟨Z989,(R (R Z6719 u24 24) u88 88),Z989,Z989⟩,(R Z2210 u44 44),Z3633,(R Z5081 u106 106)⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z5251 u106 106),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z7605 u44 44),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,(R u113 Z2554 113),(R Z4163 u106 106)⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z5425,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,Z1736,Z2841,(R Z4602 u112 112)⟩,⟨⟨(R Z746 u16 16),(R Z5621 u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,Z1970,Z3337,(R Z4813 u72 72)⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R Z6833 u92 92),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,(R Z2241 u111 111),Z3718,(R Z5108 u106 106)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5305 u112 112) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1406,(R (R Z7663 u24 24) u88 88),Z1406,Z1406⟩,(R u113 Z2615 113),(R Z4239 u120 120)⟩,⟨⟨Z502,(R Z5471 u126 126),Z502,Z502⟩,Z1819,Z2946,(R (R Z4701 u112 112) u126 126)⟩,⟨⟨Z907,(R Z5693 u112 112),Z907,Z907⟩,(R (R u103 Z2025 103) u111 111),Z3458,(R Z4843 u72 72)⟩,⟨⟨Z1114,(R (R (R Z6971 u24 24) u88 88) u92 92),Z1114,Z1114⟩,(R u109 Z2324 109),Z3767,(R Z5152 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5202,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1173 u24 24),(R Z7240 u92 92),(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3878⟩,⟨⟨Z293,(R Z5348 u120 120),Z293,Z293⟩,⟨(R u29 Z1473 29),(R Z7734 u44 44),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2714 113),(R Z4352 u112 112)⟩,⟨⟨(R Z561 u76 76),(R Z5519 u126 126),(R Z561 u76 76),(R Z561 u76 76)⟩,Z1861,(R u127 Z3044 127),(R Z4770 u72 72)⟩,⟨⟨Z967,(R (R Z5853 u112 112) u120 120),Z967,Z967⟩,(R u109 Z2121 109),Z3542,(R (R (R Z4899 u72 72) u120 120) u126 126)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5229,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1304,(R (R (R Z7501 u24 24) u88 88) u92 92),Z1304,Z1304⟩,(R u113 Z2521 113),(R (R Z4035 u72 72) u120 120)⟩,⟨⟨(R u103 Z344 103),(R (R Z5398 u106 106) u112 112),(R u103 Z344 103),(R u103 Z344 103)⟩,(R u29 Z1567 29),(R (R Z2782 u120 120) u126 126),(R Z4461 u126 126)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5575 u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1924,(R u128 (R u127 Z3242 127) 128),(R (R Z4794 u72 72) u112 112)⟩,⟨⟨Z997,(R Z6768 u92 92),Z997,Z997⟩,Z2218,Z3649,(R Z5086 u126 126)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z5272 u112 112),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1370,(R (R (R Z7635 u24 24) u88 88) u92 92),Z1370,Z1370⟩,(R u113 Z2558 113),(R Z4171 u112 112)⟩,⟨⟨(R u65 Z441 65),Z5431,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1754,(R Z2861 u64 64),(R Z4651 u106 106)⟩,⟨⟨(R (R Z776 u95 95) u111 111),(R (R Z5634 u106 106) u120 120),(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,Z1975,Z3372,(R Z4820 u72 72)⟩,⟨⟨(R (R Z1041 u88 88) u92 92),Z6840,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,(R u45 Z2297 45),Z3733,Z5117⟩⟩,⟨⟨⟨Z247,(R Z5322 u112 112),Z247,Z247⟩,⟨(R (R Z1411 u92 92) u95 95),(R (R (R Z7668 u24 24) u44 44) u88 88),(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,(R u60 Z2633 60),Z4256⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z5477 u120 120),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,Z1825,(R u60 Z2958 60),(R (R Z4715 u120 120) u126 126)⟩,⟨⟨Z922,(R (R Z5700 u112 112) u126 126),Z922,Z922⟩,Z2030,Z3464,(R Z4859 u72 72)⟩,⟨⟨(R Z1119 u24 24),(R (R Z6979 u24 24) u88 88),(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u45 Z2331 45),Z3826,(R Z5160 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19772 ok19772)
