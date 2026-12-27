import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s37818 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326211) (lf 130851950936086) (lf 90117)) (node (lf 11745468587) (lf 107214598045750) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 9150395804158429397038) (lf 1679437) (lf 1679437)) (node (lf 109412288176133265261412394) (lf 1117024657037197408) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 11342520455) (lf 3408193) (lf 1044953871946678310) (lf 11342520455)) (node (lf 11363716799950764670996) (lf 112155823800387) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 7718215763) (lf 1116991671687970868) (lf 7718215763) (lf 7718215763)) (node (lf 9372026984762366017710) (lf 1507451) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12013707411) (lf 3211625) (lf 8560226106682844512324) (lf 12013707411)) (node (lf 1548459) (lf 1135039055815114819) (lf 1548459) (lf 1548459)) (node (lf 2056395) (lf 1080963973644025910) (lf 2056395) (lf 2056395)) (node (lf 1135043461982863540) (lf 7305586267904576503816) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 99517145063557) (lf 900827139401121836) (lf 99517145063557) (lf 99517145063557)) (node (lf 1026932878649893058) (lf 783720897457799212) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16443613413) (lf 1144024264971386952) (lf 16443613413) (lf 16443613413)) (node (lf 136905641238713) (lf 972891878117212172) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1335443) (lf 3211535) (lf 972886381230080022) (lf 1335443)) (node (lf 130304812884133) (lf 1080971125167358006) (lf 130304812884133) (lf 130304812884133)) (node (lf 112713566560397) (lf 1080959575597252654) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792429645) (lf 1130531058946473992) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 909820592747806859) (lf 3293511) (lf 17181474884) (lf 909820592747806859)) (node (lf 9002857885867424759956) (lf 117653516173379) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308438262509764628) (lf 1135006070466002996) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 132507192107241) (lf 138004682702958) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 712727) (lf 3162487) (lf 140751985492038) (lf 712727)) (node (lf 12685058221) (lf 783718699776720936) (lf 12685058221) (lf 12685058221)) (node (lf 794719) (lf 963882476215304256) (lf 794719) (lf 794719)) (node (lf 69826975031351) (lf 130851011411976) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 88858040197222780681601030) (lf 1135001675037114412) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 963880284776317062) (lf 819749694476828716) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986798631) (lf 9150548943038434689100) (lf 7986798631) (lf 7986798631)) (node (lf 2072827) (lf 8560027918612425900046) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13221568645) (lf 3227941) (lf 127554355527716) (lf 13221568645)) (node (lf 11142328850567594819598) (lf 13086916672) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 44535523106831) (lf 963865983540953134) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104127590605) (lf 16845488142) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1417357) (lf 3244369) (lf 130857453863016) (lf 1417357)) (node (lf 100617327796375) (lf 6443139107) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653068487) (lf 900819985864589366) (lf 135804653068487) (lf 135804653068487)) (node (lf 7852679251) (lf 1130537660177088582) (lf 7852679251) (lf 7852679251))) (node (node (lf 1220749) (lf 3441021) (lf 140753864687732) (lf 1220749)) (node (lf 1040447) (lf 1116985074618204200) (lf 1040447) (lf 1040447)) (node (lf 942183) (lf 136347495596096) (lf 942183) (lf 942183)) (node (lf 140204310421719) (lf 972886380290555912) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 8486322021408760414342) (lf 107214061338670) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912455614661) (lf 1116987273641459756) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500738601) (lf 139646433132622) (lf 66527500738601) (lf 66527500738601)) (node (lf 9445872513899808129212) (lf 90169885884436) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4764917767) (lf 3195187) (lf 9002902910864219226148) (lf 4764917767)) (node (lf 3691405331) (lf 138551552344128) (lf 3691405331) (lf 3691405331)) (node (lf 62128917192783) (lf 9372080992216517935150) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826572574767) (lf 882787998591647766) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9597722761) (lf 3490139) (lf 140750777417798) (lf 9597722761)) (node (lf 101717040857256) (lf 1135024762163740739) (lf 101717040857256) (lf 101717040857256)) (node (lf 778333) (lf 9150503894947532996662) (lf 778333) (lf 778333)) (node (lf 66528306045013) (lf 1130534363923857512) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 352291) (lf 774711505823563816) (lf 352291) (lf 352291)) (node (lf 1614019) (lf 92364614516776) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 1144050653250650176) (lf 1990819) (lf 1990819)) (node (lf 206716307161192) (lf 6051171644292049518604) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 128105521160357) (lf 918841538447507508) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107132035209) (lf 1080958476085788716) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789388457) (lf 136347495694420) (lf 132506789388457) (lf 132506789388457)) (node (lf 141304359002361) (lf 1062968269248233492) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 891813891356016662) (lf 1106053)) (node (lf 15772016811) (lf 100066497560630) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162629) (lf 819750794927980590) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943819) (lf 1144050653250650208) (lf 16040943819) (lf 16040943819))) (node (node (lf 13490004101) (lf 3522881) (lf 1769656) (lf 13490004101)) (node (lf 134702322573477) (lf 112161125564492) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309215443) (lf 918833285265195060) (lf 16309215443) (lf 16309215443)) (node (lf 1144045712696983726) (lf 16846028880) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 945853788350218387) (lf 3359083) (lf 1062968272469459012) (lf 945853788350218387)) (node (lf 2056383) (lf 1144046259834699888) (lf 2056383) (lf 2056383)) (node (lf 6510321741) (lf 9298239977124063477814) (lf 6510321741) (lf 6510321741)) (node (lf 2023543) (lf 972867688592605192) (lf 2023543) (lf 2023543))) (node (node (lf 125905692565637) (lf 94568939421740) (lf 125905692565637) (lf 125905692565637)) (node (lf 1026932878448541828) (lf 783720899605282860) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16443547813) (lf 112156629123148) (lf 16443547813) (lf 16443547813)) (node (lf 141303956054201) (lf 6051198666989325418510) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 872488965) (lf 3408153) (lf 140751985098774) (lf 872488965)) (node (lf 1062944631225090188) (lf 1135007172595253302) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724033677) (lf 7527172397661583638574) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104396091627) (lf 1130538755527983112) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1206988890263601156) (lf 3375437) (lf 17181491270) (lf 1206988890263601156)) (node (lf 1499191) (lf 6443089987) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 1116991671688134708) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192074449) (lf 138003206406212) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 118209782145171) (lf 3309943) (lf 1062968273274765392) (lf 118209782145171)) (node (lf 16980091053) (lf 810740297540993064) (lf 16980091053) (lf 16980091053)) (node (lf 8523604047) (lf 1135019264605519936) (lf 8523604047) (lf 8523604047)) (node (lf 113038991888536552793096246) (lf 891813890416492552) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 100617059377319) (lf 1144021519279570988) (lf 100617059377319) (lf 100617059377319)) (node (lf 1646665) (lf 7896026213243641315372) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 1117004865827766348) (lf 15638257863) (lf 15638257863)) (node (lf 2072701) (lf 12349194254) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221666949) (lf 3227943) (lf 135250937036836) (lf 13221666949)) (node (lf 131403384971407) (lf 6442975267) (lf 131403384971407) (lf 131403384971407)) (node (lf 61028197556239) (lf 1135002771931168814) (lf 61028197556239) (lf 61028197556239)) (node (lf 9298240007368016167116) (lf 1130494775867523092) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 112711552835717) (lf 3424597) (lf 17181802604) (lf 112711552835717)) (node (lf 135802505322663) (lf 131948912214083) (lf 135802505322663) (lf 135802505322663)) (node (lf 8191327264458147414166) (lf 963870381587300406) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443662547) (lf 1130531063778312272) (lf 16443662547) (lf 16443662547))) (node (node (lf 1810573) (lf 3359103) (lf 1153055660864077932) (lf 1810573)) (node (lf 139650796011694) (lf 900812290088566824) (lf 139650796011694) (lf 139650796011694)) (node (lf 1925349) (lf 1080981565829988416) (lf 1925349) (lf 1925349)) (node (lf 140204310323383) (lf 8560226073697495678984) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 57727112241189) (lf 107214061436974) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035271) (lf 918828887621337132) (lf 128107132035271) (lf 128107132035271)) (node (lf 66527500509225) (lf 131948912312398) (lf 66527500509225) (lf 66527500509225)) (node (lf 14093884496544902398014) (lf 91269397528596) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 11208302727) (lf 3391797) (lf 1108004266595762212) (lf 11208302727)) (node (lf 16308936883) (lf 918844288233209928) (lf 16308936883) (lf 16308936883)) (node (lf 62128917192777) (lf 819754093462863924) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826438291535) (lf 1130533258909286422) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14026924169) (lf 3408225) (lf 129756869099628) (lf 14026924169)) (node (lf 136351858458792) (lf 131948912312387) (lf 136351858458792) (lf 136351858458792)) (node (lf 1007711) (lf 100062001217590) (lf 1007711) (lf 1007711)) (node (lf 68727329169461) (lf 1130534364192292972) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1400995) (lf 918826688060915747) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 1080956277062533160) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 8855355999663247949896) (lf 7315726437) (lf 7315726437)) (node (lf 136905775554777) (lf 90169349013516) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1044936279962468516) (lf 107214463991860) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8560226109437932765320) (lf 9298122878036193493036) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136905372803273) (lf 1135039055815114836) (lf 136905372803273) (lf 136905372803273)) (node (lf 1157564759124410608) (lf 90170020102166) (lf 1157564759124410608) (lf 1157564759124410608))))) (node (node (node (node (lf 1597573) (lf 3227913) (lf 1071957876451164182) (lf 1597573)) (node (lf 24741897609229) (lf 963877534855512118) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947140) (lf 8855256906177794457646) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727060930667) (lf 1130485978969063432) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1006739467) (lf 3227973) (lf 16376070260) (lf 1006739467)) (node (lf 134702859493557) (lf 1080976073842098252) (lf 134702859493557) (lf 134702859493557)) (node (lf 46734814781461) (lf 8855355988668131672116) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129856913489) (lf 16846274670) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5704687637) (lf 3375473) (lf 1153055658179723332) (lf 5704687637)) (node (lf 1126004373065187498) (lf 1144050657881211000) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 8389369933) (lf 918844280247222336) (lf 8389369933) (lf 8389369933)) (node (lf 69827109511255) (lf 972868788104249352) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 8412490009117514285188) (lf 963864884029186092) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821735768226848834) (lf 7527082324569524437036) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449944167) (lf 963882476215369804) (lf 7449944167) (lf 7449944167)) (node (lf 9445854497302812229816) (lf 7674521152677973508110) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 2483134469) (lf 3522841) (lf 91270471270436) (lf 2483134469)) (node (lf 1433647) (lf 112161125400640) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132676) (lf 918829987938271278) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639725) (lf 16845471756) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1207006484530044932) (lf 3490125) (lf 130855843250256) (lf 1207006484530044932)) (node (lf 11437512780695877238806) (lf 136350381572174) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 119311441748119) (lf 8855401024664405458996) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303419347153) (lf 140750642700356) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 117659959222418) (lf 3449251) (lf 1153051260938453072) (lf 117659959222418)) (node (lf 4362592303) (lf 819747497601056808) (lf 4362592303) (lf 4362592303)) (node (lf 17047478486) (lf 6443089984) (lf 17047478486) (lf 17047478486)) (node (lf 136905775538391) (lf 140749837500424) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 127005875314855) (lf 878301994572759086) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729796874311) (lf 9297978762848117375020) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911015) (lf 9372026965513663807564) (lf 16040911015) (lf 16040911015)) (node (lf 14020088513050138345532) (lf 118759604994062) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1006706695) (lf 3326251) (lf 118759605174308) (lf 1006706695)) (node (lf 1071961176664260774) (lf 131948912050211) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100949364644900102929465358) (lf 9298122879135705120814) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298226494919463764140) (lf 1130517865612050452) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5301723147) (lf 3359063) (lf 891820490707484740) (lf 5301723147)) (node (lf 9076653869361651925142) (lf 138546787287107) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 1135007169977516086) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9224480056519836713138) (lf 140754334384208) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 157234323701774) (lf 3473791) (lf 157234323701774) (lf 157234323701774)) (node (lf 175926223028284) (lf 9298059825442386935848) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925351) (lf 131948912312384) (lf 1925351) (lf 1925351)) (node (lf 9372063017957968363702) (lf 1062968268442927112) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1333122667058085924) (lf 1116999921649516590) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 128106595147913) (lf 9150503889449974857772) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807751456828358694338600) (lf 1135039055815114830) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 141304358953183) (lf 127553281785876) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 13355835527) (lf 3359031) (lf 127554489745446) (lf 13355835527)) (node (lf 8929043885775664726162) (lf 963880277192015907) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12396716473473078755400) (lf 9297978767246163886132) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 140203907735787) (lf 1130512369261789222) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1712269) (lf 3514795) (lf 140753864425588) (lf 1712269)) (node (lf 1007677) (lf 136352529055840) (lf 1007677) (lf 1007677)) (node (lf 1810643) (lf 963870381587464246) (lf 1810643) (lf 1810643)) (node (lf 136905641320629) (lf 1130538762373087342) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 29140078338053) (lf 107213658783784) (lf 29140078338053) (lf 29140078338053)) (node (lf 97926681115943860034904130) (lf 963862685677174824) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315693637) (lf 1144024264971239496) (lf 7315693637) (lf 7315693637)) (node (lf 141303956299961) (lf 91268860657676) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1044936279962452104) (lf 107214464090164) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1663051) (lf 1144008871808598060) (lf 1663051) (lf 1663051)) (node (lf 9150666052579048063176) (lf 1144052852273938516) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 141304157634800) (lf 8560027923010472411158) (lf 141304157634800) (lf 141304157634800))))) (node (node (node (node (lf 1597575) (lf 3195149) (lf 7674728322658879438870) (lf 1597575)) (node (lf 11068532865973856059404) (lf 107214598307894) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 100344827939107644646129676) (lf 95662746632238) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 59930564993069) (lf 1130512367248523272) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 13624254603) (lf 3162439) (lf 114362363281476) (lf 13624254603)) (node (lf 103915996881045) (lf 1144026463994478659) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308438262509879364) (lf 98961684283444) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13577312605488510992464) (lf 138001864130628) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1237015) (lf 3482023) (lf 1044953874094161990) (lf 1237015)) (node (lf 8389140541) (lf 774711500521963560) (lf 8389140541) (lf 8389140541)) (node (lf 1826911) (lf 1135017065582231616) (lf 1826911) (lf 1826911)) (node (lf 66528440148023) (lf 114358336749576) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 30239724216359) (lf 1080958479508570156) (lf 30239724216359) (lf 30239724216359)) (node (lf 118210990497927) (lf 810742497369554988) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986864231) (lf 1135019264605585484) (lf 7986864231) (lf 7986864231)) (node (lf 2056315) (lf 828752500919402510) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630814725) (lf 3473695) (lf 107763145932836) (lf 4630814725)) (node (lf 11142112669538808283150) (lf 5235040320) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8707854107422429315212) (lf 95663149400110) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057823917) (lf 1130533258238197772) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13758472331) (lf 3457359) (lf 15973679214) (lf 13758472331)) (node (lf 105015777091751) (lf 138551552344142) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441649815) (lf 1135006070466150452) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153054011731837136) (lf 138003206422598) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 153933104447496) (lf 3219847) (lf 140753059381352) (lf 153933104447496)) (node (lf 516151) (lf 92364614402088) (lf 516151) (lf 516151)) (node (lf 1585320401457348688) (lf 139646433083456) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 140204444672183) (lf 8560172030501967134728) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 127005875298439) (lf 900827139535339566) (lf 127005875298439) (lf 127005875298439)) (node (lf 44535120437257) (lf 94563637657644) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266164902) (lf 6443139150) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141304224653501) (lf 1071975468100337678) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1543626759) (lf 3359023) (lf 7305793448880598712356) (lf 1543626759)) (node (lf 8781505959233624260750) (lf 136352529055808) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750412365) (lf 1135002771931267118) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856929871) (lf 1130537656821645332) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 9961593105863866925062) (lf 3539287) (lf 140750643200068) (lf 9961593105863866925062)) (node (lf 101717107974313) (lf 117654187327555) (lf 101717107974313) (lf 101717107974313)) (node (lf 16644776150) (lf 918834385179476022) (lf 16644776150) (lf 16644776150)) (node (lf 68727329415253) (lf 138005085618292) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1288081174635397134) (lf 13086867491) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 565315) (lf 8855355982071061905448) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 1117024657037197376) (lf 1990891) (lf 1990891)) (node (lf 9372058511608756486326) (lf 140751984984072) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 101716168335497) (lf 98960341893155) (lf 101716168335497) (lf 101716168335497)) (node (lf 119310502109321) (lf 1135001672419491884) (lf 119310502109321) (lf 119310502109321)) (node (lf 136904835915977) (lf 1117010363385823316) (lf 136904835915977) (lf 136904835915977)) (node (lf 9445881521099734106302) (lf 891813891221798932) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 7305658333200028598407) (lf 3359035) (lf 17181229094) (lf 7305658333200028598407)) (node (lf 64324987297813) (lf 1135017070347386952) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948553) (lf 98961684168756) (lf 16174948553) (lf 16174948553)) (node (lf 140203907735727) (lf 1130534359494672422) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1543675923) (lf 3260771) (lf 8560181070686570725444) (lf 1543675923)) (node (lf 417835) (lf 139648916504672) (lf 417835) (lf 417835)) (node (lf 1827019) (lf 1135007169977679926) (lf 1827019) (lf 1827019)) (node (lf 136905641205941) (lf 8707493781512778776584) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 88255274414894044026257412) (lf 819749701120606252) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115943859833552900) (lf 1144006672785342504) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 963880277863219272) (lf 15906709733) (lf 15906709733)) (node (lf 141303956283625) (lf 127552744914956) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 7181017131) (lf 1144013269854871604) (lf 7181017131) (lf 7181017131)) (node (lf 99740291179273090748661770) (lf 810743595673223214) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9150666052579047833768) (lf 1144031961552781398) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3219847) (lf 12349259798) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 134150485868566) (lf 286725)) (node (lf 11611234443) (lf 900819991971561526) (lf 11611234443) (lf 11611234443)) (node (lf 44535388921869) (lf 9297969756748374245422) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040960235) (lf 1135039055815114848) (lf 16040960235) (lf 16040960235))) (node (node (lf 13490004103) (lf 3440961) (lf 13154844740) (lf 13490004103)) (node (lf 101716973740197) (lf 112163272949836) (lf 101716973740197) (lf 101716973740197)) (node (lf 7718232147) (lf 1135006070465888308) (lf 7718232147) (lf 7718232147)) (node (lf 1080995317913796782) (lf 2056376) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14161191059) (lf 3228009) (lf 8707800059272789360708) (lf 14161191059)) (node (lf 2056381) (lf 1135039060579942512) (lf 2056381) (lf 2056381)) (node (lf 1126021967398977738) (lf 1116992771199860790) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 1117027414004498612) (lf 972859992011096072) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 125906229469349) (lf 918841537910636588) (lf 125906229469349) (lf 125906229469349)) (node (lf 918844288368394372) (lf 7527055302971760164908) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15906676933) (lf 9372026963314640552008) (lf 15906676933) (lf 15906676933)) (node (lf 136905641107641) (lf 1062968268711362572) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1597587) (lf 3244303) (lf 972891878788300822) (lf 1597587)) (node (lf 130303739076749) (lf 1116992771199516707) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 1116988373153087534) (lf 130305886871693) (lf 130305886871693)) (node (lf 59930162339885) (lf 1130533257969762312) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1155085) (lf 3342663) (lf 114362497499206) (lf 1155085)) (node (lf 9002839869819446395028) (lf 117660831105102) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 1144013269854961716) (lf 1761367) (lf 1761367)) (node (lf 141303419363565) (lf 138005085356148) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 5838921751) (lf 3211639) (lf 1153049061244076102) (lf 5838921751)) (node (lf 1548469) (lf 783718700582027304) (lf 1548469) (lf 1548469)) (node (lf 6376054863) (lf 112156629106752) (lf 6376054863) (lf 6376054863)) (node (lf 113039213253971786519593046) (lf 134149546344456) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 88859811084653856798556166) (lf 1135014320024813612) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035937878814244998) (lf 7527091331768779194412) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6912794663) (lf 9298122895628379537484) (lf 6912794663) (lf 6912794663)) (node (lf 2089211) (lf 9002749776382260445198) (lf 2089211) (lf 2089211)))) (node (node (node (lf 11074117765) (lf 3309861) (lf 129753378816036) (lf 11074117765)) (node (lf 91277957943849737030778894) (lf 117653516058659) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 61028331806735) (lf 95663954755630) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127590573) (lf 1130512367651176462) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1679501) (lf 3195219) (lf 17181769832) (lf 1679501)) (node (lf 135801968418983) (lf 10939531348) (lf 135801968418983) (lf 135801968418983)) (node (lf 122609976533143) (lf 918834384642506806) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986896979) (lf 1130538759688732742) (lf 7986896979) (lf 7986896979))) (node (node (lf 1548437) (lf 3473789) (lf 1153051262549065832) (lf 1548437)) (node (lf 12819292335) (lf 1134999473396121640) (lf 12819292335) (lf 12819292335)) (node (lf 843811) (lf 138546787287104) (lf 843811) (lf 843811)) (node (lf 140204310421687) (lf 8560181037701221892104) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 8486322024707295297670) (lf 963877534318641198) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119310502125765) (lf 1135001672419377196) (lf 119310502125765) (lf 119310502125765)) (node (lf 66528037642313) (lf 117654187327566) (lf 66528037642313) (lf 66528037642313)) (node (lf 9335178535360133824700) (lf 828752501322055700) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4765048839) (lf 3277107) (lf 1153030367264423972) (lf 4765048839)) (node (lf 92487031301390908245950482) (lf 139648916504640) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750395977) (lf 819754092523339828) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856700463) (lf 1130511268676403222) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1171597) (lf 3539291) (lf 118761215950928) (lf 1171597)) (node (lf 136351858475188) (lf 1135024766928781398) (lf 136351858475188) (lf 136351858475188)) (node (lf 761939) (lf 9298077847537477845046) (lf 761939) (lf 761939)) (node (lf 66528306044981) (lf 1130537662458789992) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 417827) (lf 92369916002344) (lf 417827) (lf 417827)) (node (lf 1630403) (lf 92365419823144) (lf 1630403) (lf 1630403)) (node (lf 1597603) (lf 1144052852273938496) (lf 1597603) (lf 1597603)) (node (lf 206716307144808) (lf 6051207673089068548108) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 128104447385737) (lf 107214463942708) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668906121) (lf 1116987273641623596) (lf 128107668906121) (lf 128107668906121)) (node (lf 136904835899593) (lf 138546787385428) (lf 136904835899593) (lf 136904835899593)) (node (lf 141304359002353) (lf 1098997066267262996) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 936849887629803542) (lf 1138821)) (node (lf 15771984011) (lf 100061195821110) (lf 15771984011) (lf 15771984011)) (node (lf 44535388872717) (lf 819750795330633774) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943787) (lf 1144052852273938528) (lf 16040943787) (lf 16040943787))) (node (node (lf 110512261111941) (lf 3547567) (lf 15570763880) (lf 110512261111941)) (node (lf 134702322573461) (lf 112156629106755) (lf 134702322573461) (lf 134702322573461)) (node (lf 14430134419) (lf 918833285667848244) (lf 14430134419) (lf 14430134419)) (node (lf 1974385) (lf 2056408) (lf 1974385) (lf 1974385))) (node (node (lf 1220629) (lf 3195245) (lf 140751985475652) (lf 1220629)) (node (lf 1466539) (lf 1135043456478969976) (lf 1466539) (lf 1466539)) (node (lf 8389402717) (lf 9372026953419035902006) (lf 8389402717) (lf 8389402717)) (node (lf 69827109511283) (lf 91268592222216) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 125906229436549) (lf 94563637682220) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630279) (lf 9297942734051098345516) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 1080976068271784012) (lf 15369543845) (lf 15369543845)) (node (lf 136904835801273) (lf 828743704826249230) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1409359877) (lf 3424537) (lf 1153049058022850582) (lf 1409359877)) (node (lf 1062952877763674252) (lf 1135014320695902262) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130306960629957) (lf 900815589428756526) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057873101) (lf 140754333794312) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1207006482449645572) (lf 3391821) (lf 14497218640) (lf 1207006482449645572)) (node (lf 65424633159703) (lf 13087014990) (lf 65424633159703) (lf 65424633159703)) (node (lf 12617996332616565440534) (lf 1135006070466052148) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 141303419363537) (lf 1130531062973005892) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 118209782145159) (lf 3342711) (lf 1098997070293794896) (lf 118209782145159)) (node (lf 2072765) (lf 810740298346299432) (lf 2072765) (lf 2072765)) (node (lf 778319) (lf 1144026463994478656) (lf 778319) (lf 778319)) (node (lf 113039213253971785714155574) (lf 118759604944904) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 96218610196615) (lf 878300895061114926) (lf 96218610196615) (lf 96218610196615)) (node (lf 44535120453701) (lf 819749696624312364) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257831) (lf 1135019264605683788) (lf 15638257831) (lf 15638257831)) (node (lf 14020088513050675347548) (lf 14496677902) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 13221798021) (lf 3309863) (lf 17181212708) (lf 13221798021)) (node (lf 105015105872015) (lf 10939531328) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028197523471) (lf 1144009971320127534) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298240007368016167084) (lf 16845537300) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13758734477) (lf 3473749) (lf 17181818990) (lf 13758734477)) (node (lf 135801968320663) (lf 131954482479188) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571222) (lf 100062001102902) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443662515) (lf 1130533262801600592) (lf 16443662515) (lf 16443662515))) (node (node (lf 1810621) (lf 3383707) (lf 1810621) (lf 1810621)) (node (lf 175926223028284) (lf 7896107275837910876200) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990885) (lf 1117010363385823296) (lf 1990885) (lf 1990885)) (node (lf 140204310192311) (lf 8707800026287440527368) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 57727112241161) (lf 1080959579020197934) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455614601) (lf 7896125292435443646508) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807751488355205487820872) (lf 136347495694414) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 14093884496544365527102) (lf 9002758786880050085908) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13355786375) (lf 3424565) (lf 12349390886) (lf 13355786375)) (node (lf 12282388627) (lf 109962102161480) (lf 12282388627) (lf 12282388627)) (node (lf 12396716465226540220488) (lf 819754093865517108) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 69826438291503) (lf 16845668388) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1712271) (lf 3440993) (lf 134154915610740) (lf 1712271)) (node (lf 516157) (lf 131954482479200) (lf 516157) (lf 516157)) (node (lf 680011) (lf 1080963973643878454) (lf 680011) (lf 680011)) (node (lf 112434676557187077582389332) (lf 1130537662727225452) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1466531) (lf 918841537642201128) (lf 1466531) (lf 1466531)) (node (lf 46734412161093) (lf 1116985074618368040) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852597349) (lf 963880277192065096) (lf 7852597349) (lf 7852597349)) (node (lf 136905775554745) (lf 828752500785184780) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1044928033423917192) (lf 963877534721294388) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8560262138234951729288) (lf 1080958476085887020) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803241) (lf 1144046255204073556) (lf 136905372803241) (lf 136905372803241)) (node (lf 141304291885304) (lf 828752501456273430) (lf 141304291885304) (lf 141304291885304))))) (node (node (node (node (lf 1138823) (lf 3293449) (lf 1098979474215436310) (lf 1138823)) (node (lf 59926403915789) (lf 100062001020963) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344237589254090412032012) (lf 9297978763947629002798) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129722712141) (lf 1130494775062216712) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 5033287691) (lf 3260741) (lf 16510287990) (lf 5033287691)) (node (lf 101716973625493) (lf 1117004870861127756) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135158293) (lf 9150503893848021368884) (lf 64327135158293) (lf 64327135158293)) (node (lf 62129722695761) (lf 16846323828) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12147925139) (lf 3408241) (lf 972891882009526342) (lf 12147925139)) (node (lf 1548349) (lf 1144052852273938499) (lf 1548349) (lf 1548349)) (node (lf 16980353229) (lf 109956397858880) (lf 16980353229) (lf 16980353229)) (node (lf 69827109511223) (lf 12349145096) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 8412526037914533249156) (lf 94568939520044) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217785703672605851654) (lf 810742496161595436) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986815079) (lf 112156629172300) (lf 7986815079) (lf 7986815079)) (node (lf 9187586568371679461560) (lf 972859992413749262) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 4630618117) (lf 3359007) (lf 828753601907441700) (lf 4630618117)) (node (lf 25841409253391) (lf 112163272884288) (lf 25841409253391) (lf 25841409253391)) (node (lf 8117504253868195217548) (lf 8855355985369596788782) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307900154029) (lf 138001058463756) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1155211) (lf 3539277) (lf 17181573200) (lf 1155211)) (node (lf 11437512784544503480342) (lf 136352529055822) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122610110881991) (lf 9298122882434240004148) (lf 122610110881991) (lf 122610110881991)) (node (lf 141303419314385) (lf 140754334285892) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 963870385950048390) (lf 3506553) (lf 1153052360450097232) (lf 963870385950048390)) (node (lf 532543) (lf 900812289283194920) (lf 532543) (lf 532543)) (node (lf 1585320401457348688) (lf 131948912164928) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 136905775538359) (lf 7305793433487435923464) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 100617059360903) (lf 95661806960675) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120453641) (lf 9371765739143089799212) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781959) (lf 9298276018015710412876) (lf 16577781959) (lf 16577781959)) (node (lf 114852565098911132447113276) (lf 140749837549582) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1543577607) (lf 3391789) (lf 1044936279626416164) (lf 1543577607)) (node (lf 1071952929991475342) (lf 131948912074816) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100949364644899552838074382) (lf 9371909855430677545006) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9298240007367613317292) (lf 138003206012948) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 3154239495) (lf 3408215) (lf 936856486981271620) (lf 3154239495)) (node (lf 9076626847213796245654) (lf 138551552344148) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136903762043081) (lf 1144014369366474806) (lf 136903762043081) (lf 136903762043081)) (node (lf 2007157) (lf 138004280311912) (lf 2007157) (lf 2007157))) (node (node (lf 157236471185422) (lf 3506559) (lf 157236471185422) (lf 157236471185422)) (node (lf 21475369022) (lf 9371846801737359360040) (lf 21475369022) (lf 21475369022)) (node (lf 1990887) (lf 136347495694400) (lf 1990887) (lf 1990887)) (node (lf 9372063017957968232630) (lf 1071975467697684488) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1333122667058085896) (lf 1135002771931029550) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 119311039013061) (lf 9298077842039919706156) (lf 119311039013061) (lf 119311039013061)) (node (lf 136905372803303) (lf 1135043453861691470) (lf 136905372803303) (lf 136905372803303)) (node (lf 141304358887647) (lf 129752305074196) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 11208417415) (lf 3408183) (lf 129753513033766) (lf 11208417415)) (node (lf 1482805) (lf 963880284506996808) (lf 1482805) (lf 1482805)) (node (lf 132505178579145) (lf 900818886352961588) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192090799) (lf 138003206160422) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1712265) (lf 3539297) (lf 140753998643318) (lf 1712265)) (node (lf 516147) (lf 138549404860512) (lf 516147) (lf 516147)) (node (lf 1810635) (lf 100062001266742) (lf 1810635) (lf 1810635)) (node (lf 139104664576181) (lf 140754334629998) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 55528894341157) (lf 783720904101576748) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926090784102505085681668) (lf 1080956277062631464) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852564549) (lf 963880277192114248) (lf 7852564549) (lf 7852564549)) (node (lf 136905775456473) (lf 12349177868) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1400875) (lf 1080971125033140276) (lf 1400875) (lf 1400875)) (node (lf 5302231115) (lf 9298276000423524368428) (lf 5302231115) (lf 5302231115)) (node (lf 9150666052579048063144) (lf 1080981565830070358) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3162371) (lf 91269531746326) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204363) (lf 3244301) (lf 972885281718435862) (lf 1204363)) (node (lf 11068532865973856010252) (lf 1080963973643681827) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 100344827939109294114897932) (lf 95663149285422) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930637) (lf 1130517864806744072) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11476787339) (lf 3211591) (lf 14497120324) (lf 11476787339)) (node (lf 134702322458773) (lf 1144026468625399884) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544200348022960848916) (lf 963869282075787316) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1657386792662171728) (lf 138001998348358) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 188435) (lf 3178869) (lf 1062968272603676742) (lf 188435)) (node (lf 4094074925) (lf 774711501327269928) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 1144024264971190336) (lf 6510338135) (lf 6510338135)) (node (lf 69826975260759) (lf 14496628744) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 25841275035655) (lf 1080971124496269356) (lf 25841275035655) (lf 25841275035655)) (node (lf 127007083520135) (lf 8855247897879028072492) (lf 127007083520135) (lf 127007083520135)) (node (lf 7449927751) (lf 1144026463994544204) (lf 7449927751) (lf 7449927751)) (node (lf 1024123) (lf 7231862345302922264590) (lf 1024123) (lf 1024123)))) (node (node (node (lf 9463472261) (lf 3490079) (lf 108862657576996) (lf 9463472261)) (node (lf 11142328850567594852390) (lf 13086867520) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8707854109071898083468) (lf 963865983540903982) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104396091597) (lf 1130537656284774412) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1155205) (lf 3539279) (lf 16510550134) (lf 1155205)) (node (lf 101717107859607) (lf 139651063988302) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415255) (lf 1144013269855109172) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153054011731804368) (lf 1130531063107223622) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 18790662164) (lf 3375485) (lf 1099008065946943596) (lf 18790662164)) (node (lf 8523341879) (lf 963862685005905960) (lf 8523341879) (lf 8523341879)) (node (lf 193520556818512) (lf 117653516222528) (lf 193520556818512) (lf 193520556818512)) (node (lf 136905775440087) (lf 8707745983091911983112) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 6715398561535624495238) (lf 918829992434565166) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57729259970569) (lf 963864884029161516) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 131948912214094) (lf 1908841) (lf 1908841)) (node (lf 9445872513900345131228) (lf 1098997065864609806) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 2617368583) (lf 3457327) (lf 972885282657959972) (lf 2617368583)) (node (lf 1466419) (lf 138546787123235) (lf 1466419) (lf 1466419)) (node (lf 62127843434573) (lf 1144009971320225838) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856929839) (lf 140754333892628) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 11745222795) (lf 3359067) (lf 936857586492899398) (lf 11745222795)) (node (lf 136901614297269) (lf 117660831187030) (lf 136901614297269) (lf 136901614297269)) (node (lf 136354006221000) (lf 7896125297933001785398) (lf 136354006221000) (lf 136354006221000)) (node (lf 68727329415221) (lf 138005219836022) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1335331) (lf 117660831105059) (lf 1335331) (lf 1335331)) (node (lf 581699) (lf 9150503887250951602216) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 1135039055815114816) (lf 1925315) (lf 1925315)) (node (lf 2039929) (lf 8707908112678497615880) (lf 2039929) (lf 2039929))) (node (node (lf 128105521160359) (lf 98966985769012) (lf 128105521160359) (lf 128105521160359)) (node (lf 128106595131529) (lf 1144008871808450604) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835915945) (lf 1135024762163740756) (lf 136904835915945) (lf 136904835915945)) (node (lf 9445881521099733975230) (lf 936849887495585812) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1122313) (lf 3391803) (lf 1044936279760633894) (lf 1122313)) (node (lf 11363464594523139899412) (lf 1144024264971190339) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 131955422757064) (lf 963869282075672628) (lf 131955422757064) (lf 131955422757064)) (node (lf 140203773485231) (lf 1130537658029604902) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5570224147) (lf 3309923) (lf 8707755023276515573828) (lf 5570224147)) (node (lf 11585104751533025017898) (lf 139646433230915) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 2056415) (lf 1144014369366638646) (lf 2056415) (lf 2056415)) (node (lf 139104664461493) (lf 78074452492296) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 99517413531813) (lf 94568939257900) (lf 99517413531813) (lf 99517413531813)) (node (lf 125907840344261) (lf 9372026945722454507560) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443580645) (lf 9150548940839411433544) (lf 16443580645) (lf 16443580645)) (node (lf 141303956283609) (lf 17181016076) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 3154468875) (lf 100059853537315) (lf 3154468875) (lf 3154468875)) (node (lf 15772262603) (lf 7896017207143898185774) (lf 15772262603) (lf 15772262603)) (node (lf 9150666052578913616040) (lf 9298239994716249522262) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3227907) (lf 108861718052886) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 90119) (lf 3449251) (lf 17181098006) (lf 90119)) (node (lf 15772000427) (lf 900827140072210486) (lf 15772000427) (lf 15772000427)) (node (lf 59928551710789) (lf 9371756733043346669614) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726091) (lf 1144046255204073568) (lf 15906726091) (lf 15906726091))) (node (node (lf 110512261111943) (lf 3473729) (lf 13289062470) (lf 110512261111943)) (node (lf 101716973740181) (lf 963882476215304259) (lf 101716973740181) (lf 101716973740181)) (node (lf 5839151123) (lf 1144013269854847028) (lf 5839151123) (lf 5839151123)) (node (lf 1144046262788374702) (lf 16845930564) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 12013723795) (lf 3309929) (lf 1153035866970128452) (lf 12013723795)) (node (lf 1564851) (lf 1144046257687216240) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 1135007169977778230) (lf 1810525) (lf 1810525)) (node (lf 1135041812513980596) (lf 90169080578056) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 99517413499013) (lf 94568939372588) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412634141899923931268) (lf 783720898799976492) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676901) (lf 112155823816780) (lf 15906676901) (lf 15906676901)) (node (lf 141303956185305) (lf 140751985016844) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 7158066364012550996100) (lf 3391763) (lf 1062968269382451222) (lf 7158066364012550996100)) (node (lf 846771849111306380) (lf 1116992774085738550) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121510062301381) (lf 1135002771931004974) (lf 121510062301381) (lf 121510062301381)) (node (lf 68726792233005) (lf 1130534357481406472) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 42334217674763) (lf 3424585) (lf 14497136710) (lf 42334217674763)) (node (lf 9002857884217955877012) (lf 6443089955) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426781003847) (lf 98962489638964) (lf 65426781003847) (lf 65426781003847)) (node (lf 132507192107217) (lf 1130512371275055172) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5838659603) (lf 3252619) (lf 1153055658313941062) (lf 5838659603)) (node (lf 16980091061) (lf 810740296198815784) (lf 16980091061) (lf 16980091061)) (node (lf 8523604055) (lf 1080976068271767616) (lf 8523604055) (lf 8523604055)) (node (lf 113039213253971786519593014) (lf 17180983304) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 88859811120682653817520134) (lf 1144008874291871788) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466154191170060422) (lf 819749695416352812) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040927463) (lf 9371909871923351961676) (lf 16040927463) (lf 16040927463)) (node (lf 2056435) (lf 9076536752677232869390) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13221601413) (lf 3162407) (lf 130852890460196) (lf 13221601413)) (node (lf 96218744414351) (lf 117653516083264) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028197556295) (lf 1080959575597416494) (lf 61028197556295) (lf 61028197556295)) (node (lf 130307497500845) (lf 1130517865209397262) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13758734477) (lf 3375445) (lf 130857722298476) (lf 13758734477)) (node (lf 135801968418967) (lf 6443139139) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116066455) (lf 100060793143350) (lf 135804116066455) (lf 135804116066455)) (node (lf 7718199347) (lf 140754334302278) (lf 7718199347) (lf 7718199347))) (node (node (lf 1810581) (lf 3506557) (lf 1153052362060709992) (lf 1810581)) (node (lf 17114325175) (lf 1144006672785080360) (lf 17114325175) (lf 17114325175)) (node (lf 106994141370981130044981282) (lf 139646433132608) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 135805995245751) (lf 1153030365385375752) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1384489) (lf 95663954444323) (lf 1384489) (lf 1384489)) (node (lf 110514274869385) (lf 1144008871808335916) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642281) (lf 1117010363385823310) (lf 66528037642281) (lf 66528037642281)) (node (lf 2089087) (lf 7305649324896429572116) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9597689991) (lf 3326259) (lf 1044953871812460580) (lf 9597689991)) (node (lf 12282405043) (lf 139646432993344) (lf 12282405043) (lf 12282405043)) (node (lf 62127843418185) (lf 7379517383576880857140) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826438324303) (lf 138003206029334) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14026924173) (lf 3318163) (lf 140751448506448) (lf 14026924173)) (node (lf 1116994424628740264) (lf 1144031966183538774) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 761931) (lf 9371864823832450269238) (lf 761931) (lf 761931)) (node (lf 66528305913909) (lf 1130538761970434152) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1351843) (lf 107213658521640) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 963862685006069800) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 918844280381472840) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141303956300021) (lf 828744804203675660) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 128105521160329) (lf 98966985932852) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560262142083443769540) (lf 1135001672419541036) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835899561) (lf 139646433230932) (lf 136904835899561) (lf 136904835899561)) (node (lf 141304358969585) (lf 9003074038853966594068) (lf 141304358969585) (lf 141304358969585))))) (node (node (node (node (lf 1204357) (lf 3178761) (lf 118759605059606) (lf 1204357)) (node (lf 8633859947400709554314) (lf 107214598209590) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928820162573) (lf 7896026214343152943150) (lf 59928820162573) (lf 59928820162573)) (node (lf 9224444023324234301610) (lf 1130481580922486792) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13490266249) (lf 3178821) (lf 15839199340) (lf 13490266249)) (node (lf 103916265447589) (lf 112163273048140) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309182611) (lf 7896125296833490157620) (lf 16309182611) (lf 16309182611)) (node (lf 62129856946281) (lf 16846225512) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3556941843) (lf 3260783) (lf 1153049061109858372) (lf 3556941843)) (node (lf 2056371) (lf 1135043458626453624) (lf 2056371) (lf 2056371)) (node (lf 6241820749) (lf 9298276005921082507318) (lf 6241820749) (lf 6241820749)) (node (lf 66528440377399) (lf 828753600028393480) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 6641602578041397330052) (lf 107213927120940) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 47834058006599) (lf 9371729710346070769708) (lf 47834058006599) (lf 47834058006599)) (node (lf 9003074085041038983332) (lf 1135019264605536332) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 9445854497302812360920) (lf 6051207674188580175886) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 4630585349) (lf 3473689) (lf 1153051257046138902) (lf 4630585349)) (node (lf 8707709974640019669132) (lf 1144021519950659638) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793800333) (lf 918829987132964910) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057873069) (lf 1130484879725854732) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9887797121270128132100) (lf 3440973) (lf 127557308317776) (lf 9887797121270128132100)) (node (lf 11437260579116744491030) (lf 131952334995534) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12618104422856248672278) (lf 1144013269855010868) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303419347177) (lf 1130534361507938372) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 100065692762246) (lf 3375481) (lf 140751985573968) (lf 100065692762246)) (node (lf 1564735) (lf 819747495453573160) (lf 1564735) (lf 1564735)) (node (lf 1040479) (lf 5637783616) (lf 1040479) (lf 1040479)) (node (lf 113039213249465437307715638) (lf 1044936277747367944) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 127005338443943) (lf 819750793317302307) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729259987013) (lf 8855256905078282829868) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847527) (lf 1144026463994642508) (lf 16577847527) (lf 16577847527)) (node (lf 14020088513050675347516) (lf 127552879132686) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 7231862348606289805445) (lf 3326247) (lf 882806693040783396) (lf 7231862348606289805445)) (node (lf 131403384938639) (lf 6442999872) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929465414) (lf 963865984212058158) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8855504637150434525356) (lf 138001058529300) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1171471) (lf 3490133) (lf 17181868148) (lf 1171471)) (node (lf 7010591510958326464662) (lf 136350381572180) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076770979996205891734) (lf 1080963973643763766) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577880275) (lf 1130534362313244752) (lf 16577880275) (lf 16577880275))) (node (node (lf 14832279693) (lf 3408255) (lf 14832279693) (lf 14832279693)) (node (lf 175926223028284) (lf 900812290893873192) (lf 175926223028284) (lf 175926223028284)) (node (lf 1876163) (lf 1135024762163740736) (lf 1876163) (lf 1876163)) (node (lf 135805189939383) (lf 1153035862943596552) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 57727112224777) (lf 1080971124630487086) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906183) (lf 918828888426643500) (lf 128107668906183) (lf 128107668906183)) (node (lf 108807751488355205487820840) (lf 138546787385422) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 115457101795695841518534718) (lf 12349243412) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 10134610055) (lf 3506485) (lf 114360350015526) (lf 10134610055)) (node (lf 16308953267) (lf 109964249645128) (lf 16308953267) (lf 16308953267)) (node (lf 12396716473473078771788) (lf 819754094670823476) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 69826438094895) (lf 16845684774) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1155209) (lf 3473761) (lf 17181638840) (lf 1155209)) (node (lf 499763) (lf 136350381572192) (lf 499763) (lf 499763)) (node (lf 12765696389844770111562) (lf 1116992771199713334) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 112434676557187077582389300) (lf 140754334613612) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1351717) (lf 107213658685480) (lf 1351717) (lf 1351717)) (node (lf 55531042086981) (lf 1134999473396285480) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047258181) (lf 109957605867592) (lf 7047258181) (lf 7047258181)) (node (lf 141303956300009) (lf 7305649320498383061004) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 8560118005452542083208) (lf 98966986031156) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8560262142083443769480) (lf 1116987273641721900) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789159081) (lf 1135043453861691476) (lf 132506789159081) (lf 132506789159081)) (node (lf 141304291885296) (lf 7231862349700968775702) (lf 141304291885296) (lf 141304291885296))))) (node (node (node (node (lf 1204359) (lf 3326217) (lf 140749837615126) (lf 1204359)) (node (lf 11068532865973856059428) (lf 100066497658934) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 100344827885064449117683724) (lf 9371765740242601426990) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68726792478797) (lf 16845438984) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9597722763) (lf 3293509) (lf 2097336) (lf 9597722763)) (node (lf 134702591025317) (lf 1135019269370642508) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327672045637) (lf 9298077846437966217268) (lf 64327672045637) (lf 64327672045637)) (node (lf 13577312605488510992464) (lf 16846340214) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12147925125) (lf 3441009) (lf 8560226107782356140102) (lf 12147925125)) (node (lf 4362575925) (lf 1144052856904466556) (lf 4362575925) (lf 4362575925)) (node (lf 1810637) (lf 109957605818432) (lf 1810637) (lf 1810637)) (node (lf 66528440279127) (lf 107761266884616) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 8412526040113556504708) (lf 94564442988588) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821732469624815622) (lf 810742496564248620) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274567) (lf 1080976068271833164) (lf 7047274567) (lf 7047274567)) (node (lf 9445854497302006923448) (lf 6125057700878335901710) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 2483200005) (lf 3408159) (lf 972868789983297572) (lf 2483200005)) (node (lf 61026049810447) (lf 5235015715) (lf 61026049810447) (lf 61026049810447)) (node (lf 8707800064226900869260) (lf 9298077843139431333934) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104396091621) (lf 138003205947404) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11610988683) (lf 3359055) (lf 15571026024) (lf 11610988683)) (node (lf 101717107957927) (lf 138549404860494) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610110881943) (lf 1080962874132398132) (lf 122610110881943) (lf 122610110881943)) (node (lf 1153054011731837160) (lf 936857582399258694) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 117659959222406) (lf 3539321) (lf 1062977069904658536) (lf 117659959222406)) (node (lf 8523358271) (lf 918826688061112360) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457348688) (lf 136347495546944) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 140204444672231) (lf 7674728314962298044424) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 127005875364007) (lf 95668450885678) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259986953) (lf 918828887084367916) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 9372081008709192351820) (lf 16577781927) (lf 16577781927)) (node (lf 141304224719085) (lf 972886380693209102) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 2617319431) (lf 3457325) (lf 1098979475154960420) (lf 2617319431)) (node (lf 1071961176664260750) (lf 131954482479168) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1712209) (lf 1080959575597514798) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 1130531059751780372) (lf 1957999) (lf 1957999))) (node (node (lf 5301723143) (lf 3424599) (lf 118760410644548) (lf 5301723143)) (node (lf 9076653869361651826838) (lf 139646433132611) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136354006221000) (lf 900819987475267638) (lf 136354006221000) (lf 136354006221000)) (node (lf 66528306159701) (lf 138004548747372) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 157236471513110) (lf 3539327) (lf 157236471513110) (lf 157236471513110)) (node (lf 21475369020) (lf 918826688598081576) (lf 21475369020) (lf 21475369020)) (node (lf 1892547) (lf 138546787385408) (lf 1892547) (lf 1892547)) (node (lf 9150697582724241866934) (lf 1098997065461956616) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 101716168335525) (lf 1135014320159031342) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107132035269) (lf 9371864818334892130348) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789404873) (lf 117654187327572) (lf 132506789404873) (lf 132506789404873)) (node (lf 141304358887615) (lf 134150351650836) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13355901063) (lf 3424567) (lf 130853024677926) (lf 13355901063)) (node (lf 29140480991253) (lf 109962102308936) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027432137) (lf 918833285130879028) (lf 14027432137) (lf 14027432137)) (node (lf 140203907735783) (lf 1130531060959739942) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 114358739894408) (lf 3162467) (lf 7674737355146901635140) (lf 114358739894408)) (node (lf 516139) (lf 138546787385411) (lf 516139) (lf 516139)) (node (lf 2056413) (lf 1080963973643927606) (lf 2056413) (lf 2056413)) (node (lf 139104933028069) (lf 140754334679156) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 88255274378863047984037892) (lf 810742501865848876) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681079912863791333380) (lf 1116985074618466344) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 109957605916744) (lf 7852564517) (lf 7852564517)) (node (lf 136905775456441) (lf 114358605185036) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3154485291) (lf 1116991674574110772) (lf 3154485291) (lf 3154485291)) (node (lf 7181279307) (lf 9372080991117006307372) (lf 7181279307) (lf 7181279307)) (node (lf 8855486620552901755048) (lf 1117010363385905238) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3187075) (lf 7231871356900223533078) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335435) (lf 3293453) (lf 9002893895968383074326) (lf 1335435)) (node (lf 130303739125925) (lf 1080963977066709046) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724082885) (lf 963865983540789294) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727060930605) (lf 118756383612936) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624270987) (lf 3227975) (lf 127556503011396) (lf 13624270987)) (node (lf 6936804533563976614036) (lf 5637783619) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544308438262509879316) (lf 98962489589812) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1657386792662138960) (lf 138002669437008) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 188423) (lf 3195253) (lf 1071975471858434118) (lf 188423)) (node (lf 8389107765) (lf 9371720700947792756776) (lf 8389107765) (lf 8389107765)) (node (lf 6510338127) (lf 112155421147200) (lf 6510338127) (lf 6510338127)) (node (lf 69826975260727) (lf 127552476479496) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 56628003282983) (lf 1116987276527599660) (lf 56628003282983) (lf 56628003282983)) (node (lf 127008023044231) (lf 9297969755648862617644) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449927719) (lf 963882476886474828) (lf 7449927719) (lf 7449927719)) (node (lf 1040507) (lf 7305649321597894688782) (lf 1040507) (lf 1040507)))) (node (node (node (lf 10000343173) (lf 3522847) (lf 114360215797796) (lf 10000343173)) (node (lf 11142328842320922066958) (lf 10939433024) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 52232238784583) (lf 95663954706478) (lf 52232238784583) (lf 52232238784583)) (node (lf 139104396091565) (lf 1130538755796418572) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11610988677) (lf 3178833) (lf 2097368) (lf 11610988677)) (node (lf 135802102669479) (lf 117653516222531) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 9298239976024551850036) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153054011597586640) (lf 1130533262130511942) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 18790662152) (lf 3391869) (lf 140753327816812) (lf 18790662152)) (node (lf 516143) (lf 92365419708456) (lf 516143) (lf 516143)) (node (lf 193520556802128) (lf 6443139136) (lf 193520556802128) (lf 193520556802128)) (node (lf 136905775440055) (lf 1153029265873731592) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 8486322024707362447522) (lf 107214061289518) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729796874249) (lf 94564442964012) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642343) (lf 136347495596110) (lf 66528037642343) (lf 66528037642343)) (node (lf 9445872513900345131196) (lf 1153055654555844622) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4764852231) (lf 3506479) (lf 972886382169604132) (lf 4764852231)) (node (lf 3691421747) (lf 138549404860480) (lf 3691421747) (lf 3691421747)) (node (lf 53331750412361) (lf 9298239972726016966702) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856897103) (lf 1130494776001740822) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 11745222791) (lf 3391835) (lf 118760544862278) (lf 11745222791)) (node (lf 136901614297257) (lf 1080981565829988419) (lf 136901614297257) (lf 136901614297257)) (node (lf 136354006221000) (lf 918834385984782390) (lf 136354006221000) (lf 136354006221000)) (node (lf 68727597867093) (lf 17181925592) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 303139) (lf 136350381572163) (lf 303139) (lf 303139)) (node (lf 614467) (lf 9298077839840896450600) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 1144046255204073536) (lf 1925283) (lf 1925283)) (node (lf 66528440393833) (lf 9003056017858387312648) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 128104447402121) (lf 107214463828020) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668971721) (lf 963864884029325356) (lf 128107668971721) (lf 128107668971721)) (node (lf 136905372803301) (lf 1144031961552699476) (lf 136905372803301) (lf 136905372803301)) (node (lf 9445881521099197104318) (lf 7674737328758622568468) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4899282953) (lf 3350935) (lf 140749837746214) (lf 4899282953)) (node (lf 11363716799950764785700) (lf 1144024269602144328) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1728595) (lf 98962489475124) (lf 1728595) (lf 1728595)) (node (lf 140203773452463) (lf 1130538757541249062) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10109185075051545919507) (lf 3342691) (lf 1153030369411907652) (lf 10109185075051545919507)) (node (lf 1564861) (lf 139651063988320) (lf 1564861) (lf 1564861)) (node (lf 1728715) (lf 963870382258569270) (lf 1728715) (lf 1728715)) (node (lf 1135043461982863588) (lf 7674485120582419595272) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 95119098552453) (lf 107213926957100) (lf 95119098552453) (lf 95119098552453)) (node (lf 112713432342661) (lf 9372080988917983051816) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241477) (lf 1117002666804510792) (lf 15638241477) (lf 15638241477)) (node (lf 141303956283577) (lf 140749837533196) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 7181033515) (lf 100066497396790) (lf 7181033515) (lf 7181033515)) (node (lf 13758980235) (lf 810743596881182766) (lf 13758980235) (lf 13758980235)) (node (lf 7449976939) (lf 9298276023513268551766) (lf 7449976939) (lf 7449976939)) (node (lf 3260675) (lf 114359276273686) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 882806692101259286) (lf 77978150488493595035746308)) (node (lf 11745452171) (lf 107214598160438) (lf 11745452171) (lf 11745452171)) (node (lf 42336231399437) (lf 819750793988456494) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726059) (lf 1135043453861691488) (lf 15906726059) (lf 15906726059))) (node (node (lf 11342520453) (lf 3506497) (lf 13960151120) (lf 11342520453)) (node (lf 99517816152213) (lf 963882483530252364) (lf 99517816152213) (lf 99517816152213)) (node (lf 102158438002440724053245970) (lf 900818887963639860) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1144046262788341934) (lf 16845946950) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 14161207443) (lf 3342697) (lf 1044953873959944260) (lf 14161207443)) (node (lf 1564843) (lf 1144046255204073539) (lf 1564843) (lf 1564843)) (node (lf 6510321749) (lf 1144014369366736950) (lf 6510321749) (lf 6510321749)) (node (lf 1135043461982748852) (lf 828752500516749320) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 125906229502117) (lf 107213927071788) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026930679425286276) (lf 7895990184446622285868) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443547845) (lf 963882476215320652) (lf 16443547845) (lf 16443547845)) (node (lf 141303956185273) (lf 1153055654421626892) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1089541) (lf 3375385) (lf 1098997066401480726) (lf 1089541)) (node (lf 1062952877763674276) (lf 1135007169977434147) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306155323589) (lf 1144009971319963694) (lf 130306155323589) (lf 130306155323589)) (node (lf 110016824881924623630630988) (lf 1130537656016338952) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 42334217674757) (lf 3293515) (lf 127556637229126) (lf 42334217674757)) (node (lf 9002857885867424645268) (lf 10939531342) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65427317907527) (lf 1080962874132299828) (lf 65427317907527) (lf 65427317907527)) (node (lf 141303419363561) (lf 1130517868833275972) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 5838921751) (lf 3277175) (lf 1044953874765250640) (lf 5838921751)) (node (lf 1548461) (lf 7527082322370501181480) (lf 1548461) (lf 1548461)) (node (lf 778327) (lf 1117004865827602496) (lf 778327) (lf 778327)) (node (lf 113039213253971786519461942) (lf 882806691161735176) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 88859811120685952352403462) (lf 1144008871808360492) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035945575395639430) (lf 819749695819005996) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577798375) (lf 1080976068271931468) (lf 16577798375) (lf 16577798375)) (node (lf 2056427) (lf 91268994875406) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11074183301) (lf 3211559) (lf 134151425392676) (lf 11074183301)) (node (lf 131403384971431) (lf 117660831105088) (lf 131403384971431) (lf 131403384971431)) (node (lf 43435743043599) (lf 1116988373153251374) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104127393965) (lf 1130534357884059662) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13758472325) (lf 3391829) (lf 135255768875116) (lf 13758472325)) (node (lf 105015642742935) (lf 13087014996) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571270) (lf 100061195796534) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577896691) (lf 138003206504528) (lf 16577896691) (lf 16577896691))) (node (node (lf 1548429) (lf 3539325) (lf 1153052362329145452) (lf 1548429)) (node (lf 17114325167) (lf 7527172394363048755240) (lf 17114325167) (lf 17114325167)) (node (lf 1892581) (lf 117654187327552) (lf 1892581) (lf 1892581)) (node (lf 140204310323415) (lf 972891877848776712) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 22542605918217) (lf 95668451147822) (lf 22542605918217) (lf 22542605918217)) (node (lf 119311039013063) (lf 918828887218683948) (lf 119311039013063) (lf 119311039013063)) (node (lf 62129453998121) (lf 1135024762163740750) (lf 62129453998121) (lf 62129453998121)) (node (lf 69826975227999) (lf 972867689397911572) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 10134560903) (lf 3375413) (lf 1098997067341004836) (lf 10134560903)) (node (lf 12148170899) (lf 139651063988288) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192781) (lf 7527091336166825705524) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826438324271) (lf 1130531059885998102) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1171593) (lf 3375457) (lf 127557845844072) (lf 1171593)) (node (lf 136351858475176) (lf 131952334995552) (lf 136351858475176) (lf 136351858475176)) (node (lf 778323) (lf 100061195911222) (lf 778323) (lf 778323)) (node (lf 68727329300565) (lf 140754334580840) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1368227) (lf 900827139132686376) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 92365419872296) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 918844280784126024) (lf 1876069) (lf 1876069)) (node (lf 136905775554793) (lf 972859992279531532) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 828755251310133384) (lf 98961684193332) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7969930299079227113608) (lf 963864884700430380) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 128108474212521) (lf 1117024657037197396) (lf 128108474212521) (lf 128108474212521)) (node (lf 141304224751857) (lf 1153051256911921172) (lf 141304224751857) (lf 141304224751857))))) (node (node (node (node (lf 1335429) (lf 3211529) (lf 1044936278686892054) (lf 1335429)) (node (lf 1417261) (lf 963870386754863158) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 819750796135940142) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 1130484879457419272) (lf 1941613) (lf 1941613))) (node (node (lf 900812293645844612) (lf 3195205) (lf 15973417070) (lf 900812293645844612)) (node (lf 103916265447573) (lf 1080976071694614604) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327135158341) (lf 918833286473154612) (lf 64327135158341) (lf 64327135158341)) (node (lf 62129856946257) (lf 16846258284) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3556941829) (lf 3285391) (lf 1153051260133146692) (lf 3556941829)) (node (lf 2056363) (lf 1144050655733727352) (lf 2056363) (lf 2056363)) (node (lf 8389369941) (lf 9372080996614564446262) (lf 8389369941) (lf 8389369941)) (node (lf 69827109511271) (lf 7305658325498614562824) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 8412526040113757855906) (lf 963864889196724268) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 56630151028807) (lf 810742495222071340) (lf 56630151028807) (lf 56630151028807)) (node (lf 1892455) (lf 1144026463994495052) (lf 1892455) (lf 1892455)) (node (lf 9445854497302812360888) (lf 82472901722126) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1409392645) (lf 3490073) (lf 1153056754604359702) (lf 1409392645)) (node (lf 1062952877763625100) (lf 109964249595968) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886822541) (lf 7896125293534955274286) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127639757) (lf 1130485979237498892) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1207006484530044938) (lf 3457357) (lf 129756331606096) (lf 1207006484530044938)) (node (lf 11437512784544503578646) (lf 131954482479182) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 119311441748167) (lf 963869282746941492) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507057856721) (lf 1130537660042870852) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 117657878806662) (lf 3424633) (lf 1153049061915164752) (lf 117657878806662)) (node (lf 4362592311) (lf 819747496795750440) (lf 4362592311) (lf 4362592311)) (node (lf 17114587351) (lf 117653516173376) (lf 17114587351) (lf 17114587351)) (node (lf 140204444672243) (lf 1098979473275912200) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 100616656707719) (lf 819750800632234030) (lf 100616656707719) (lf 100616656707719)) (node (lf 40136939708425) (lf 9150404810258172526636) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 9298239989218691383372) (lf 16040911047) (lf 16040911047)) (node (lf 14020088513050675216444) (lf 17181032462) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1105927) (lf 3457321) (lf 891813892295540772) (lf 1105927)) (node (lf 855780147877691534) (lf 13087014976) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100948774286038799349235726) (lf 8855401021365870575662) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9298240007368015970476) (lf 1130512368053829652) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 3154239499) (lf 3539285) (lf 17181884534) (lf 3154239499)) (node (lf 9076653869361651925158) (lf 138549404860500) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061472918) (lf 1116992771199598646) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16309182643) (lf 1130537660848177232) (lf 16309182643) (lf 16309182643))) (node (node (lf 120958896734348) (lf 3441023) (lf 120958896734348) (lf 120958896734348)) (node (lf 175926223028284) (lf 9150485872852442087464) (lf 175926223028284) (lf 175926223028284)) (node (lf 1876131) (lf 1144031961552699456) (lf 1876131) (lf 1876131)) (node (lf 9372063017957968363734) (lf 1044953869933412360) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1333088032240467976) (lf 1116988376039227438) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 119310502125705) (lf 8855355984270085161004) (lf 119310502125705) (lf 119310502125705)) (node (lf 108807456308923179341512744) (lf 139646433230926) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 141304358953199) (lf 114359142055956) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 11208351879) (lf 3522869) (lf 14496874534) (lf 11208351879)) (node (lf 16308920467) (lf 109964249694280) (lf 16308920467) (lf 16308920467)) (node (lf 12396716473473078771784) (lf 8855256909476329340980) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 110620845065368920025317422) (lf 1130511269750145062) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14026907785) (lf 3490145) (lf 140753059119208) (lf 14026907785)) (node (lf 499755) (lf 136347495694403) (lf 499755) (lf 499755)) (node (lf 1827037) (lf 1135007169977630774) (lf 1827037) (lf 1827037)) (node (lf 139104933028083) (lf 1130537662861443182) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 29140078370853) (lf 92369916264488) (lf 29140078370853) (lf 29140078370853)) (node (lf 46734412128261) (lf 1144006672785244200) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852630117) (lf 1080973869248528456) (lf 7852630117) (lf 7852630117)) (node (lf 141303956299993) (lf 972867688861040652) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1044936279962468488) (lf 98962489499700) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8560262142083443753096) (lf 1135001672419639340) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835670185) (lf 1144050653250650196) (lf 136904835670185) (lf 136904835670185)) (node (lf 141304291852528) (lf 7305649325995941199894) (lf 141304291852528) (lf 141304291852528))))) (node (node (node (node (lf 1335431) (lf 3178765) (lf 7305793441184017317910) (lf 1335431)) (node (lf 11068532857727317475340) (lf 100062001127478) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100344827939109294114947084) (lf 918829986595995694) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792478765) (lf 1130511267736879112) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 11476770955) (lf 3342661) (lf 108864805060676) (lf 11476770955)) (node (lf 134702591025301) (lf 1144026466477916236) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135043605) (lf 9371864822732938641460) (lf 64327135043605) (lf 64327135043605)) (node (lf 1657386792662171752) (lf 2097403) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 98966046916740) (lf 3457393) (lf 1153035867104346182) (lf 98966046916740)) (node (lf 4362575917) (lf 6420241649148895789096) (lf 4362575917) (lf 4362575917)) (node (lf 2072797) (lf 1080973869248479296) (lf 2072797) (lf 2072797)) (node (lf 66528440279095) (lf 108860778528776) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 1368103) (lf 107213927219244) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 7896017206044386557996) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274535) (lf 1117004865827668044) (lf 7047274535) (lf 7047274535)) (node (lf 9445854496202495295672) (lf 90169483231246) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 4630683653) (lf 3440927) (lf 12349374500) (lf 4630683653)) (node (lf 61026049777679) (lf 10939383872) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132620) (lf 9371864819434403758126) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057823949) (lf 1130531059214909452) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13758472331) (lf 3408207) (lf 15839461484) (lf 13758472331)) (node (lf 101717107957911) (lf 138546787237955) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415303) (lf 1116991671688233012) (lf 135804250415303) (lf 135804250415303)) (node (lf 1085498367919587536) (lf 1130517868967493702) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1543675913) (lf 3187075) (lf 1099005866923688040) (lf 1543675913)) (node (lf 4228309039) (lf 92364211748904) (lf 4228309039) (lf 4228309039)) (node (lf 193520556818524) (lf 138546787237952) (lf 193520556818524) (lf 193520556818524)) (node (lf 140204444672215) (lf 972885280778911752) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 127005338427527) (lf 107214061174830) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729796874309) (lf 94563235004460) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 117653516222542) (lf 15503777959) (lf 15503777959)) (node (lf 141304224653533) (lf 972891878251429902) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 4764803079) (lf 3506477) (lf 140749837729828) (lf 4764803079)) (node (lf 1071961176664227982) (lf 136350381572160) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 44535523156041) (lf 1116988373153349678) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826572574827) (lf 1130533258775068692) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5301985295) (lf 3490135) (lf 1044942878038360132) (lf 5301985295)) (node (lf 9076653868811560468630) (lf 139651063988308) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564376776) (lf 918834384776822838) (lf 14564376776) (lf 14564376776)) (node (lf 66528306159669) (lf 138004682965102) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 157236471513102) (lf 13086752803) (lf 157236471513102) (lf 157236471513102)) (node (lf 1597507) (lf 918826689403387944) (lf 1597507) (lf 1597507)) (node (lf 1892515) (lf 139646433230912) (lf 1892515) (lf 1892515)) (node (lf 9372063017957162926262) (lf 1108004264716713992) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 128104447402149) (lf 1144021519413788718) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668906181) (lf 94564443078700) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789404841) (lf 1080981565829988436) (lf 132506789404841) (lf 132506789404841)) (node (lf 9445881521099734106334) (lf 17181081620) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 13356032135) (lf 3506487) (lf 134151559610406) (lf 13356032135)) (node (lf 64324987412517) (lf 109964249792584) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948557) (lf 98961281515572) (lf 16174948557) (lf 16174948557)) (node (lf 132507192058031) (lf 1130533259983028262) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1204243) (lf 3195235) (lf 972886384317087812) (lf 1204243)) (node (lf 1007679) (lf 138551552344160) (lf 1007679) (lf 1007679)) (node (lf 1827027) (lf 1116992771199762486) (lf 1827027) (lf 1827027)) (node (lf 139104933028021) (lf 140754334695542) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 88255274414891845003001860) (lf 819749693805658147) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115941660810297348) (lf 1134999473396383784) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 1135017065582329928) (lf 6778560549) (lf 6778560549)) (node (lf 136905775325369) (lf 14496661516) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3020251147) (lf 1135006073083625524) (lf 3020251147) (lf 3020251147)) (node (lf 5167996939) (lf 810743594733699118) (lf 5167996939) (lf 5167996939)) (node (lf 9150634525732254580904) (lf 1135024762163822678) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3195139) (lf 7305658333195195957270) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1597579) (lf 3162383) (lf 7674737329858134196246) (lf 1597579)) (node (lf 130303739125901) (lf 1080963973643788342) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871749) (lf 95663954591790) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722466349) (lf 138003205914632) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13624500363) (lf 3260743) (lf 134153572876356) (lf 13624500363)) (node (lf 9002857885867424759972) (lf 13086916686) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308434414017740820) (lf 1080962874132250676) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1657386792527921232) (lf 138004548485228) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 450583) (lf 3228021) (lf 1098997069622706246) (lf 450583)) (node (lf 8389107757) (lf 783718698434543656) (lf 8389107757) (lf 8389107757)) (node (lf 8523620447) (lf 112155823800384) (lf 8523620447) (lf 8523620447)) (node (lf 69826975162423) (lf 129751499767816) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 56628540203047) (lf 1116999921515298860) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035945575462789314) (lf 9371756731943835041836) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986798663) (lf 8855401037858544992332) (lf 7986798663) (lf 7986798663)) (node (lf 1007723) (lf 972867688995258382) (lf 1007723) (lf 1007723)))) (node (node (node (lf 11074084997) (lf 3195173) (lf 14496858148) (lf 11074084997)) (node (lf 11142328850567594852366) (lf 5637693504) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 61028331806791) (lf 1135002771931119662) (lf 61028331806791) (lf 61028331806791)) (node (lf 132507057627309) (lf 140754333827084) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 13758472325) (lf 3211601) (lf 129757942218856) (lf 13758472325)) (node (lf 135802102669463) (lf 117660831105108) (lf 135802102669463) (lf 135802102669463)) (node (lf 118211661586583) (lf 9372080995515052818484) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986913395) (lf 1130534361642156102) (lf 7986913395) (lf 7986913395))) (node (node (lf 18790645768) (lf 3416479) (lf 140753462034542) (lf 18790645768)) (node (lf 8523341871) (lf 1080956277062369320) (lf 8523341871) (lf 8523341871)) (node (lf 843877) (lf 131948912214080) (lf 843877) (lf 843877)) (node (lf 136905775308983) (lf 7674737322161552801800) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 8486285992611741450374) (lf 95663149309998) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12101532530700077006856) (lf 1080958476085624876) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 62129454243881) (lf 138546787287118) (lf 62129454243881) (lf 62129454243881)) (node (lf 9445872513900345000124) (lf 7674521155976508391444) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 2617434119) (lf 3522863) (lf 8560181053094384680996) (lf 2617434119)) (node (lf 7717953587) (lf 138546787147840) (lf 7717953587) (lf 7717953587)) (node (lf 62127843434569) (lf 9298276001523035996206) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826572574799) (lf 16845553686) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 95667109314694) (lf 3440987) (lf 1044943977549987910) (lf 95667109314694)) (node (lf 136901614280873) (lf 1080981571400237142) (lf 136901614280873) (lf 136901614280873)) (node (lf 16644776136) (lf 8855355989767643299894) (lf 16644776136) (lf 16644776136)) (node (lf 68727597867061) (lf 1130533264412213352) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 319523) (lf 139651063988259) (lf 319523) (lf 319523)) (node (lf 680003) (lf 9371864816135868874792) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 1135043453861691456) (lf 1990851) (lf 1990851)) (node (lf 206716307161204) (lf 1153049057083326472) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 101716168319113) (lf 900827139937992756) (lf 101716168319113) (lf 101716168319113)) (node (lf 119311039013001) (lf 94564443127852) (lf 119311039013001) (lf 119311039013001)) (node (lf 132506789388489) (lf 131948912312404) (lf 132506789388489) (lf 132506789388489)) (node (lf 9408965512754617893054) (lf 1153035863748902932) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 9740205152082650513412) (lf 3375425) (lf 972891879862042662) (lf 9740205152082650513412)) (node (lf 11363716799950764785684) (lf 112163272900684) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 5839167571) (lf 1080962874132135988) (lf 5839167571) (lf 5839167571)) (node (lf 1144046262788374758) (lf 140754334040102) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10134659219) (lf 3178857) (lf 972891881875308612) (lf 10134659219)) (node (lf 1548467) (lf 1117024657037197379) (lf 1548467) (lf 1548467)) (node (lf 2056403) (lf 9298122883533751631926) (lf 2056403) (lf 2056403)) (node (lf 9298276040563618513076) (lf 6124994647185017716744) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 125905692598437) (lf 900814494413422636) (lf 125905692598437) (lf 125905692598437)) (node (lf 125907571875973) (lf 6715398563727063498796) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638241445) (lf 1135017065582428232) (lf 15638241445) (lf 15638241445)) (node (lf 136905641238745) (lf 972885281047347212) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 90068884478223274941366282) (lf 100060054945846) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1053954476615417994) (lf 8855247898978539700270) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7315742795) (lf 9372081014206750490710) (lf 7315742795) (lf 7315742795)) (node (lf 3293443) (lf 14496743446) (lf 3293443) (lf 3293443)))))))
set_option maxRecDepth 524288 in
private def p37818 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13321c3c361070d4a7e1c980d91046227294ec5490d054a6e27e84f9098d4a66185824ea5270f6c94942bf89760afc098428f851e0a1418852678b520d8c1e69266a4f749ec450442d885a108428144bd897a140a164c72f0ac90b0e16182c906214a5e43e892a91ef24e447b8544a52b167c1ad92730952228439688e5125107060b381c0924324dc49052938afa17da447c57d111d4a46301864ca51f0af40e0528d86b200b41bb52858c061a0a919c6a10b4a1a0a447c36125091cae10483108e4f48cc44745418e561504393528b82be168415581a4a50b0124942528982be168c0d251ed8b5647b2943c4a302614a161eb8386a50703dc0995281895249fe35f8728a4fb46ac44d527b91ca212a93cc5590d1112c625a84b10a05133e2ac86fc899b133427b84cea38b01dc8e252778d8e161c2b252758b0e22628b8c36122e149861559260a4e7167c2548394a4e32394409526f80ce023a16ac5b300d60e92169c2d3060a0b52936c57b0efe17da935c57b0f0217da930c15f24c149a634186890fca1f6a424c84910472494411526789720e92932c00d001204b2931c009025d49862cb805f03491dae363876b0ea90e7e1b1839e854f01c41d142a3854e0bfc151525f8f3a147c1a087c924bb45740aa51a980ee46a292dc4b7073d1c8e2a2872311ee24e4491525987aa15f42f85257973a320c18f8b8e973b0c6418a8317173904d627a84ef068a1f6a098c135002a04c292ac73923d5494e0b2804303191c1e19987018a424852329c7070a961c02327c6530a92193a928c94310ab246442a524f8dbe1b946a1524d8b2a1742925c1f5047d49262c58194a48f0d0c166524581fe04ba483c87d120d490e07f81168eaf1e8c3d087ea8ea71d4c2a98756a16342bc858868d215949060b381c38b6a070a43ac93110e9247649c891ca47f05a410180248a87005c2b241758a7e150c0ba523d8b460e4e1ad8392a4770d6c0318394a4730994188523782ce16c42b248458766211291ac1d90b6201a40df483f907e48ce49c880ea45f45bc47f4845908a48bc03f5231a44222f2917c937101948b6749875d1d2948ae1de83b11c3148a624c92279282232649888c8a2d31e6c8b4489986c20f6402083868d9b15943d286cd0a0521161ad815f108a22640d28719072924f62d285f2912b057444a8178900724f440188e90a6d24be198834e900b2014497522586321eb2911c50b0f550dd61ac837487230d6c1c85221926e226290fc15d02e91eb63cd87aca43b134426d521b8f360c743d6521986b215b41db8374a42f0fcc2848412a42b482429b52138f4614bc3a587daa4230ce408f8154a41f0cf406b8156a41b0cc48f2520b863e18943d8520986a2106e47788f1110d105620a84e50835481e2838532a40b144430d9168a40712b4900c8d5106d1f0628987c0a3ff1e843df87c10d8e16042b251fd82ca00fc2c4829503be064a3fcc04907051fde00387f90fed47ee30483fea3f31e8c39787db09ee1b428fbc5390f9647d68ad88e6905724c441551f3868e1f7a8f8c57d070147be2bf81d70be947b60b382bb03b607028f5c3450fb147a61368310a3cf099416751e586320d428f1c049022d478600d812ea3bf03fc09947df8f461f7a8eec58308560e228edc201044947662c5804b0709475e49c883ea3ab16a48e851d382020c428d2c0470536045a419d1a510650e861b183a0a3a30d8c1d151cf8f6a1fc28e2c36323890a2614485890d961c128e6c5210a562f5a8ded1bd1065472e32a8254a393113c8b6c80710711eae3cd87aa917345b445c51c78c0619fa8e2c5b70745470e0b381c2a383041409651bf81fe04b28dec94b11cd46ee1008254874f0d8c1d351b9a34e14e28dbc3630b6e0e9a8dac1670b6e070a8d9c2010c7a08aa8d8c6550d3546be3f08d549037249440d48b5929622d2437c6c70df92026404886ea35b1e843e051ab9272223a8d4c5b7038123464a588d0900f201c45c4853927e214a8d3d16711d146964a5893a91af23c446b48d5900a235244ac89511ca210a8d1c51308714686307869e8fb31e8c3ec519f911e24e4480519d8dbe0c743d7519b8c06192a4a4c9490d35466643589311281465e10082508bf7169c2f845f98bf2151c2fd51958a8e152433f5193814646463079188929325244a58910922f201c48b518fa2b624ea8c6c2d7061609628c5c16902d60c428c4c201045545463ce865f22a1461e3d083290c8e1f0a8c2d1570699460e0bd9181864208928bfc27f22fb2204434c93f10d145ee1b283670a0545e623f84aca2ef09948bac20106420c428b9c10b0275455e8b3888090171e6c18f861d0d362444489880b100622d449e87b109c2455a8b8c587070d45be49b88448d0f45341a946858d0a154434348f5869a2226404888890bf202442f47f58fea23d42a2516d9232254242dc91910b521664a58858a2d703fc01251698d361ec44899167927e24f28b0c79d22c1459643f9163929620ca8b0c52b0cbe0d043e5915f82ae45764a9883b91e220ea8adc94b129145664a489511016201c49d88b90f62455e2728450a2ab0c8411351538a8a23fc49b88f4a2a30cd429487cb229f0d448a6c949129621fa1aac4610a3a14e21a9c35505d60d4a29ec5210666055229dc53d09c214ea8a5c32f06a5) (ReplayFast.packedGroup 6 0x207e81e802f1262049403483a501f207740478027008200ec2d581bf0462252c01e88211ae649b449c8059046240f48268f6b240a3f0c82a8091092e036440f83729ae716ac0ee905b20a24b249358fc720d2419c25484971ae5208602c90591eda3f14827809125c249ac06c90611042125c2b991ab06f1252e7f78fed1ec6110402e80910816211690580d881f3049403483a5126200bc81e884500b2252c0478027008200ec01e80f9088229c26b5d23108d529c68209039252a3da207cc05920be41647b68fc506b2249404880f9111a1fcc0908a709297477c092492580662492422c069074a2114047804100763fc2422c1d91fd504966bd81251f3224e47cf4125a062211481e8441005e24c46bd894b25ae226c451884d1fd203b481b8d6b0b46057c02e835b0952049409381a7019e3da482487f725ba00cc2be9038a4ff15cc1bb48459af62114493c92720b935ee7cb8931005e40f493b80ed1fd240ec81b903106b601640af92df25ae226c44f88a3023e046c09088c3109a069c06790411ed21fdc96a8027207245c48238d7b0eb6136c81f4d7b9af6412c3b8927f20914b8e0908b4a92731e2c26e4931a07e24e4498904a9047208c06c52e18802102c82c80410afa0e1249cd27712714b7e2cb85a320bd4b762d387750bed30ee61d812718114b6e0b385b10382009413581089047208c3fd52d58066165449292cba4fa0e5294ac033124a16549654ff19ec63fc47f78fed0b2a110402e803325962492941c8c1112149ee47f85caa4ef01ac1d0484580d62112939c3fd014146361a1918ca42f0c2c16b520b9042208c8d5889d0a7f0dd429f8392805f019c017800d025d4816826840b1ed500be033802f011e252e0f29036805f019c0478067074240f44a580ed005e477e0ec9036805f07a4017903b08823e7c26e82dd0261471e43f834e8843026421091fa9f2b418c2b68037120246ac1bb494b80ce0e8449cc94b207900be0e2903b206200bc49c8fc10552477a017cf9506b63e5c8188f6902be48f449c8091005e228c1549283100146768b18154a2b316541c950638ada173a4a5d03b0762410249fd23108dd24e691e8937a4f64a22498c78509b9249e26e878520c5249620592189233160c1c2490f805e1fda484c0b3004923f62d291c691f7036442481a291f316c40df43a58b6e0e92422c5a9074916862d0884491e31e6c8ac48ef8f364812472c0612529238e1b092d491c30d8493b48df86b649ca46ec79b2415236e22c92168f671e6c3d9417982ba05e20bbc15d02ed0dc61ac837086e70d641b9437986b20de20d3c15f034d06860af81a0872b0d6c1ca41a382be068a3e6c79d0f991f263ce87c891171e6c8ce47af8f361eba3d8c79b0f611f2e3ce87ca907b222c41e4831911620c2430c8f110c1233647888ee916323c4466487d91e222c2417c8f1105d209643e882483ff21f40ff480190fa200240ac87d10290fe647283f88fff23943ff48a191ca228240ec8e5103922be48c88ae909f246442748a592622292435c93110d5214649f885085f724fc17d40fd927e03f2455c93f115518064a5860090c7252c4314871929621c23fec90f0ff9230e48789269183249446044879272121a131c93904c5206649c88188fe724dc3f94601921218022a2c8fd0a89229e47d854490f723e42a244ed91c613b2432c8df09d9218e46d84ec90c32384276485191ba13b2243c8c3090d0fe645383f885f721ec17d426390c2098a412c86504c51ff6431826283ff21440ff40fd904a03f2003c7fd000d1fee3fd80068fe71fcc00347ff8ffe001a400c801000d4b662ac864aa5af168c031844107254a260319288854f0d8c153524982ca492291ac167246948f6031923ca3f70d948fd47c18f421f02907c52b241d1fe61b087f8a3bb0d848ee51f186c247c28f7c5ab23dd1b463d286d0841b05a410647d78f461f5a3edc7a30fb51f763d187dc837f059c0df41bd82ce06f21ffc36507fd06560b28194832705940c9418f82ca063a0c8c165032106ee0b381ba87070d841c1438986c20e22306c7a70c191efe3d087be8f7b1e843de47bb8f421eea1d2c363074909c60b58270831b05940c647c38f421f0a1c2c36107090e061b08380a3db01cc8f65213868a484a8dac077236947661b091d8a30f144c8c34f9580ba018c7ca52d588520e12969c30b060e0b3a40fc81f111908be0ec91a8845308a4180822ea5a301ac8e852cf8b5e474216ac3cf06c612dc16a52cd8c061922965d27d072545de1a19176a59301a40ec928e909b21f442652c781fe0094061851507fa10da962c2b506210b2e2d682caa45f48bc2e752c38a5e47ca960c167057a16d40de528f82ce4a3a95fc78909b9496e2d9925aa57b126495dc8e9118f24fc463437786b20dda0d2c15f03490b2e3e7874e838701cc0b382cb038546a60b382bb23514ae603883a6a51f16d494752b7857604c295ac90510272394409807ea56701dc8db52b1a33e4932483c815120e173a25ec4c109794abe426854510fa23f2933c07524cd2436493890f121947de28f91f6921724e4485481f926e207a956c03d011d4aae103824e90f3252c43c82faa5531b1c3a752a78af2180c350864c87470d8c2d483d107454a960b391a8a52f1ca494b884ca5471cfc16952a18e7e)) (q (ReplayFast.packedGroup 6 0x1c129e7c07109a14f362c48194a7970d1c12bc7370a5e1f6a129c257060e094a46ec509237223729e4c1f504314f1e31d8430a78b11fc43153c383520b4a9e0c67927654efe32990cca77b0d0c0d493bba5a609429dcc57f03294ede3e4894f265d4dee22d937aa76b222427653b3868e1f7211fc0d70cda08fa9d8c0a3082d4ebe2da81bca75b142c44553ab891604229d4c1f501ae08fa9bbd37712814e9e33093a5868214b43e553a38b8a430a9d0c5c50ec520264048762a73f42343da9090a73b0c6c0b7828091e3197c4789336a737035c983c23f260e1142970c58125c219329ccc5110f614e5e8ae8158a39703348e5539590ba08fa0c7c585031d4e4e39c87da90bb20ec42e5391833208e213ec16f042a0be413e538f86020bf417f81a904a21f3c167538d8b1216143e1530b8a3e4c2a9c5c6250a221eca9c4c32b23594e1e28888dca6ff214c434937ea70b1f9433c9254a707042c24d538187e6105a9bfc21905f209fa9bec6f70f7d4a462c09290a6f70cd432f852912914de6273849c9013202449a5377919212729bac1b3248d4dce1b7836d26e31ffc453536f8ca64502316c6390c5a159299ac52526694db619a87c8a66f14a499b536b863a1ba43d748d791ae12b2499c8cd12654d8e05e9362a6d308041a38254a6cf14ac1a09336a6cb19843e55363816a00929b0c17b03cd4d7e13282a0a6bb201c228535b89f210da9acc8c907e212641b48432a6af194c875535588664d4e2c1838690c321844a25351a30a1eba9a7c709269b0464169530d8a5a4c32982c50f0ebe4c143d7534b869a4d268ab87b0a68f197c4a45303a60610429a2c3f30821466618e91990f5d4d0e43a8836a68316c40de533f8cf20d1c128806f04a94cf68ad87caa0e3071c838533b919e20241405339911224d299bc65f0f954cd638887c8a66714ac06b8158a66305ec14f532f8dca1d7a996c3f308a14cae0378024a65318f48d653278c7e4c96062822aa6470a5c329494992921f2a990d16d08a149469288214a63f0d048af87c8a63b16cc1cf48b99172113298dc60f04554c6633687caa333466413f5317a2ce222a98ac7cb11721142989c50f0dba1eba4a7c805129d4c4624987b2a61f1c843e4530d86764c2e38987c8a61316ac0de530790be22ea982c8051281235e46b8952a60721f44a2530192824bfe4028762a5fb0ffc28152fb844a4be61028648a5ef011c0c652f582321c241684ff78352093a787c57f031d3c0603a83a09dff3fdc780806300c23bfa780cff71e1e017c7804ff780a6015402b8ff6a5e715fc01f8190a2d701b48b552f18b46068a977c02d00fd4bb690f831091f301bc47c52eb80a601fa974c071259d4b9e35485f4a4ff125c93f48139026212a972c58b07a6238a422c06f10894b862ac8702a4fb010c0c85259a4fa48f2483c58b120d20fe354925882ef20fc0bb5069808e41a296fc6cb04e14b760df917703814b5e03982bb03814b2602385890536064a958c04507054a561e18386a51f161c1c4526d8b16012c1c451fb813247ea935c20d0621487e305820ca41715642a48702a40b00a48efc05100fd475e07f8293022d46a60ea91a8920f012c1c34425920e01fa20ec4d7083a1094257c4b3095e140a21dc23708750f562be83d511c546de024917091c70114471506983c215fc833c293032541862bd87790be1417e2bb8374879316a41e4505d87f6183282dc26505a141662be838687930f2415350558b6e06fa7f8c8c910c93fbe2c481929fd709941a182d09f8f13bc2654fc58a8e47427d2c03f011d3e8e19091889f43031421a4f9f80d2023a7cdc1e3007e01a47cd4f9d8afe06427cdc5ab0afe3e660e081bf032645dc0c84f8d8b16064a7c4c30704551fee054881b0ff53dbe2c58190874701ac1d14f6d807e06327b1c01b022d10ee2cb81cb034509d6407880d23ae45bc0bb921f0346069418d827503ea0cdc17d8873055d10d621a84f30875243e2b692b1124923e612688938b62470a422c24d11f1087e377856481ef230c4494027804e3e5a017c8e70a6d009e07b890f03ba01a407685ab037e08c401383db07c60ea481e802f0882017482d8f6f0122102c0198844812f087c30380968a7f00cc205853e9ae714dc45ec85111d114fe23588bf117a46ac910853e92971a44822489184ca0a72017c027207a35cc1e7802f129603b47b68091124a00cc2058891103602aa6b9cd7320b93d8610485649af715443244d7381ee01a48db4a718c16025e04b820c929729c44a5905e94e30f3c1e890649273467c2e540f79f2e40c449c903d004e0ea407b8fe9121e0f6c81c80ed25ae226c0af805d06b63da4048803302361fda487c027075224e481e805d088240fc1ec80ed14e103de96b889b02be01741ad806701da3da40489245025e3f0407b890e9273009c49c903a92970f8c82e4939879e40fa498c5790be5249e204921890434a0c235402f90420f3c0174821a0ba0f1482d481f868a0c42092c067248903e62d783a6805f0f6482c4027a07a00bc498812500d20e9407c8f8d1f3a018440f808f004e010401d803d1f363d847c4840b10423e842d58d7324da3e647d192c90ae6125c7d2837924fa237a410c06125aa12a47d2928f1f31207e0ec8f9881f3049403483a5207a03e440f8441124d) (q (ReplayFast.packedGroup 6 0x1ec2a91c26722e954862f186f90f254c1636e9304a7c704549f1551f84b605b414e53d78292032c9eb551d80e606faa8dc6fd0541546608981150049150e1a282650bd21f948fc92550e7253bc90986710cea0b3c1688543246e008c097551789de053aa8ac52b2421544e1858250aa230ccca1f9474aa1f45940ab550d8c06089aa85c32106160a1c1125509a2c6483c6e4529d8a8e4a72a83c1230275541618583011ec1540e1858301053d54060908cfca9ff143c3d854fd84d21b42a7dc29f0542011c0c854f99326265c2b254f7827653d6417888695cf2b9c5758564a9e718745e651f984d21bc48fc43d388720f4c21b52c38e6e4b0aa78c267004953be37c878ea9db0c848ba918b04d215929cad20f067a4e52a75d16302ad53a628a814ea9cf20ac09e54bb8e9252eaa72d4c9001201041d383ec80df09440378254a9c70c8c13294dea9c30fec1fe820ca9bf0d1c3d187490e863d868c58f610621536619894d880df01bc0e054dd85ce536e0bd81eaa9b30cbc60754d784d20c42a6ac36106c60f92a69c12702a108b611682a4a9a30c448c582050ac9533e0c38228a99b50fc90854cb8b0653261f783e500d60e9aa63c2f90475531604d820ca9870614114428385060c42a60c50f0c3a1ec2a5fc3210a2a032c0a78293045152f633e8564a9771d0c2b254b9840a4172a5bc6790bda1adaa5ac33302ad46c68d887dea9670c9c99254b18cf64172a57c6790d6952b60d881e8a9570814306546f907a51baa54c1270a4e05529ccc61b2731529e0c181f0a94b195411d54a38aca52740da82ce845b0c2c11654a1850e08b2a4fc6d911ed5276399873d0ac9526e0c181e8a93305ec0f853eb8ce619dc2b251f78a2a4faa29fc3ab0a7d23ee3ce91f680b7016c47d54478b2e511aa04c3192811525e283849c921f0ec448752d587624b529f2c58727c94d9619f9364a92b146c8bc522f8ad648baa15c5ab2855513602b944ca44f0c7491353f988b24fe2a07c527281d4c7e296931ea6630c84998443b80aa10ea300c79f0c01121e1af8486904b058c41247fd82c61ff2131c16304c507fe0b081fe87f30d741fc54858a5a5212987c33b261d4cae192932aa0bf00e482f52f180c64bc29c4c51727114dae287936aa4ff00dc93f538b863e4e2a94ac0492529496e1b1925a91bf018446f5493a30a486a215c58508554b7e14592dea8c7161ca314f6f80963dba9edc51727b54bce0f192f2874b01dc1d2524980964922a48c7a106561f0c320862f0a0612242b2548d8682458c8ad948ca91f4d9c8fa8354a91b14b4a4281550e120464265548b868e19f40d69196a91314242338538a68f147c2309346a90f251c444920ca90b0d043e454838352491a987c525261d5206399873d28154f961c0851527c951fe28f8536a8fb06b433b9196a8f70c84060917709ea053aa32c5eb28c951e608f853ca8ef118429d4e359c6a140a901d20302a951d6293812102a951ce29b9471a3ea1f227fbc3431fed51be1f9850d09d94cae37b87bc812b094412a8095265551b618c9312a48301bc920546b80924d4aa34c6470f81519e1a386790fb10b2639a82c8a8cb0304193817b05be460c0f8830b0102021c14e8113247d10ae02182230329107e20f842b0a050ace2c0942485630acc17982b0a5bf040496f546380920e227d6c5a70ee617da7d3cefb1f5a072c7d35461896e1d4aa2fc5af0cfd48be2c9875d0ba1068e91781a2a8bb01b406f45438032150a217c583008a10bc1c4545b8ada0dd2a2ac74b09a10f061e09454a8b3180c2d786a50d05515e8dc87b0a8ab109c8ec545385b604c2a28c04328a150ce2bc8787286551462c28223032130ee11b844b1875513e225929e902302ac40d8810a89b0ebc1c9544b80f603d247dc2370b3a110c47d54498a5a055a941d28306e9511e2b481cb0b9d511603780dea887172c8cf8924a883483ca1fd165069d415603b9054a87b22041a5485590aa2212986c52d261a4574908543ba3b250e6213822aa86f15e42fa54358e6e131a002c40b000950ce35685f2a44f044491352338c0648caa18c7e10f7d02b6073824e800b0eac019846b0a7e22fc002881901590dce3938372a85f1bbc368542d83ae17caa15c78103b617ca9fec04727f950a62ac8650a53f017494f542780ae0e52a12c603246d507e0c28224870b160c1e9842707095076a0e941ea8470f6c1c354218aa21942a0fc7850f7d50762bd877f0be1506e20783bb06e9506629093dea82f16ac0df5415811a17b41f4541386660d3aa08c08d03d5503e0908152a81b19dc8e8540b8c5618dc2b254098a164d2a9c4c7e72711501e3f3832b0a2e4f6c8d686ef27ed501619782ad069e21d444154038f4e1824281540182d2059c12753ff89be13329fec29b27994fee1038254a7f314249c053f78c6a18a42b253f58de61bec2b253f38a3e4c2c8fa85368dab1c3436a875ea7e3146c28f8d4ea7df154c2a38702a6170cec98553eda37a14ea9f5c14f236e10d29f4c5d527cf0e5c1f253e58b0e46dc1c393e3818e053a9f0c4fd09f2132a9efc157043746f429b421784360bbc10b4f49a2023d241d79114a7bb06a412952278a1e1ba43d9922727b14f6e19587bea7b311fc24e53d7a3f6140a9eac5bb03d54f4e28b9388a7930c5c9e453d18ab2) (ReplayFast.packedGroup 6 0xc643d846cd8b661b32b3dc11127b159e693d8713275f20dc43a93aeacef0ce41a08d06aceb07d418d82faace71b7c3d656718c7e52ca9d7c25d275d59be18e87b2acdb151c2c295bea4f3154c93c55b9868256e499a4f6380163d8ab1cc0cd2c7154fe1a181a9068214b4a41953f059d581665d8cb7261a31b213bc85305f609dc10a54f3a9e636ac5f7861f1c0553ceb02861b29e55816b028beaa8d30ca4a34566b86521bbc3df566986520c42b33c2dd059d59960bf8228acc7089430196618b0a192204ec09d07fd597e3728de2acbb16ec03d81ea8d971b2c37f565b82fe191411446cf8d9e122c1385659821609eab04c3412c11595e13682ceacab1a94114565383520d0c8cb55f9866a57e2b28c48d0da1501612e9404ac9f155c2ae867eac9b458c8ad91caa3331ba428781112331592e29285291b85592618a963eac8f0c749cc557582ca059c0f45573aaea55cc62d40c982fa03241145575aaea3154b22c65f187955d63309574ac87151c340564184d60b42b0fd61f10fd58fe19a834eac7b0cbc19a8d06ac77048409d55618a265582b14c1e92c5207bab1cc1190e1219548c655618c821f0637a87ba8dc70d14ab0421f8a261f043df862f0c82087a36bc6d70dc61512b1bc5a90ac955ceab98e04ac6b06a48c6563383523fdc12995e186165782b18c5ef03dd58aeb158ff6aa27054c08c93c329061f3ca89562fa6d63792b16c33910e2458c1568151032e0334127562b8616520a04dc249013558a601f93cc905f04fc417886cac4f01ec09f561d8b0a5872b12c26b0621588e11380432c4315fc0c9561fa2c65122b0ec03f032509068b1915b25ea0c2c8e5423d84820bd411e561b8afe08a2a54c8812ac9472e1a091caa6870ce4a54533786764cda7c6c04b1f19049e0938527055e4d0c0aa4fef8456089c0218feeab13586cac48d06ac37586c70487191bf1586e38987211be9586619a9336ac2f0c5c10a54bd8cf652f2b0ac317043156968ad95a50f91584e19295c50f8558461508047053d583e8ae927aac1b14b41a08154a8930d04a24560b95fa2bac32f8aaaa9eb53d409e5609869e459493d56078dba4c02b02c6251b4d580e1cb83ecac03081c05cc0b924e557fe085814eabfb19540668252831704540c582a28eab4ecc3ec852f0b6a1d52afdc5b503dd57e68a787caabc31f3caf055f782d2059c12855f583664dd40368252abe7245c34b55f18a5e1f7aaf7d08d206e084c7b955eda6860ab28afd3a5068214b48af55eb97562fc49868becabd346540c855e78b0a192aaf2c1ad04a5578e13286f90de2528a395c7a70e55578612382cea48f091492355df8af217ccaeec5510c95535e32f8bd6a8631e94a6b521f864a1bdca18409b8136487aaedc6f70fc24f6a9f1c51506464f8aaecc48b0a05575e18b8350a94b065ca5255d5906e20ac09d55d382164f62ae8ca89151a009207ec26101f9573e8bd851515194bd6296834122c6456c97a5393868a4e4aae6c29d0b120a82ae5c1f52b59572614f831102da07cc10a55c78a22186c3d955c5853e1614a7d55c3ab6220da3e6c9530f9957061b5849909d61042adfc1e903e201a48e155bda9c20c42addc5130c761f0aadcc953107651d2adbc1192b0956d699b8bd6ab671ce4168505f8812417aad8c82b027156be2e1869eab5b198c9ca44ad8e3211fc09384acab5717ac35e55a98cea1f62315c6710c55569e08c813aab4b14a4698557d8b4a55f2ad1c7192b2f11fc901c527240541c6acb904120e23c72acbd5970396073481853158a524c52ad0c06500d2093aacfc32104520a6c0a7559d8e261d7aacdc3210536088c0a755999e4a41e40e3904aab2f3c140e48f0aab2b0e2493680450449564e2aa855b0cfd55b619081852ad956462d585f2ab1f14b41a08265059e5614a9fc709023254faa73d4e7106d5636607930d18ad562e24487310de253f292ec3410a5a49749d255899a061c4467e5587875a3cfaab4c3412ad1561613282ccab073c947eb8137200956068b1927a906720cc3d5557f80ce04b2abec5a70fbd55ee1858224aaf3170c34e55778a4e0d04987812724b955d63368dc8aae7198c6e75571850e0c42ab7c2650e720b3aab6c03b044955a6100824f232e033432a9569289155ae1d485d0912701a44495569a2ba4e92a76c34729d9559e2929364a75f047c157527b8a5a484238fc71d0e3e1fd493d41bba75e46d40dd80730999556e132953122ee1e94aad5565865e0d3a133c26701fe0a72aa2d5451a09558e18c87aeaac31d2c3ef555f8dee55763f393daa65718f43f3932aaab709948bb83430f4e528a315c62b20b9556638486550f99555e0bd8228aaab19f48f954ed8cfa19eca7655538fc21ce409a87beaaa31be40c182a2a87b18fc11453c9a7920c5c429943caa9f0c1c3ef554da2f647faaa5c60f0f6a08540b6829eaa931e8c3d08e0aaa8f18ec3e0554596ee066462c53198a524c62aa1c1a9059d55068e284ccaa7f4974a4252f5a90a4bd40aa553d89e213f421c553b8bd61ad2a9cc16b29e154de10083470cf2519c03785b5232d54d60da9196a3974e948e59448a6b713bc9ad55338f4e081418855318642061c37c829eaa5f195435b552d860a0bf415054e9819653a2a95c135029d54a63f29254aa4f096c43c5525a2ce)))) (q (q (ReplayFast.packedGroup 6 0xd8cb1b57af805200ac71657ad8b5207babd5c7a10f461d6c3f4541b805215a4a0d57a9881e0dd2a2fc7a70f46517a3acc4b70eb15e9e2b4868d0b995e9676983b51c3d5e8e76297a19d660ebc715579f8f421e8c3f4579d9c3e3ae41d78ea8a52b162c94a579b89723c02bccc7570d695e5ebcb83b1076e3a92bcbceb7075a3a9a0efc1df1d055e563488e872f2716bc74857918f4e1e940b283610b161592bc7cebb1d560ebc71052838ada15ac7574471881215c49418470af1b119c30d9456af1715b41d6924caf1316942d881eaaf0f165c2e841a38b2e068abc2c333062a09741a5823310fd1f36296833f241e19b441d87ccaeb70cd4285975aaf07198447d578188ee18fc35c55cb81ae572abbfc31f0c3a515aa76c7a329d95df6290850b2d995dee2909456851b0d0c1465779823e57549085777805a15c41bb43798aee0de2bbac32122ea54cc341577380ce4ab2bb8d77122411306260931caee33d641d7910aaedf030c21a54238082508a06cc091046e036291dc5a324755db611892f082f300e40bc576ba29e4db2bb4c76d0ee61dd4876568bad1632d28fac5210a7247d4a42547182de40da44ac51f28e10de644a8378aecf01a40df5765818a08a2bb1c61b22915236a4688e6a9270c5430e9492aec3047c19c8f10aebf587c1a9575d83d2169c879575b86321eae904947e880b1b74288879b08fe146c90388e711d2231c8b384990f5610144315349863218749a495d6aeb31bdcb9657578d36245c4765755869e5b0eb618886aea70d1c3ec57518a765d3e20d963eae9b18bc82e574b862a0d3ab4fc0d72641594628d8536ab5b035cad65377a6d61ba49bb50df8682056284bd0df07760ed484b564b92461ca2ab7c2db2add12b629384ac8a870b6c2a155f786525a7aa69c33929a552c628f964aa8570824a585319867e4c6213ac57b285509be1379650806b00d413a54918a2e524204ad5f701294dfe18d937e84fb0c6c13e574980da49122d0c0630b41515e2859456a76f0cd49db553986465464a9c82a4adbb28cc53096dd12f95d1e39f84c6a67b147c99e8536ae8b5b6447357439e6e0edc7a750b9853e46dc14e4fab9f5642e48375741863e1ebab9fd1f52749549618c9524ae7b0ccca3a5033a06614e2b9dc5b70ac95ce697a893aae6f0d0447d57358a12141c5aa57339e4e0eb479450dfa13a0ebc853458da1ae0ebc86f43838df21632116c22d070516360c3858cae635c5cb8ccf372e323d3ab97cf1d1e2a0eb478b572d864a1f0aa38d4710a714cf699e88e6ae570c1417e829eae5314ecb93c41b06a55c9628b87c2850741c41418e8d1c2a5c8e0e58e6cae430cd447d571f877643fab8ec12d09915c5eb8b9107075e4462b8dd7171e6e5c661d68f40ae2f0ed41dd90f6ae2b14242838d1e985b14242838c2cae27142c2838ad2ae23241c21a56c586465464a9c96c4ae1f0d04a0c570da3b20e043fc858705455c2e0a2917b2a31133e2c084cf0ca15c262bd857f053d5c1e14b95baae0b0b7c3f557038a16141c6a15701a2ca575ab7fc8b1110d08b6025822cadfb14242838a82adf70c949fa87c2a8e7147ca3956f9a07e41bc0e38f1aa853152ca1456f7864654e4150829f02ca5462b7ac51508615bce3f587570a2e140a840c16521015bc605f8024addf09941a282cca843151ca10421b8a42086c0a954d186425342b76c88122ce558ab75cccf2686352a840c16703cd41ee19e8c16a0cb444c89383b51e8d414e2c18380a06b0d143a19656a06746f40aa4f118a42086c0aa4f0d8666543a146d4bb0fbd0a0e1468282903f1e8c132881e9e0f3c4478381c9039a3c32783cf07039640ca788d05320f6071c7964f09a0ca3c240e481cd1e213c2678481cb206941968328f4f038e4202116c321008a012411656e98b22173ab73d06b1e26072c84556e58dba488ab71c6dd22555b8693682a4adbf0c5c18c89a0adbb118c46e56db8a16142469456d9a2c64842b6bc32329e3462ca788310adab455c1a950b9846e42e29a8c31926a15b4ea36831923095b468b393869eef3ddc109903ead9f148419996cd8a7246f40ab56cba87e055ab64c33d28315b1e28585090a0e3662b62c14f004a13c408453df8a420ccc9ef551b85421b1cae6951aad87233429d56c188aa16ec35b56bf97020c7c61251cba2b6458c1008343239508ce19e8232ab5f1194ad756bd8abe153438156bba68632baaf9d5f312a14a469ed929127a55ae62c0864cad6f214c10a56b583ea08ea929cf6f031e494c21a56b382de412ab58c1212baa51d2119d16310e221e40a882330559463e8c787b0ad5f0c4415a824eaa03047ca80554d8a2e55329d7c339275d5ab62bc919aad13162437f565fad12597c65c56898dbe5a22b55c2dd03524b4c7fb56a98b121c12b53c58503295a9600d826b25d9554616f9550ad4714bc3ee56a182d6008400b812f05ad5a7e32186f50f795a7629793b2824f0ce4093569b82de2cf2b4cc5810e095a5e8ab892e929f253c3b054e9864e53a2b16c11f2c595a560e59078ad270ba484a5691829e4b24112568f81da41c2b46c34304815a2e5b9816f17d55a2636e8ca4ab870cec296811f2b860552b39c61d2ce55a1e11b9078ad0b0b8c84a5683862a09fa2cec5970b3a1a5ab40c047044959fe9b58db8acfb) (ReplayFast.packedGroup 6 0xdc47138e0f0eba24e493f43719cca4a32001c56d0096077c2a3858525ae000c7138eeb1cf64a348cf9446800715b435f875d0b9624048d5891d08760ddc1b886eb0006388a714c2591c3e077c6b894610b3e012c7718e211c52399644692211cbf509c25184d69c53012c93f8e7d1ca9387e27d870909fe0e2c26884d69c271d747494e0d8f125e7a6c1c03f1d5215b42cf804b23fa3b643ae85cb120223fc8d5922115fe237c72991d71cc935c601f83df24dd30ee71581cb1cfd30263cc8e9696133bd47598aff1cb51f1e02390668f331e843d187ec872703048c4425988aa15fc12c805718120f7423c84751c5235c42ec8c3b1db60e4c76c87791db90e4e3d187a70cfe3b5c75481650f4a15943cc87a107262c0c5848acb15ce2a44557850f0f8e123c29983f3117930ee3b68edc8727166c1ad804b0f4230ec32f865707262ae454f895911361b9ca4f4d7198120f7423c87a30f421fa476e4d6f8f4a1e8437e4c3b8f421e8c54d8b150c363b52604c0eb1811303660686630cda360a606cd710cc235ba604c0f11c62077c2bf8c3b06120c3c12a804b0f4e1e941818165181a08ac7ce801100121594a0b8c08981b077c2bf8c3b00961abc70991ef1813163c7488e6d1c82024411b944e84b303cc12c4069861e0c0c034425983be5ec412c85f907ba387a12cce2b0f0a387a032c5d90ac9012e1d4825900ca012c60691d92f3a383470d8c092f4138a63d387a10d5e192270dce1b07660ebc7534e1b9c360eac70b4e0d80ca0ea460691d904b2012cbce8e191d4a0ee475b8c091d8930ee2d292e6981b012c03282590752241cbce84312f4630263d087a3181110c60ef850109ea10cca28843098131e1435987e88097302403282592f1e388475d83b32f4a012c7644c0984b2019460683a903be0c3c1818c092f3a3dbc8ec80c5287530369158e1b076a3ada604c25900ca48ac60483b5075a385c0258e1a98130964032922b1c323adc1dd804b1d4901a6077822a80cb09647438c0d04b203cc71497971812019c034806500320ea40ef87a70f4a13ec27f81651c1a15fc2b28c3b0a8e3eb42e9921c9c5303cc60682590752077c7b7979123b20c3c032806900ce0c0c9938e87187738a472f84fb06120c3c12787a30d0a0c3427f8e8d1c8239b474885a705ae134461d4e2987623a22025c1df00963dba709c6af0be9383675583ab1d9130361d48fa498133aa475c83ab1d8d1b360ef830f060606340c985850455096612c83a90d991c6e4858e6c870b1d6c3ae8e99070a3aba366c9071d0909661b187a7061e14043d284fb061213d43d1830d02ca0d64b44856d07763f1448586cd0aca163c2d79795009e01d4038806b073a384416b82591c1a384c7148e25055608dc0af8c0d181230540d386650e364ababcad68907760ea470a8fa583be3e927e2d68907760ea42c485850a8e15b41ac8309061a0a9c7e2804f00ea01dc0358e111c26387c7118e271c1a165cbdb8e250bfa08dcbca8e2907820b343ac579582be1afc15585452e7721340d356a983be023ab44ce8d2c6f05942bf96368eb31e943d185b30eb1579e3558ec4a5df11e451752e5a33e49fa94ac02d124d242e3d387a506c65cea313c90b293e189a926c67f0d5638aa001c615000623da8a9c6911d21077e0ef81d51d0539f602391d69ce70eec73994611cf60f0473e922f120224148d5927122a50f063d287a30eee0f028a9c02d24fe39240238293022e03fc9758e5c83bf077c7364e3d89f60d840b2858b09ea1e9c28086cd1cfa0ef4739946107864a5473d8e49245e00ac4829271026e01fc72e804f09720e8257fc3ad24fd0e163d287a12f75077e0ef83851c290f062d984b70e9d0e16bdc838522de23fc1e081c515fe3a0a111c7a70f42431c71e82232bcd2bfe1da8597250e493474943c187823a2a21dc56d07764a321e0c38522de23fcbdc85971d06071418184f528c20f04bc8884b08765a249728293029d212e2b58e9288773a241de97950b9d0f061c2884b24e25ee40e283c108760ef41dd8ea688773a1402a92ee87833a0ca30838522de23fcbdc859707820f1c74343c1a506071474283bb0ba21d6c26f4385af723a0c0f081c508760ea41de83bb076a3a2ca3096a90302060c16f8e851d120f041b08165070a165c0af87a70a0213ec27a8e871d263a3c36697b71d2a3a44bcc86bf0eba1a34bd385fd15fe454ab54ce851d125a26924804b80960c3c18197b4878315a42b58eeb1d9e0f0476054618f4a1e8414a87832d1110ee0e28e832f7210ec95ac59700aa069415487a31d0a15b49438e93256a1744917875b1d2a3a2ca30924d1d0d4ad601692b4a50f1e943d082952d5110eebdc8e83038a1e9c28087a509f613d43d0816506c2162c21d92610d9a3a549178e93052a5a243be8e96a4c310ec2cb8e87249a4984749524d8f421e8c2b585cf249a1a2c3ad87e91d2d49862c587a50f420a54382443baf22165c02a81a5055223fc21d8e910b5e16b47438e9524c24a1c72f443b88763904482927100aa01fc01480e31c615eee14a9688af733a0c0f08e8caf6f1e9c18783090f4616bc974824f0d115ed6972838504555ece3c48ee6a50f4884943923a926f1e943d1874f0ea2128c154893681b3015422580d8926f24dc91d57b18d6638aab1bc7a70f4a)) (q (ReplayFast.packedGroup 6 0x48ec70a8e83094647f4165922c89b700143518e9687bf16542b6944286ef0174220853e800b3a4400184311d0a10fc00283771d1e069e3d387a12cc1001600184311d0a069c34583df1d0a077ca288005006f102c71840059d0a10fc0ef9451000610c43d387a10b0a194410780050ada012c01b83752356136a002c0051c6d00de2c281df28a200dc0198e2d0dd71f1c71944db887e012c45f846a87bf000c2188e850d6e069e2bf843f0f4e1e840d386491d1e0dde204868f1b15069e2bf804b0f4e1e940b2868b034e10242058e8f03be514437541a79b16359453f85d50ac9019602e844122b10186742800308620d6c02581df0f4e1e943d087a302ca019401b80610ae2069c2bf837708122d1c5ae896b12d22d7c1ba8565111a163c2ec85a50b4e17545ad8b590d1e1844778870b0fe90dde0d3857f00c2019400184310096077c0b283770f4a1e8437e87811d390dde3d387a50f423b3c1bb849707be2db44b6861b0aca17545b441a780c2019401b80030862012c0ef87a1034e162426d85950e3a3b3c24b8b6d16aa186c7ca471d924e467c46f44db9d923b8c204849716a9069e030857100ca00dc001843106b6012c0ef87a70f4a1e843d18165034e136c764840916ba25ac4b48b5f06ea2d643088565111a1a3c2c7916f1dc21fd491b85ad1cea3b9438e928889b7069c03080030862077c11184090d262d62111c0031d11069e03085710c1e019401b800300961e943d0868b1d1a16542e78f951202125c8d586bd124e3b1c767877b0df9018603280030862012c3d387a50f42018476585850c921a2c26d8ec90b2a3e5424b8ec71d9e1bf43bd8ed080c3000c218804b03be05940d382230b1201843ad889b0f4e1e943d08ed51da619242e985e912ce159244dc1df0a0213ec27a84ff121e3b54a288e34844701940d380030716012c0ef82230b760f945a484971db1088e03280030862012c0ef8222834f019400184310096077c48e81a70447088c44d8497169225b474781df0f4e1e943d0816528a2161471b85650baa1922111c10b060613d4051814e834f000c218891d00ca077c0d3840b16aa125c74941a780ca000c218891d126e1d6c2ca810b0096077c18187a1061a226c93f84970eba22345b68b551f2a488436f868b08b62ca4111923d0542069c73649378096243cbc592e5113524763d287a10b121bf43ad877b0efe3b9c4878eed03be514471f48df8b2a1a4c831489b83be3baca288e3a87bf2d744b58b550aca1b742ec8b5a86ef1e845a48b510dba3b1c5a787851da101960328377008e077c1ef80031d391d4601997a889b71ab4768406586ee136c03246eb8d5a38fa26dc40b0812136c71981df28a23a7a26dc1df0f8e0a4c2c292f7018238e2032c377008e000c21881df16aa01941efc29325ee0304366406586ee000c21881df12d61e845ae804b168e4b24023838b0f4e1e940b283df0dba1ba45ad8b2709b60fa42bf806489b725ac187850101065bdc05980e701410f7e1bb81df25923a8a1c2c47f1fe24f621bbc0030862077c72883771c9a2d5472981df0f422d74a308e590dba2d6c3c48e5a86ef077c204840b1cae514471643718bd2535212cc0f307d501862c48d6e80073a0c74594611d263a2c00180611dee01a63c4875680c33a2c12c80611d1a1ddc0d380691cd9069e3d287a30b6a0af43a840698d161ddc3ab819728c24a0c2ca8777009601a4375923b0946392c7428aff235624041bb83df09b50186745877704b2012c3d387a50f46383403483710b2a0e143a78751094612ec15482bd00c2018c0d3923b0d02228c118973a80c339bc7248e5d24fe018496543859d1638342da8e7f0b5a16d47459461009609643bb8e0d00d20dc43d181a705521d4c25186eb2475069e74594611c1a0e14031804b034e4564375c8df11350e1646f8846834f018c745946125061654706804b034e1bac1c2890111bf46ac58446eb8cc63bca1c2c7a306ee0f7c6068ef286e31e8c7558e5524fe125c446916f24420e142c785b50b5a39d47708063247648f425183710ea50e163d287a30e9e1d4425182bd247639d2034c77704b2012c0ef87c705264bdc2a3858505ca0af40348e8d1c5639fc0e5893686ef30ec2e743718552069c33686631bd5000e12c838b18121a2c741800306e23b4c6c183ea86e3000c7418c090d16167c12c804b28c20f7c1b883771c42389c2b6875d0b96240447f91ab24422bfc46f8e0f1cfa38421bbcc091d06000c1b894610b3e096402581df06ee1f1c2b38585070a1bac48088ff2356488446f8e7d1cd2506c0a08e2e870b077c3e385850ace00b40258edf1cfa399c46f889b23560dd420781411c6d0dde6048e8300060dc4a30859f04b2012c1bb8ee31caa49fc4469221284e128cbd984d886ef51842cf856d0dd624048d5804b1c9649fc74943718096518412c8eab2506167c34583850b9623fc91083df1c2e509c25184d90f123aca001ce8318121a2c2cf82590096077c745946100063aac1c292830b9623fc91088df1cc635c472f8e16800751842cf804b03be387c6b88e290ada000c73e83711c4e1bac47f922106ed1bae345804b1c26172a1bbc59f1cbd0dc62b6868b0b3e1d7424b85cb11fe488472f8e0e800738a42b6868b1c3e077c6b894610b3e0d6c02580030f8e) (q (ReplayFast.packedGroup 6 0x1ec2165cae515be156c2aa8aa30cfe204a049c54d0aaa0ea41b083632e363d3c2f8875b0fea11547aa8f411c3a22642ad836711be10041658f57098e133428c852f023219fc7a9960b01262a7c565865f15ad024e35f859f0ae6123c24a8093155e111445e920681270d5c049895f0e46196455d409386ae197c32b920712b2229c473916310c6437c04983f885970d841b1971b1e9e0ea42a685550595237e1d4847a917f2b4c1b58a9491374184bb8489986c23cda2e5c52f0b95212e14d82289027197c7a947f586c60d843fa8f371e820eac7a347f586c60d843fa83b3077243da3fac36306c243fc1d791128f33148419c90328eb30d8c1b397468ea319e490789d48e4f44640f290dc8e3f4c4c563471d8776561a38dc55b0aaa15342af94f92aae27c2375c0230032004400f845708ba5742366c8e90a7517f60b0816305f517468b1920e8b970d8c1b394348b1f11d421a457186c60d84a0a4569915e104229fc5370a3a146c55144db89b629fc2338aae89b711642308a9088d74844502404b887e012a218d0bb09523ffa214c0f321550dd61de856d005a0dd4393828287bf1abc11442b985724b121e5c6030c0e09521e0c5470aa21932165d7690be10a0e02883bd00fd088e84b972e83bf10bca31814e834f0c7c30e850b0f6101a655380d7138d012e1d5925920bd001630196430c91000e002804b1d3a077c001858b1ede1f1ca74926c8097077c0018f6f24da10a41878303287100de75e843f1dd10016001858b000a2264745400580d20014b448e86800b01a474381650006162c48585bb1c2a3a0c0ef8f8d006e38f400197910b5e454c0ef8f8d1c2a05942c5890b0b7600dc7418295000a163c0258055034e01fc93889051096173a034c38b08aa000cbc882230b5601a41f6890680d33a0c0348e968447385402b82230d16001400181df1f1a012c3d18e8f1cda5144718802905063a348a9803700fe20348b7976d0d090a0e34587a10f463a0c74b87870fd1088e00197910096088c7468e6d0b4a3a4421f923d113a23042358e8b08020f5c8ec42239c2a39b40ef80031f1a16ec01b80570716001402581a71d06204c93041a78006162c0ef802b034e514472b87c71d3d069e001858b03be00a437597ae80c3110421f8e46806f01ec187830905063a0a002c0030c1e077c7b7830f060608ac0ef80031ede0314936400387be01840ef92a500ee16dcb1b800500f6000c22a8309061a00dc8e283a707de12e425b8e6705a204dc72a804705260504366403782ca0f7c030890b0b12159c0ef92a5006e0014001804b0d263a1494a91ab12023a4c74182bd1d2a164c3ae85ca80c33a140018037009600141ef96371d1a1a4c94a91ab1202136a01bce8f00c2000c0ef9451006e3a12030ce8507be58dc7468005005a01ec1ef96370006115416583ef0862012c0ef87a30ada486444691ab22de24041118b5f0782069c030868b2dd10f062b6822307be001402583c11cee165c02a9787034a0aa43898759218d0f0611183df0096059448585891dd648bc86383c11d3d0b2e00184550862012c0ef8b4704470f7cb1b800502ca3a3474781cb0b0a1c6a002c00507bd068e2218e4280c30d8c3d387a502ca1614bc98564800b385401f81df00d63a2c1e7808e8007018474480050006012c0ef82231d4a3aec1ac85710afe068c83492871c9e3b0493f888d05963b1435987870be50b2e2c785a50b4e16ac75f8ec31ce217f435f815f0fe9088eb4480619d12000c1e580611d4a3ab4a2f86ab1d6501861e58e8900c21e9c3d18223059638942d7924c8447000c0798e1880c30f2c744800300c23afc0d18eb92bce383476241a380063a6a030c3cb1d1200142b4804b03be018494381a31dde088c34587991de5088e01683590ad21e843d182231cf2057c2cb81cb00aa511c48088ff1dae46ac8b783c707825ddca2d81a516a22d4c77886dd0c2a1c7a111d2a505520af477885930eba1afc2e588ff1dae24841e3872909460e920d1c7a70f4616bc344867f04621a2c1119723009639cc02a81a280c30f2c744853f078e0184750453f87963a243d387a31dae16bc33f86ab1db90f2e7448e8307be0f2c002868d0a7e23fc8b7804b1c2a088c73681cb256914fe002804b1c2a088c26dd4471cd90f7e0018e868797000c74382cb807e01ac1e596a88447077c27d84ff0b6e4a9403b91a9057a47441d383c7099500160018e872c6e3a341b187a70f4a1e8c0b280050b5e159433f85850d563bb2030d1c52f6d00160b2800500c2242c2c28e8e80c339b40e580f31c29001674280050ada012c74885910ba2418c34597ab1d2d001602581df120246ac74794511c6200cca2d8401034e1ac474b400384461e9c3d180050006169433f86a71d2d000e0028e8505961024205800303be0184a2886a31c7d018674282cb08123a3a001c0030862069c76f806107bd0b2e746800308620b2c0d380050716012c0ef830f06061e8c1ef8061014608ac26d803f2bd1136e74783e90d2635a21efc7a7061e0c243d1867f0d0a16c412742cb9d1a0014165868b009601841ef8e4080c3077c4228e311cda01840e580e11c290f7e2208d6b00c90b2e0028e8500c2000c26d86bd0d160ddc02581df0f4a3a3c7468e410ae21d441ef8845111a1d6c73692210396) (ReplayFast.packedGroup 6 0x194487d9103076a03cc79d45a3806a16ec085836306c22b1c08889f10646053c07880ed07d2088c53b4133a826455c9c540358022006401a8133011e042c563811113e20c8c3708a8d01da053c52784ef0a2e2aac57b879b05462b6c2b88b5315e115c61b1802300320d9c26987592e390a8e295847f28de5cf2099cb09006a023453b809302160d8419186e1151a2b1c26f836b01e62aac37591010f0a441201ac13312e20a8c0858ac7022227c419186e1006a04cc4b885710a2e05242d1855b0a9a1dfcaab8b270c911dfe546855b0a9a0d844b586511df23d6c79d840b07ba3d2a2b8c10b158e04444f883230dc22a3401a813312e2156c2a68361029e030407885a30ae219345af45a382162b1c08889f106461b8454684df14ee0dac2d146e18a2a030c0a745a3958e04444f8813312e20b7c01a83611e4d00d601a8ac68b430c54a884035826625c4151813702160d8c1b0811113e230345ad8d65022227c4099897105461dfc5aa82d91432293c1978137181a2d6c578832302160784152830b006a125c3b189351112575c4cb80c1230500d6085811113e20c8c4b88b5503c20a940ed82a307ba0b641d4813700560d8c00c836123823bfc730901d202e3fd480c8fed00fe1b842d185a100692d561918137021600641b082a104ca2d548e09006981b1dfc08889f10646042c1b1836109be29dc16f858d05421e141328b5521b11dfe08889f1026e042c1b18361181a137c53b877f05be1632606c3230ab615342af8b5b09b21bf428b89e91876053c2978571018603043f7864d27a52d6e011801909a617bc16f8b5a8547042c2a683630abe0d840498a77158e0f9c1f5811108ea11e42f789f1064630ec37e8c0c826707142aa854d06c60d84099809314ee0f9c1f584790be62b1c08889f1012629dc23c847502160c8c56382a3187630362ad854d06c21924165913b092e4422151c55b0a9a1e0437b8649059643a2099c10b06c60d8409982a3181a01f453b8d6587d211d423c8d651ad7145c0788d698656053a6b2c54d0ab6192416587f1228530361518133038a3cb426f836306c20fa423a8479181a042c17483231877145c078814e981b156c2a6864905963d6a151c133054615340e285550bee0f742f98f2506c21ab4bb78b5f151930261a3919696bf3c6478a84091e3d0a8e09b82a32d7a0c8c085854d0abe1bf428b89e9029e14640608a4f0666265c5aed70102a92d6618c951085470a8c584c9f102222b1a151caf1038a042c2a680110546099419182a5149e0644a3d80c11392053c1988ac70a0a145c5848af685470714085854d00222d6419082e703220a8a5acc1c505ce042c1b082a121062d5609b8019158e125c8e0901282670714085854d00460064008836116b21dfc3c58b55026e01f453b84d307ba2b1c08889f106460a8c150819104ca53a40608133151a3d94803840b20152d563c5877f06c23cbc5aa8f2696b30d845ac8f391e5a1e0c5aa8f5c96b3008c00c813700fa29dc2698ac7022227c45ac8b5b825e403a5acc02300321e2416d813320552d5624b8ac696a7581ca364b5188f20fa25a7c513243d2d2619282a0968f09941a295b296535ccc1da83bb21a12c9e23c857096131b749a8412784ba1c640934aff86ca0d8432380c523452a4618e918526d528364e49177143127a63d0851722f5271e8878497028a3f9a4c1c6dd0dbe27a24b6c3192ac925ae57b8625132d25a622c88dc92cf17a435e495f8c4a443a4adc5370a3a29fa4acd74f28fd24e60ec81c0926f0cd4a39492791d2459c9b5491d82f606a4106490f868a55ba47fc4cd11bf046429e489b89ea48449078a0d22ee27020a6c14d0a2e29820a6c51511be293c44d8a550f521e6c282855b0a9a0d8451986490c36442489e87ed0fe2172c523851b0a66239c47491672446290423f849710c63f84203814d1f05237e527889b14aa119c28a8a329137293c0498a2f0a2e14545198479113622f622c8a3a913729845208093145e15341b1855f06c20f942f48a590dfa5b8a44cc54d0abe46b43dd83250e05204e1b28361278d1fd698c89d48e47078c0c94657862e5442222ca9b270e26a2218c431152218944cd44318c3618744c1438f88624292049c3610e46195c2228093071e079486a83ab21c51c9e519836b14811c8e1b1836121ee1114049865722260edc393465781e6024a24ac3452c65111604983a900320044047438f871e43fc1d69126871f0ec41d5910681270d841b180932e2e1fd41c78445092917fe84d83af2149129e95d849a888b15341b0836301265c5c2aa83a908891256049836306c243741d790d4888b17c43c39770871f1accbb840938fea024c22286b3071d11161b083632ee10fe6297850286f300e41bc438f86c60d84b8c4093875215541b1836101265c6c44d8f4e8597156c2aa854d0abe2b9c546861b15ed024e1b18f4101260b2c1c68a9e85970d841b197711eaa226424b83a90a9a15541b083632e363d3c2f880931e820e343fa84550eda3d5c25484a71556481cad888ea812722641b08363075215542a6971b1e823d547a785730be2024c56d8abf091e0b2c551851d071e1f1456d850712b61d6c3fa845506c20d8cb8d8f4f1c3a0d5cbb89769240e1f847ab88e711d2291c57186bf0e46218c8b383190bfe))))) (q (q (q (ReplayFast.packedGroup 6 0x1e8c1bb917b0a5e1d4455c8aa306662744b2847518f460ddc8bd85190542116429c88e7131a267c8b1875086ef26dc27785210032007c9e080df0a9a157c37e82a10d160d8c1b0814911362ae45598a9f137a1b741989111224a3e1c4e88fbd06ee14e250cc3a9151926de4db82a10a420ccc55c89d58a6e274618c92088b470d1c2d149b78f46226c8bd87d3133f116428e82a10a72239c47991631112263419996cf241e03344ea93692bae268a4c6c459063214744c1c9650a71226e22c851d0542226c58696cf0a72033406b88e913a2459c33c938726d2267a44dc4ef08b21474150853911ce23a48b19167136e51b4ab1898d1136260a4dbc36306ce0cccb9e947902aa2b8c515811928a92636a3693871319259619992088853116429c42a188520a8423c8a190f4628ec4b28a2f012626dc4be8a610fc62d4429784d4936f286415084790852259451d851d15ee28bc04984dd242614d4ba28a0088530a8423c92ef0126283426b42a1885229844b282a1147628643d1897d92ca147429988e722c61c1451988dd12fa5d849078a0122ee26da214c965054228643f1842916a213bc297921f09b110a61b18361012628bc21483e692cb142c2848a610e3e28ca150ca1916520a840498a2f164e0ba487142a194322bf45948af713ba15340088b5109de14bc26e8b2712ca064c81e816f054225f25a8ca3b0a3a28649e089b714ee483a594ca0d148e29044ee8023003200440978117022204847df4afd9476286453089dd0a3a14cc474916726d6290257bc9dd1476147450c87e50fc6296453086df0a160c743d78945119a481c5204af1a62e23a2573c63b27a52b1e285850915292aae088977894ef46f429a4a4f8a2a45ea50cc705117b22f4519493392661d8a4cbc63d2711204e31d93888e370ca431e87bc85430ca499440358e36204c9ed832b0a2e00d450c8c3b029e03b415089970f063f324cbc36306c2024c1f38a7685431c6c28b832b029e038c61d899710260044011801f00320a8438295d1006a0d8c5558a4f05d22c9c53b84571fbd293e7ed8fd908823e2a50cc9970022008c08b49c985d251c24cbca4f1026272438d82a127a618f44cb89f1862e504a4e4c2a10e36557c0088023003e006438295d110262b1c2868af127b61b4c01a836306c2220444188c710562014250813f06d601ec53b847907d225c62dd876290271c6c4f48519054200d41b187e70fc6293c5788afd066a204c4f8887f1106458c8ad89c910561f2c9b6871314320b64555897102ae112c221813f214601f423c8a7693e31c6c4f488130542293c3f18afd066a0cac28b855b0aaa15342af834f062e53e4060863d2b3e1f0a4e4c51922b64db43898a1904ca2aac97a85d106862722409c2a10e36293c3f18afd066a1f9c28c89f1062a58fc555887f0ba2458c8ad89c90f9605540ab811f0caa033450c93dd06860ba4120471f88ee144c409471b8e3e25c457b8a4f06321c6c578833315ce0a8401a836306c22b6c53b84790bd2589c1f44adb80fa04fa38dcac70e362bda38fc2a10e3e2c9c53b8a8d89be024a38fc71f13e20a8416f85eb151a29dc56d807b149e0ccc57b8319006a2bae09f8ae79056220c1a74adb86c60d842c6cb290b1a3cb2546c36306c202345a84a0d86c6008c00c83670fca484c2978737025a13424b5d73d02425752454c117029d1dfe0fa875981ae4e52382c36506c21454382471f95ee293c18c94131102459c9b58ac68e0b11dc2b1c0c308650a86150856315ee0c645274563949e27a43d082a105e22bac2ad85550a9a008c00c80110abe007c18a831713e253e457f95d1158e158c57e870515b625ac4a98aab1076483c93d8a0c8e0b0a841758aeb2aee51d450c883b22ee254cab389c88ac714bc3ac8aaa8597116c9c042a1949e1c7c15082cb13e2576c57e877f15d50b2e15082730656145c57580350ab6153401180190022007c08b86e1029e574406089970c9a187c7e942a1854209cc57b80350ab6153401180110abe2b1c38286e90ac6192416581171fc9158e2ad854d004600441b283610a2a030c21c864b022e53a2150caf70e3e2bac1b2836105424e645468515018610e430794ff158d0a8656389f1128e22245278af712da286413282db1282232449d915b15d60a8445482db00322d1c92287a30ac6006400f852f2e150a8657b850f064600d42ad854d0dc20a8432482cb0da63f9c9ec87ed0ef6172c56d471f949e2bc45738af70dd61c7a584c88928252b9e57589e9282621fc8ad896b2a222b6a4b5c52f11532bf4b0c8aaa8eff454455545a38cf2095201ac5a30a2e2bdc563803515e21c6e527831928da1bae8ab9412806b293c2d18ac7022227c4191851715ee1e6c27a84ef2b9e00d42dd836306c21bac555871b08f20f94269875985462b6a38dc3190216156c2aa854d0abe2b9c9cc893b128e456c444896d14320b6c132829d04ca157c2a685550ab62b9c00c8011003e2aacb0c8afd0e72243c40f83451f3206a410697750fbd1bae2d1851715ee0c6455585a309ea13bcae783f30a2a29dc3758ac706d604444f8851715ee141401a85bb0aaa0064008801f029214ac3ac820f0efe183c38d8fa312e206fc4e4808f01be035c7d3477f8f36104445488af10c6250c98847598ab615341b1836112d6) (ReplayFast.packedGroup 6 0x2c4456b946d16292c0eb898a6714aa523c51d49cd806a5c4c29089cd1c1e2c0a708c9650a6d27362909713139a383e19989d4939b5c4c58a948f157126f629089cd137a00ba3fac7f5157138361b1936d0e1223fa6c5ca6d2df9270656b9319138129b623a8430806f156c2a6865104e20d8c5368adf006e3b2a565c36306c22b2a6c1ca5514ce197c51d49bda2b6275c4de93a4955f4d9498c8aae9ae3147c9b24d6f867e5e0a6b2cfaf2d0e432a606c0c104492ca623c8b2896bf047c3cc4b5b8da61d8a5aac6dd2e812d4e1a0947496a3142cba04a9f86c6008c00c812d099a14c2534ca9f206d26064c08a69270e29e2594c5e90d752c9e2aa854d283a17c2586c0cd2e1d2bde10990ae95cb091415c4adf94d226043128a789007200c3d84a05861e28120d1c3b1077a3cca030c1a300c23b342258e44834709c41b18ebf03463ada565ce1b1d6e38641dc8ea4937b198432f89bc958f143c23f811126ed09c61388034956745ec181830f0006089254fd06b0392422a393c727145d29fe4d18a7f08c629b24d1c45908ba29a2138c271134619541a096fd26792a4e2698370949f145c45449dd8a420d8c1b083e509a62784572453f9ef207247b8427184e20a8429f8a6693a327c44d4453f84e2274415089a31536277435382a1149e29f4593853e949f0d8c1b08463215a42641d690a28a7f14241b1836506c20d9c52783e506a6221c466853f0a6e134c28c96f2949f00640088a7d08c6023c4e149dd84e20a844d18a9b13ba116455d49dda166274629082710542268c4ee8a670d561a944e884550caa293c47988890666299c9e991e513bd293e22a853893bb268c13886ab0d4a274422a86552e6d27469e98ac693471c14138491d9e7a24747a24563819a457a26dd18f274909c626d827108aa10c226dc03509b609c2218c36506c2158a138c9dd2b2627444d182710caa0d941b084310a2a030c21c49c7a1e243bc3ae90f288634f4c01a801f0f4610c454f93d3003e15342af83610dfa45244e38a07159527464e895929347564c4d1801f0069268eac982710ab6153432687a313ba2a4c527491d875a3d7a218c4311606268c30f8a9484e32474ac98035003e1e8c4ee855b0aaa1a0c1a38271153f2a4c8bd4271864e156c2a685150a2e1924138491dab2600d400f89dd123a2a4e29784d8944303040a7491d8ab61554ac98683123a0c9c3d1854d06ce27a432493d723112846290853484e3080418885550a9a008c00c80110abe08ac11380e5049e3e640d4817b04e1281ebab853a940b000c1134a0186824cf24f9c36306c2441488b83ad225d27ae192937c93c7123c42849dd8ab615544ee867e93bf2984b908b1493bb42f44e8c035003e1f4c4f487f0923b0d941b08515019610ca2b1c5150ac5226e18c93988b9728144b68a78803f006401185cb025a2c3400f82a11526148444d8a2113e62744bbc489b8a42226c51d8a11140211844ee489b8a42280444d916313c6281c43f83152ac9226e23093ed1401172e00f82a1068a1ce42e582570fb2195444d891c93bb20dc8b1882b11ce04ec29a810b0a120cac3708a3293a30444565489b913629544f985a115bd226e44d89dd13d6278c551973c9137008c00c812f1136291c090901520521e0c9ed489b86660c541a6887f110a458c48b853d1136118434d860f27a5256e16e93c28b97007c15087e10b96247648e895b1605247648e8319063a277248ec521123a136c54f978d13a228ca48ec36506c2030c28a84390866183c22a94568b971f8439c8345003e0a843d1852f0b96134c3ef8785149e2b1c2ad855500320044290868309b611ec29b88e922ce24744e1808f01ce5aaa48ec9df14f24dac537401f86460a84011801915661f8457b87a30ab615542a680230032004400f83450e720b6c5a391e704ca04bc2e5877b053e3e6448e881e95ef04b45868a9295672bdc16d801900462aca57bc02300322bdc1a28ab3825a2acc586c36306ce14bc39b84d095fb142cbb04a11823e04845084af78046006412b812f168e2ace15095db152714845498ab322ca2802559cab314aa28844b68b029567118451d8a0712da2ae2549c521153e2a4c4adca611572256c551d1bd28ed2a4e285853911ce458c500d21115260ccc5004a9f94aa2b7c581850b13c12a4e908947514212a362858a8786321c1a1c9c32707252a0e9b589dc93870d8c1b089c31e920eb4539c3b51e6928363f0946893870d8c1b090f50e3a44524cfca7314de141c4f04377915e23b2150c70506ee28344cf832b158e0a824cfc7050f46267c8bd89e90a0a0a8615085210666270c44d8f10933f1c14150899f14fe226c28483331e2129de0b78026933f146438283770fca0a844cf86d327b6270e56382a113a2116415083770fca278457196cf0a72033406b88e711d2270c8b191670cf24da4a3c938724aa2ea24f0ca772e7927461998ac7150e26de0908f10933f1c144cf8a872e7a20d44639167136e557c4f08a830222141c9ec49b7958e558c54a499f8a3213bc28484590a721424011801111ce23a48b188ab22ce558c4ad955f27a6045c307814f131b028c9fc495bae7a2b8a1bbc3770fc627a4297875091370484551475189b242f21bbc70505422b1c1bb8a93152a2a0ca368945119a256a1bbcac70542)) (q (ReplayFast.packedGroup 6 0x260600894de92fb0044a71409580220252164c0110591255e0089480927f0044a1242b380220aca484c01128c918b6008862c91ff0044a5148bf8022524245ec01127d5200e008949c8feb0044a03477380224fda3abc01128151c9e00893f48e4700449b1471f80224b6a382c011258d172e008923e8ae3004491b4565802247fa2afc0110ac9009600880248ab714bc39b87d680cb0ec449f80648aab15547dc84412239155621f84431f69153616d91e689f700fc39144b58a16147c401446b81da053a222c50f26ed012e0258e86881f1ab4325440d800639aa1b9d67511010d9eb68888086cb03b4112404b9cda3a247478e9100963a121b1c0031cda39ac0e38e1486c30c2c180829c842f05bc10b40b7802202dcb7840bb802202ec48442a180221614a124271805a0dcc03f4241801a498a0a6c011206a52f2049c093029a3e042048f7e829b103420790fe812744a47c1840b2211018698c915d241d00de18a9750806b05742bb803926e1008ea34877b230d007e3f395468033142c4ea4011806a007c150801900225c4c290853711e6222451d8abb0ab62ae200cc011147600d400f85210e3e5bf444c4011803e00d415083630a3a00dc22a847908ee5bf429a88e711d2458c8ad88ab003201840118a7d26da27a438480110a62137c47f40239432004600c8037003e008c008832b2abe045c61d4061806a5bf422a92ef0e4e28cc50c83f30822183c9c44019806a007c01b847701e2147400c8061096a4bbc27a8ab32db901860498019006a007c150851d006e11dcb7e845508f214d4479888911d2459c473915b01e203ac18c80610f622acc307814b04e208ac4e0814d06ca0c2c183896d26d64c6426f89b113560b6c97a4093803200d400f82a10a3a00dc23b96fd08aa11e429a88e722b6458c1b1836714c22c5453c936d01261c242e584d6803300d400f82a10a3a00dc23b96fd08aa11e429a88e722b60d8c1b084fb096a00645698b15152a1fd453c89df06d6024c50c93df2ec2112c51590fd06861e241204019806a007c28e803708ee5bf422a853511d213ec25a84ef11e622248b388e722b6006407880eb0aaa008c00883192ac61ec4369860f00c208a4138832712da05340a7822b2632045c1438293060e26c499892dd2b1d09c61388431a3120d5e17e91ba80c300d415096fd0a3a14d44749167063223cc444963f088900de218801f006e13ec01a8357096a1474b8982a10a6e23a48b388e722b60d8c1b0853108d60534b9b931926da1c2403087f527be5d842a6844b14561fac87a91cb152622fc4c04061803e00d415085312e2609c418c87b10c1e1ae435b87eb00c22a4c0498a9f15be472c4dc44b5806a1474b89853711d2459c382855e86af00d400f851d05420d8c1ab83610e3e5bf425a89571482299c51988bd0f3a0fcc29d88e722c65cdc332866906825124788811d02360344431844b0ead15361388363222e112c89944b58a9a042c00f8035006e13bc38f851d2dfa14dc150832b0a6211ac0a69737029e038c07685711f6e3bf425a81371f2115c61b1844b22263cfc25a8137203d153600f80350e3e1474b7e853711ce456c150857115360cd43e5846b0a9915c601a801f0e3e5bf428e84590a7205342b897208eaf12049b990f48ae311642a6c51d0a7223ac4158363027e01ec9ef80cd089603d40a08fdc829b23cc44488e722c6007c01a82a104e24f7c9079761019a275c516834304aa08044e84037806e141427a80350a3a007c150836306ce27a4382814d0a6e239c47488f322c6459c444855f08d6153426f84d70ae2172e46f84d08ae31cfc3b7877313e6172a2a6c01f006a00dc27a89e90e0a0534150851d0a0a14dc47491670abe05142a6455f9482298445e897d1505153601a851d0a6e23a48b388e722b609c4235854d274a44cc56b806113b9156e19a91e48a9b00d428e836306c24f7c22584491fba445c75a90f51ae61fac248857113c22afa235c45906664f7c54d837188864cf20a6c035054214141388363029a0d941b887eb225a448421f913e86cb024c28e836714fa268c4cf948d0a7101863c287ea806f007c138855b0a9a0d8c1b089e90e0a45ec03080e701c62acc5658651006e1ae435b83e70f0a1d5a030c27100c1007e23583650ab615342af8035003e28644c387f10dfa266c52a8a59145e298453686dd0c925d8c519499b8a0e0cccbb08a8d1e2228ac090921315c5261e01a8365003e008c00c89e90a5e04bc26c8987148e04847ff4987806a11ac28389e90a322266b93853688d70d945208035003e0ccc50c8a6f1b163c44546812115a62afc29789e886cb00d41b28a4114ce141c28f853711ce456c6c193a486cb27343d0803500460044290832b0a2e11ac1b293df2ec214dc51688f3111227c455d89a901ae03044eb814f22ee045a235c51706560d8c1b085071b165bf45378431012603cc593822286cb0cd44e689e9006a1484a3f88e711e6458c8ad888926da1c245578531137a383444c836515fe575c4cd9619130d0d9628b84df0f420d94258803514fe11ec1958517164e156c2a680230032004485987890ef61f0c32680c10402053c112811702f63fac04789c308d5226628b832b0ab6153453684d30fde22649ed864d2d7a566c06091da939b00d44e68b0295af) (q (ReplayFast.packedGroup 6 0x145c0a780ed03d616ec512831712f2264c52e8988944b0ccc1a7887f1106458c402876315da51e45124b05823e568a567d4492bfa4e92561c979261a2692556d3a5152d295e8b393ac941319e412849e594ae2ab402d89e5133a0c5c1998aed0a422824585850b28262b2c440811f22ce2894ab182d91a11282618b833302ce30ec19585170f86183ca098acb10fe220408f916322b628940ab82d9068a0d0c4fa8b0f139e1e749d281f5046e09dc83b49e594ae0ccc50489e4942b14844fbc50b0a6d27960078021022e016c55682e314ae2c146848a1513ee5b4c4f28ac30a165bb4ba549f793ee04445674b0582ce05949ed8c3b0656145c3e18345029e1fbc07686ad03d528566848fd49413295c02d816b02ca0b6419182a502162c144bc8a1514120c5c709c5211ad325944f94b05823e53dc1a94a5d8a0e5d8252bcaad00b6292c2908a57160a297428597610a6e27f447482d922ce222c4ed4b0594ae059c007802118760cb451e85072ec250644fe82d9068a0d0c4ed811714c626d43728111267a08dc7e54aad80b60b745568ab193fa292c290921122c6239c29089f314792ab602d82df14d60b744f68aa70a42504c44388cd13e62822553c05b05be29ac16e89ed14eb559443f916328f129ae18a831712e927b64f68a1506660c5408f8acb0a562a9a50ec51f0f95272e3af933906a525fe1a28343129f298c3e6c9b500c228da3a7c1470621016e4e5874f0f9a4204aba81c50aae153c04680ed01e6039c2f8816702ca41ac8438f732bde3ea404886a100b6423a3e6d081011a25fa3a7c9cb210201ecaba874f12f626743e687090b76287408f812112f2263c3a589a5129e521250ec33314391f3619987cd143b04f4413916302aa14ac4c247cd82ce046408f82d312f11d3e3a787cd0232420400b807b02ce00840b5812f025a287416784bb21112876196831729ea0d2a507c87f2bad1f363a781192102005c073807b02ce05a4010816b025e04b47fb89b50f9a0b3c1a28a6329ce58323e6c7090e962874531474f8e9e0ea47fc811f1ff2059c1698557002e048450791d127fd1d8628b8d688e9f420407395750b76059c0b4816b0e121d847fb82cd0e9e1d2c1968a6b14ea2c3c4e787cd156129d618b8a0394060d3a535c70914c626d450ec7cd146d1d863848761143a27f23b0c761144a287608f8ff88ec30c5c3b08b091269280e99c8760939755d42f790950eda17ac8408017004203cc501812d2aea42543b685eb0bde420407980e702ce05a40b58ff7059e0d1450e8b05139601845564a1da10e287453a846114d52876234845f154d280e0b382d31c1a28745018a1508d2421a50ec16705a6383450e4a4f801e00845274e0da1263fe4155906a881f1a8482243638caa3592025c5570a9e17dc2f987a10aba059c0b28e6b06c63a5c94983d11b061a9c207804a9b17059c0b28e8d1cd607247364d83801e005c23c808e9a13342458589f70dca2b3a684cd0913ca1b744fa4d0b82ca412a0e3d0371e26071c8354d098dbe1ba45664cf5a632453449749af865e0cc44d74cdf84ba4662637c335152130ee3d0832b23151d3e2ab81670ac205ac16682d3068a1d3a608c53d15f12eb643f84e123392c9e3f791ac962b1484296852b1b9d1836786835289e718a427987dd09de13e48d683010c1913ce17e8307235a13cc3064b11930e47aa581c74714fd2a0e1a1820104aa0c9c188826b04da1c8c5414aff88b64cb2571c6790fbd2b7e0d491e695af095449f824e95a71cfcb554acba87e055255fc79b0a1e214255cc2092e991fee67a8ccd1a0233ac28e89f30ff6342418c89648ff733346808ceb0a3a27cc479888911ce458c55c832b241e3044a098317175a462432387fb19bd2aee0db825295732ae468085090186337a55ccd010a4203045d680c319be2ae429c845919d52ae6666831712c92ace28695c0955f4594907486f8af621ba54fc51b13e52a6e372849c952b006c00a89dc94b31d1c3a0855e943f0c649a54a1ba7b208bca3a4983a57612723fdc60f1a021424675851d08b20fcc29c88e711d2458c45593f9082200cc4c18317175a1fec9078c109307142428e845913051fee307851d0a7223a48b3967d1a12239c8b18a1f1436083c3218a59152a0d1c685879d289214f406a8863012203ec3fd4a95a3760334b674a5984020cac28e853911e6222450e86552e42342c1a38a5913552a0e1008a82952708048dd8a83849e4624150822494ff14bc3eb4a7d8a2e4f4c9ed8a332d7129e617b947494df0ccc536d5d502a9299e1c6902094c35a7c9074a59a86231bc52ac3152825291e0909596845f232441b4221a3da08bc1f2421d843a08841884a4188b623ba408c0911022481251dc55105b609942a9854711fd28ce194966b2bee46b4318855e945f16b48d686030ac928b603883a09457180c2d7855e943310d4924903c93e7141c29b49e98bd61aea063c37d018e10ca4f0c47f0a3612aa4efc52120650116022842f0712161c3e140998c0a02641ff4011802245aa146c0110519277600896f693af0044a9c49d1802253424e6c0112df5270e00896c493830044a7849bd80225b5a4dcc0112a31087e008821e93630044af149ab802252f24d4c01129d9268e0088f60933f0044a82499b8022556a4c3c0112975) (ReplayFast.packedGroup 6 0x7141e882e712c20d943f287e7155a264c9c38459156925be02d81c507a20b9c4b0878705c2059c0b4816506425a3c112436580b625841e881c505ce1e1c170816702d20594838896f06420d924b7c96f12c20f4402d81c505ce1e1c4fe8e1102ce25cc4cc8979033241d4331898492df05ac4b083d100b60714173877d02ca0b8471b82fd054a042c3c389fd1c2225bc0b3907100f62ac4728c31715d5390e02d816702ca42fc82181c920e538de02d896107a2071417387871b160b840078169002e00744de4e1182ce094c02d816702ca039c83849fd9c86593c1e8805b038a27f417043d182ce016c0b28a6912c20f44410c78521110f4602d81c51c6e059c0b28a690aae153c2fb83d107b60ea44b085f30d4e1acc3569037211a421c8479083210a10fc4104af38cda1dfa544c05b02ce0594856903d039241b2518c05b02ce05947e08fc903923f424fec00f02d2005c00e87a3068e26f24b0c05b13fa42544b089b58f1642f24b0c05b02ce0594acc89fd038a155c2a785f707c642f202dc9611462016a4d7c5ed282125be4d789b492c70ccc1a08a6292c3258c4b7841b0a4238440b48165062e263c4b0499395e6264c3128a889c9f0c5cb044e4d955e4832228c4610cc6035c22896ce9c9748448b2914a9c9343bc83e81c920ad391e18f93870c4a4942722c61d22d1390e2ae85570d0539063d18345231538fe2ab8017074e0f141e793e12de938e68ad91630a5a38e40aa4e3d8a1646e49b54e3b8642207a71cd34f290938de0b38165038d38d618c96089c672cf43cc8b2c8f87144c3e14e318d76180c35e4e2f8bd60b1e0f7803f03d10b0616382c10621208e02c8091104538b613593aa9043102482f868f104138ae02083d91f3d20fe2d2883e975b1ccc13682d089db14441f984ec96df1e44bb4879696d70cacb9248498af615e43dd42b5807e3e7a084c2bb056a042206cc23701b221249784b69863e5b543d84b618666575c5d69348965f147cafc4b219f1a10d258cc3432802080412781b315060d0c3d287a323761e9c100824f0ae2281431c919495270d0c100824f03661e841948a932c4a1c8a549c3290f420d0c10091e915252a3e29787370fc20d1c3ed441bae6a2a3c28383330656389c58c841b2b762da4aeb8887119a51dc5b0441b8666141c547832b1c4e2c6420d86e10a424b24590860f0c761ed45b495d710fe458c9089475165e2d949098b6f268e2d8220dc4550a76106caeb4b218a0e14140618b61151e0cac8d68e2716320c5c370810b066638ac5b48a970fce2dbc5b5930d00c22cbc5908aeb28260d0c12f807b10fe593412280f49c571184714d03d15ef2bdc7ba4e27819653a4712c647230e388e96482289c4318ec70fc4772edd38761a295e093630b6c4d8421d80060872063c515018d2c1619c8b048e3b0edc38e44f38fc613ca5a3c6a12d592b8e1a38ae2952b003454a457785b62d1a0bcc57702f1267e183899e8847000c7cd40998846026227dc57f09f528161818a049217059c4854e1b8c6652e213bc31b04ed38663d0954c9c2f0d0cb5748ff868623fa478c52911e1385619396908eab0d1c3aa49b1868626c2685c331279108b6829822c98770c6cb394c0d862a50125b6c3392cf12c3e2bc966c93370b6c4cd499f861e267a57cc52f23e62ae452c4adf8a5e29643ed4ac384da1b42553d68d10fd2a5e3f19546951f142c2838b6c91eb0804b384451866213842728451260e22ec17788f494d7059cb5045d18ba2239a527c3290c8e4c92525c0c5287928de3d09668946305a40b2898e933b0d1c188498f864e303212fc25f282526264bd8989066626940b38169131e2674561834304a2093c32a8562931f28c44c7852d02ce05ac51b9609159625e408c873f13c928deb6f955f14d528c6a8895b92dbe29acaaf899c945314ac5654a098cc6432a4fec1671a1641e40e490c293eb1a1c9d3498982ce05a44c449ed852e0b8a4f2c34305ad26d64fe83371369273e3528252937757cc9d24989868e28224aec50b136d019622080648dff0b6456f4363a2ba583212fc87f22c6456c567415b8632504a099d1a72ca101a654882f32331016e0b3816500b62794369806905be0b743c0878303d603b4099815b04be0ccc535834f1102459c5858aa71451097e0108017025a27f408f8ffe82b727b452541338656293a034c9e500b6153c2b081330dfe0b8c61d83450686253c0ad8af900d25d7a0adc13313ca153c2b086ff00b60b8c61d832d068a0d0c4a78a6b069e21fc8ad916311020aa40b3815b02ca148429e815700b20d8c4ce895d13ea2c3c4e7951102361e749b687cb2cea033c2cc823704be1ca4818892302e21fda1b1c13313ca153c2b086ff00b60cac1718c3b065a0d141a1894f14d60d3c43f91630a42055c0668887119a220c402915b0da60a441b186e102160d3c441880502ce0594575965d0ec50d8e3698167152e26ec55693650caa0d8cba88763151e1ed4b6042918a1214da099c9e500b60b6414b82910dc204cc4fe8a4b1462047c19c850913be116451b413380b6279414882970dc20b64369800f002e008400e89892dbe38544c98af30266574270ac333069e21fc440916322ce2c2c5148d098a424842585c50b2ac5289650a89a09313016c4f28291052e0b64369816702ca)))) (q (q (ReplayFast.packedGroup 6 0x15dc5154a1186660c645148aa893f30d6c1ae851d0899269eb4b93868d9b21942b486cd162526461af835d0a4235ca366ca3115f515a62b486cd0fc22a641958ad515f614841ac835f0a0e27cc47488c70936232e08586e08d9b15a428b89eb0d9a2bec54c89f915aa141ca3489a7063629943838afa8d9b4f6c369856906b20d7c36688cb15b22af45428507093251a446789cd1321232e9ed93d30656145c4f587a1154214bc022842f083e1d8424591e28d9b28fc4658a89147e4f6c369835906be126446288b50d9a156c51c8655149a147458846cda7b61b4c1af8359147e126446388e915b21b3450848cb8ad2232c56e8ae71509232e19593db27a6145c5508045152e294a366c461147115a653d85690fc22bec583846715aa14241ac835f06ba1b34208860f16d61b4c24c92bb0a751b3645586cc8ad329ec200832b0a2e4f4c9ed860f0da6077c56f856915422b642908ab48ad3100456f835906be0d7457d8ad5160e1264233856911952a86377858106b20d6c2ad894f21ee29648684a7b88020d641af835d271255740b587e70c1e011456f86d31542126446588af082229ec56c8b2f15f52a8655e8b2f15a929ee22a846308b22a845978a7b09a64fa2597c6750ab52c461ad835d08c2113257cc51f117128c62908a3095db23ac29d4ae989362b12515ca2b13dd2b7e5668ac50a1a2a2a566c5070a122a02518c35d06be1e6c285885111d227da515c50f146122e61af835d0a6e28ac47382f110c5222e23088b88267142c099888a956b0d641af835d1d6235ca515c35f06ba485417b8d7290cb21945154ab186561b82515ca2b147d2ab633c96529527586457440458656145c02287610092518c1c4858316d529663c187890f7d264e16d899293870d7c1ae8d72937329344e18aee91b3044452c486586be0d745158527024226e446c88d5107a055417b88651513141c5264a83918e127a53ed3a508865122535d303270d298eb7f849e94b31b9424f4a3daafa17c251dc50f143d22e6294835b06ba22e2519c5b3054d28c61ac835f26d61ba49144a2f8c1e1b4c5b54a2b8a4e26e4900973c944b044457549db81ae276a4fec65f2bf1276e1ad835d0a5647240ab49d78c1e2daa4e6c88913e122e6b0c865f1171270e1ac835f0dba143c914946c93730d7c1ad81210955127e24f84e3094126c619286f72aa526ae0a09681022d26960bf85e103e12686132935f054a0b6493e499b8352097a4ccc999221a0ebc891499987760ed487e499384ca2d224c4c20107a254ec7f749878c7a1f8c9e94445a6d611144a284e7119a27ca4c2d65f196e37843748e0692ff030c19585170c7656ec710935b086e47dc27e93e1078613424b9d1eb12e5028610380a092f7011cb104979a2b658624bad1a116d525ce53f813092df1b4427884fd086e49b2007c00f1525258e0078ade92c3003c57c4957801e2c424a7c00f145523fe0078a5891c3003c51748bf801e28ca45ec00f14f9200e0078a828feb003c51d40bb801e02ea05bc00f016d0536007814c8023003c008428d801e0a323e6c00f13ad1dce00789cc8eaf003c4e14727801e26e2391c00f1c31087e007821e8e0b003c4d8462d801e26aa2b2c00f1335158600789868593003c164455f801e255a2aec00f0c59155e00788fe8a9f003c45f43d1801e22f21b2c00f100505ae00787f482d3003c3b94167801e1d5a0b2c00f0e4d0516007872280bf003c382405b801e2382025c00f0ac90096007855e8043003c012401d843a064200bc05f2515003e1e8805b038a2584010878705d20c8c010896107a21e1c02d81c50aae50cc0b2816905d245540258145001e005c00e89bd103e1fac5b586d302ce0d4c4bf4167804225841e887870b76220c4438805119a1d8c5768acd015b14844f9402180b605940b3907101da05ac056814512c200843f887ef06563902010c00f028a0f444b0802105b60d943f6853f822e1d821b2c96107a21dc402d8d8b028a15742ab834514d614bc93487de82d70f444b0816b06ca1f944b187e7028a0b6c0b28169131e016c0e2816502ce41c46c1855d0aae153c2b0897529f225ec4d089a5062a5024597860f2a5d0d9602d816502ce41c41e881c505d203b41b2853f06a625ea29fc3d100b60714174816502ce41c407683650aba153c2b0855729f201ec44188871056233409f810b0a7e0c94512453f87a2016c0e282e9028a25840b4881f0ec21faa1b2c16902ca46020b5c05b038a05940b39071015a01ec6c5814507a225840078169002e00740b582e901da0c8c4de881f065a1fac3b0810b06ca3944531436580f639443e6416b92c21f94056894f041e0d4c43f915b07a225843f2805b02ca059c838816b05fa071407687e7028a0b6c3c48d830aba153c0078021022e1b8432883890d6e19540498aac82d70f4402d816712c21f940a282db0ee2362c0b582d7231604640a18a3106ca0d4c43f91632c1a30421b2c9db022228f2056c05b02ca059c838814502d20d0c056414587a2016c0e282e10646005c02d816512c20f440e282e70f0e059c83880ed1b16462c0b5877d05c20a9407383651b062a24007808f12de1f943b88789004205140968ab106920d4c129898910fe220432a86a322b6459c7218973086e38fc94d8027042614fa4b9c96f00b6) (q (ReplayFast.packedGroup 6 0x182404e4e798d56484a73bc12b0252008273acdb3192611146cb4e73845208ac0ea921693fb27f46408d5f0dd235024fed24f19061b7463c48bf888614e239dc31513f91cc628b873b0e6222fa738c327062254cc10086889cdf13c47e34e6d86165282735c26505ad19163228633004939a61fd84389ccf1bdc8c34e65886651ac21b4e638dba127272fd53113a129ce001957093333d2438e8a7321e922a66428d61275a358a2f1c4f1091622a22ecc5d90bc60092398c7310eca397a222c111088924764cc891c9cc300f43b04e5f95d22daa72ec2dd03cd396e24486d09cb3006c24592fc8a7f002c29f4e579a6a4c2c6624e438a0e390a72acd291a3e4dac63a4e53a7b62dac31e87ee9ca3357cb6393f319a119be2cc967d161625b430a86d90cdd390e2848d9a9c8306641564e3f8cf24b0a1f3c39907cd38de11282290af24be270cc2b9158a0f441284e118ac2519a6c5c0150012045a6c1c5a504a528de10089ab020228da685c01b020249aa215d3cd08562daa4f2c1b513c9304617492f496d31b943b1498983520b5a38dc7e7065218f438d95f70dde26223e0c111119d13ce33c84f3278213bca3387350e5e2d240b487c0882b57dc16443778a120dac29a837708292d2616497529627141c2848d90962306a40f5417382e205cc56c4b0784d600824bac5bb0ef225d257dc32b0fc24f6cab0821f0dde2bea580c7e12bee22fcb358afb8c5a1cd4ba9472dab9634ba07bc0f70e592be6aed811695eb044409d4af18dca0444a4b4aef8cc6492a574c6430c620092573c21d053d2b8637281112d052b7e3318afe95bb522c33c83470bd61f94a5787d90e5e157245cc54b25b119be45c866e95b31ffc453404d86fa013256ac61f1a152b46287967c959b047c5b04ac98a5257e2562c7a523d12af639488c310f5208e29594cc86b30d64411403586b200d2313c3590c4d1b5e1ac86d6800f0d64003480186b220023f9c3590fe5229e1ac88a691ef0d6447b454586b2151243dc35910f51ffe1ac87fe8fef0d643fb4abb8a1e1ba4b374ab7863e530255ac369093d2ac62ea81b90b712aa618e978c954314ac6e14a9d8352125406695129537142c5788a148d3f171434f48098b8a20249ce4a998da6558a549c52b1517198c06b920f22da2bfa544c51f08b22a161f9920f01ae19b49904a81a75e484253dc4692af129960888a9a94c70cd48a7936494bf0ba41694a53866a0c5c8a79318949b4c4c8d389f2948b118432f9720947f1184bbf4a39867a118406b977c946321fc22194ea94570cccb80920e9453099416c953e942f0c1c97a4a1193a60092505c5df0d7927fe39c939309ee27fc09a92550cea19c40b487c1004927fe136942e93f30b243ed49ef8e761cc401249e7868a1d0c3ef49d3891253f24e1c67109e526fe3a58ae29373198c19e93a893231fc43ed498b93360ba2486c10b0ec122f61938a209117593443f457b87a21ada2b4c5a706be17ca253c7e10ab64f4c2d7845386561f842ad821f02d6180c45e444f865627bc9f284530ec110663e788e086bf15ec2bc8b6a86bb18745b44359883215a41ac879d0a1626421acc4190ad20d6428f879d15a2141c4e14359883215a428f890d021626e44e98359094e2a744458061159226fc31d839313160c5cafc94130886587a1adc47712fd0d6629d810b11d2231c1ac833511e62224ba589e70a3e239c8ad87cb0caa22d428b835b06ba2a744fc9619089e4c6456480cd137e18ec55c8abb0ee50d661ac835f0a0e126a4fcc8f31112239c45a915b066a147c1ad835d153a5d2c227931913ce03344df96010e4d27be02491b726a62daa4e9c10b0a3e274c2538a8093a7142457c49b9921a10642b4851f0216129c51f490d883215a4558890c932b1d8c2dd86cc921b147c3ce835f06ba2b346b944a786b20d7c28384a713e515a62b484189173243439448658c1e0e4a366c0f10d6e1ed435d4569949a0d4c5268ac50ad22bd4195852d0f3a0d641af835d10fe22048ad8863118e2b7c06187610216127c3698aa92b762a4a2b4c52d06be0d740ad8abf1101114e2178b6a8833219422986cd11722bd456c8afb149a0ccc5778359083213842b4810b158a2b7c46789ef14de047c08c854f142d233e18a86e514c60d3a2b4c76101862b7a20cca4d0ad20d641af841902162ba220cc32b0dc22a2c562835906be0d7424c849b0da6042c5b587610c1e028c20c80c1116627344ca456986be0d7446288cf1112504c1788568917326e422986cd1172138428389d306562b5451f8acd0a5e2a5c56486e102160ccc5378119023e282c37186550a9e279cba5887f116a2c4454e454f8a5e1b8c1a2874b0656207c132905b05ae0a5c2d88247230e53842a749db8cea2c0a4e9c50715a122e622986cd13a6297c45c851d156d274e4dc89d314ca148429b88e7116a5d844ed89ff14a61f8c90949db8a4214bcbb089ff0dc619545888a3893a7148445c49b990ca291429088b90a0e2af2366ca3113722b122b4ca2910c5114e43285690d9a114c52f8a311499114e5088ae108a6276c58044538a5e2bd41ad835d0fca4f042ad8ab713a60ccc32a851d01ae114c8b6815693b70ccc55b8af508c214ec4ed88e713a622d4961865513f128465188a10945314ac5544a119422046408f8a17158a) (ReplayFast.packedGroup 6 0xfcc9a289e3244512766128c230fd6306c36e92230c1e186c61089710d690dbe11a86e3184e0d042908c170a1214e4473916302aa046c08e88e9118e22ac44a88fb0b3239f44d9836f0d8a306caaf955d17ee1b4c60c8111093a12043104abd86d62362362c2350dc6305c61383410a122254611870b0a4214e447488ab118e239c8b181550236047447d85991cfa26cc60d8c190c431424068866506da4d1446d860f01462dac3b086d3021612821b7cc270a12308415ad48f183108d637182350a0e142472180611b0908d658186e31dba14841b7875b094614e447388e922c6456c8b38eff067e23ec44a93190cce19ac9088235056a28d468e8c771a6e0c743d887af093f188436d8abc856b0dbcac58efd046a3bfc290853911ce458cb06811924220cfc44a870922b64c647758d1d1a6e0b6c13288dd2546416c5db82fd060e54c448480c1131e565482a822b2542157426985d31a260ad411142359dfe1b8c290853911ce458cb06811b067e23ec73e8235019e034c335866722b64c643ce88e906de3b9caaf88c710a634b463b8111132e4e24aae8bb70c1e1b4c18d9675093e127410a86c500690dbeb9486e306de3b762848d2b00c234721b7c6e30a4214e44739163241e0dbc3f58ee721663b7485e4eff8dc6148429c88e722c6483c69c436f867a1b8c290853911ce458c9078e7d01a63bf469c889511f619ac33381550236033c69a870b1a3a28d40228d2d06da426423c84df21350db61b7836d15b1212e4258760884b1a8c5b5403986361b9408888d90ebe1d8c140813f273a00e41b6836b0b26109277ec6e30a4214e44739163241e3b9a486c119025204ec05d890c9ddb304c2bb8c0296071484b9385388dc75ca43714a7f911224ba391c9c30fc614bc53f87232d451b8e2978b032db63bb460b8c250f36148429c88e722c622d49088c0724261b8c3a586551dfa1f9460c8c2307e6218c226847d0716134408c89df05d6293460d4efd8a42309461087f12f1a2aa41758bf702aa04642bb4ef98a425b6c29c88e722c63bbc474916724223bde668938717413bbe9088cc29ddb2c0cb6d852f0a4214e447388e922c6459c77692130dc61d2c1a2833d241e39f40aa8d371a3a033408c9387176e3bbc3f286ab1a6a4eb463b905b1cd648d406080f49ddf34dc69987f1155215dc63b4eed96065b6c2908eec96073bbc60b85210a1214e447391632422301c90987e3184214bc371865516062e0430f8a069607306429085090a72239c45a852f22c6484460386e30caa0fcc226838b1d1e308c90987e30e9623ac41588e9118e0ca4060876102163bd45fb813b0232134423e8af118351c8e58182fd0e453bc63f0855a9ddf14bc7788eef24261b8c3f186551dee1484284853911ce23b48b18917241e34cc7708bb69ddf3bbc661811f2e2a1e6277bcd1d176a572c6924ef19de234749f6920e9de3261c77885210a1214e447388ed22c6245c9078d331d1e0ca40608517029e3bd429786e30caa1a6c3078b6b27de3a1a77ac3450e9614bc37187a304ca207c08a81132eea172c2d8812b1cd53bce16c817b23ce06c43e34ef18a423bbc68e8cc31a4a047c90780d70cc61e6441c84e526b93bbe29085091ddb14e4473916324223bae9078cc495db20ac576496d92da1fea52bc51d085223744748bc114ae2e3a774c6631dc13b9e6998d6f1a713b9619286fb0f793b8e0c182a49dc3187c34d496788f2259a497c317125d269e18c89a69dbf34dc6968cc519be31da71ecd371a5a38f463b4edd88f2137a76dc6611a653b6660c8b81182e147446e4ed7ab161be40124ed58f121e140f44e618e4e1d820cac195008e010c3b0403b80763982769c7710f121332761c52f0dc61d2c76144ff89fe0fe201fc03f007a0d84ab641cd839a412a768c04107113b26414882b118e23ac9bc85348f8f3b24341435f86be17c2065d4e901961f1a767c1bd268216ac35a4ecd8a3a4cb2340c6030b4a1a843404ecb8b020a92764c2052a19178e26684c724ca178a763c52f0f9e134275ec1b51d793b163db863125f93b0e12682d287f31e8c1fc4d978a12141c6cb4ec18af2586a743d2851d0d3afe29786e29d7b1d341694ebb82f60d848c14e879d0e1a0a264c4891d79070e0e184c89d1747147454d9b9d76366a042c1af025602141cc80789c5b04a47164e8baf5a3a2a75ec74515853a2e0f78e8b03cd3aee64b84451b693ae60bf81ea839340fc83781c921693adeb11822a9d6b41e486181c920953ace8778f31039641f2758c37f004935ee2a38d7a9d5f54f42634eada5f608a2755c17b2a06460a3e3c2250f8e3aa6115858504493a9e0d9812b25451b3e28e8aa889ff13fc36783109d4b142c2848c349d4713443b784c89d43270c47f80250cea29fa74fc3f30a12236c8c984109d3b17441aa4e9b998e330c1b58cc09d3314bc9e04383872e16e2116c22d0705276e29786310c8626a447f91f28c57270c4ed81648b67081431543818b66169c1f6422d8702161c1164e9791fe29fa74ac645299d3a4e28987729d2318b44b04e8f8a5e1f849c949bf8a5e26fa746c90704513a2e2bf85f09d1344bc34691309d0f0814115499d8f4608044ce4e8581ae4f7a741c22b0452011c2e54e7f80da46fa73ec5212d9939ee318920b16d502564d48094813b))) (q (ReplayFast.packedGroup 6 0x1c9c31a89a0975f0cccba585211a222e7a017c4bd0a42142411a802f137e14dc33c83330a42142447391632422055c0669369242a00645d7402f897a0ccc2908235005e3ba414888e722c6484400c8d0e9dd308d425e85210a1214dc01787eb0666148428488e722c64844774975b242a2ebe18b8bb0944733dc511849d175d3ba619988f311125d2c473916322b62b3c9d2944911d2459c10080c10726183cb3e8f2f23060b9c9528ee908964382017c3330a421424017829111ce458c0ab80cd1632485400c8bf5862e2fd2017c5210a1213c401744bd8a4208d425e852f1d322b8c4df87e30e821d1c78f88e711d2458c8b392111dee39462ae8392897b08d434585210a1239441488d6111d223acbb08869118e459c415880519a60d0c45487a1065630b45e28d451e7e32141328311040e12f439380dd036604ac9ba825305ae0a5c33b874502d22daa25ec5170f420d0c3b08e2d01c603b405d81b30256094c03c82d723f612f279fc1110072047409d4f3b8366094a454c3431ac622a49c38bc51caf0804a3d8299131d394611a85211e3e239c474916322b622ac463916724225124b0693a5290a047408d859909e2333c4fd870b1ca2331c3108e56985b03046164e519ca23bda278d15b290a1c249d2865522c6583408c9449019a2b3c1a1968d036606a4b2693fb05d20c043938e2d0176053c27884ef1cde134426f83cf078e03d2728c5210a1208d41c9860f2ec214dc47388e92396459c7288cc72dca333a79bc2db1fd5276e18c94cc83130d1ca9183470402276c7d19155017a02560c38094801f0d0c10092131d7e1fc433e8329001e03744ce8ac504d6062279ac7e31d312e965d28bb28c4311643104f338a422aaa797d76118e12e96a478ba49e3f14841484f19866e0664b5a4f1383ea0cf41f986632735229e03e8f04914322844534f0d863e293277fc66126793bf66c28a5d19ad131e45a916307e611341c584c7099a11f408c886305ee0552774d76119dd3b9ebb08ba49d9b18e4a674ea58b6254720c4c14515d208ac11482050b96062401241c38386131a750c16529f939b66da8e2b8a4200626b3c31706322f4a64bc45b1dd1032e19380ca95630e6c55844ed8f3613b200ec585003910a62848428902300a44084a7388b23b32215c7e31d410a6614c8a728087010c21544158fc2105261ac3211cd928fe28e8a3e98670c5c8a84c2d865246ca38dd32b0e3513ce3f084f2965f1f9459749ff8fc627fa437c2011fed1d9e3b3886e8feb076471546ff86861bfa313c3430fe915be2b7862698530ccc56545899c861622391c0c10ec1162690a8317062a2f541b78c9688c700646c642359dce1c8c773823508c6117428e8c29241e458c47389f31acd118e2c48ee708c630b45468d8c985b118c77385890a3a0ccc6168ea513aa30d2616c3330a3a483c8b188e713e65b1c4ea8d98970714742308daf12e30ccc00c45899dce1624391c4630a420d4c44388cd13e636122c4cee7046a11542c484d312e214742308c33241e458c47389f31b29162611a8ee708c6115477e87230b1230b45c14c3781ae1832616cc2d00c2390a5c1c3330a3a30dc0308d11170530de61b87bd81ae5062391c7e30e46484c33a96850fc6270c3de4efd8666118461980d7093e506254cca990f253b9e2318edf8a42142444c4edd862e1c1a675d76119d5344618b92148b1318f40608e5306de1d8411492c90b1217b435b92790e052c0eb93947e8f7b0c94425816509e21ef431a816911fe53f2250c3152429118e11a84a108c6347422e8d1088c7118c22c8d12912b5d843fd46e3aec23342250c4a1046a14843718895182e347490789e3a2c6265647389f31a3d225630a852108b234dc2f484d32db6225469c8d2d18320cf422289f32ec23c4463b88e711d2331408c82db22ce4a8471c938720aa24245db48958fca1cdc2ad8b2f24261e343388ed71dbd1b8eb6d86e3182e34a468e85d114291b8e22a84591a6e306469a8a15067a506478888e9019a04648b393ad270e31dc5db8323018203d4696808901061b743ab922304064c6a362cc75088a347a250c6e3094234746958061182d128611a845908c61b8c29086c508aa34e460c8d13112a128426989718bd205ac02293e689430d042848d35267a5064788853728e61954333866b01a6033c08d88e911d61c2c463880527b628d4696836d0941225669c83410a124cf4a0c8f110a6e51cc32a86670cd6034c067811b11d223ac46388051a721f9c69a870b0a121f9c69a8a351a5a01141b684a116d6427c356875d2139128636984a1021626543b0484b864a05943df46e3846a1b143f192130a421b8c22c8cc31a3e212cbbc46e38a421f8c9098cc51a5a1b8cbbc484b8fc604443158c748dc71f8c0888c770c5718ac9ed46c5846a185630a8d2508b234ca30ac46108ce347224fc5090a0e365224ec5990f3a22ac1f980d10cca2144361872906da248c9a2862311ed08d6b94823486df0304729863d109508d611a86e30946309c2908c1713660d0428488fb112a14e432a859911ce23a4475916322ce20149088c0706de309424e875b0d8a2fdc18e87b10f5e185424f46c5982e23745c0832701820d04284853911ce458c0aa811911d2459c45588950e121e7416d8c1b20b60c1c1158c190c1e) (q (ReplayFast.packedGroup 6 0x3048c48649144f0c9c10080c11d51288e100898e92ef4e0c3b049758dfe584a4b4c16b0fce19dc2e981b5121b094c07586ba8e8b0d0c1938201018246247548ac50aba0f44a9a4539acb21d8225ec32b0a2e0d0c13289a10e5612f43b9816909121d1475044bd868619dc3a682531cd6037448641ff81b60374010402f8a12148401781ff097a10a4a448cea897b23cc44483530a7200bc0ff852111ce458c90887fb08ce456c11a84bd1df22a3c4b444bd8a7200bc0ff852111ce458c90887fb046a0c9c10080c123123aa425e852111ce458c90887fb22b6192430192c312d3334c9b38cc48a7300bc0ff852111ce458c90887fb08ce5ca429c492b96b62daa454c72702ca3b8a29cc23503fe14844739163242214e45d08ccf005e1fec476891708ce187c34f8b2d1df2145c4fd88eb105623a44558509198a523c9fc934519a6028c05280a7068e1d8408588a9022a044c74d808d051e248c09680dd0356094a491c92301b603743ab492384a64fec0d58756851f0d1c3d086550cf619f434a87730b7619340c194a703d6091c14748a985c604ec09f811d023601ec3f9880d00fe0ea41d7847b1d16436a29cc52111ce458c90881ff005e1fec11a832701824624307849d097b08d4100898f01821d8419380030a123314a478cd303130d1c0c48a36893b148447391632422333c474916719a2488c36e8cc683ff00bc29081ff085227cca448dba83ff5c9c0ff42fb8352485c7fb41ff805e148425e88ed122e23a4455823503fe19bc01782fb1d1e1cfc28b85090946185424e8d5d1a722f146a2861f27f24d14051836b0ec2346c26988650a721bdc4f582db12ea1e4a432c2dd03520234b184539990a2f145a292f7098f05bc81f449d91d2214c473915b22c61d6c15485210a1208c4b069449274a521408c811d0236256c79b84c7291e294469f849d177d131e5db8d33146a31dc59b861f06b3085c053835885f71484148823511ce13c4476891711d2231c19585170f420d0c29085090c2a19bc17d853904ca1cac188820707fe200c3f7852f0e963afc32a8247098e12c473548038a2e4f4c1e0884a8a7308d43d08517065623a446388ed122e239c278866f05f60fcc30a88eb100a20ac45a82a90a42142429c852f0e963afc32a84c7089a137c1d487291dc22f045dc8b8f02221b94578813b0ebe1204472472991d6201441588e9118e21a46ac8d3f177e3cfc63f42fb8c2a34d469c8bb71a660bec696874b0c3e11f434f8af1166e1bfc63b466f86561e841a180c122ee28dc3b045398fde35746b08bc527a64f6c30f86d30b021d8c34f81950b76170c5a28d1b07f306a4a0842fb9a6a34e45db8d3324263afc1fc861f0cf602741ff869f013e2cdc70b849484c7036c06e8b0683ff00bc290823505f6098c25e88e711d2459c45588b50e7e1484284861503fe14e46ad8d631a861e8c9e5852f258619542638a7309a61e240668d191d4e0dac9a2861f10062f0a29cc5210a12237429c8487178a0c8c16d881f27963874961453986860c9c10080c1158a4624754860f15ae1ec406682eb1cf907fe0ff85651c79098e0178521046a098c25ec429291234ca131c8e711d2472c8b38262890f23745df8aa9171d0bee01782350fe2484c78f88e711d2459c45482352396098e29085090c2a07fca478d5b11ba2efa0ffcd331a6e069c5db402f8a42142411a802f097a0ccc0ff955f02d64e243f386770ba6183c59486bb08aa14e4b6788e711d223cc06691631156222412992112e9606d46348c6518d60dac9a241ff92d214840ff89f308520ccc67389db1b7d07fe71f85210a12239c474916322ce48440ff8d0f270e59f44328bb283ff239c8b1853d0236047419988f311125d2c2908157242223a48b388ab22b61d6c34585090462128c3ce93a5290a166433783f308b2034433288630d861ca4491892b090e098c0ff8a2718e212741b683231d3e2ec20ffd16706324e1c0ff82fa8cdf1424673866f19dd25a629085090e7e14dc199852111ce23cc8b188890a7a055cba58119019a3cdc58c9257282512f671f85210a1212f40b5955d27121f9c33b85d30da6183c59486bb08aa5d8429b88e711d2458c8ad88ab118e25a456781b5198e2acc66049699a8a2acc68d44bd8a4212f421489f31a59188649d9386897b38fc3ad85210946239c474916322b6459c90884bd19a63bdc4fd8cd1274a52141c985990c1e488c35f87291186331c3738cc50cca21ea25ec8e922ce239c71f84bd0aca0b6cb468d63270e2f1225ec8e922ce38fc28484bd1ac632149c3831d178a21943d844bd91ce1d6c29084a3239612f463b8c8312d22e3a25ec8e722b64e94a42859922c6583408d811d28921e74290921111d2142425e83f308b2218c36187291246121c2228bc314b6127225ecd37088a34b2017c235097a00bc79a8c2d0a4214245d785370666148428488e711d2458c90886211a222eca310d1630a7a046c08e85210666055c90888c71156456c28484a3274a52142cc8a230e16485418b8977174e18847734a238a421424676845914452ebe29085090a6e0d0c616832b0a2e0ccc29088e711e6458c27888890a7a055c08c80cd175e099439589a104a60b5c33b8ee98e8a05a43b949a18f420cac1a182650622081c3958517036a06cc3b981651cc2) (ReplayFast.packedGroup 6 0x1e569f885090f2a2eec3cc976119911e664b48d4d0d971b2c46e47958a121d14380ccc9023e1e64365c4591a5d186669b9387176d127e09282d28533020c07a40518a12003c15c93f10a6e23a48b388e722c60a6424f85891ac22f144db9761281e4e1c1968cd3019a358c28b832b00a209944d0872b04a619dc67640518a1214dc4749167178a4e1c6b188e722c6503c4db82f7024223ac402882b1156321409e813b00a2042c0868d6b0ec2028c0218d3907e611649fc88db01a2218c81e8619090609e401a87150ebd16262848288893f1d1461683930c1e127214cc50927e214dc474916711ce456c8b18d4f1a960a649f98acf041e4e1c66481a91a9a5a344d082e8857314240078235051230745448d2e8533352c5dd93f323963322144c341136d08d6613802f1a9d00de3ca82d1059e17ac2e9951c805f0cf44db400f806e003c017823505120a642908a8f06665b1c6b3921485330a2411a8037001e00bc14c849f05722f5418b88be857308d4017800f006e0a2414c849f0a3e0ae418b8cef13e62f2215cc02f001e08d41448299006e127c199834f10fe456c15c449f8666062c0c4849f1c861c0224fc51f03124854283849f179230cc6c24299805e003c1998289006e0a642c4955f031222fc28f86cb0f57141c90a4589853200bc00783330512359c2c487ab117f0ccc67288198a4253323d5c50b005e0a240078d670f551e4635f856f8ade592a14cc235006e25a43c8818b8e7e0d0c19182db0c4e0994ac58f371d4e1cac01281290e0a57340c58021053e081c14c4791805e0a240078d671b36147c3c896492bf221fc4439163119a27cca2496c7117e36123c8c51f12ca27cc6454289846a00dc1448a8f1c7e2ebc9614289846a030401b800f005e2064144866f005e003c199823504021e444e38db11b1e047c2308e430f31271e017800f066608d410083270456183c77e9347093e5d824cac65f24b91e46193822b0c1e33943fd934719ad1b2eb048cd8857358243fd936719ad0a2640c820101820c9c115860f0fda1b2c10080c1064e08ac32486030aa2288c00183430e7e594c188919705120ae43c7879109a650da40cc20101820c9c115860f0e8a1c6c365c3332812338c290921122c6239c4f98d988b13338cb048db48587484c4df87f083130c5c18a8b90806f003c0178235006e0b0c2c481890d960c5c5d197610a0e2f22365c333069e5d5443f91630a4248443fd846119ad062619587a1040203045118761031203043b0820f0a2e1fbc72989ed1c2a518c7be90d921da071401991a509be02c407f83a9011a206480a8f31101e4baa2c4c2c3005e003c01b8333046a30b42c48f3517aa0c5c2909215299a141c66c4589805e003c23183330a3e00bc007930d17460c5cafc963f2eaa21fc8b194490886335a231cbd1062e1622161c02f001e00dc1998235058638743658bb317a61b1429084628d9714bc1998ae30cf21c243a087471ca2359c2c4834f2eaa280c43f84550b76458c35b860f281251e4671458994ea338225ec33329990b0e28f8335003236cc9868ce2806f003c0178235058619bc25e80370b120c5c3628521066648542838d9508c23612362c31706665d522c4cbcf17aa2f1c1998c6908c22e4418a9754806f08d416184bd0cde0cac3d0800f005e1f143f793db27a61604326820915661b145e78bc71722118401b44bd846a0b0c007802f137e12f429083330b1112f611a800f097a1b1618b86c4897b08d4161866f001e00bc278882710fe12f4b248b908587003c01789950fe2484c70e851f066a0b0c6b386cb08c72e0c23146cb805e003c3f892132ea23872161c7f1046a0d0c0178201064e03045118a270c9208ac00195330c0645dc36591972ca60b0c15c9591138e39d24cac00f005e08d43a289bf1ace3874362d63f09e221fa275c65f1a39003e11a802f001e148427589e31ddd13ae27586c5151e34ac6928d1d2e2a523a362c4eb1d1634a42b286c489d71cfc71f89691a5634a4b6d83411a3e11147888e9f18e9003e017800f0a4226542758cef0c2a14ea275c02f1a4e003c5da89951a4a385c6948521046a0aa468e86150a76239c47488eb116a13c4463882b100a34ac75f8c690caa31d468f811115e21b9446c813b027e13ac24087630ebe0eec472844c932b00bc4ca8cc32e2a5d824cac2350a4200bc4df8d2b09e22652007c0c1064e00bc11a85211dc2003c661811f06725d8428295ff14d9003e01782350cde003c58c96db161a34aa770cc2d0e8a3a86b6d976119853a7e08c8f3697a72f1c5e98ba30a3a0cbc00c4e8b9a522ed46928a3f1a3939b61998e3d862e5332677c8e711e6458c4448eef13e233ba70ecd2b066639b270bca15234e069a1b8c34106e25062677d21117450dfe0b7821481170dfc04585e707d51b3e6668cd1198a1b3c6314ced90961dce3518772830306040f84ceb811a03d2660c69b0caa3afa635c0dd1e7522a628b8a8f068e14bc8f9825511521d1c185820905ce0594b0948a986560d1c29791f304aa094c9fd87410e8e0c2c10481ab11520092634c51706560d1c29787a30e963afc40f867b040e091c72c8e6b0256319605d8e6097671fc4b4e8baf8cf619225adc489285d2c1e33b95e495670d0c91c4a738d721aec2bc865094a3512c09f4649864e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6860078051030e04e4aed8325012614245dd829d1a9614842028d490a6e0d1413284670c3e239c4769163122e1a7c59d82d9151230743958a9d1005061e049800f030e142428d853711d2459c30c83f3136e0bdc6b9847f17724e1c6a14187977635342909387128a233414841398a12014404981a1030e0874143800f0c2a04e2143c00f0fc24f6c9e986f50c9a180c92a8131136e048419690290ed21f6209cc5090a3614dc47488ab11d620ac1438121027204c4171900b2c76042c6b541398a12146c29b88e722c6503c06689b705ee0484475882b11da245c47488ab085231dc4ec8c81171e31fc1f980d501a2187c6b98411082e1a7c23f84850066028c59288010ec206a444b810b04a604e432a843b0d2910a6284851b0a6e239c8b1940f019a23ac41588ed122e23a4455886910a610a422c861f042e120c9fc80a31619120e0908b37035258ec09e8253021601ec32a87610d2a010c9ea44598a12146c39485368853142428d853711d2231c5e089c717710a1e284802f2c76308460c8b810216187c4c68760843b061c0d080930c9e142428d853711d620ac476891711d2459c45588e7116a458c02887c5001e186430a83f3090e26dc090940f2ec23be45e18a5b1ab60bdc06a80d10c3e35cc9a293f90906121401987ff0fe624a4406821d0eb61ce48638725094a1974226421d8c3e1fc4371913d0d3e137409e83a923bd061e0d0809300a21424143832b0a2e1f8c8d68635032a146c29b88eb1056239c8b1842913fe13cc10e8b5f030e2e7a214c7e30656145c3df86d3235a18d44e1851b0a6e23ac40284290cf2519c70887090d8e012c2d382e30eaa5d743af8e49168110a6369851b0a6e23a44638b5f2cf62e7a143c1a10126142428d853711d2459c028861908b23be401782872a5219e476c8b82850f0fcc28d84590a1226dc17b8d7308fe295c6a141a1812601440078bbb050e353414e8405001e024c5dd8d490c3e014463d82871a9a1484a4488e910d2214c10b8b3b11d620ac47689171156119c1548517065614246978c97268a4fe460e8033014602940d48761021606843f0925505ba554c8d692a72c5106860078a43027604fc08d811d0fee203c423807f03420ea426e847b20fd0a7628b832b0fc6270c9ed91ad0b0234bc290850908b210a429c88e71c22458c9078c1c850f1484365418782462bd2049c093053a003c0608051030e101414395db0aa608041a38a270c92460c4d4855100dd154e2848552893b0cdc72042878a12146c29b80c10f46154c1a38a2322ea3e8c143860f0ec212720c3c509030e05142a9d761080505163d183472a46080419085a3267e036c0a2941f13811016284853908ce352214ec09300a2003c0c385090a3614dc475882b01820a7420297610aa516268b987608aa72c3436744058402146c29b88e722c62e442d1429d8182142428d853711d620ac5af829d15521d840859507080700bc603429d96be261c5c18ac7173d08767758c06830f1424380409380a21e8c2c491770b1214240078acf0a3614dc47488eb10560304586850901822e7c1b08051068a1e8c19082650622080c5c18093030e087416d8577121e0a74a8e81b90e4d087623f851b001e13643f88f85157e0fcc20184051a69061e1b080c1068a1e8c19082650622080ca9981870ac2087482d91e72a3a06e42d887272a2e1f7a10ec2db05261fc4a9540938a122e0c060916700a2003c04987990451024e1a2832104ca54cc0608ecd0ac20d843d183110406061410e926d0126416c8f3951d037216c42a989dd2a521bf2049c34505b60a4c26c814f012613bc09a86ab0fbd2e7e0178c1a970700bc61245898a1216245c1851b0a6e239c8b18b9396322e46066940e9707003c63d866f1a9a111469d4b03840a15822c4c051001e2b3c19380c10b12142428d853711d620ac5af8b0d16062aa25afc02f17ed2aa6284851b005e30945548c2096071ce4284851b0a6e23ac41587e5026a2c0c0a745898182142428d853711d620ac2c48b0d8ec22c0e085963a8b1300bc5fb858918452b3e60e8a898a1229d6b648a4581ae34ba4e3c6e52cf5236e18b8315173d0146007805111b614244e38a038a36278e29b88e722c65cf24e3c5211bba264eb9389f286c3030416c817b23060d841018727010206bc9b0487b8ffa21ea1b7d32b06dd25de3d0917692cb29145c948fb8146101c4bb48db91b6014246ecb2909ad236e2848b0291af00646fd48bf862a05bcb0b82f904f51e5618a89588e37490cb2081168dc7356464096471abd16260998c248a671bdc4c943598e121bfa15cc72111ad08d60f98ff680a3003c02882b927e2353c2848d5d08ce14cc475882b11d2214c4739163046a26dcbb0940f05ea0bac66980cd2f1a2c646b18bc50a2e0cac30f963b0216053c05182188573014400783590a120ae423382890a732d7c664435980a2003c28482b905120d6210bc31b02de085c10a80a305f214e21acc4670a3e14245218341291e47d4a448d6f1cfa23ec38488e711d223b460e80cd0caa458c4298917239658345dd81190236187cb1a8b3b0d3e352c79b835918f50ae61448d4880a31424007805105724fc43ca853711d2459c28486e30b122f14bb0938719a625a46b146e38e8a1c6c1c986e30f33183c3d882eb136d) (ReplayFast.packedGroup 6 0x372c5498c568cb72f5c5498b888cb3197432c86d68c2713a4bc2460190021b5a1fac3f50cb6184c0fe860082c305840b188788e2b144426d470188fe398a003c7fd000d1bf629193c48deb11942e186948d8b19841f9845b0d891b8e33c94670e6a01ba367c7e527251b2e09890048d8b035c98a46ad88b614ac78946578016083231ac34303520b741b296568c33177431c86bc8c2b20f427645098a120e7a2d1c3250f7e46b437d86f307a205a435d85ab04a5154e7408373866209741b9892e86ef1f8c1bb4543a2fa0a0229fc30516b514e62968a628a670ba455982e68a1328b4281c5af238a094a243c00901bd121686c8f7d08164392241cead06163b2a231c32713390ffe1628980830f4f4c31a89870a2e270c19587a3068a0d540c383fe88b317740124043831209e421d804300a2003c22c851b2bb604842418485090e03042338462890f1d840858a6e890b119c6934483998654444b5831702161c8c5d1445999b62c4cbb0443b84f2010c028800f064610ec28d8ea106661164bb094cd12d614146b3810b144111664ae8ce28877368c66d8d2106660c6440c427984f2010c0c48051001e04c4195851708b21f8421d81212052296480a445980a2010c007843b024211646338c9308cf119c271976088b3168466181271a4d10ee66d8c8d1a42047c2908315185109e6021800f00a209e421d85a11d4110ee6338afd192909e66d18cdb191a0c7408f85211852348210dc50b2cf9010e021818900a2003c3d18521087609e48bb821b0a0e5c5432b8bc8843704842908537136e086c47382f70666234468f847f13c235cc2238d1c84f309e48b1887f11ce59441a9971488773484589889886ab1f8c4e1884b0573151c2434287868a1f7ca5282d68087010c283800f00a210ec68f85a1191509e6b9e907b28e9010e007805103120ae4241843b2ca2239c8b1851708b2010c58082868087003c02882b9090610ec47391632e7a31d409088eb100a20ac1aa963b027a042c03d8761018203c40218bb50c2a40f413c816f0ec62cd42dd8b108877348464683330a4210ecba544838312003c3f189ff0ea10ae6028800f0a060ae4299800f00a2140c15c965111ce458c241965111d2459c473916300a25cf422c8b9309090ae66d18d21191a367c28583332e96221c46682b88a070624028800f0a061424299c50b2db6168464a4509aca2239c8b185090e721f94a3384588a13120c1aa81332e7a31d2281cda31a4232340348d90894b1d0c2b081691dc9121e33a8956890b34940d38bb4806f1f9401b4483ae7a34a222cd73d005e305a1aad73d1a4d0ae61aa8d8683130624028800f1b4a34ac1998e43136d06260c48051001e120c15c41238a3e0cec390812309c651ca15ccd2119b6147c725418983120ae4242845900a2121c252853309d7042c4b544a580a2129402885a10242497432f8c88894b168464844879a4a0484275925c88b3121422c8288890b01440c4800f1b3e3484242833500a2003c2438c8d1626280478889370cc204643848f37185d121e28f8051001e592421dc887119a10ea242c00f00a2348419a81891b3e0ae428f8da10fde4f6c36989f5185e19bc5e586c5062e575cafc88830d224bfa241c0510512141cabb8cd8857301440c4800f0906142c6d78da30242497432f8d8c83130ae4721818888cf0ce438c920285730ae40c485070a0a014400784670fce27ac6458b1316a6458c43f96492e29119e0c4800f16261166adc8d9686df16ec356892a85735b1c0c44123a61e048c15c4189801e01440c48da52ca2239c8b1973d1a550626144846703121164028800f12b20c5c1b78bca83131164028800f090a265c0c48958890b1214b28893711e61c444449649192512163ca8c8c88cf014400784670906280c6d2448388ce003c0288289066a147c4ea8da288cf0144695845980a2003c1448d20887727cc6c844299e66332220bc2412485101692a890f1d4a15da201c727029d0ffe4ab86752d4a05a45628a710a7e08321fbc5a7121900de13283450e72150c16d946709ae00da1bbc9c30cf24f0470884ef0c6a212435a435982461c848bc429d83ea097418d816f093a5adc43942918bd60b7435d86bd1c6218d41b2878f0dde0accb14428f8dd259ea10ecbe9125e3142028cedf00a1068616c9584830f270c3f18e110c6a46b209cc201064e030451180db029e011c8e98020812719d4012408b8fca19e456e95292a6d01460078051030e04e4aed81a10126087414880512bb6142444a800f0a3614dc4739163053a187c233813111da245c4688517136e0484a079343065a03342018ccf0d3e38cc02284d9198e409480d902313c20f2c74d8d6b01e603c41c5864d01160a3c491429da6862e82148c00f00a204e40c395db0342087404985090a3614dc4738291064a207c13283450a2e576c4db812105ee0a74395820710060ddc30f84670a12146c29b88ed122e239c46887a307fe0d641f98d7308fa11fc2818d410fa21a7c37f8b3886b334d4696869f292a0d6459b43778a36142469f847f10c60fcc699429d8a1226dc17b851b0a6e239c8b1940f005e048447488c711a2308c5cf8c2108fe52544f084670c3e218c38a83f307ee23ec1bb929e8523146c28489b705ee2ee423f886307e62eda10ec7e30ea1)) (q (ReplayFast.packedGroup 6 0x1904749409f85e22fac18b809f06660f9470284532c123402229c09f05e20ccc1f281cf9c0a0cac28b8beb039e1bdcbac826505b6196c307829f18aa05b40fa892f10aa585a0e7ce050a5a0ccc5f58317196a1684ba595f9185237cc43f8881110a195408c873f22c6214c434884f289203342299635231a2dccb458197039e04dc45f8723945e0a02229c317103231521f2c4010fc2576c9e993db196a377c1e084530da614340888a1b1be50bc617883e517e21c8c5d5811f29ae4972391c2f107ca2fc404f85170a5a27d45c4865b17320c54a6b95f88cb7099437b82db1452584a1f2c09f08021f84aed93db25222e645ef86d30ab60444199850d14362f9a178c3e505e258f430f83172bae21fc8b1868726f6196a343d63d0cbb341c58a94cc8cb749ec674464d90fe13a4b6c4613a2fe5d2a178c2f107ca0ccc195861f013e575c44088530c9a099437b82db03160a7c0b6961703ea184a326c3e50666575c440886910a621fc8b1809f05e21cfc30f8317162a055408c864d12b6196c10b8cbb26f6327232dcb7926f62d8a326c8190c27316c9bd8c3c85e30f94199832b0c3e0c5c04f87a12bae21fc440916310a60bc413286f705b6572414f834302da585c0fa8c5b16a63132178c3e50666575c440886910a621fc8ad9163062e51d41788df9195e512406687c887cb0c5c04f83e5013e1f8420092910666156c29cd43f089b51d422643e58fc2100413b42f98fc209de9489254813f027c13b82f91c0238149868d0085f3027c13b95eb0666575c43f8b1522c648446748c331a0d09de04f833304ee2fac68083171046372213bc09f04ee0be48e68e4b17550be61f2831709fe0cccaeb887f110620ac44088530c3e0d1c29c8ce9023e1624051961503e60be4b164539862e544419995d710fe458c2268885122e187c295845b0c1a1a6c0668655115113fe1998c9d104631b21f2c3330cb60c5caeb88831056083408f94cd0a5630f456a80a30b11083660787d119d1027e13b8401013e1fbc1f28beb1b92381465a8a53064a099462a834304190f9604f83e5082b2f5c5f886872c310f96200809f07ca2c543f783332bae21fc8b18157019a0d0c9e993db0b020f2c32643e58666196c18b95d7103221fc62d897918790bc629c8c4c841b1cac401409f84ee0ccc200809f17d6372465a8317069e544443f8df322c631a49078c54813f0d1413b83330802027c10682f118d22e62178cebf0caa100430f95d7110a245c34d845b18d23272106c20d17ae2f9ca8882f105462f7a106c333062e187caeb887f110a458c48b9475195e37d46e1852b08b630a434f811916e206a40d0409f8666100432d865d0e460c5c30f95d72a22221448b95af06e63afc32a86970d3616ec22a845b1ada1d2c75f8325068a1e8428b881f008a182c341820d0b6216bc04f8e6b09620f921b9cc4d0fa2370a13bc333062a105413b834f10fe458c58a921119d2341c8a88d0084ef105418a8333069e21fc8b1837309fe09dc3fd95151b9113fe8e69211175509de2d08333062a0d3c43f9163089a0d1c440861f042309cc171908d2d0a3a049cf87b70f7209dc0ca81f3206e13fc10880991ee5113667e95151b850dce1998315069e21fc8b18415089a0dcc607951518790dce1998315069e21fc8b187d106e633a2226cb891756484408f861286e748442748372882b1004139844d08291f266fc8df317ce14b43e4960d274a187c38481190caa085cb1a8b70889b203418a8333069e221448b88471d7e1d2c32a8897089a2fb46e5861f10e5225e1998315069e21fc8b1827317d637240ca852b1852055c08c80cd05f60ba4a388b7285f70d0c17d444d901a211c75f86550f8a1132439c45b0d35217e94c82d6889b09cc0ca8333062a0d3c44289171102231c43f88b5101a0aa4424860f0c3e2dac5eb91cd0da62f7c1f9845b185214345328abd089a120447289ca909356bc34d869708b616ec2e28d6d07f22d8a0cac32b0a2e4e340ca484786660c541a78885122e2204434885310fe458c2d08dc31be62f9c295845b0c3e055c34d8217019a19549ee8b70901b0c54199880d069e21fc8ad881918aa30f4b0c8c5a90332c543e88dcf14c6372229ccdf90a7237ca406c333101e203462a8b89187a187c22d95d70b42221462689171981203e32e8e00901b0cccba5887f22c6483ca3a8dc30e9614bc3ff8db8872f0e5c34147ff86665d2c441882b110221a443f885902222b8409d82f904b6046414347fd9976018464e44ad895a4804a6947f7862a1f4655794128f6b0c143ccc30b04d22b5a3cac5e920e11da65828bde8c571f8ca33804b0b4e57ea025c9c328ce4f04277804a894b2a9c1a740a7814e2b621aac7e30c5504d64e187e306aa04d43a484a48e8730cc6c44729ab96362236bc0cd15fe34c2360c7b52b8910563f786d6847b4d9c69841fd983e2a4c69841fb98aa01846e4419d8616285a0cdc66308b60fcc30d85110f3614ac19e8aff260e22dc45d82ef03f607f4455916710a220f442f82cb268a571c0ac823d006615cc36080fb0336067456c42278fc2105204ac3290402089c8c483470f46548c04a4725930a4efa391cb9917fa1ab464e472181ae2b7a38cc34523ce416c75287de8daf4f4c97093da882b0d1c58084ef27661f6c33d84148cbb) (q (ReplayFast.packedGroup 6 0x54415782b109361b5406780d304c2067c1b641cf824e027c0fe81cf1a61057e28986ff05b2057c20a972c839f26c46a995cb183e0f1c6a381210a560d1419293e30dc2073c40f8d3d0216044c59e820708fe00842e2813b0366209c416916311a2245ca0791790956112c384844123ce1a6414b89d683fb027c09389b11aa6348c30f8d3107e61ab422d8c1f18d2351c69e850d039e2cf434f891122c629e437e41cf8a2e099419286ff05b206a44be84192dde57d40c18267025d049e04f8bbd024e027c0e78ccb06561b840858d310a565de20e7c09f18fa027c18d81270656030c0ca86e11a62572c2958c1f15f6354c0e781fd0432484a0fec10b023229b409d82f3105221a40fe42198e963afc1a287a1050e09b41358e910c82362c8f184352a7a11d49678ec6839f2bec19586e10216030c18d85131a8e048409d88271052458c4298869281e05c40668b3d05f206a409280f504a607ac23a867d06bd049e04f8bbd013e073c665811f1a4631f43d48219024e354c8d78a8f25224f4c9ed81312ea60f043b59014824f332c30f81271a8e14bc1a38d3108b614ac9088a8110721c2448b91b08433027c05541cf813e31f404f80ab013e1ea40ca81cf1aa646bc13b41cf9a46187c0e78d471d7e34c432a845b0a56086437a86950d3e34542dd83f91679086628b8ebf0caa348c30f832b1222244c48a88b510a621a441586d7042e2cf410c95a705f1073e0e78d228433044469e41cf8a4e048430f831b039e0bd41798235105220d446989130276503c08587610146086442b887d1a622124165844b09c612aa11ac61f0636214c434821901461d8408581fd84fe1b9469e41cf8a4e048418d947514da20d4085885310d21d8410b80a301c62cf411a8218815707f4691409f8156027c680872317d6393c702409f81561c8c702852d0c260d0c04f8da70a260cac370810b039e099432d872b0fde212c9ed8a6f036a0a5cadb41cf81561c8c7028335196a5d2c05587231c0a184c3a181cf1c011d0e43f916316a637cc3ad84f08e4702ac5f583170e4634046e487298a5612f2391c3330156027c6d3861315f62fac18b834b10fe458ca3a8df3078e1d2c44b8cb48c2702ac5f58c550662283c055950918a9180623a8cea89ff0b6c27f4569864a5d645934415864a0d1c37d841489ff1bdc132836512e9114ea69885d2495105637983730c5a479c55c81b502c90f962938aa086e7144c20c8ab90ac10be60d482fb0832094a11dc0d1019e30f2108d6bb18d9057e31786410ac102ae055841501560cac04f8bcd0dc2042c8e6815f1756058e08f8a6e82bf02ac195809f179a1e84370810b12d62f9c8e68bd706660d1475f874b186e2e241e38b99062a30a408c8373050d02ae04f815f04220cccaeb887f22c60c5c0558b152422341c8a88ce881570cac19995d7110221a4429887f22c61b8408580c3062e08ec58a815702aa033408c811d02360f9417c960101561fbc0c5873f02c6256c0b88b6318662de20b8c21702de1c8a055c10b27a64f6c30786d30156058c1328e61052e4dd20b1c3171976454464e40ab90d20c5c309828126fe058c0b880910fe6205c05543e5962a0c5cae58a631b9d0be618b8c5b22a230f211dc3332bae21fc8b19475062e37e48a88dc28423057c04f87431b59057e19582f90dc2042c0af8333062e084457d87e12bb64f6c11d86d30c26097460795cb19d1084617c831702be15a406183330696220c415860104220f1e1a3852f07ca114c3ef421182be0be4061832b062e15a428b86e106660d2c441882b0c020b8c0ca872912c23a4420c8489062e13fc1a38333069622042978d8b237e132c26884df07860f1c21a860f04211ca606186412bdd180618b820d023e16222b4c3330a710be60af8333062e027c66e834b10fe458c908852b1b110b3608595a70a9d057e19582f90dc2042c1a283170666057c57d87e12bb61ce4747955327a6495411d8d8b0da61bbc15992450c26096c16b415f86560be406186e1062e1e8416689f110fe220c8b1882b02be15a413286008ad31d2c75f83450ad118063a58ebf0a5e0ccc085826d04d60dcc3168c9d0c8214ac6c591e302aa10d4a9e81190b3b11d496784d08ad3042cad3828686e7096c13686130c5a1b4c32087c2850f0c4412382d682bf0cac17c82cd13e2220c41580c30dc2057c2a781190b11057e166832b05f21b8411d815f18ae572c6e5423b97fa572c64e415f93e2220c415810b2b4e3afc1a287a12d4a27c444088690216057c621811715c2002c12d92ec82bf27c44428917110221a443f885922c63afc32a874b0a5e0ccc18b81f524960a1c11d80d3019e096c0af861304f659d4369817109d21e7c3e181550c1e046c2ce8600859b0ccc19582f90dc2042c1a2831713e20dcc43f888322c620aca3a872904ca207c9f1811309b2081c010813b15d606cc08c807b059a0684735829316e215a4784472993e2220c402887f22c60ccc0ca8caf0e52370c295815702aa033408c82fb13922dc2394cdf50e124cbc6ea437386660c5c4f8887f22c651d41b942f9862e027c199872918620be44f8887f2a22458c6ce874b18d2362464781950a56055c0aa80cd02320bec4e48b5688a719f433d8e9302ca19044e98e9087cb0cac28b87410e8e10647488ab905e3) (ReplayFast.packedGroup 6 0x372c5b18aa5290a4e94b0688790e161c3c333811b0ec620942e08544800f00d419995d71102214c0ef887f22b64c64441882b0f3a07d4154831704e6183cb0a8215014600c40ae8dcb1b121624a4280a5023a046c43c870b000d061e022851703ea00d41328317013e1e8416c821116d61bec379823d08f2061a11ec187011a17b41f483ef03de1adc26c84af0c1215c2108c3252a95077e04f8035026a08d20b9c5130fce18ec3dd86ef2a8e0bf4ab089c3059256a4012416b81b64fea01cc42f01e900d601c809f006a204c0b5955d0da605cc5de8b9917562f345ef831504ba0444286827f10ce21b48b188b12cf62f9c597927b17e105ce04f8173006a05ac2e987e70cee1aec6b5810b09e600e40ef8c7d18da0ccc08f8b1514d9077e04f8173006a05ac2e987e70cee1aec594955d0656204c28b938903be065401c80f301d62c1c28182e10b1a51c45a64173813e00d40b5803902e631f46368bfd125e047c43f9163042258345978cba82e700d404f816b0ba64e24314955d032a0cac28b80390f4205cc1a4829d029e03b4366816b0ba64e2430787e7047a5e24170429da5be342c1888657022d08f614e81f1047a07a20b9d55d02d6174c9c486290b021f9c1648b2f0cea25cca8087d9065a2ca435d84d71ad6362c1d081731a62351c5338d1482e70c6c29c4035806a00e45d58b99239a2aac5ef40cf981e33d4674403580720654195809f006a033c0b99604850332dc9868cba82e70cac1718173019f1f8c33c804b28ce169c2da890c806b00d401c82e3032a033c140947116790a761408ccb183e2cf408f829c850351c414085531661033e01c8c7d17fa536418b834d019e21fa158c131202900d601c832b013e00d416582b1197631f47278c6c8563027c01c832b032a0b8c01a82cb02e70c6c17982b106360bcc18d8b6d2cee14b46658a132bf230a41a7825f023a046c43f8ce922c6456c332866928925214068844b08861c2c0b9903d209e11e48e242f38d0e355a165c2e30fc6012c31580e7160d0ac66a98267ac12340a11ec89301e61aea01ac09f032a00e4171803527b64fbcadf85ed030f137c8444035813e1f8c0c38d53006a38220c3c09f0fc6061c01c8035261a332a0c3c23d18b5033e8b1920f193900e60c38bbd18fa00e459e816f013e033c1bb8d5706861e844b4832b032a0ba46a98d3d04ce1b940888e210dc24e748f18867033a474a133cd231a7a0114088904d1f8641440a084df1ed611e4205903c830f027c0678377030e2fc401c8969066a2e6418a82e90949061e18b809f019e0ddc01c8969032a0ba4199818728e2129465d4187894a2de2067c0cf177a307c04f81871aae2bcc69840cf819e00e404f89ff0666557436981950656145c3f3909514b2099c5cc8b8917ae0a4618a944084cf0ccc133829117fa2bcc64e4291898e2c8c5798b6285032ff4a388b2284cf236c5bc8bf1197637941a5816f0222150a11fc7fd17f900e604f823f0522099c01c8bbc84ef0d0413b403986ee355c6988529068606a41408d2307e60ddc6ab83410f3a354c63e868b1a7a1b94088850d070a29b46a3811d09e2209c43388c5125a00e2148c1a90fce0b742f58865052207bcb1480e90f2e2b4c26b4277a2c6456ca24960d019a04649ee955905f5099e11f81a904ce09dc5cc831504bd0a061958e210dc256ec02491e324164fbc921826b00b60b5a13bc3171335099e04f8377066625a45f88cbb11b638241338e2106d21f046f2426786ee25a47048cbb162a36b4345941318522204441811d10d2231c415880500723792130c52d150908fe04f8195047e0b742f594ad02d508fe11f80cf183e034e0308d30819f08fc01ac52d066a033c5c48bfd1886315c18b96490dca044443f888114da4edc46795f922c621a408e811b0e1e1c2c61e94490502199411d8034819f033c5f68af31b95033e0308bd700c214b419a87c5062e24bcbaf95f9185221fc44080d3019e19ac333811b22b621a4a42870b0ffa36e43e086e5022200d4140423f813e061c62d8bf1047b355c11aca2b1b9d061e3f18186824f0cfc11f409f824e027c6a8421988ea10da0e7cc3d03322d8a093c127013e2ef20a8c6612c89049e093809f1aae05440e7419f833e355a0b8cd57261a354a0a8c171024e0994192809f1aae145c0a883430e5608646a3818b0fde4f6c401884b0dc21d340da829723cd0866adc865b1aa5054604f815083fb048492e4171813e049c6ab8171039f332c0cfc19f24f505c604f81271aae05c40e7415182a2307a0b8c09f18fa355c0fe873f02e234c20f3c1a905ba5aac07381e682e3572c60f865f06560c6c9b3925d129a0464429886912b62cf410b81710c3e042c3708d2283fb0cac28b809f18fa355c3f793d30c1e34c4ae593670cbe458460f894d24ba033442988690232085c59e81a905f6238412941cf9a8e2d4c0cfc83b12a608f2093c09f177a073c093809f1996067c60f82191a462bec1e38d5303fa351a10cc61f013e332c08f83391a7a143469883f308b614ac9088a6d106a042c45593b10ec107f65828d3c833f027c0a8d5cb1a6103f6286811f067229b409d819f09ce209c414870d0e2e458c1fa88c702a2126c06780d301fa0db20cfc50d023e0ce4536813b09ce209c414883122c621c41fa88c7126a)))) (q (q (ReplayFast.packedGroup 6 0x4ec415888306a629246918c1f1aa6332c048c0fd1aa1011e003863d006200ce08f80468063001c01a8977006a00c437b93db0062001c01a826505b654c437b8b6b0c620d9430780c1008a4cac3ad82a904e6083c05287a921264e7c7b9908306a61afc2b9803310fe1bb48b1891b123e5cf4490881b01521504048975e814f14349cf908306a6101c24793b4806300c4053803504e6001c10780c10ec20d847298045052e4b2486c8f7d20ae00cc0bc8841103602c40548485012203ac7d940a7800e00d401887ef0c7a03043b083611c46394a04fcc431bbe56b46dc4031806a04d4003832901821d840858ef5006225acb58833d183d011e0678c0e806b00d40238c7d000e30b43378d511996027c113819e813f001c3378ccb04ba047c10080c10ec2042c0b883472c5a209c09d4047800e00d46168035013e001c11380c10ec208044c78047144e064c33783292312029c0558cb51976047c92e865f193902ae00380c10402263c0b6876102160c5412e827b10d252a2053c227066608046368d07062a097c1a785a1035a21fc67e8ae92c9a1cc429f409f800e00d4100898f02da19bc19980c10ec2042c04f80ab1ca61b4c05382808157001c060876106520d1c51b409f865231b418a834f014e220436988691ca609ec12d899c806b00d404f8ccb0156001c4cb898702e102ae052809f806a02ac6478c6d013e001c4cb89870501027e04f8bfc819f340466e8a9319d102ae003803501821d84085831529b25d2c441882b041a047c09d4035806a001c4cb80350156307c003898700b102ae01a80ab0f8a0ccc003863d01821d84729822902161b4c0b680a7047d02ae01a8333000e18f40608761130e394c114810b19761b4c0b680a7862a150c1a74035806a029c6918c1f1aa20d043628d30814f14b40fd815113ea57e418a8bfc806b00d40038329014e355c60f8c7d1a463a3caa9833d1a7a351c1f28d310da6143409080d72cf608bc0ac40a78156001c06080a70ec102ae62d8e051b9e2a4c6d640a782163a3c4b58030806b00d4052c0ab1aa100d601a880f1b5100d600380c10ec2029401a8d89191e1fdc61840a59976316c18a8818806b39ec085896b0062145c19987a10a5e484c75f874b1cb21a0c08b93ef00162dac762847d006a2ff4621974b0a1a5bfc5324035806a027e65a8a93193900d618a87ff0fa236e2018cdc307ca31346f98a8b1b39001e04f8035064a001c289863b152e56ecbac8031177a2fc45f686e102160a5c5eb8b152b7257ac537806117ce04640d78b888063027c01a8325000e56ec36985130c765d6401880a5014e354c665833b0e265674ad2892c814f00c419a8317013e00d419280072a8e144c31d9759014a0d3c441880504ce56ec37986fb08ee029c10a958c814f00c406780a5813e001c01a863b014e144cbac80a4814f029c18b8211006108561b7857a84230cd404f8007069e21fc8ad84770a5a30a4a428119030f1c244bf40a7862e00c401a80070a26027c31d975909b20c9423b8e210dc2030c9f1844f022610dca5895f907fa0fec32a80211d26020c1c08ab08063027c01a8325000e144c31d9759152e355c0188187014d00c604f8007006a0c9454b8d57062e551c11a8030835f0c94add86f30df618ec1e88ebd15723a4a0b4d163033a38e4a2481af019a02dc069d2730041001e01a809f2abe001c04f803501a657ac0038bed013e00d40698bf12b722f9c13283250f42145c5eb806117120d0c4d084f115661cac496820703be0b5c384874d02d2212a069cbed026a0d545d5876917cd001e04f80072abe00d2025c52506b1001e00380d31996354c025930d1aad012e01a8325013e1f8c1aa8d471a7a12b40668d3101ae307ca338679009616d412940d3800e02966a980351a7a145c04f81351aae099419287a101a6351c0528c1f06862684559872b040e077c16b874d1dd1077e095812918c905a698f875f019a1b4c212825281a70d043888a46814b027c01a813500b3034c6ab4007800e061c0538333062e0d3c133887f1102456c45591630f3a0c5c98694492c1a52149d285fd19ba016408d870f0e1633cc674850d07e6110c06880a4814f0c5c28b8333006a0c9404f81df014e4f6c9e986fb0de605a41e882111a0e047c58a8a6d0216053c6b580e30b450846a33875507ed029e04f8333014d077e62b8c5b181e0d546268b051885061e0c380cf84620c5cb0480ce830f00d404f818727b61bec379823508560ccc497887f22c611320c3c333062e027c053c7e30cb9001e0038035030e4f6c37d86f3014e027c01a813506660c5c62d89a107a2094c0d8c34b162a0334a874187800e0c5c01880a786660c5c1a78881115621fc8ad91630f3a00d404f852d185251249d294850bfa047408d80a71342097a053c59918ae30c46218c3d04761c2c28683f308860296332836d268a104c31180a68063145c04f8035026a0ccc132832518b654441a189a10e560d3c6fc887f22c62c540aa81570232033416b82530e9a1dca003c00703ea027c01a813506660aa418b827327b64f4c36986f302d208d4051835310fe220c40280308147145c19282d90362175c0f481ef27fa11aa003c1df006a0cccaeb887f11062014440885303ea0aa418b8273030e001c5b586d30063456c98c91630f3a) (q (ReplayFast.packedGroup 6 0x1b1c4bf416981462fdc5ff821117f1028e051816900860c8c11f819d035a034c9ef80cd03720304a74823108ee044c121803101e906e62908043035a034c29b88e922ce0c8c11f819d27be033428a93e30d1610043ad82cd04ca0b6c0dc821b1616183c3698a95053e030c23b8e1f086e03d42c5838707fa00c20dcc8f3111206e2166c52101a614dc47491672ec20ccc4db8c150676304c4d68b7f126e4cf410d8b0b0b32085630b8790833b06b406985210d1610043ad89b3184a309c10a8c1b0f360d0414482a905b627cca39933d2832239c4748599033a459c60c84490cca4c9c6b98b812d7e12045a8856f096908fe02181ad0fca00dc166823f04290cee1998c0b13b63122166c63f08ee259c121423f8666148411f850b171638f4609423f86661484bb08019182508566128afd180d00de3f29213006d05a602180a3042a05a429080d30a6e23cc444823f02b6148429b88e722b630846139367183108fe1a98c24837327c45c5416986461b84089851527c6399c4f597590372141c0b441b9983631146258b85186630e20b4c5211cce5d8429b88e711e622240dc826505b61b040b48c2713e22e320b4c34102d1085602193e30646028c5a786e10226034c29097610a6e239c474916322ce085411f8577103e243c08c80730a7a172c61081a7170108fe290853711e62224bb08353180d085661288df1dd906e61af8c0682af048423340d38a16141c62440a38086055c06980a308ee0c8c06186e102160ccc29080191892141c4f993df11d603344158a508147034c0ab809f064a2a5c19995bb0c76144c23b80c30dc247dc21b811305160a5c9fe83fd07f609ec73080311d260d2405185d503723c1c2908b17083634420abc0d30676055c6128a1511d2231c612847718460c8c370810b183608fc36e863f156a3e820abc52106760c94add86d3183627cc3708e2111d2042c1b48a8281a7034c21d80d30fe208540ab83210dc2042c290833300320b3462e8c4918c2141ca478c3e859b0ccc290896b003229bc628811f2426304a0abcc2301a630942859761180e085460d86dd06c2055a10ac0d30fe208fc2908333059a085400c83170f563122166c3330a420b3400c8c48859b0ccc290850713e65d844db88f311120d7c909821d189e385c5c3423f8a420d62069c043008a034a0abcc231842306c58f852113e617144994045818a191c02240d38a260b342b4862f064a1fbc3df81650dc20a5c1b783330a42044c9f180c301a627cc11f40d38a42239c479916322b6222429e973d1a12055c08c835f019a034c384874d290a314a069d05b05a60c1c0dc80d286df308460d8c270a0e0ad2166c3250dc20b341bb823f0a0e0ccc29089f3136e23cc1c0888906dd0e0647388f322c62224684853d06be04642a743779842118460c42cd864a1b8429d88e711e6458c44482cd066614f408c94751a120d7c2a7836f93e22e1a1afc9f116fd0b36475882b11ce458c08585212422301c166963b18390b36475882b05990d666118c1b184a5afc526433b80a2305a163c1e9058e5a9a17dc4610cc6281a17cc47314150bd626f90bc85e70b6c39c87188597111c4f0429d8cda3b6a140cd2d08c234fa13dc5012b79099e19f8eff1a65090e062863f2e22292a11fcc45042230e211ec63f08ee5e0499386bd040a169434442358a26191c2b44231840649ca113ce95004908565c5975b171908462309728841b0c645fa41fb87e20f4a0d6c7e70a2627aa0cfc9f3193105fe23b863f2b5505e623b80c50c7e2c84525410583520d0c16e8739206a5aac9e193bd2cce18b406d80dd020a1794163802082e3083c864818f2d6505b6a9392f481530cf406b93190cda25444a9885b1076090c0548151867a4cca09ac7e50cf21aea07fc99f04a103f623b9252819f199433488f6819340f40c78a1881574a142a3919a8153065c9a640a780da4784a2e40a5ae863d1a041d4e5251d00d60058486806302240418020804716049e88650801b26148784007800e0ca401880c50c8e46242899469230e027c01a87ef0ad21a14ab980230efa1d940528d8b1d0652cc713801b001a03fc18380df0e3618048b891a327c2540480840a5800e00c428988bc806b001c01894690fc200d204fce270a2622f4525817b0c8e11dc7d08329264e080c0629189230e362c8db80df0c0100d60038031018a191c01a8045aaae389a01ac0070062389c003803128d21f8c19486470a2603148c380c9149e08a4183817f018a46249f787031d0e1b1c3ef84f926b610e423a8386806702f4a614031800e00d401980310402030428b93db23063852018c0330062001c616803501821d84a85846314460a4c1949189008a029466540458ec2542c231860f008a027c3b0950b08c602a204fccdd19e6341c3ce852d014e3dca019c0350066027c37b93da813f00cc0188007006a1f84995809f014a02a658a8e4a814b067c6a8409f9996303c68089f51a0d011e183820512c500ce01980470062024617390948067011c00380c10ec200cc3f78e530c7a388a019c7e3000e03043b0810b006202441a98883105600cc00380c10b1102465248d23183e354c66580911a79011e01a8007008e1bdc16f80c11d55011e01a80070182555c0bd898f0062011c31e81f3013e001c06087610216) (ReplayFast.packedGroup 6 0x148428389f3136e23cc4e68ba882c714841cd83f102c61fea1f8c3f1086e33ec5d38c3319cd10de290850713e623cc44489f117490fc6290816287370e6c3fd8a5d1a7d0e6e1cd8cc719a6141c1e3d48f19890e6e290811f1a12458c47389f31a8a0fdc92e40118022010a1b9c74d23cd00460088273001e02e419180c30dc21c9c06e81a105e90a6626f90ec834311d414c404d817200c423a80f501ba013401040b9840e036c05c419181ba1e620afd5a1011d01e6bb08bb080230f1c139800f0fde0d1c03c819102be06a40d082d904824e3c00841918fe201e4139800f0fde0d1c1e384d92f3e0c9417883f106e64f8c06186e1156606440858297040e1f0c3e680dd036639ac0928075068e5be412980f50fa611d41cd8b3312d62d2a03cc273001e1fbc1e38131086e1fc41a3832505e24f8c06189230c5a50c4103809b1cc218042848078886f0f1c26c82e7211110ae12289bc87f35cc497183f8878f09cc00787ef078e1fc2037c3470f9e1d0403742f18a8e152417840bf88ea02fc0448435129e0fa2008c34704ca125440f81a90dfe068410380112a35109e1328ab300060a7a212c6270df21bc4382899f02ce0f4482e4079810206ac03c441bac22277220cc3b3223101be4cf806e882b080406541cda186073479244139e4a5a548614181810e0602205c253049e16944cf4407ae1253ea1d0c0f301da4d5405f80f307410fe67818f9310223d9a1fbcd2d0cbe35121fac4751a2d0fc62898265082a584a0b2c477064a18ecadd86fb0de60f4455c82530d6e16ac0b243d384020c84a0f43a1808210ca1cdc641084e28f4b98427b8c2a054211ec3230dc107ee28a847f094600dc3f28131024240a455f84d7018607ea007c00f014609ec11e8355008613aca744355ae0600ba13dc00f014608f419e947522c6239c43f802f153e142cb81892f17c908f600783250146010c370810b067a146c0908a6c80a31004028421d8d721aec0e1c5d302cd003e0078042823746d40e1400f801e028c08d823d04f62a340d68dc7035a11dc030920f1bfe458c3f2887f043a18fc062836f1d9a16cc9ad89f884f706b46a6850b14e908f608d800f014608f413d833d0a420a6ca0c853701ae23a48b38db71b8a51b46e3429b8a16141c6ed427b864a56ec289863b08ee1b8406184d9022610dc8fb83fd07f600c47308e93073617541f6423d8236028c19e8d3b0a0e2914a0c41df83ea4e420c3c85d1e31046e00781870536046c0d680a303be08f4285850704ce01846f8423d8a424f7c29b80d711e622244978bdb2eb62f620efc1ad067a14843f2835904f6156c269865500320d54272850704ce298422e8d768237003c0c380a303be0df40d6970305360cf429094190a6e3c4406b88e711d228d469c8bb71a6e456c8b3879d143a5d8408d81f5063e5d04335866710f21b9c36c887a83bf06b4b8183232b160cf429087e5165e0d640b384d3283214dc23b86e101ae23acad5810b1a2620ac56d8b36830f061c00780a303be0f4c3f58323047a0e821e9c0a3001e061c0ef827b07430d542908c3704cd0d5619e852127be14dc06b88f314fe00645ec4187801e028c1aa818707410f0606b8d3687430df4b8187eb067a14844f9941911ce035c8ad83771a724e9432a9780830f0cf4290837d0a0e27cca0c8f1111ce035c08c847722b634e40c39484870301846b0437d9a5a01846a24355801e028c1aa827b2e060cf429087bd06ef34d469b8d2d1e1a2eda1b7c30705fa4c9a1acd58b0fca1cdc597855b0ce23b5c01285dd0f190a6e06183230dc211dc31f93271d9a090c1148205297e134c2f4829b13de1e4a1a4c671004a177435e433b864a2a5a13dc52f0f460c8c37080c308ee16cc31f932714963e847668c3511fe0c1c14d896f13a219d43ef41df864a56ec1aa85130c7611dc710809f01861b848db935b086e0a2c27e83fd07f609ec7308e9306920e643a681df09a10ad628585071bd109e69078d32847f5c243c942318cc226ea0cdc0d703350116551920e801f028c290833d0462003c0218045047e0cec46b423f9a92353451c8d2e801f08fc0078359067a14841b7920f22c6239c13c42678a16141c6df400f8646003c370833d2e06506406b82672ec20c8c69c8ef5198908fe191800f0dc2030411f423184620ad429083771326375a1bbc521067711444c98db6856b2eec3968d4884630ad4118833d0a420d641b7920f22c621fc473892f06750dbe00c8dd086b314842288353110e23344fb89f31b7d0ad6118833d2e06506406b8d331a6e385c5db42318646003c3708231067a148415a835922c6483c1afc9931b750d6643f88e72bae0cee4f98be0856b003c19e852108a20d4c43f888722c6456c46681551ae227cc08c8dc10a9e51e467342318a420ad469985d104610ad629082b511ce0bde4f9853b059b118469642b5801e0cf4290916322b6483c0aa8d711a72046408f854f198909e64f989f71bd108fe32395571c4908c64f98d3e842319c476b419d856a309a0b4c47f0242141c29084610a6a277c47388e905ee458c46888510596503a051c0a317ee06740b480a304f2204c5468c02837314bc367419d81462fdc13c83330a42300400c8c03065605a454b863b2b763014adc8bfb08ee030c3708e2123ee0df42c387032486))) (q (ReplayFast.packedGroup 6 0x45d20ebc57f03ad081e269820688d70d0c9dd43378a5629820efc33703bd090e23b824285f318dc17c40fd82f203f21e9c54b0c690a3e287828e817b02f41e943e58a420f9215cc551057111a60518bfc801f09cc0074467864e53a49368224889b1bfc77940b186863862057c5071d9100060588001015d112e1d184cc888f3ddc85b44399a7e10e46ad443b86562a5a21cc927153d0fc61f88d5a841b350c1068bb8843b1f9423b867928ce1cbc10e4437a2c6456c53e4425a2c6317c9078dd287e334dcae58c2484f309e461043e79846011469a43c788d21184689439b878e334a1bbcc77291e32121b9c679026a1f9411a857916910cee1a282d6864b05bc06442f18e92059a165c31f1c890a660308d3682af35346af815719a10a2e3f293c0846b19e43f286b8844f19e4693847728564d6c35b843515c615f42b088ff2dd501be2978ae31d3219e4a5b86b70bbe01ba10acd63291e34da106cd3f147e34b2103d58b0e6e4b0ca90862c83f71fac87641d783ae102a0dbc3f71a7d06be2838a9f08fe4af20c8c3431cad05963d183472a460642008c01102ca1e8c139800f068e548c021819188c60c8410080c501720f4c1158ea9032200820b2c04300220c84139800f04024c9c008804304e6003c1908201018a08ac3198ea9230602e40d78e670fda1454a7480cb1c2a05943938b6f09ae0374ac589ef044e1e3c0db8d82835f010c008832104e6003c100932704e6003c0088043046a1fa41908201018a089400191830a66059414c40118022010a0d6d33d28e65064b1c8f1082cb02e411e80c30e4e01e606e81a0802314840fd8333003207ec0d7801104e6003c03c823d02ca141c10381ad1be200dc19242079bde0cec6f6416586460cccbb093df136e3c4406681192c021c9c0b281ad040e099416d9374840f343c71f8cfe82cb14841998f1102324f7c066816504ca4dd414b92152b760c5c5f9407983f606bc0088273001e0c8c11e80790a0e081c0d6832517ca062c18b95111bb5081e28383331bda2f8cadd831705160a5cb048cf706864bd4507407984e6003c00881af03f608f419985212ec214dc49b93df1e2223cc38480cd02322224b00872707ce05940d695d700f105960b28d0c83f706bc290801104e6003c106879b0f52142cbb0853711ce23a48b188d1042a08f410381fb270a26fc6a083771a960484a0782cb0df907ee33c91671742333c663831f25861ec4664860f03f5081e1918d6119a6351416d818b084a0d0c2138d4f040e0484393949503661c242a642158a420834285853711d2459c47391632ec206bc20080110d1609cc007834105124cf4a39960d28921c242cc8119019a08f4b00872707ce2e844fd8cc7063e2d4410a84b4841b06bc008820d05e20cec6af803719a25c0cbb042f19ac606b46b0420d835e004410685072e06557c6a0420daec20e6a0d7c521035e25c40d78a1511d2459c463850b2ec20dcc0088273001e08f4085820d05e21b743809741174226fc5dd42f18cf20c8c50a88e722c6331c4df881f1a76081ca078727019a3cea106cbc516aa35120d7c3730a420044139800f05e20c8c11e810b12d629bc08c811f041a141c0d78325053626fc6f841af952e56ec67d8ddd052e06ba106c52114de047c4b58333242a4f7c18b80cd02ca08345d889bf17d10bc61b9801104e6003c191823d05e2141cb818a971a890bc608585212ec214dc47488eb118e20ac1788cd11ac626fcb1d8d4c85e3042c19187a1152e56ec1788cd31a8a1b4c379828b052e0d0c4d093d913460b3c3a68d4e86e709cc0078341261a0dcc2858a152eb63c44a0c947311d20464066870922ce4f8c11e9601022600841f38ba1198e1b745a84373a61a56e4290801104e6003c1b98323047a042c0898a6f02320fc42838437068610e45f295bb052e06bc5ee443984ca0d042908317282657e4baa860d10fe110c97a970704cd10de98683410a422e9c18b94132bf25d545188ce687e31484537811927c64c341a0941928e648540668709062e580401083e702ca2ec21b9c01104e6003c191823d0736141cb818cc71a761e84add82f113420d0c13286f3052e0dcc4d1439b847a044c9f1834104e6003c788941928e6046406687092c0200841cd83e7868606cc735439b82ca33420b1c03107cd0046021823d02264f8c1918163002209cc00783f10736142cbb084370ff60d0c13282db0e561c14213829f040e00840d99375121e153408c81250fda1c241b297691d66497c0c18b7a886f08f41f8839b0a165d8408993e30646058c0088273001e10dc1a1826505b61cac3828427053e081c01081b326ea243c2a68119024a1fb438483652ed23acc92f8183163a2d845a244378a16148421b965113e633c221bc8e711d2458c8b381a717525cf45d0439b87e208f408993e30646058c008839b04e6003c1a1826505b61cac3828427053e081c01081b326ea243c2a68119024a1fb438483652ed23acc92f818316f90e6e192976119a20e6c67c43f182c60044139800f03160fc4285889504e6003c008816303160fc4285852115fa10dc7078ba0886f069c51f8947139a33121f8c3252ec2334476e8bb0864b1484283970317ca39b467c41638086144c00882f104e6003c19286f70f8618bc27f8b4f047a042c0b1439b8666) (q (ReplayFast.packedGroup 6 0x36dc2288dd68273007c07bc3150e0d03262d0801e8077141c54f847f130500be1a28bac803f007c021805104e600bc71f87e50372156c163865506a900be02180c3019200ec1068445041a0a1c2909703008601441398d371786114c24a81110246118408288eb168620ac56d816f005d00ee06497030086030c19380f7063a11146968d3f090a118401d8c1a81ef1e8c0218515117a09cc6c580c92e06114c24a834502722c62064c051003e1cdc29780430a2a09cc3f0832b1d1e3bc454784a7043e46b450685210b6216940f6403ba3225dea017c0c908ea346200fc051003e5c0c290853711ce23a48b1916700764dac69d802f281e4d0c04f8c1b019a331c58c820c8077350c6a68d3702d2027c21c401f80861f84195801f15f600ec07b4287841a11146ad40d195da58ea028c04301a210ec0288521050e0c541468d691bcd0a36143831500a2034413980430a420a342d084bd282630a44438119119a27cc6ec810119ed0a3629083332e96221c46689f31b7a1144623428780a20344139804306561b84290810b087635046ac8d3502463ccc1f3816911d6333c6a5882b2b4e0402140c60f0c8218bc34d8655051903de6978d49008a3072028c051062a010c06880c306561b84085833308e65d5457580cd015f1154a25405181a20cac02186e1021610ec13980c30a42048c475882b027e01ec09d8119100a5de41438051015e065407b8101198e0fe417187fb0dca2da440485bb03e22cb2091c9f3050214ea080cebf0e9614bc19586e11b16030c091810104da478c74886412ede54f42ce40f782165de402180d108760cac14c80f71a7e09e48de89f281ef0bdc08588e911d6231c41595a701ed0a6666282eb053103de29780d10086144c13987a3068a1d2c75f96a523c603dc23e953d15e2183c60d82fb1a5903de26584d128060e5c26f40af81860cac370810b0876191c8c391891cf64fbc3418ebf198a0a6402287fa80a301443e28d2f1a76352423086e513e602bc47488eb027e231c40288d915e22da43af802d090216f42e180f728b50a1e13980d10656010c3708d8b021610ec06184a32c76048426c9245104e20ac806916311d60ba4a07853b019a18041e34123868e1e8c3a582871d7d034609180d1088a2a346a04123953603460688d5f062a14842d084bd282637f4686887f05861092068c12301a20c5419482c306665d2c44388cd0a420f064f984bd19f10ca6199974b10fe458c18a832904ce1c1a194c51d242a483c069415780d603d2091c0d10a420c542d0833305364852068c0d10a5e14840918c25068e0b0c194870915c62642091c33d2e060f02068cd4d14b6010c0ab8123013e356c69b84610a76239c47688eb22c6245c4158805281e58ec06680d101aa042c086810f10021b8427183011fee2d0a091c1210a36010c612833d14da042ca748bc302460fc2272c7f12425138e9d085c50cb21a72263c3452a52101448791f90ce217aca778570895716ac169445980ce04ba194ca8119a1009e073802683db144c06181950dc2178c0858d8b237e134c52c84d109fa0e840f68f0706522c7a1aac35507f21dfc6038f331835114e6688f331a850fe65d08f3317710d566628f331a590d2619e84528593059c1a486b8817f19c422c403b86561b840859469001e146c251803b06520a6201dc32b0dc2362c92293d30c5e4f6c2c082c90dde51a40ca80c30802145c3d0834524aa5a94919894f127e2be48f182d3001600ec05f82dd14b2037c78483f886530ca4bbc8cc486535de4175c7fb2b962e8214cd779180d089e39a95a883d3031432383292311027e28d80430266004404f849b044e142c29b88e922ce07a44db802f05d6028c3d7821d13f907a628d81e9044f027c24d81330022010c641951112d60c4c465409f8266004428d809f0a1614dc4739163044e2d4c64242278a3607a628589e2813f04cc0088043013e321464195b91026320204fc1330022010c28d809f102632fc090973d0512497441b916309c6235447384ab0a7610fc650409f808604cc00881e9197e544404f88da83d304cc00882890a0e56e46544133808611dc28d84a304e6048c285831d03d2030c29b88e922ce1ec4307935b02661f94ad586cf05c204c409090148267010c0618123063a142c28d853711d2459c3d8860f11ce458c09981e9080216840178227184507a60918ac709ca048c2858288835f2bdc50c41238086048c24d81af043a16841aa8c24835f048c24d85a11abe131c6a14123808606bc40984e700860a6447a81af102609cc23b851b024616846688bc303d204841a089b716a603f45a1925d09c620dc0b788d5207a12ac21f8d36853306bc021881309ce06bc02188130b420a6461244c78a3627cc28386e5257659ea0d7c1af098e139e2d08d62898f1684adc8d5e835f010c31d8e2116d60da436981af098e13962d08d44898f1684adc8d40858f11dc31f95ab02f107a647a85eb03520b740f482c72492387a256c7892095126e21d804288bb34e42308d5c878f0f1c22e4215842a356a22ec45d1a6512566128d371d3a356a247c34319f1117622e8d1687370e6c6664487ad3a19ec4b14381870234d2242cd2d1d3a34fa1e0c3c128310dde1bb8c7e88e7148419996ca812b1e8c1a380bd2a4602540ff86430f6a) (ReplayFast.packedGroup 6 0x624061803b0022003c0f4819500a6027c31d8813009213642238b9680a700640c4800f03d2014401d801100b6017c051850700a6329a051cedd00a1017e00c8189001e07a4028803b00222e545cd850712c9016e00c88db1c2632b2028c03b0022016c641850b0032321428f81890186003c63c89f311d2459c0288b8f24ae069c25a8c7f0c1e11dc63b8371035d014600c81890a2a000c1a1805080b700ec008805b0a0e31e202dc011007600640c48c85051231ec024837680a730cc64c403b801e00640c4805311ea148401d83152826221c46689f306665b2c06684bd0b420044061847701ea016c051804900be2a3424740a388ee0c546788bdd133603f453b8b6480b700640c480530a4200ec18a9413110e23344f985a1002237740248a8d1be1014e290803b062a504c44388cd13e621fc8ad84bd00a6016c029800f0686017e01d8521062a00640c483332d960334061941310fe221c46688831056003cb2683010dc2042c29d80af027d016e3fd961919cd014e00c803b0a420c54a098887119a27cc6f5853b08c2370201dc03b063a014c25a860f0a3e142c29b88e7001e00640c4805b11ea11140088bb9018611dc70f92491a5a10dc714405b8076111418e80530a3e34fc02d82cd28ad016e307803b088a00640c4800f1a7e18740618bb9008b0c9c8c4403b80b6011422980190312014c008832b2b76204c01d801903120124056404580a6147c02f8d4313e6239c8ad9163001e00640c4805b11ea2f0c029851f0022030c23b9449274a09dc69b8443008a2d0a01dc01127de1b4c00c84a300764aa426c8d410e2242ea02fc05b00a6027c00c8189102618ec19580111c3e012437091e31a7609ac02f405b8146014c00c80d11e66047c02d40d18032331c283839a815b10a469d40a38032028c00780110032062428a83430006014c28f80ad036e5cfc09140ad8032062406187610216014c1a0851f0022003c28389f3035a4cf447488ed11d6065c0d4885310d2213c41580ad177e34cc59f837115b60fd402240ad80a6523c5db8b3702de085c34681d081475c0c10a405f8682003c1a1851f0022141c4f981ad11ce06a4608405b836e4972029c01900a611146a24053802200640c48053013e358c0248d4e80a7014c00c845c80a700640298cd31e663512029c053002200640c4800f0186358c6a7876103d2042c5e2819500b6358439f805f03ce2d1202fcbc502de011423a80f3114e346a02dc31b0032357400783430eb614ec3f788e911d64f6c434882b100a1b4c09d875f04fe202408c870904b626245a24053803206240618d630ec2042c0684045838a0c92001ca23000605a2021d1d50d6d00ee088803a801f014c00780a3088a2a3460d400f80b6014c1a080a30a42003c021805f008a141c0698c411872012460d873b188901161a0805f0a42003c02180ad008a312461c8049291e3112022c52100be02b4051800f008600644f984a111ce01140ce9163009209e2056c0a30942307202fc0a3136e16842838c1a80b7014c00c80a30a42309c52a8887119a27cc625405380a6016c007850b00c2017c5438c7680bf00642228a8d06f9016e0298061067a14840078043015a040407b804904ce1284650404988ee030c31d8e210656204c3b095bb1b1601249f7920b00be016c1ad40f7813e003c6db8c9b0a0e03da080c0610086148400c837d1a6e27cc710881311d20da41c088c711b231da056c0610a42003c0568101193e003c6b88953119a067a080c0610a420c54531835e815b00641be829d0a0e2802029c33d001e00640568053195a141ca0c80d7194502b619e80191a8a141c3de8d3880a70cf42908019062a295444396cb119a035c4f98dc0808b028c6128445183500660088018803f1f9439c84c68033011404f80ad00a6010c0808521066600642908045003e32cc47a89bf24ae12f46384101808a007c6418c7b0a1626fc0284053803e028c290811d066202b400f81010a163a1402941018a42047419880ad003e014c06b810127bd0476056801f1906142c19e801f2832035c63b40ad89360112028d76118c50116008801f00a2327c28e80ad008a25c465e41018a0e32aa022c043008a007c0288c9f0a3a02b40f48b9b062e544461484bd1962046408087fa80a302b4b94846100a102b600f8c7f008a02b4641804318ee28fc5c780d5868e1e8c28a8168815b007c63f80ad0089032608e80d502a502b600f8c7708c214ec47391631a12318c4768917015a31ec75f86550a5e010c0618761003e31dc2308afb19020404140812914f6478c63984752edd02b602180c30ec2042c00f8c7708c20342029c01919410146290801f00a10116022800f003e028c0298c9f01ae4f7c2838ca680a7148422880519132141c64c4045803e028c0078c7f008a31da00fc0c900a2010c02981730266007c199974b110e233418a8051027202b40dc851d07810326546801e80a7007c18a80c900a61c1c15a826728261184b614169864e22f410091d3135502b60568dbe82730a6c07b4053803e010c28a840101860c5402882730fc20cac57d821f2ac246b450681950ec2154439a810b1b1604e428381690a5e3a3c77884a712c646fc91985b10bc60cb426884d314b213f4575844f0742392486c858d202a014c13841699882))))) (q (q (q (ReplayFast.packedGroup 6 0x194c31f43f987f2111a333d0bf0d1e430229dce5b04de04ba1fcc4250c3a06ba1ccc24725a50bbe92e83f884730d0c42f421986663a64a3384730e12291c25a4127866614d406b920f145620e48b183f110b621fcba59413084a0bbc18981270eb208e410d86550a7a03048f5881f1d9a2c0a05bc1690a4e0c94295833306a6392c306887f1102220c27c80cd01ae458c8ad885310d220ac29a973d02aa4d9c23981190a76086c297874b05863cdc21284b502222b6c13b8b1909a60fc473793e1099a22fcaec83990c1e14fc05b82188cbb195433c821b15920c92304c6091d121a3c34891428cb707ac0f882bd24811966214816909c6337c280433f86660a3419f82708caf174c2ee813e8c9b074422984f103da31bc13b464789be43aa321c7eb0a8a4dba320c79d0f36086a1b3c31706ce0d3a31fc545212118f6345863b8fda120e2a48685219506161908483045100ce1908033030a120e24182248c731a142f1463787f22b2413f463587623d3a20cc3bd083118c62b082ce8c5f1fc448787ec8c570bac33187fa8bff0a3414c85350a260c6439441cf8c260b34192829905d60d4c3cd8319039e047c43f8859298e08ca2b4c0070336118623080070bfe17f2230c33306320d2c43f888122c6459c2b4889b0a3e393415a419b86be0b34228846102d2066c1464629879e49da313c3450ac239ac52f4623854a09941734615848249ba0d1c61513321c740d1461fa626185e49d91630a9504ce18c81328c2b266430a83b907563d0a30acf39076643e2309c333067a0a32304d147228a1a4c899419b833611722ffc3250a422a4c29a4187830e05422fec0070a4d155e16e85568bdb0cd4bb5440ba66e14020eec1dd0815178e3f690ca88cb117c232851e8bbf17fc78d45d7a0a63a322eac00707e1174608f83530c9a5e122e5c11112d510ee0d78425156e10ea2e2c581053d17062a395dc87370fc436e839a8b7b035c28943ff84ca19e40d494830dfe26fc1ff82532e9257322dac5ed03dd16ce00387f08b4f060c50845a389b240a201dc7530fd600ec817400d8fe200320ccc28d033214022cec2ff2af5162e1998a1e8b1318741e0457ba2c615ba2b9c27706d612d22b7d20f06490e961cf83a52f5915a614d920f05f5154e515832489035b4c240454f8e5e1bc48fc82690f1e0bf42f584068a970a3490782cc81ab059406a4471818a18fc23b8434870b0ee4238423b82160e12001c003047515260019572839f000c0e740078006001a2a2c00313090196001806488e3000c2384543800654022a0c0032ced14fe00194f28a7b000caa2453b8006552229cc00319f914de0018b888a6b000c62c453380062712293c0031c0514960018e068a43000c6d5451f8006362228ec0031b5111be001846e8a37000c560451780063752289c003181d142e0018c6c8a0f000c66e450380063352280c003199513fe0018d0289f3000c68244f38006341a278c0031ae913ae0018d9289cf000c67944e3800634f2265c0031885131e0018de0896b000c6f144a780063792250c00317cd126e0018dc2892b000c6bc448f80063672242c0031a8d12060018df488fb000c6f94473800637da236c0031bf111860018a4888bb000c691445380063452228c0031aa1113e0018d52888f000c5cc44458006323a21dc003194910e60018cae8853000c63e4425800632e21fcc00319750fd60018baa87e3000c5f743e780062f5a1e3c00317990f060018bbc8743000c5ef439b80062fb21cbc00316e10e060018b2a86fb000c591437780062c6a1b8c00316610d7e0018b3c86b7000c5bb435580062de2198c00316cd0cb60018b568657000c5ba4329800611b2192c0031b990bee0018dc885ef000c6dc42eb800633a2166c0031a610b1e0018b62856b000c618429d8006313214dc00318a90a660018c3c851b000c60f42898006315a143c0031bbd0a060018e0084ff000c64e42798006372a13bc0031afd09c60018d5684cf000c702421f800636b210dc0031c15085e0018e08842b000c62d420d80062fc20f6c0031b0107a60018d6c83cf000c6be41d18006321a0dbc003185506be0018cb4835b14b4199811f2c12484417695ec834f0b7ca4c419f80ea019c1f44195832a594c0cf83270311067e0ca83432ca606741e8947d027e2ab41368e70833b18e4b32419581c621ba0c4c2012cc64622005c00b001202f406f41738e8e55520b4c0031aa9054e1e8899f04a904fe3d287a7004904ee2bf942c82730bf47c4413388ca23ba091c0032b6a2fc208ec003181e33a45158baa820341ac952908481ef442c829913c81a7169423540af800602ba068c003197658bc70540af97322fbc9b58bde815b000c6e6967f1939029658a94b48147000c5cc8bef15222f7a04fc0a5013e449c1dc9106813f0ef4b8f400d8006194c006405f80062ef4b4d8c7c80b752ac012405980061c92029c00300b2307a028c6e92925012672a936b2c8e34fa022c733158500ee00195888033000c6e740118e7e550a007c167004a177435b400380760044024805f0006004401d92570e0e0142001c0110076012402f80190312030c28a800f0006011419683430c1e016c029405f8a0e142c655405b80a200ec008947f11d2459c10d8f2e80a7014401d8011003238ac65f40498032) (ReplayFast.packedGroup 6 0x393425e81cf09c217bc54c40a189f23934175407580ea4b0cac5862d212a1cdc0c191c5014206dc3c285e50afa0d9c2ef40a180ea4b0c0c1824d212a1f9400391c5012a14bc39b81af036e0a7c0ab8181035646fc26884fd0916008405d80a0830701d404a852f02e64b0c33d8ed72b1618b439b90950fca06bc0db890f10421e4c0ab81831da9055e003908b0b8e0d7c1ad8371159a0dda03ad0950fca0dac0db80070a5e1cdc3d1829f0646044c28a80c30416088c18287d502ae03cc03a81c10b1a1e142ef407588aa145419181af000e562c8e28075073a0cbc257823f004a386c70684f90a260bac2de862b10160fd211fc6f9047d0cbeac583fb27c200943c294a72dce38341b841579cca13f4197815709fa4a6c75187850ef655fcb9589070345088e1b580c30a2a045419190950fca001cac5852f0e6e1f7c94e8387044610d473280ab129e4a6ca85877b15cd088e94e80c30a2a06dcac580f3044616343c292331d5d088e2d794591cd20092105c0c30a2a04540db872707fa399407980eb24e60c1c10587df0d064a7496785a5070e088a1b5d0950fca11ec0db81af08ca421a1b3d77308950846597821085ff4b4c2a682cf05fe3ada197c06d279d07663f781d90fd50c3623f829a86130b1c32f83548607537417142ef8d6e06bc85882ef0ccd0bee25f84c3083d0bbe85886910d264312176c1ff04a50b462db85ab0345005600d801501bd027e04f83ef036d0b2693b83a4854b150c7fe427786420d1492a8739089a1012125c38d036d010e9678042839b06dc48e91d90399054e37c86f102a501f603e81b684430fb420c81b683470fa40d181b683db5cc40db41e986d606da0f3c941022221ac9ce41d18646100a0dbc1b708a506e619a91cb238d06de00382770632088427881e9036e07b4003827700d207440f381b905b60a7a0f3c3332da6079a0f4c503000e09dc18c84bd0a5607a20dbc00704ee0c640db8221aa2212520dbc221000e09dc0f48061036e0c64b0485030e7e14b43e28c2902323cdc3264221800e09dc19a81e72da613c20ecc7a90d16049a041c0832991019e098824100ce0b7404741d58ba61cf433b81b50b71070648390b8823707648f6822107de0b44125813f0b0e1e9c1878303061213d43d0830d057601cc0e081d52386046c0cb8119237e0a940a780e304aa195433f82ef0d1619640938069181a139a157c33506cd092e8f681d904420fb495b84bf09860fbc168824b06f610b420f82bb098a130c03981c123da47048df812d0a2a57640a783fb064600941718e5b0c021df447c86b9055d092e95b91ed03b208841f684c307de0b4415d80732386046c8e0812d000e092c07a81492bb2108404c82c8849723e412582450622052caec8e590c0a0b2635b81af0fda1822110c1d923da0b2415d811b032e0882168c1d902364adc8f682bb032e580c2db8419044307b428181ad08a5076615d807303b24b5c2a39265237e49bc11082e1047a0e22157c609035d046e95b82bb00e614bc08d817312720aba08dc52f00e6046c083812c8593471420c42af855e0aec03992b7068e1e8c93291bf025a006c21587a3068e006c297823d137a03d410481491cb10abe95b82bb05c614bc3d18073238204b4083811b068e4b0c47c82470e9e03d2156c47f127625049ac86fc85371e6c1f9886127150a1e23c8cea82cb01a42654145851a0cccb6984ca81f30b1c13f816f07cd01c603880f8812b051405e87a3068e548c0ff809502ca2ebc8dd4281889e4c1427142678a0209c4389844e84bb0c6418f83c0849f080407580f1139e04e41274233a3f20b2210cc65513d1049e14081af000e05a427c811f04660974133812705be086429a8909050d086600386791c7e0a2ca338325165211cc09884c104ee0e348044127865e001c1ad812708e651d441b916310ea21fc08f832f000e08641a5853505da1272093c0071d32049c1924267800e13e414d816884bb001c27c852504ba4c3410d425d800e05a410c80070a4a05a427c853504ba21fc49783f101823b3425a8b0508e6011c1929183024d0976003857a8467001c0b48425062a13e412e811f065e06bc156974b1852099c43f84e9046614d2156c00702d2109418a84f92c12086a140c1af000e05a427c82810a4a1f9414dc21b0a5a392a140c00709f205a40d7875b0fd6099c29a8281050f154c1f84281800e05a427c875b0fd6099c29a832f050251041924281800e13e41338535023e0cbc1768315084a030425a8b0508e614bc1408877107615ba140c4f9055e0ab4384853d2aae460c351954e84cf001c1338315062e10940a285d484cf001c25e852b064906be22881af04ce21fa0d7c5fd035e25b2133c1af0ff6458c3439210835f06bc22882d1050217f418c82672a2211f2133c007050e0a7c133818b0536018417d42d1800e149a14fc32304ca0d1440f92130e963afc96987f105a216c41cc860b00e606fc76b85a7053d06be2fe81af0d0a1142143c5fd050e19bc140428788a219f42fe826705b606bc63782868cfb11442fe83190cfa046461486878a560bea33ec67d035e17f4342c069050d19f62fe8319000e15dc3f89511242611f2293c5270cdf114419996d3050d18d618592468833419420c86351e81057e020815e8cd7111c9c384448c7f)) (q (ReplayFast.packedGroup 6 0x2114818907106620cac94482a905ca001c1ad86dd208e0a5c7e0802b00fd09f681e8f9700ca03d4349842f208507de00b83d91e0a0f0c81d805701b241042ca84a306ce2274460903d1296411421f836a82e3131c0f4851c802f036482080171e0a0a4481d8171002e03648208f05049240f41979039052240ec206841d01b2410400b8f05065e40e43fc83b280831d74940401781e640dc06c9041207a0a7c13e9039207649d402087f505aa01ac823808f206241243ae86bf038a18a406c90410b2e128c25c8fe9002e0aac94b4171af363fa206cc3a32076036478283e3075e40f412b8171207103661d1903b03ee40f41ee827b2072223c1ea8fc11ed201f409b90371fd203ac3c591ed1f2e20fc81880d9208907de0fb904b0f0a0eb20fbc3a320760a2c1eb90390d1607dc1d890430b36103a1d8c68b051607dc82186a1208a10fc1b5923128990e8e1d183af207a499c7f483cd07610ece09b8fc087633c1416181372072223c7e043af875e0eb4359904a875f1e1482543ad800e1fc482543ab87560cccb6984ea8757001c29043a9862a28920ddc1bb13710a3e18f816f02221ba499d828e874b150c05e42258fd6359205ecff3200208dc7c7401d84ca0c8410080bd1f460d0c00e822484170484105439d889e121499a8270872b09740d7861d07820e46a8884a0871b132c98c82f6870f144c279931905d50e1627195110a2d0d26a88849a83bf148c0a880d703be0d221c1d5110539077e41a883910a2216c22481de867b11fc10582cc82b3113c1e0828d09c60b3424286dd0a1e0cf41f280d7024211fc0ac829b106a117446395d30dc101fe1d4807e86ff0ea42e7436b875211ba1b3c3a907290d661d48390836f0efc0db43398b8e06da197c3bb036d0c6e22f81b68597115c0db42c3877206da14fc3b7036d0a461da81b685170ecc0db427d876206da13dc3af036d096e1d681b684af0eac0db4249877a06da11fc5c9036d043e2e181b680df043c03740758fca01d211cc7e50a9d08b6003862e844f0c6c1bf4223868a18c2008c3430021084602882c2841714ac13d41f9a562175a0fbc02d0709073e04685b4804f03cc01340c98a5603220cdc0072e0904ee2d5813a830f1f9411341738ab20f4a0b8c57d2845043e2978172821b0d0425240af84e605c2056c1391ce501be4df806e80eb0d1c37140518336061c9618e3f0cf601d405681af000e196402880d50c91014618c80510a161ca413f4051866602bc1fa805109cd02be18c8cdf0e520bda056c19b030e01d408280ad08520d7c27186e926d604448cc894104b621ac231939d078102b60c38105033638fc9e592c30cf614bc0b98075039e081c0d7820b163219540039089035e0c643be8353099221fc4408885004a458c429886922ce245c2b380af015a10ec9b5861d06ba22fc28d837f04fa1a5c270810d021e03240fc81f70db616fc56c420b8f121e1426981b7040e171c8454207866201a41c041cf830e04140cd8e3f035e4b0c9e5824d01ce073c3c487851d860534b738119144e2d841bb41cf830e4b0c33d80e7049203ac39b807502560d1c3d181cf0286474c8f18ac5013e17640db92cf0bbd073e0738187258603ac39b812b0cf614bc0b993cb1c5a07fc84487870efa027c11084c91d624742095c12b01ba06cc11c41c183fe4aaa0cdc1871c7e001c0cd8007064a14ac0b48075084a0c5425e84f88337041405b4187800e061c0b48075084a0ccc29a8325000e0a440b44187830e01d4050818706320ccc003807502b6510444091670159061e03a842909c6185c9b54183a6d6138a050c16508d101d6297958b00ea0b7c16d80a10d162cbc3f2828b06b2049c2ad82570f16134c32a867105fa0c1c012818304ba066c280835f051a0b341e0811f030d06ee42e81508337184c0ab4183a64e15741164157869621fc8b18859023a055ca8a829882af483c1638f1907cd028603a82db05be02840d78333000e02dc18c834f1102459c0ab967d2692183c0c18095297e11820c1c87f22c6473490883f482af0c64270850f185204ce08f84e6814301d416d8501023e0ce4050823d02160b342958a6c8143001c0b481af00ea0b7c297873708ba02843ef86550ad20b3404a825d14810286003807505be0d1c0cd4075826602840ab8075047a1182099c0a102ae06bc03a80072b16081c9618095036e19543169551026602de05b835a826704cc0c1823d078d060e0998183047a13aa0c1c50f059608f423240a182ae06bc00381690142081c9618095059a06dc32a83c104ba117c271861d0a1e45a20abc0750fca156c12b82112a5902861468075000e0cf4191823d08ba066c05080c11d75028600381690f360f0412e938703ea24ec723951f10f101d603a84d306b206bc10387372a42001c297829f0c26060c3ef83070bfe06ec0ab84610142198c061811f1c960c945b084e1239a287c307813883771404166811f051a184c269958b0a56035c0a8883910b6201c5778721078211740608e1b230600942ec81bb0705060e03a84d306b206bc39b8007053e081c3098113064619542ff81570a020b3408f852b01ae054441c885b100e2bbc39083c108ba030423a8e870b5e1694b01957f0999055e00384d30bfe02848a5887f22c615bc2ff80a10632452c44091670bfe) (q (ReplayFast.packedGroup 6 0x5412e809d02b10386191881e811703e400b4063802a052c032806301c24e14a9486550222022c1d082f71456132a045c1470b96022c2508a2b0935051e223827f0efe11a2088c4e3090a10a4166828d0242143c374967b045e0542070c7a90a8a194c26c80e109c6121421481210222409c20b8fe281c3051c1998b590901018e0a587a900ca0dbc03281310a86018c1708ff8811f138c242842907820a3c1af4063802a01940318163011e0384234416389c610a428083e5155503860478447145609fa031c7e50bd600540a587a900ca19e4070821d1652008c26b80630f2d0476b588484811f022c2e8811c8117168414e40638fca17ac33c80e1043a519c09a8b2920a61ddc98e81ce802b01940a5879b011e022c03180d7002a184c2a180df09c6051e18c838481af035c14640df81be121419e845c81bf0c641f28aca81af0a7426582b505460a62047c065002a00be2a184d9003f04c47ff4015802a007c017814b00ca0c9c3a286e109c61214166828d00b611fc105401580ca007c26c802f02961ea43a28015089e138c166828d01ae1b747dd93231f61007e017814b0f36019404586cf003e018c16684ef0a32138c242842908ba0fcc45e850f0dd208ea017c0650e8a03040b182b9028e1b3c39c801f09de22f46c58f63248a037c0178967050e15740df826d067500be0b18745028e007c36784ef117a362c7b180df00ca491415c83a72a5219c403180c103f2135c124861901ea009401e808f05ba00ba124c6a9039f03cc0f641638fca051e3a28147029500563a280a70029027604e809a802b1d1400a803501820c9c1a281172a1638ec1b08ecd2a66080ca22862682970194059c007016611ccb9e916310fe0d4a059c00702d101963458065024e484c75f89bf0fc619543518535064a02cc3bf85d481670c9c19285351d7e1954060822b03e61d62037c0b302c602ea032c05100de01940a3c33301360c6404ed4410109026e26596d30511021617b96d304f10196037805100ca0c8c29784e3089e0a3428786dd010a0304766854b1066183c115813903e6081447f87df0caa1d64166408584ba01bc27180510c3e113a037c05100ca14bc04a8ae304ba1c241408065012a09744df805106660d3c43f916300de139ca8a82f680df0ccc12e96d309fe12f4295827880cb1ea402885450ca601944df82e30cb2191c18c847900de183c37587ac80cb1ea402885450ca60194171909080cb484c75f86750d4e0a5c1a287a900a2151432987a30d16026c04e808509be3eec895913700ca092488f92d11ea902161438085028e02ec06096a4813b01441ac409b80a21ea42a28653052e3afc90986a70d4619d42648671004a0d143d18035002a039c08b809d01360ba442296e7026f081c1af409d89be4ba4110409b81c6067404d837b0b1d026e04d80e7013a3c8c7ea813720060adc0e790eb0582052c25842b785760adc4d7831124da052c04f84af03450dbe17184d90a8a4d5a1b5c1f903d90d762d2929d0be10d66174863e86af0d9416b432b82221ba4417939c862b0c543c48771071d0c568428ff9095242243b79092861b0e0419682c706620d6c1bb83970a461434374830c85e30c5418e816885233c9c868829121ad0b963f5969280ef01dc88242d585aa17942f085b321790b562f285e709bd01c635d807103450b46287835c8587188c174428b83da246416842578586095c1458f3c85873d1416190fc85a344d488d82911ea10ab619193e50ff25b8200ec54901820d8400e42ab8532132c15a82cb03d2434a14fc2c706aa01841be42979cf23afa141c27b1e6107ee26f81fa84fb138c0f4845c84d3001c126c7ed212908ce050853483ef250446486790f361b7423f82ad093213bc1b48ae313ce0bc421a41eb96b20e5a0bfcb5909410076003801d0c71052602884e480c70dbc03141458c9e14fc864401f85b6007a070c6790fca54ea06cc11f09f1026685090a904f63c9203bcf4d04f6445a031c47114961f940c3847702fe08cc7c6405d8672430a02dc45d0756147202bc1d9212901062ae805a805b09a4378840680570d5c8ed4027828a0a2200bd03f002e009c81b8479000e412c3c487f0804f40dc016802b20720364820903d004e24048d5892501c63da2013c02d0082009c81d80d9208200ac81c856d207a005c02b9049096e01c44a590450b220dfa02bc0d9208200ac81c856d0082015c81e80170b2655ac1bf875d0d161a4c8259047239e410a016c041005640e400b802720760f3c782802d01b241042b6903d081a3e5c1ba8283081249c407a9043120a40dc02b84d9013205242574057802e0364820875b0eee55ac2c990488083005c013903b079e3c1401580d9208210340e2907105a240dc96b8fe9008203d40a083b280834a9482a8077207a2114572894b035e1aec35b87890f721fac4df83a6804f00ac06c838b0346009c01580d90716068c00b808d005603641c581a3094640e481e904100823e5c02e92d501da3da2020c01709460364820859501c23da449292d5111a018c910903106b2211421f9044805740dc256801707b23c141e1903b00ae0364820859509b2128c1b3889f1146230c426881503ee09f401581eb049a23e432d82a905760b648248fe90082411c003865280573c1402b801701b2) (ReplayFast.packedGroup 6 0x1c22a847908ee00d4038802b017e024c18b865c81270c5c049860f0c4a1ad428f821f0caa2b22049c3170126087c275850f0f6201a449d844505b65a32049c0a3055e024a051c51101be028c17b40df81be01a407b827f0316135a06fc511014502fe22a83c1059a11740b480bb84fa02b6288862501470fcc535407188ee00ac003847908aa16ec35786b323e20bd42f580a300fa01c41e082cd08ba05a413e85110c4a0fcc20888ad114a06da051c32d06b602144af837680e30ccc2f5802b08f201f40388f0f0d661abc015800701463c94864801701de084c7bd407188f211dc8f886b30d520d0c13282db2bea475406f85d30d5200ac07492f304aa054ca81402b806a11dc23c80f1005608a48ec80f301d601c48e280ad000e02ec35586b30fd610c40f68789053e01f47948f2d04b60a4205dc0f1005608a40758071015a11dc23c8455017e039435485ab0afe10c42fb8ecf037e0024b1082db0175039623b847901e601c48e281cc817f001c1ad835f040e3e8c072402b81e603ac078847900e2065c05684770d4a1abc358803501f200ac8dd91d9068602fc03e835f06aa06b41b840bf817e021479e40f988ee11e40568071238a03cc35786b1006a11540e680e5865a0b1c1be83f301f100aeb2a802a80e303cc038409b8a260a249868214812f08141b292d280e311e423b824f000e025c29a828d0666059423481f9013601c484182db0bfd025e084847900fa3c2c084847908ee01f41278455022208dc790803503f21aa40728f15012e3c72088c479021201f40758efa821311dc056832d058e0fcc127837d08aa00d407cc3550cda0cda05fc1cd238a104a05dc2650d5e16ac32b81392a3a2eb472f40ad806a03c405d86a5064e08ac102820306160e4c23b822902fa11e48ec8139033a03cc50286a90d16115493c80e51ce215c42d785ad03de092405f82dd015a39dc26e40bf824e0c6458a84bd0a260bac03084f2817b18dc21440bb81e600d405d85eb034e02fc23b847906d611dc05d85eb000e1a2c22a8109017a0b743c4812706661ad418c860f069e21fc440916322ce1ec4288851f2a2a141a05ec0bb0bd602fc23b847901f20a4405e8f2904b63cb2084c659032a039207cc9a508f2476447183df03e1038613882cd0cda0a3205dc007006a1fac05f847708f207e407984df221607b405d8f5881bf438414190d8817f001c23c91c5017e03cc07081ef0bd60f2406f40e1817e038416e8479238a093c23c91c501d6001c6b285fe81cb0a3413882cd04c21172070c0f308f2471407094db02f61abc060822881c302fc23c91c5000e11dc1718195004e039415c80e081cb11e48e2839f054e0a5c11240e181d6089205fc0f301d611e48e286b303de001c12980e11e0202fc16e80e3874a17fa070c1ef000e03843f58ebf0605038612981ef000e1e2416e8fab0bfd02fe23c91c50d62001c3f58c09004e02fc0728a2d146604e4af840bf88f247143588fab24b603c409c87df09664afa05dc479065e02ec00386b30bd602fc1e491c501bf094c06bcd65004d02fe359847904f642a205ec47904f60cbc00390c30fd602f48e290a6817b01ec0f78789216902ee35586a9218502762b98520812f11e412d8035064e030423b80971e421a9409c822b140a0c2c73885af1e2d025e01a8093000e025c0f484b505ee0c64336960900e21d142734097806a024c00385210a3e0c64336960900e21d142834093894e07a410f4085866207a41964071856a07a42654027804e14d2032c4e308522b1c0b44063871a129a01ac063002a11e401a87e500ca00dc26b8543026240a201ac01501e60054032803508f21354031814b028e0b64038807d1e3501c60f5835e806b018c00a847908ee5c3403284d521aa43b435990e704b60cbc86e92771e5500560318015006a01c404987e504721ae435e8675017d01c6042803500e208d40a34071810a018c032809305be514c0384093828e021601a8063002a052c3d4806504ba0c8c01b808501260564199834928820e0a049c6790d6e31ac1918265068a1cac33c816b05b200dc393809315c613dc27781d101c602ec0848252812715843b3857f058502160328063006e1364844403580c600540a58065006a024c07083010c0e00dc26c90e3013a0ffc0ac8333012e531414390ed05921a8c2aa8084813b01940a5809300c6005401b860f01c20c041328345006a1ea4ae280f9099e056406185150cf205acafa81d0812700d403285430262024c26c900c812700d40318015047202743f285eb026a1aec7188b0f01250276032813100e201d603a860706e500d60318065013a514c16f82db064600d403883470e560dca038c01502960974032807107060a32038c613002a052c12e80650a861f9403881570caa23747ff40718f36138c24283c1059a14041af850f08fe077a01ac063064600540a5809d04ba0b6c032854328a60b7c3f2879b060a0c2c142818700ea1b840de861301ae00d405e865502ae037c2714035806a039c071814f09de47743ee923300e10276307809d0222051e032814b07ca005412e85431852138c242844f160a1402088c0150296097403280f909c612141e082cd089e0f94287847f0dba0a6c3d9845d018607da07cc25d066628ec1c2409d80c60c8c032814b0c26)))) (q (q (ReplayFast.packedGroup 6 0x18429980a105b6132c03582ef0c1e1ec449d894322c6456c21b8863115e02940aa80c9290a4d1436180fb00060db2035c5e923e20aaa031c2b500c2147a022cb15007a002418c8333000e1fac1a795f910fe220432a854922b6459c35c860f2cfa143c031403d80120c64199800b000e0d0c58c8b15021a0d3cafc825f10fe19540d481b32c9a05ac104803d0fd60ba4393823d14e603a201ec34306660c641a7887f2c9a07cc440916710a6456c12f81a9162a57e40868b1905b600f40d7936702461874184822704fd00f618c810d05b60c0412f81b3036a06a4afc8655163200f406186e1001e03d4956877d165100f618c810d05b619ac03484eb00d20abc1d0400f84120c0406186e1001e03d401e81170206011202bd6ab2c560b14a9f404b800e18ea01dc0b90a2a030c11e81d105be044c04080ee801700ec2a08009000e002c22a802b035e1fb4241806b0a5203c432f895512922224307861d07260974a0983c08077015c166400b807642540058009000e1fb40ec804b06320c7412e89090851012e0ec800b000e1fb42f5806b0a521504004804b0a0201c449d960f0f961954177860f0f62143c2714071ab021402025c03b0a820d4443f804b210d01ae004827101f213ca01dc00b0a82002401d81d90f0e066c035831900e2028c279407186320d34440916710fe456c8b185290f961954177860f0f62143ca8a84e680d7001c32c403b801600ec2a0806b04e2010c1b1807080d701ac85940718a521f2c10c80f0807742cc01d900500d6010e08f8500807742f4859803b0a82002425c82bf2152433c1338319069a21fc8ad80708017042400592a50a82024c28082cd04e2010c08f82e70a5201ec04e843f08824e5c9d2409da1663ff43c4811a8127042400592a50a82002418c805700860b9c1a6887f22b601ec03890b30f121dc408d84cd054901ee85487890ee2046c26685431ff501c621f843d0f9612f42794043832e421c021810080af002418c8092808710fc220908f108a3ea2005c0090086421c02b906b00d614041388199023e3fe4932800b00e2288c513819280170b34280927b1076254c078883522ce20f408f8ff90a52138c03d8fcd047a002c22e83c109da124c9c5407b8226050473f957f01e901c60c6805f002d01ae00483190a820d2c43f804b80120c6404980a3086e13ca021c54100120b841738111008603040258319069621fc8b1915b00d60a4c45e8505143e183c7d180a3070d01ae004831914460e1ca8a80928097002428082710016042c14995c300f61e5403e400b89c649ec41b88d500961214415883d023e0b3429480c11d9a53a422e84ed00163f247e795c303960b2c2f48fd08017124409e807b00fa03d4269800b0712426a021c2e705c201ac0388043047a0a4c4da8eb480d7002412e82e705c201c402187710f121e1c28a80c3047a044c1498b1520e230a4abf85431da64f840358433078a4ab2038c00904ba140413880530782047c04e925d00e219549f1823d02260bb2088c2e1000e1fb424190b30222001c3f681af001209740748093047a02e418d8113052600c4acc4111800e1fb424181af0646150400480c114460e4c1008415052a0a4c3078467031243340a78fd72142432c2828497143e0fda084c00906e20d7c71a835481b3039c04f40438012010c27983f5055e141a042c5430d95010e004825d2c1202141069387043d0026003821b064a002409380d913290026003864102d2086c1928009008611cc0308535032228a40c585d5016e1fac18b802b21662b24221975e8087001c25a8007054625ac290810b04790026003842505e20c9410d8169001245440934009800e0c9410d8109000e1094178821b02d200244c5810c8013001c212816905e20c9408880b706b600ac3a285d502de168400b84731f1a3db4787818d031e068c04f800909a6010a088c2dd000e018408682328213018429a40ef83de060407740f98632028a01dc0070a8604c401d40f78d465a643c640f1835e586420540ef83560082074c7ed0289039615e954081bf02fc25585f0817f17e416a85fa80ef095c03b40bb86662d72056c0ad0bf20b541a385fb06ba1f5a056ca3d05aa17e204ed387010a140415784f2810b251c444893b22c6559493d827080e3097422e80a30a0d00ae01a802b0d160214038812704ba02741e080a307e9027601a808500e200ac345812704ba024c23b847908aa027405180bb08b9028e58a84bc813b139c051850681270064166960905d5021601a800708ee00ac23c845501260214288809d0c4a4e1c49d894322b622bc03181e9268a0a644d382cc813b08341f380610a6d024e10d832507e205a45298534810b087c15a83c708ba294c28f4071806a001c23b847900e2024c3f584df03f644e432182d904ca0ab48858171047e0212049c477000e00d40158479017e024c1d083f1041a0974637844705b60432049c47908ee001c0158035017e024c355809c814707a4056409d800e0c5c04e8b15062e0ccc1a180070c82056c61495110c1a21fc4408119019a459c1298255270e47140f9821f091e3b4c0b6409d8666086c25a899b06b601f41d4810d05b61092049c47908ee001c015803500e202fc18b84550126148419284b5013a143405186b50c1e4d1458488b28147) (q (ReplayFast.packedGroup 6 0x1d14008808e8047003c016802b046a008c005800f006219cc32a802d005608d4382800908520c6405e402380460d0c3a28024806300b401586b90ef20bba012c02d0056003c11a8273000e0bc4012833300320d3c43f800304be0914b264025802200b4015800f046a023c0044023805a00ac00782350015003e016800f0056004403a800a801f00b49c2800900460c64199860f001e4d2c01693850012143c3a283a0801f00b49c2800900460c64199800f004a06cc0da83430c1e4614b3e9225270e143c36984eb0abe059c136853b1759008e007802d270a00241a1860f002209c43a283c109c6143c107831f006a1ec41329738801f003c01685e90b76009416d8197270a0024307874504ba004401a8333069e22044429167109e59f4287833100fa074a007c02d0056008c3c48031013e039c007403586be0f0421484e315761ba40f3400f805a0b6c008802b00461e24018809f2c3a0d0c3519385001246ec007800300be09c416683c108ba40f421b8620801f0d0c01186a304aa00b43be82db004a06d4015800e806300b4011877d0d460b6c01281b5068600ac0038583006246ec1e58255001e1942018c025036a160c09f834300461a8c0b5802d0f120aec9c280110056091401a8ed3044214c40af8ed10062059c246841e806b00940da8583027e2b941898245005a008c3be87890d460aec15e938500120d0c95993e1099201040b3803504e20f0422e964d0c4100d6016938506860ccc00c888b069d008e012802b0d76008c0088845005a0b6c9c280090e8a000c0474023804a00ac35d824700220aec01682db057a06cc00380350f1a4a849f080e50b020acc48580b109120c9c01180b9018e050c38f403580220094422802d05b606d49c2802b0f06134c264855d02ce0a84001805f059a1174165903c804b00b401a82db002200dc33b8025270a195435086a30c0601ec01c812b281a01343c184c90aba063c75a8009002204da026c02d05b6004401582212c3a01aa01cc025005a4e1401a80370caa180c350807b05b60d0c015800709a603dc13682d7025200e404f8089038200c201cc02d05b6004400391e3085e3e340268745285100960169385006a00dc32a86a30c061a8403d867705b60d0c015853100ce022c012813f04da0b5c01c86c90f06020c20f94c8807309bc29d845900da00e40cf408b802200b401580070c320be42c28eb50619019e0169385006a00dc32a86a30c061a8403d8677068600ac28484d70f1a08842c08067004a09b41ab407b805a0044015877706ca1614035c1c900e20d7a01bc035005a00ac01b87750ee21aea01bc03704a60d0c128830b005a00d401582d700f601ac35d87890efa13244cf858301b101ae1a18781099201aa03dc25301ba0944185802d257204bc083807b0f021b44035407b861600b401586bb0f121df411086d100ce532c4cf403784a603741a18251061e0c041859197005a00d4003873d03aa50844f28037248a1b8201bc02d0056174c35d878905f6036201ac02d006a1cf433b846a806b00b41a1803d00d600dc01a873f08d501ae2ee86a101fd00d60168343007a00ac01b86bb04a211ac01a899f0ede532a01ec7332cad00de32a802d270a002430780110aba059c1e8825d0b0a29a41aa8715065900d62848343002200b401586bb04a2094c23586350ede18541104011802200d4004802d003201ac307833306320d3c4409167244a59f427085ed0d7e00f42cc80070c8221fc0b08511006e0b742f581c50eb600ac3459087211615ac2e689011206033c4608328806f00ac01b40118056004401bc0150015004601682dd0bd600441328323006e0d0c0b981a90e56526c2ab4037800e05a4016801109c6143c484825d006e09c4035860f09b600b4008803701c10046003816900d6183c2148011090a489c2714011805a0044016805100a501ae01685eb005656ac17787e50caa002403d8271274a25348b3806b030610a2035c02d005656ac3f2800b00d601ec1388011051a1cfc16e8909059a0f040fa80a880231cfc16e801103525aac1358e2f03fd01ee016802b2b561f942f582ef0caa01c2035c02d005656ac3f285eb05de195403580718032158c001406b84e207f42424063a906098cb154045800e0194242400380060062016c02b002a002c022802d000e05a4227825d00c624ec98984e280c700b401a8271000e1fac22781690056456c9d286550d721aec30785bb00c601842144063805a00d413891632892033401580070fd6456c9d286550d721aec2bc94850e120d041ce804500a60d0c0b5812b07961c9c11e865080c31b7c980921a808b00ac00a802d0e8a014a016c02b005a005400c403d86320cd41a795f911021384a92402d8f8a002418c8335005606c400140198666002418c834f1102459ca88846d003200b410a800b000e0344199818b042e5b4c253402d9c9a0022001c03d00962c5400483192bf2011401e80090666002c32a8003005a0bbc307806300c228ec265406385320bdca438ad0805b001c2f5802d046603f40bc8061011500b62f485eb06460b6c9f1824320b200b40e18e1e80071954031851100060a64a4389a72cfa0f9c30780c1027208a417786b901ea108c3b6854d09f5000e03185110caa2c5418c8333000e1904334866507e6) (ReplayFast.packedGroup 6 0x262000c01d0046007c007800101da3b040738011064e2c6402a8229045613ec16d80968047007c00080ed001e243c011802f09f600c40338228803f003c00080ed1d82039c0088003127a17cc2a8801f004e16cc4ab402784a6000c00387e901ad007e001800f000203b476080110be61544073893d04a617e41f18007002a01343f48058803b004400580370049004600081e5003a004401180510262003c00185db000e039c076802f064e3a1c0714011803a00040f181e505aa003c008800a803b000404682d50006001c2f885a5003a1fa4005803d004e039c6b2401d85aa000c000808d0be216942a881e5009a137400a8039003a088a00ac543003d003e0008003000e003c00a804105aa079404685f1017e15442d285a90b8200d202ccd65013500d600181af000e00d402687e9219203cc865868f2165013600185b31d2d00d609884dd006901060078015004b000c2d98090802b00040078003000e009401c85f9002a0f841ed85b321925dbc29f403980060b540f2808d01bd009600780030b6600040078003000e009401e8041029200e201ec00100060b540f2808d0be202fc06940398006001c2fc8041002a03a41f083db07c604a4037858e804b000c24192130099003e000800f03ca00e40118087000606bc003802500c618f2012c001001e079401c8023010e0094094873f00a607fcb554025804a00040018007024a00f417e86e1028900f6000800f03ca00e401182d5007a014c07381dc80471ce41a2805100460b4a01cc0250002003c0f2800b00a2150c15840359c1a0e3c29c40258002003c0f2876d004a000c00387ed00a204c42a18034804b000c00382d30fda0d140288023859e00761358458801f00e4bb48001003a009400181af001e008c028800904ba187410683c1005745441f34023803a0004979802305b60c8c24f88908047000401292f3002e008c02f40258a2a030c00180070af2170432585f50c0a0f841ed8432804700049798017000e2e74001800f07f200940b78390803b000c003853f0c9e003e8648787211900060018007001e000400e802b00463c3c7ce890f27c603a2011c059000600740158007016e000400781af004600941bb835f21922d843c3876d26990166001801d0056001c05b80010c1e15e432785c10c96030c28a83fb0bea11d42198f6f00460d7c1988333147500ae000800f0056016403080670f0e2082033d23324a90186001800100b2003c1a2890f0e72001c0a4801d018208a417f962112f61e1c120958280b3000c015804a80ab0cfc0018007016e16ec0d7860f0d02178c02a8019143e198428784ca80ab000c0d7828d046209c2015c00f00060d0c017839311fa465a00ec001001e0b5416e801d064e030404b822b00aa00bc0154055803a0304193800f00020b5416e80970456176c2f78003000e0934001800702921ce481a82d30c8a029c23d80f4803b003c0008e5d05ba000c003801d00a6052439c890f05a609049dc40538006012a00ec00f000239742ed85ef0006001c1a18173020a075c3f680eb054e241c03b40018006003c0d780070002007402681490c79013600185b3212a001c02082d900b100a6003804c803b00040078003000e00740a48041005201361f8817f0781010600185b3000e02dc00a8395219100a60018007001e00741a185b30b7606bc16a8029029a19ec31682d90ac209b419d87db0232146405d804102d100a61a182510412255a00ec00f068600040018007003a0b54014804d0b822d1c45c80fe809b000c0d780090c3a16cc86440418c3a10a4030844e8053002412e820d04be0f0200ec0090002000c2d981af000e005407490c9212a0b9411e861d20d256641bb4001801e000c0608ec100020d0c0178393232e00ac49e4001801e000c003802d029200740608327041e000c2d9800f0552001c83c8f25212a3dec02a82e9005207140f083ad1c6e10040008817103a45bc4218175034900b600185b30ea1003e00180390b66003c2a181310b45003e01c80030b6600b400580070a5e003c0a290791e4a4254061805505c60b9c7bd8273047a07140f0802913da0eb4056807f219a15d40bb400f864e03047608047131e08ac007863324663a5a007c00f03c24252016c02d0073002c01bc0510262150c01a8787010900d680a8785201900be0018007072603546048a27259900b600185b3001600bc01682d5012100c600187870b6500b61a384868057000c47e9652804b001c1ad8003035e186c30e832d2eca0dda011d5990f0e071a00ac003000e577a007c003000e35ec4984003805600540018009067e008c18c800e8047000c0294011812e263a007c02b0061000e016802b001e08d400180110316002a008c02d004617a4015800f046a002c0088009004a0d7c214807d09c60cac3a283c0804b00b4015800f046a002419983190061008e016802b001e08d4004800b05de19543a2825d017a01c40048271274a25348b38182800700b4015800f046a002c016800f004600ac11a802505b6099401a800301b60374191841a806b008c0128485005a00ac007823504e20d042b2826505b6004419184e3084e101c52382ef0e120e62012c0250e8a00b4015800f046a0ccc004825d00630d3c43f9163000603340524025805a00ac00782350012))) (q (ReplayFast.packedGroup 5 0x5c00e85b3004a484c016401d8006005c00d8051002608f4393801d0aee01cc116401d847a042c00780030022001c05b86130a8604c408e8ff9063252fc1c2860f1475006e0288011001e000c13b8084802f000c008804a8027005c0078203064202d48c1801b00260044001804b103e04b401280510a86032c7fc4017801e080c19080b51d5208ac8c1801b0026004400181af000e4b346bd804b103e17fc096802500a2150c04283a720020c54331849a8023003c04a81910015003e007800702d20074008800f0002000c0d78007059a0974011864f002e11741a393990a22116c4a188af268a0da4013821100a214bc02185b3089e007c3ed902d2262043c25d84c504b1009e007802308ba144416683f3000606bc12e93990f3624ec24286fd09c5008e00782cd0022000c003802300521fb40288485024200bc284824b00560d7c01381311ff500ae007848500560b32017c0c30a2a004405c800f000e019403c81d0805700440008003035e0ce4284824b214d00a60618515002202e400783c1003a000400181af00520d7c057842903a203740d0805c8053008c00780110002001c01d8659004f097400782cd003a004400181af020a0b74432827106360d0447880cd00ad008e0618515002202e400782cd0a560f040008003035e001c2d9844f27460d7c00f810f0c02033406e916103a209c42148c3b1276458c908940f0a020524242401f800616cc00090c2803b003c00181af000e16240b44017800e000c32787ed2191004600b8011001e000c0d7800702d20a342d9861d219202ac50482cc802f00440078003035e0a340298051090a04840dd82cc80230f04007c00f0006001c00881490052003c0038003002205240d7833307ca02ec09084732692143c28b401180220c5c199834d10fe458c0038017064a545427c4017800606bc168813316c100461fa91cd1c95003e00180070fda051400180070fda06bc004825d0032002c31e8011001e187401540118002000c86181af2196197c34890b308ea266c19c82c6801f000c00387ed232a466c8644001801e000400881db2129004600780010006076c008400f801e000c84a8011904216ca007c0010b5600c496b8011001e0b6c3ba878b254a1334042400f801e00441398003000209d40188007016e16ac09d85f3126215f400181af000e433400b90c92142288c30d861d07360de2007c011000216ac96b800304ea00c400380b7035e4c24bb381bf20aa4b0416d804f001e42a48669005219e04ec2f989310b3e1afc25480170ace43241b3815d0c222282008c2e90f1600c485e400f800216ac00185f50afa) (q (ReplayFast.packedGroup 4 0x2c0048001001e001c006827108520c9c0088201068655a48e58393158a06d449d8645009100460028052801b0014029800500120c6400c800b0372003a002c00d000a0144059400d801a001402880110b4201a428b4011800a01440008044801b0014028800108522d6421c4005800a000400180070b660524329854509b24502002c0010006001c00282e30019001602881310a8602147fc87891ffd00060028001002e0044012801500a2150c7fc4011802e00440018007029200b42bb8073121d004600780c1000600440008005003a004c003872703a213bc01980210eae0054716802d05e609a200ac00100160094028813080030014007800102f65264076801e800b00740098011001e0c840008003000e030400a800502f60b6416f91832aae0614756800b060e183c6bd81150e4e160c0408eb9236a006c1f587c72d46136200dc00109be0a2a002c015003a004400181af000e02dc00d82db00b600b430d8511029243242c5800504e20a3433085e28037002c00d8024802b000c00387ed0b6601443c482db0029007e00e800f0642000c00382290b3a1714756401d803a003c00f83610015007e00780c5003a460cb2d80130002007c01181a705be014401f808102621d5a011c00f000616cc0238084803f0d84007401d8006) (ReplayFast.packedGroup 0 0x50006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37818 : (runProg 6 (evenMask 217) (s37818,get4 s37818 0) p37818).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h15 h24 h28 h44 h64 h72 h76 h78 h80 h88 h103 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u79 := (R u15 Z724 15)
  have u16 := (R u80 Z777 80)
  have u96 := (R u80 (R u78 (R u72 Z817 72) 78) 80)
  have u112 := (R u80 (R u78 (R u72 Z818 72) 78) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s37818 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3327,(R (R Z7339 u24 24) u88 88),(R u1 Z4 1)⟩,⟨(R u93 Z1070 93),(R Z4472 u96 96),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1924,Z5518,Z1924,Z1924⟩,⟨Z2705,(R Z5863 u112 112),Z2705,Z2705⟩⟩,⟨⟨(R u72 Z173 72),Z3615,(R Z7612 u44 44),(R u72 Z173 72)⟩,⟨(R Z1333 u28 28),(R Z4595 u106 106),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u45 Z2089 45),(R Z5605 u96 96),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2835,(R (R (R Z6451 u24 24) u28 28) u88 88),Z2835,Z2835⟩⟩,⟨⟨(R u65 Z440 65),Z3794,Z7742,(R u65 Z440 65)⟩,⟨(R u93 Z1486 93),Z4715,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2325 109),(R Z5698 u112 112),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z2995 u106 106),Z6770,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨Z923,Z4332,Z923,Z923⟩,⟨(R Z1759 u106 106),(R Z5420 u96 96),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2553 113),(R Z5782 u112 112),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3093,(R Z7009 u44 44),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3384,(R Z7363 u44 44),(R u65 Z31 65)⟩,⟨Z1139,Z4500,Z1139,Z1139⟩,⟨Z1957,(R Z5538 u96 96),Z1957,Z1957⟩,⟨Z2751,Z6008,Z2751,Z2751⟩⟩,⟨⟨(R Z244 u77 77),Z3649,(R (R (R Z7651 u24 24) u64 64) u88 88),(R Z244 u77 77)⟩,⟨Z1356,(R Z4627 u103 103),Z1356,Z1356⟩,⟨(R Z2162 u44 44),(R Z5630 u103 103),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2867,(R Z6520 u28 28),Z2867,Z2867⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z3850,(R (R Z7781 u44 44) u64 64),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u93 Z1531 93),(R Z5333 u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R u15 Z2386 15) 45),(R Z5719 u96 96),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3018,(R (R Z6825 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z957,Z4362,Z957,Z957⟩,⟨(R Z1813 u103 103),(R Z5443 u96 96),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2590 49),Z5804,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7089,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3491,(R (R Z7506 u24 24) u88 88),(R u65 Z65 65)⟩,⟨(R Z1173 u24 24),(R (R Z4528 u96 96) u106 106),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1984,(R Z5566 u106 106),Z1984,Z1984⟩,⟨Z2777,(R (R Z6124 u24 24) u88 88),Z2777,Z2777⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),Z3691,(R (R Z7674 u24 24) u88 88),(R u78 (R u72 Z287 72) 78)⟩,⟨Z1400,(R (R Z4653 u106 106) u112 112),Z1400,Z1400⟩,⟨Z2232,(R Z5653 u96 96),Z2232,Z2232⟩,⟨(R u49 Z2901 49),Z6592,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z3876,(R (R Z7831 u44 44) u64 64),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z5370 u96 96),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2496 49),(R (R Z5735 u96 96) u106 106),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3037,(R Z6849 u44 44),Z3037,Z3037⟩⟩,⟨⟨Z986,(R Z4396 u106 106),Z986,Z986⟩,⟨Z1845,(R Z5461 u96 96),Z1845,Z1845⟩,⟨Z2643,(R (R Z5822 u103 103) u106 106),Z2643,Z2643⟩,⟨Z3208,(R (R Z7203 u24 24) u88 88),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3555,Z7536,(R u1 Z103 1)⟩,⟨(R u29 Z1266 29),(R Z4548 u96 96),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2038,Z5586,Z2038,Z2038⟩,⟨Z2796,Z6255,Z2796,Z2796⟩⟩,⟨⟨(R u72 Z380 72),Z3739,(R (R Z7704 u28 28) u64 64),(R u72 Z380 72)⟩,⟨(R (R Z1460 u76 76) u96 96),Z4687,(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u45 Z2297 45),Z5677,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2960,Z6660,Z2960,Z2960⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4254,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5390 u103 103) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2519 113),(R Z5751 u96 96),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),Z6887,(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z1030,Z4436,Z1030,Z1030⟩,⟨Z1863,(R Z5490 u106 106),Z1863,Z1863⟩,⟨Z2667,(R (R Z5844 u106 106) u112 112),Z2667,Z2667⟩,⟨Z3291,(R Z7273 u44 44),Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3339,(R Z7344 u28 28),(R u65 Z19 65)⟩,⟨(R u93 Z1083 93),(R Z4486 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1936,(R Z5524 u103 103),Z1936,Z1936⟩,⟨(R u113 Z2719 113),(R Z5867 u112 112),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u72 Z180 72),Z3619,(R (R (R (R Z7636 u24 24) u28 28) u44 44) u88 88),(R u72 Z180 72)⟩,⟨Z1342,(R Z4602 u112 112),Z1342,Z1342⟩,⟨(R u109 Z2121 109),(R Z5617 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2839 u103 103),(R (R Z6464 u24 24) u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z455 u77 77),Z3801,(R Z7749 u44 44),(R Z455 u77 77)⟩,⟨(R u93 Z1492 93),Z4720,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2331 45),Z5703,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2999,(R Z6799 u44 44),Z2999,Z2999⟩⟩,⟨⟨Z928,(R Z4342 u106 106),Z928,Z928⟩,⟨(R Z1763 u106 106),(R Z5426 u112 112),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2557 113),(R (R Z5791 u103 103) u112 112),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3097,Z7039,Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3433,(R (R Z7382 u44 44) u64 64),(R u1 Z36 1)⟩,⟨(R Z1144 u88 88),Z4506,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1963,Z5542,Z1963,Z1963⟩,⟨Z2762,Z6024,Z2762,Z2762⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3671,(R (R (R Z7659 u24 24) u64 64) u88 88),(R (R Z268 u8 8) u14 14)⟩,⟨Z1360,(R (R Z4631 u103 103) u112 112),Z1360,Z1360⟩,⟨Z2209,(R Z5635 u106 106),Z2209,Z2209⟩,⟨Z2872,(R Z6544 u44 44),Z2872,Z2872⟩⟩,⟨⟨Z554,Z3856,(R Z7798 u44 44),Z554⟩,⟨(R u93 Z1535 93),(R Z5345 u106 106),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2396 45),(R Z5723 u96 96),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3023,(R Z6830 u28 28),Z3023,Z3023⟩⟩,⟨⟨Z967,Z4368,Z967,Z967⟩,⟨Z1818,Z5448,Z1818,Z1818⟩,⟨(R u113 Z2604 113),(R Z5808 u112 112),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3158,(R (R (R Z7107 u24 24) u28 28) u88 88),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3501,(R (R Z7510 u24 24) u88 88),(R u65 Z70 65)⟩,⟨Z1190,(R (R Z4533 u96 96) u112 112),Z1190,Z1190⟩,⟨Z1993,(R Z5570 u106 106),Z1993,Z1993⟩,⟨Z2781,Z6184,Z2781,Z2781⟩⟩,⟨⟨Z292,Z3710,(R (R (R Z7681 u24 24) u64 64) u88 88),Z292⟩,⟨Z1404,(R Z4659 u106 106),Z1404,Z1404⟩,⟨Z2237,(R Z5657 u96 96),Z2237,Z2237⟩,⟨(R u113 Z2927 113),Z6608,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z3880,(R Z7847 u64 64),(R u80 (R u78 Z712 78) 80)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5375 u106 106),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u113 Z2507 113),(R Z5739 u96 96),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3043,Z6857,Z3043,Z3043⟩⟩,⟨⟨Z993,(R Z4404 u112 112),Z993,Z993⟩,⟨Z1850,(R Z5474 u106 106),Z1850,Z1850⟩,⟨Z2648,(R (R Z5828 u103 103) u112 112),Z2648,Z2648⟩,⟨(R Z3234 u64 64),(R (R Z7215 u24 24) u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3564,(R Z7550 u44 44),(R u65 Z117 65)⟩,⟨(R u93 Z1287 93),Z4556,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2047,(R Z5590 u103 103),Z2047,Z2047⟩,⟨Z2804,Z6276,Z2804,Z2804⟩⟩,⟨⟨(R u72 Z386 72),Z3759,(R (R Z7713 u28 28) u44 44),(R u72 Z386 72)⟩,⟨(R (R Z1465 u76 76) u96 96),(R Z4695 u112 112),(R (R Z1465 u76 76) u96 96),(R (R Z1465 u76 76) u96 96)⟩,⟨(R u45 Z2304 45),(R (R Z5682 u103 103) u112 112),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2965,Z6676,Z2965,Z2965⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4277,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1712,(R Z5399 u106 106),Z1712,Z1712⟩,⟨(R u49 Z2523 49),Z5757,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3081,(R (R Z6947 u24 24) u88 88),Z3081,Z3081⟩⟩,⟨⟨(R Z1037 u88 88),(R Z4444 u106 106),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1867,Z5497,Z1867,Z1867⟩,⟨Z2671,(R Z5848 u106 106),Z2671,Z2671⟩,⟨(R Z3311 u112 112),(R (R Z7308 u24 24) u88 88),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3353,(R Z7349 u28 28),(R u65 Z23 65)⟩,⟨Z1101,Z4492,Z1101,Z1101⟩,⟨Z1945,Z5528,Z1945,Z1945⟩,⟨Z2736,Z5968,Z2736,Z2736⟩⟩,⟨⟨(R u1 Z195 1),Z3635,(R (R (R Z7640 u24 24) u28 28) u88 88),(R u1 Z195 1)⟩,⟨Z1346,Z4608,Z1346,Z1346⟩,⟨Z2145,Z5621,Z2145,Z2145⟩,⟨Z2846,(R (R Z6480 u24 24) u88 88),Z2846,Z2846⟩⟩,⟨⟨(R u12 Z475 12),Z3826,(R Z7767 u64 64),(R u12 Z475 12)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z4728,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2337 45),(R Z5708 u96 96),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3005,(R Z6811 u44 44),Z3005,Z3005⟩⟩,⟨⟨Z932,Z4347,Z932,Z932⟩,⟨Z1786,Z5434,Z1786,Z1786⟩,⟨(R u49 Z2576 49),(R Z5796 u106 106),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3101,Z7060,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3439,(R (R Z7489 u24 24) u88 88),(R u1 Z41 1)⟩,⟨Z1148,(R Z4518 u96 96),Z1148,Z1148⟩,⟨Z1971,(R Z5554 u112 112),Z1971,Z1971⟩,⟨Z2769,(R (R Z6056 u24 24) u88 88),Z2769,Z2769⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z3677,(R (R Z7663 u24 24) u88 88),(R (R Z273 u8 8) u14 14)⟩,⟨(R Z1384 u28 28),(R Z4638 u103 103),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2219,Z5639,Z2219,Z2219⟩,⟨Z2880,(R Z6567 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z3861,(R Z7811 u64 64),(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1555 29),(R Z5358 u112 112),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z5727 u96 96) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,⟨Z3028,(R (R Z6838 u28 28) u64 64),Z3028,Z3028⟩⟩,⟨⟨Z971,Z4376,Z971,Z971⟩,⟨Z1824,Z5452,Z1824,Z1824⟩,⟨(R u113 Z2614 113),Z5813,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨(R Z3182 u64 64),(R (R Z7121 u28 28) u44 44),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3525,(R (R Z7515 u28 28) u44 44),(R u1 Z89 1)⟩,⟨(R Z1196 u88 88),(R Z4537 u96 96),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2001,Z5575,Z2001,Z2001⟩,⟨Z2785,Z6204,Z2785,Z2785⟩⟩,⟨⟨(R u15 Z315 15),Z3716,(R Z7688 u28 28),(R u15 Z315 15)⟩,⟨Z1409,(R Z4667 u106 106),Z1409,Z1409⟩,⟨Z2241,(R Z5661 u96 96),Z2241,Z2241⟩,⟨Z2942,(R Z6628 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z3884,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5380,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2511 113),(R (R Z5743 u96 96) u112 112),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3047,(R Z6864 u44 44),Z3047,Z3047⟩⟩,⟨⟨(R (R Z1011 u24 24) u28 28),Z4412,(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨Z1854,Z5478,Z1854,Z1854⟩,⟨Z2652,(R Z5833 u103 103),Z2652,Z2652⟩,⟨Z3243,(R (R Z7232 u24 24) u88 88),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3572,(R (R Z7572 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z1304,Z4565,Z1304,Z1304⟩,⟨(R Z2056 u8 8),Z5596,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2815,Z6416,Z2815,Z2815⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3763,(R (R Z7731 u28 28) u64 64),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u29 Z1472 29),(R Z4700 u112 112),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2314 109),(R Z5687 u106 106),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2976,Z6696,Z2976,Z2976⟩⟩,⟨⟨Z900,(R Z4296 u112 112),Z900,Z900⟩,⟨Z1733,(R Z5403 u112 112),Z1733,Z1733⟩,⟨(R u49 Z2528 49),(R Z5767 u103 103),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3085,(R (R Z6959 u24 24) u88 88),Z3085,Z3085⟩⟩,⟨⟨(R Z1041 u88 88),(R Z4452 u112 112),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1871,(R Z5502 u112 112),Z1871,Z1871⟩,⟨Z2675,(R Z5852 u106 106),Z2675,Z2675⟩,⟨(R (R Z3316 u96 96) u112 112),Z7314,(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3373,Z7354,(R u65 Z27 65)⟩,⟨(R Z1119 u24 24),(R Z4496 u112 112),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1949,(R (R Z5534 u96 96) u103 103),Z1949,Z1949⟩,⟨Z2744,Z5996,Z2744,Z2744⟩⟩,⟨⟨(R u65 Z227 65),Z3642,(R (R Z7644 u24 24) u88 88),(R u65 Z227 65)⟩,⟨Z1350,Z4619,Z1350,Z1350⟩,⟨(R Z2157 u44 44),(R (R Z5625 u103 103) u106 106),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z2863 u24 24),(R Z6496 u28 28),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨Z512,Z3830,(R Z7776 u44 44),Z512⟩,⟨(R u29 Z1504 29),(R Z5320 u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2382,(R Z5715 u96 96),Z2382,Z2382⟩,⟨Z3009,(R (R Z6821 u24 24) u88 88),Z3009,Z3009⟩⟩,⟨⟨Z941,Z4354,Z941,Z941⟩,⟨Z1800,(R Z5438 u112 112),Z1800,Z1800⟩,⟨(R u49 Z2586 49),(R Z5800 u106 106),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3105,(R Z7084 u28 28),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3464,(R (R Z7502 u24 24) u88 88),(R u1 Z45 1)⟩,⟨(R Z1169 u24 24),(R (R Z4523 u96 96) u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1975,(R (R Z5559 u103 103) u106 106),Z1975,Z1975⟩,⟨Z2773,Z6084,Z2773,Z2773⟩⟩,⟨⟨(R u78 Z282 78),Z3684,(R (R (R Z7669 u24 24) u44 44) u88 88),(R u78 Z282 78)⟩,⟨Z1391,(R Z4644 u103 103),Z1391,Z1391⟩,⟨Z2224,(R Z5645 u112 112),Z2224,Z2224⟩,⟨(R Z2890 u88 88),(R Z6576 u44 44),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z3868,(R (R Z7822 u44 44) u64 64),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R (R Z5366 u96 96) u106 106),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5731 u96 96) u103 103),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3032,Z6842,Z3032,Z3032⟩⟩,⟨⟨Z982,Z4384,Z982,Z982⟩,⟨Z1831,(R (R Z5457 u96 96) u106 106),Z1831,Z1831⟩,⟨Z2626,(R (R (R Z5818 u103 103) u106 106) u112 112),Z2626,Z2626⟩,⟨Z3199,(R Z7154 u44 44),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3536,Z7522,(R u1 Z99 1)⟩,⟨Z1200,(R Z4544 u96 96),Z1200,Z1200⟩,⟨Z2032,(R Z5579 u112 112),Z2032,Z2032⟩,⟨Z2790,Z6224,Z2790,Z2790⟩⟩,⟨⟨(R Z323 u8 8),Z3724,(R (R Z7696 u28 28) u64 64),(R Z323 u8 8)⟩,⟨Z1441,(R Z4675 u112 112),Z1441,Z1441⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z5673 u106 106),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z2952,(R Z6644 u44 44),Z2952,Z2952⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),(R Z3942 u103 103),(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5386,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2515 113),(R Z5747 u96 96),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3051,(R (R Z6868 u44 44) u64 64),Z3051,Z3051⟩⟩,⟨⟨Z1023,(R Z4425 u96 96),Z1023,Z1023⟩,⟨Z1859,(R Z5486 u103 103),Z1859,Z1859⟩,⟨Z2662,(R Z5840 u106 106),Z2662,Z2662⟩,⟨Z3259,(R Z7239 u28 28),Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z139,Z3589,(R (R (R Z7577 u24 24) u64 64) u88 88),Z139⟩,⟨Z1327,Z4584,Z1327,Z1327⟩,⟨(R u72 Z2075 72),(R (R Z5601 u96 96) u106 106),(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨Z2822,Z6436,Z2822,Z2822⟩⟩,⟨⟨(R u1 Z408 1),Z3771,Z7735,(R u1 Z408 1)⟩,⟨(R u29 Z1477 29),(R Z4706 u112 112),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2319 109),(R Z5691 u106 106),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2987,Z6726,Z2987,Z2987⟩⟩,⟨⟨Z908,Z4322,Z908,Z908⟩,⟨Z1737,(R Z5411 u112 112),Z1737,Z1737⟩,⟨(R u113 Z2549 113),(R Z5774 u112 112),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3089,(R (R Z6976 u24 24) u88 88),Z3089,Z3089⟩⟩,⟨⟨(R u29 Z1051 29),Z4467,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1894,(R Z5513 u103 103),Z1894,Z1894⟩,⟨Z2679,(R Z5856 u112 112),Z2679,Z2679⟩,⟨Z3320,(R (R (R Z7332 u24 24) u28 28) u88 88),Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3331,(R (R Z7340 u24 24) u88 88),(R u1 Z6 1)⟩,⟨(R u93 Z1076 93),Z4474,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1928,Z5519,Z1928,Z1928⟩,⟨(R u113 Z2708 113),(R Z5864 u112 112),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z174 72),Z3616,(R (R (R Z7633 u24 24) u28 28) u88 88),(R u72 Z174 72)⟩,⟨Z1335,(R Z4596 u106 106),Z1335,Z1335⟩,⟨(R u45 Z2095 45),(R Z5606 u96 96),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R Z2836 u103 103),(R (R (R Z6452 u24 24) u28 28) u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u65 Z441 65),Z3795,Z7743,(R u65 Z441 65)⟩,⟨(R u93 Z1488 93),Z4716,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z5699 u112 112),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R Z2996 u106 106),(R Z6772 u44 44),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨Z924,Z4336,Z924,Z924⟩,⟨(R Z1760 u106 106),Z5422,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2554 113),Z5785,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3094,(R Z7017 u44 44),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3385,(R Z7370 u44 44),(R u65 Z32 65)⟩,⟨Z1140,Z4501,Z1140,Z1140⟩,⟨Z1960,(R Z5539 u96 96),Z1960,Z1960⟩,⟨Z2753,Z6012,Z2753,Z2753⟩⟩,⟨⟨Z247,Z3651,(R (R Z7652 u24 24) u88 88),Z247⟩,⟨Z1357,(R Z4628 u103 103),Z1357,Z1357⟩,⟨Z2189,(R Z5631 u103 103),Z2189,Z2189⟩,⟨Z2868,(R Z6524 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u12 Z522 12),Z3852,(R Z7786 u64 64),(R u12 Z522 12)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5335 u112 112),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u45 Z2393 45),(R (R Z5720 u96 96) u112 112),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3020,(R (R Z6826 u24 24) u88 88),Z3020,Z3020⟩⟩,⟨⟨Z959,Z4364,Z959,Z959⟩,⟨(R Z1814 u103 103),Z5445,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2591 49),Z5805,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7092,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3495,(R (R Z7507 u24 24) u88 88),(R u65 Z67 65)⟩,⟨Z1174,(R Z4529 u96 96),Z1174,Z1174⟩,⟨Z1987,(R (R Z5567 u106 106) u112 112),Z1987,Z1987⟩,⟨Z2778,Z6136,Z2778,Z2778⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),Z3699,(R (R (R Z7677 u24 24) u64 64) u88 88),(R u78 (R u72 Z288 72) 78)⟩,⟨Z1401,(R (R Z4654 u106 106) u112 112),Z1401,Z1401⟩,⟨Z2233,(R Z5654 u96 96),Z2233,Z2233⟩,⟨(R u49 Z2907 49),Z6596,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z3877,(R Z7836 u64 64),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u93 Z1590 93),(R Z5371 u96 96),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2498 49),(R (R Z5736 u96 96) u106 106),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3038,Z6850,Z3038,Z3038⟩⟩,⟨⟨Z988,Z4400,Z988,Z988⟩,⟨Z1846,(R Z5462 u96 96),Z1846,Z1846⟩,⟨Z2645,(R (R Z5823 u103 103) u112 112),Z2645,Z2645⟩,⟨Z3209,(R Z7204 u28 28),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3559,(R Z7538 u64 64),(R u1 Z104 1)⟩,⟨Z1278,(R Z4550 u96 96),Z1278,Z1278⟩,⟨Z2041,(R Z5587 u96 96),Z2041,Z2041⟩,⟨Z2797,Z6256,Z2797,Z2797⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3741,(R (R Z7705 u28 28) u44 44),(R u80 (R u72 Z381 72) 80)⟩,⟨(R (R Z1462 u76 76) u96 96),Z4688,(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨(R u45 Z2298 45),Z5678,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2961,Z6664,Z2961,Z2961⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4270 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5392 u103 103) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2520 113),(R Z5752 u96 96),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),Z6918,(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z1031,(R Z4440 u103 103),Z1031,Z1031⟩,⟨Z1864,(R Z5491 u106 106),Z1864,Z1864⟩,⟨Z2668,(R (R Z5845 u106 106) u112 112),Z2668,Z2668⟩,⟨Z3292,(R Z7275 u44 44),Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3341,(R Z7345 u28 28),(R u65 Z20 65)⟩,⟨(R u93 Z1088 93),(R Z4487 u106 106),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1937,(R Z5525 u106 106),Z1937,Z1937⟩,⟨(R u113 Z2720 113),(R Z5868 u112 112),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z183,Z3620,(R (R (R Z7637 u24 24) u28 28) u88 88),Z183⟩,⟨Z1343,(R Z4603 u112 112),Z1343,Z1343⟩,⟨(R u109 Z2122 109),(R Z5618 u106 106),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2840,(R (R (R Z6468 u24 24) u44 44) u88 88),Z2840,Z2840⟩⟩,⟨⟨Z459,Z3811,(R (R Z7753 u44 44) u64 64),Z459⟩,⟨(R u93 Z1493 93),Z4722,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2332 45),Z5704,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3000,(R (R Z6806 u24 24) u88 88),Z3000,Z3000⟩⟩,⟨⟨Z929,(R Z4343 u106 106),Z929,Z929⟩,⟨Z1765,Z5429,Z1765,Z1765⟩,⟨(R u113 Z2558 113),(R Z5792 u103 103),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3098,(R Z7042 u28 28),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3434,(R Z7387 u64 64),(R u1 Z37 1)⟩,⟨(R Z1145 u88 88),Z4508,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1967,(R Z5546 u112 112),Z1967,Z1967⟩,⟨Z2763,(R Z6028 u64 64),Z2763,Z2763⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3672,(R (R (R Z7660 u24 24) u44 44) u88 88),(R (R Z269 u8 8) u14 14)⟩,⟨Z1380,(R (R Z4632 u103 103) u112 112),Z1380,Z1380⟩,⟨(R Z2211 u44 44),(R Z5636 u106 106),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2874,Z6548,Z2874,Z2874⟩⟩,⟨⟨Z558,Z3857,(R Z7800 u44 44),Z558⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z5347 u112 112),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u45 (R u15 Z2397 15) 45),(R Z5724 u96 96),(R u45 (R u15 Z2397 15) 45),(R u45 (R u15 Z2397 15) 45)⟩,⟨Z3024,(R (R Z6832 u28 28) u44 44),Z3024,Z3024⟩⟩,⟨⟨Z968,Z4372,Z968,Z968⟩,⟨Z1819,(R Z5449 u112 112),Z1819,Z1819⟩,⟨(R u113 Z2605 113),(R Z5809 u112 112),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨(R Z3179 u64 64),(R (R (R Z7111 u24 24) u44 44) u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3505,(R (R (R Z7511 u24 24) u64 64) u88 88),(R u65 Z71 65)⟩,⟨Z1191,(R (R Z4534 u96 96) u112 112),Z1191,Z1191⟩,⟨Z1996,(R Z5571 u106 106),Z1996,Z1996⟩,⟨Z2782,(R (R Z6188 u24 24) u88 88),Z2782,Z2782⟩⟩,⟨⟨(R u78 Z293 78),Z3712,(R (R (R Z7684 u24 24) u64 64) u88 88),(R u78 Z293 78)⟩,⟨Z1406,(R Z4660 u106 106),Z1406,Z1406⟩,⟨Z2238,(R (R Z5658 u96 96) u112 112),Z2238,Z2238⟩,⟨(R u113 Z2928 113),Z6612,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),Z3881,(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5376,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u113 Z2508 113),(R Z5740 u96 96),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3044,Z6858,Z3044,Z3044⟩⟩,⟨⟨Z999,Z4406,Z999,Z999⟩,⟨Z1851,Z5475,Z1851,Z1851⟩,⟨Z2649,(R (R Z5829 u103 103) u112 112),Z2649,Z2649⟩,⟨(R Z3235 u64 64),Z7224,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3566,(R (R (R Z7567 u24 24) u28 28) u88 88),(R u65 Z118 65)⟩,⟨(R u93 Z1292 93),(R Z4558 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2053 u8 8),(R Z5591 u106 106),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2805,(R (R Z6356 u24 24) u88 88),Z2805,Z2805⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3760,(R (R Z7715 u28 28) u44 44),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u29 Z1468 29),(R Z4696 u112 112),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2306 45),(R Z5683 u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2967,Z6680,Z2967,Z2967⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4280,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1723,(R Z5400 u106 106),Z1723,Z1723⟩,⟨(R u49 Z2524 49),(R Z5762 u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3082,(R Z6948 u28 28),Z3082,Z3082⟩⟩,⟨⟨(R Z1038 u88 88),Z4448,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1868,(R Z5499 u112 112),Z1868,Z1868⟩,⟨Z2672,(R Z5849 u106 106),Z2672,Z2672⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z7309 u28 28),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3357,(R Z7350 u28 28),(R u65 Z24 65)⟩,⟨Z1114,(R Z4493 u112 112),Z1114,Z1114⟩,⟨Z1946,Z5530,Z1946,Z1946⟩,⟨Z2737,Z5980,Z2737,Z2737⟩⟩,⟨⟨(R u1 Z207 1),Z3637,(R (R (R Z7641 u24 24) u28 28) u88 88),(R u1 Z207 1)⟩,⟨Z1347,Z4612,Z1347,Z1347⟩,⟨Z2146,Z5622,Z2146,Z2146⟩,⟨Z2852,(R (R Z6484 u24 24) u88 88),Z2852,Z2852⟩⟩,⟨⟨(R u78 Z491 78),Z3827,(R Z7769 u44 44),(R u78 Z491 78)⟩,⟨Z1500,Z4731,Z1500,Z1500⟩,⟨(R u109 Z2363 109),(R (R Z5709 u96 96) u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3006,(R (R (R Z6818 u24 24) u28 28) u88 88),Z3006,Z3006⟩⟩,⟨⟨Z933,(R Z4350 u112 112),Z933,Z933⟩,⟨Z1788,(R Z5435 u103 103),Z1788,Z1788⟩,⟨(R u49 Z2577 49),(R (R Z5797 u106 106) u112 112),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3102,(R Z7061 u44 44),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3460,(R Z7490 u28 28),(R u1 Z42 1)⟩,⟨Z1160,(R Z4520 u96 96),Z1160,Z1160⟩,⟨Z1972,Z5555,Z1972,Z1972⟩,⟨Z2770,(R Z6060 u28 28),Z2770,Z2770⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),Z3679,(R (R (R Z7666 u24 24) u64 64) u88 88),(R u78 (R u72 Z275 72) 78)⟩,⟨(R Z1385 u28 28),(R Z4640 u103 103),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2220,Z5641,Z2220,Z2220⟩,⟨Z2883,(R Z6568 u64 64),Z2883,Z2883⟩⟩,⟨⟨(R Z562 u76 76),Z3863,(R Z7814 u64 64),(R Z562 u76 76)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z5363 u96 96),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z5728 u96 96) u103 103),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3029,Z6839,Z3029,Z3029⟩⟩,⟨⟨Z979,(R Z4377 u96 96),Z979,Z979⟩,⟨Z1825,Z5453,Z1825,Z1825⟩,⟨(R u113 Z2615 113),Z5814,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3183,(R (R Z7127 u28 28) u64 64),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3528,(R Z7516 u28 28),(R u1 Z90 1)⟩,⟨(R Z1197 u88 88),(R Z4539 u96 96),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2003,Z5576,Z2003,Z2003⟩,⟨Z2786,(R Z6208 u44 44),Z2786,Z2786⟩⟩,⟨⟨(R u15 Z317 15),Z3718,(R Z7689 u28 28),(R u15 Z317 15)⟩,⟨Z1410,(R Z4668 u106 106),Z1410,Z1410⟩,⟨Z2276,(R Z5662 u96 96),Z2276,Z2276⟩,⟨Z2946,(R Z6632 u44 44),Z2946,Z2946⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z3885,(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5381,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2512 113),(R (R Z5744 u96 96) u112 112),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3048,(R Z6865 u44 44),Z3048,Z3048⟩⟩,⟨⟨(R (R Z1014 u24 24) u28 28),Z4415,(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1855,Z5479,Z1855,Z1855⟩,⟨Z2659,(R Z5835 u103 103),Z2659,Z2659⟩,⟨Z3245,(R (R Z7233 u24 24) u88 88),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3574,(R (R Z7573 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z1307,Z4568,Z1307,Z1307⟩,⟨Z2068,(R Z5598 u96 96),Z2068,Z2068⟩,⟨Z2817,(R Z6424 u44 44),Z2817,Z2817⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3764,(R (R Z7732 u28 28) u64 64),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u29 Z1473 29),(R Z4702 u112 112),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2315 109),(R (R Z5688 u106 106) u112 112),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2979,(R Z6700 u64 64),Z2979,Z2979⟩⟩,⟨⟨Z901,Z4314,Z901,Z901⟩,⟨Z1734,(R Z5408 u112 112),Z1734,Z1734⟩,⟨(R u49 Z2530 49),(R Z5768 u106 106),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3086,(R (R (R Z6971 u24 24) u28 28) u88 88),Z3086,Z3086⟩⟩,⟨⟨Z1042,Z4456,Z1042,Z1042⟩,⟨(R u45 Z1873 45),Z5506,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2676,(R Z5853 u112 112),Z2676,Z2676⟩,⟨Z3317,(R (R Z7320 u24 24) u88 88),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3375,(R Z7355 u44 44),(R u65 Z28 65)⟩,⟨(R Z1121 u24 24),Z4497,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1950,(R (R Z5535 u96 96) u106 106),Z1950,Z1950⟩,⟨Z2748,Z6000,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z232 65),Z3644,(R (R (R Z7645 u24 24) u44 44) u88 88),(R u65 Z232 65)⟩,⟨Z1353,Z4620,Z1353,Z1353⟩,⟨(R Z2158 u44 44),(R Z5626 u103 103),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6500 u28 28),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z3842,(R Z7777 u44 44),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u29 Z1505 29),(R Z5322 u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2383 45),(R Z5716 u96 96),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3011,(R (R (R Z6822 u24 24) u44 44) u88 88),Z3011,Z3011⟩⟩,⟨⟨Z942,Z4356,Z942,Z942⟩,⟨Z1801,Z5439,Z1801,Z1801⟩,⟨(R u49 Z2587 49),(R Z5801 u106 106),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7085,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3465,(R (R Z7503 u24 24) u88 88),(R u65 Z62 65)⟩,⟨(R Z1170 u24 24),(R (R Z4524 u96 96) u103 103),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1976,(R Z5560 u103 103),Z1976,Z1976⟩,⟨Z2774,Z6092,Z2774,Z2774⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),Z3688,(R (R (R Z7671 u24 24) u44 44) u88 88),(R u78 (R u72 Z284 72) 78)⟩,⟨Z1394,(R Z4648 u103 103),Z1394,Z1394⟩,⟨Z2225,(R Z5646 u112 112),Z2225,Z2225⟩,⟨(R Z2891 u88 88),Z6580,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z3873,(R Z7824 u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1566 29),(R Z5367 u96 96),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z5732 u96 96) u106 106),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3033,Z6843,Z3033,Z3033⟩⟩,⟨⟨Z983,Z4386,Z983,Z983⟩,⟨Z1834,(R Z5458 u96 96),Z1834,Z1834⟩,⟨Z2628,(R (R Z5819 u103 103) u106 106),Z2628,Z2628⟩,⟨Z3205,(R Z7155 u44 44),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3540,(R Z7524 u44 44),(R u1 Z100 1)⟩,⟨Z1254,(R Z4545 u96 96),Z1254,Z1254⟩,⟨Z2033,(R Z5580 u112 112),Z2033,Z2033⟩,⟨Z2791,(R Z6232 u64 64),Z2791,Z2791⟩⟩,⟨⟨(R u72 Z329 72),Z3733,(R Z7697 u28 28),(R u72 Z329 72)⟩,⟨Z1443,(R Z4676 u112 112),Z1443,Z1443⟩,⟨(R (R Z2292 u76 76) u106 106),Z5674,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z2953,(R Z6648 u44 44),Z2953,Z2953⟩⟩,⟨⟨Z830,Z3950,Z830,Z830⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5387,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2516 113),(R Z5748 u96 96),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3052,Z6869,Z3052,Z3052⟩⟩,⟨⟨Z1024,(R Z4426 u96 96),Z1024,Z1024⟩,⟨Z1860,(R Z5487 u103 103),Z1860,Z1860⟩,⟨Z2663,(R Z5841 u106 106),Z2663,Z2663⟩,⟨Z3260,(R Z7240 u28 28),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z141,Z3591,(R Z7582 u28 28),Z141⟩,⟨(R Z1328 u28 28),Z4587,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R (R Z2077 u103 103) u112 112),(R Z5602 u96 96),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨Z2828,Z6440,Z2828,Z2828⟩⟩,⟨⟨(R u1 Z421 1),Z3773,Z7736,(R u1 Z421 1)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z4707 u112 112),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2320 109),(R Z5692 u106 106),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2990,(R (R Z6736 u24 24) u88 88),Z2990,Z2990⟩⟩,⟨⟨Z920,(R Z4326 u96 96),Z920,Z920⟩,⟨Z1750,Z5414,Z1750,Z1750⟩,⟨(R u113 Z2550 113),Z5776,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3090,(R (R (R Z6981 u24 24) u64 64) u88 88),Z3090,Z3090⟩⟩,⟨⟨(R u29 Z1056 29),(R Z4469 u96 96),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u109 Z1905 109),Z5515,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2680,Z5858,Z2680,Z2680⟩,⟨Z3321,(R (R Z7334 u24 24) u88 88),Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3333,(R (R (R Z7342 u24 24) u64 64) u88 88),(R u1 Z8 1)⟩,⟨(R u93 Z1077 93),Z4476,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1930,Z5520,Z1930,Z1930⟩,⟨(R u113 Z2713 113),(R Z5865 u112 112),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z177,Z3617,(R (R (R Z7634 u24 24) u28 28) u88 88),Z177⟩,⟨Z1336,Z4599,Z1336,Z1336⟩,⟨(R u45 Z2096 45),(R Z5607 u96 96),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R Z2837 u103 103),(R (R Z6456 u24 24) u88 88),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u65 Z446 65),Z3799,(R Z7747 u64 64),(R u65 Z446 65)⟩,⟨(R u93 Z1489 93),Z4718,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2329,(R Z5700 u112 112),Z2329,Z2329⟩,⟨(R Z2997 u106 106),(R (R Z6794 u24 24) u88 88),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z926,(R Z4338 u103 103),Z926,Z926⟩,⟨Z1761,(R Z5424 u106 106),Z1761,Z1761⟩,⟨(R u113 Z2555 113),(R (R Z5789 u103 103) u106 106),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3095,(R (R Z7021 u44 44) u64 64),Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3403,(R Z7378 u44 44),(R u65 Z34 65)⟩,⟨(R Z1142 u88 88),Z4502,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1961,(R Z5540 u96 96),Z1961,Z1961⟩,⟨Z2754,Z6016,Z2754,Z2754⟩⟩,⟨⟨Z257,Z3654,(R (R (R Z7653 u24 24) u44 44) u88 88),Z257⟩,⟨Z1358,(R (R Z4629 u103 103) u112 112),Z1358,Z1358⟩,⟨Z2203,(R (R Z5633 u106 106) u112 112),Z2203,Z2203⟩,⟨Z2869,Z6536,Z2869,Z2869⟩⟩,⟨⟨(R u15 Z525 15),Z3854,(R Z7795 u64 64),(R u15 Z525 15)⟩,⟨(R u93 Z1533 93),(R Z5341 u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2394 45),(R Z5721 u96 96),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3021,(R (R (R Z6828 u24 24) u64 64) u88 88),Z3021,Z3021⟩⟩,⟨⟨Z960,Z4366,Z960,Z960⟩,⟨Z1815,(R Z5446 u103 103),Z1815,Z1815⟩,⟨(R u113 Z2602 113),Z5806,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7093,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3498,(R (R Z7508 u24 24) u88 88),(R u65 Z68 65)⟩,⟨Z1186,(R Z4531 u96 96),Z1186,Z1186⟩,⟨Z1989,(R Z5568 u106 106),Z1989,Z1989⟩,⟨Z2779,Z6140,Z2779,Z2779⟩⟩,⟨⟨(R u72 Z289 72),Z3707,(R (R Z7678 u24 24) u88 88),(R u72 Z289 72)⟩,⟨Z1402,(R (R Z4655 u106 106) u112 112),Z1402,Z1402⟩,⟨Z2235,(R (R Z5655 u96 96) u103 103),Z2235,Z2235⟩,⟨(R u49 Z2913 49),(R Z6600 u64 64),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z3878,(R Z7839 u64 64),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u93 Z1592 93),(R Z5372 u96 96),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2505 49),(R (R Z5737 u96 96) u106 106),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3041,(R Z6855 u64 64),Z3041,Z3041⟩⟩,⟨⟨Z989,(R Z4401 u112 112),Z989,Z989⟩,⟨Z1848,(R Z5463 u96 96),Z1848,Z1848⟩,⟨Z2646,(R Z5825 u103 103),Z2646,Z2646⟩,⟨Z3211,Z7206,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3561,(R Z7546 u44 44),(R u65 Z115 65)⟩,⟨(R u93 Z1281 93),(R Z4551 u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2042,Z5588,Z2042,Z2042⟩,⟨Z2801,(R Z6268 u44 44),Z2801,Z2801⟩⟩,⟨⟨(R u72 Z383 72),Z3756,(R (R Z7711 u28 28) u64 64),(R u72 Z383 72)⟩,⟨(R Z1463 u76 76),Z4692,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u45 Z2299 45),Z5679,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2962,Z6668,Z2962,Z2962⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4272 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5397 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2521 113),(R Z5753 u103 103),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3079,(R Z6921 u28 28),Z3079,Z3079⟩⟩,⟨⟨Z1035,(R Z4442 u106 106),Z1035,Z1035⟩,⟨Z1865,(R Z5492 u106 106),Z1865,Z1865⟩,⟨Z2669,(R (R Z5846 u106 106) u112 112),Z2669,Z2669⟩,⟨Z3295,Z7284,Z3295,Z3295⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3351,(R (R Z7346 u28 28) u44 44),(R u65 Z21 65)⟩,⟨Z1091,(R Z4488 u106 106),Z1091,Z1091⟩,⟨Z1940,Z5526,Z1940,Z1940⟩,⟨Z2731,Z5960,Z2731,Z2731⟩⟩,⟨⟨(R u72 Z186 72),Z3632,(R (R (R Z7638 u24 24) u28 28) u88 88),(R u72 Z186 72)⟩,⟨Z1344,(R Z4604 u112 112),Z1344,Z1344⟩,⟨(R u109 Z2128 109),Z5619,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2841,(R (R Z6472 u24 24) u88 88),Z2841,Z2841⟩⟩,⟨⟨(R u12 Z462 12),Z3822,(R Z7758 u64 64),(R u12 Z462 12)⟩,⟨(R u93 Z1495 93),Z4724,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2334 45),Z5705,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3003,(R Z6807 u28 28),Z3003,Z3003⟩⟩,⟨⟨Z930,(R Z4344 u106 106),Z930,Z930⟩,⟨Z1770,Z5430,Z1770,Z1770⟩,⟨Z2574,(R Z5794 u103 103),Z2574,Z2574⟩,⟨Z3099,Z7054,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3436,(R Z7391 u64 64),(R u1 Z39 1)⟩,⟨Z1146,Z4512,Z1146,Z1146⟩,⟨Z1968,(R Z5552 u106 106),Z1968,Z1968⟩,⟨Z2764,Z6036,Z2764,Z2764⟩⟩,⟨⟨(R Z270 u8 8),Z3674,(R (R Z7661 u24 24) u88 88),(R Z270 u8 8)⟩,⟨(R Z1381 u28 28),(R Z4634 u103 103),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R Z2212 u44 44),(R Z5637 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2877,Z6556,Z2877,Z2877⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z3858,(R (R Z7802 u44 44) u64 64),(R (R Z559 u76 76) u79 79)⟩,⟨Z1553,(R Z5352 u96 96),Z1553,Z1553⟩,⟨(R u45 (R u15 Z2398 15) 45),(R (R (R Z5725 u96 96) u103 103) u106 106),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3025,(R Z6833 u28 28),Z3025,Z3025⟩⟩,⟨⟨Z969,Z4373,Z969,Z969⟩,⟨Z1821,Z5450,Z1821,Z1821⟩,⟨(R u113 Z2612 113),(R Z5810 u112 112),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨(R Z3180 u64 64),(R (R Z7112 u24 24) u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3506,(R Z7512 u28 28),Z87⟩,⟨Z1193,(R (R Z4535 u96 96) u112 112),Z1193,Z1193⟩,⟨Z1998,(R Z5572 u112 112),Z1998,Z1998⟩,⟨Z2783,(R Z6192 u28 28),Z2783,Z2783⟩⟩,⟨⟨Z300,Z3713,(R (R (R Z7686 u24 24) u64 64) u88 88),Z300⟩,⟨Z1407,(R Z4662 u106 106),Z1407,Z1407⟩,⟨Z2239,(R Z5659 u96 96),Z2239,Z2239⟩,⟨(R u113 Z2933 113),Z6616,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u78 Z715 78),Z3882,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R Z5377 u112 112),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2509 113),(R Z5741 u96 96),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3045,(R Z6862 u64 64),Z3045,Z3045⟩⟩,⟨⟨Z1005,Z4408,Z1005,Z1005⟩,⟨Z1852,(R Z5476 u112 112),Z1852,Z1852⟩,⟨Z2650,(R (R Z5830 u103 103) u112 112),Z2650,Z2650⟩,⟨Z3237,(R (R (R Z7227 u24 24) u28 28) u88 88),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3569,(R (R Z7570 u24 24) u88 88),(R u65 Z125 65)⟩,⟨(R u93 Z1293 93),(R Z4560 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2054 u8 8),(R Z5593 u112 112),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2807,(R (R Z6404 u24 24) u88 88),Z2807,Z2807⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3761,(R (R (R Z7717 u28 28) u44 44) u64 64),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1469 29),(R Z4698 u112 112),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z5684 u103 103),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z2968,(R Z6688 u64 64),Z2968,Z2968⟩⟩,⟨⟨Z883,(R Z4288 u106 106),Z883,Z883⟩,⟨Z1729,(R Z5401 u106 106),Z1729,Z1729⟩,⟨(R u49 Z2525 49),(R (R Z5763 u103 103) u112 112),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3083,Z6950,Z3083,Z3083⟩⟩,⟨⟨Z1039,(R Z4450 u112 112),Z1039,Z1039⟩,⟨Z1869,(R Z5500 u112 112),Z1869,Z1869⟩,⟨Z2673,(R Z5850 u106 106),Z2673,Z2673⟩,⟨(R (R Z3314 u96 96) u112 112),Z7310,(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3359,(R (R Z7352 u28 28) u64 64),(R u65 Z25 65)⟩,⟨(R Z1117 u24 24),(R Z4494 u112 112),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1947,Z5531,Z1947,Z1947⟩,⟨Z2742,(R (R Z5984 u24 24) u88 88),Z2742,Z2742⟩⟩,⟨⟨(R u65 Z221 65),Z3639,(R (R (R (R Z7642 u24 24) u28 28) u64 64) u88 88),(R u65 Z221 65)⟩,⟨Z1348,Z4616,Z1348,Z1348⟩,⟨Z2153,Z5623,Z2153,Z2153⟩,⟨(R Z2861 u64 64),(R (R Z6488 u24 24) u88 88),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u78 Z502 78),Z3828,Z7770,(R u78 Z502 78)⟩,⟨(R u29 Z1501 29),Z4732,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z5712 u96 96) u112 112),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3007,(R (R Z6819 u24 24) u88 88),Z3007,Z3007⟩⟩,⟨⟨Z934,(R Z4351 u112 112),Z934,Z934⟩,⟨Z1789,(R Z5436 u106 106),Z1789,Z1789⟩,⟨(R u49 Z2578 49),(R Z5798 u106 106),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3103,Z7082,Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3462,(R Z7494 u44 44),(R u1 Z43 1)⟩,⟨Z1164,(R (R Z4521 u96 96) u103 103),Z1164,Z1164⟩,⟨Z1973,Z5557,Z1973,Z1973⟩,⟨Z2771,(R Z6076 u44 44),Z2771,Z2771⟩⟩,⟨⟨(R u72 Z276 72),Z3680,(R (R (R Z7667 u24 24) u44 44) u88 88),(R u72 Z276 72)⟩,⟨Z1388,(R Z4642 u103 103),Z1388,Z1388⟩,⟨Z2222,(R Z5643 u112 112),Z2222,Z2222⟩,⟨(R Z2888 u88 88),Z6571,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z3864,(R Z7818 u44 44),(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1557 29),(R Z5364 u96 96),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z5729 u96 96) u103 103),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3030,Z6840,Z3030,Z3030⟩⟩,⟨⟨Z980,(R Z4378 u96 96),Z980,Z980⟩,⟨Z1828,(R Z5455 u96 96),Z1828,Z1828⟩,⟨(R u113 Z2616 113),Z5816,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3195,(R Z7138 u44 44),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3531,(R Z7519 u28 28),(R u1 Z91 1)⟩,⟨(R Z1198 u88 88),(R Z4540 u96 96),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2030,(R Z5577 u112 112),Z2030,Z2030⟩,⟨Z2787,Z6212,Z2787,Z2787⟩⟩,⟨⟨(R u15 Z318 15),Z3719,(R (R Z7690 u28 28) u44 44),(R u15 Z318 15)⟩,⟨Z1411,(R Z4671 u106 106),Z1411,Z1411⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z5667 u112 112),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z2949,(R Z6636 u44 44),Z2949,Z2949⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z3886,(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R Z5383 u106 106),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2513 113),(R (R Z5745 u96 96) u112 112),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3049,(R Z6866 u44 44),Z3049,Z3049⟩⟩,⟨⟨Z1017,Z4416,Z1017,Z1017⟩,⟨Z1856,Z5480,Z1856,Z1856⟩,⟨Z2660,(R (R Z5838 u106 106) u112 112),Z2660,Z2660⟩,⟨Z3246,(R (R Z7235 u24 24) u88 88),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3575,(R (R Z7574 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z1315,(R Z4570 u112 112),Z1315,Z1315⟩,⟨(R u72 Z2069 72),(R Z5599 u96 96),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2818,Z6428,Z2818,Z2818⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3765,Z7733,(R (R u72 Z402 72) u88 88)⟩,⟨(R u29 Z1474 29),(R Z4703 u112 112),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2316 109),(R Z5689 u106 106),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2983,(R Z6708 u64 64),Z2983,Z2983⟩⟩,⟨⟨Z906,Z4318,Z906,Z906⟩,⟨Z1735,(R Z5409 u112 112),Z1735,Z1735⟩,⟨(R u49 Z2531 49),(R (R Z5769 u106 106) u112 112),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3087,(R (R Z6974 u24 24) u88 88),Z3087,Z3087⟩⟩,⟨⟨(R u29 Z1044 29),Z4458,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z1879 45),Z5508,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2677,(R Z5854 u112 112),Z2677,Z2677⟩,⟨Z3318,Z7322,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3378,Z7359,(R u65 Z29 65)⟩,⟨Z1128,Z4498,Z1128,Z1128⟩,⟨Z1951,(R Z5536 u96 96),Z1951,Z1951⟩,⟨Z2749,(R Z6003 u44 44),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z233 65),Z3645,(R (R Z7646 u24 24) u88 88),(R u65 Z233 65)⟩,⟨Z1354,(R (R Z4623 u103 103) u106 106),Z1354,Z1354⟩,⟨(R Z2159 u44 44),(R (R Z5627 u103 103) u112 112),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6504 u28 28),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z3843,(R Z7778 u44 44),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u29 Z1507 29),Z5326,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2384 45),(R (R Z5717 u96 96) u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3012,(R (R Z6823 u24 24) u88 88),Z3012,Z3012⟩⟩,⟨⟨Z943,Z4358,Z943,Z943⟩,⟨Z1811,Z5441,Z1811,Z1811⟩,⟨(R u49 Z2588 49),(R Z5802 u112 112),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7086,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3467,(R (R Z7504 u24 24) u88 88),(R u65 Z63 65)⟩,⟨(R Z1171 u24 24),(R (R Z4526 u96 96) u106 106),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1982,(R (R Z5561 u103 103) u112 112),Z1982,Z1982⟩,⟨Z2775,Z6096,Z2775,Z2775⟩⟩,⟨⟨(R u72 Z285 72),Z3689,(R (R (R (R Z7672 u24 24) u44 44) u64 64) u88 88),(R u72 Z285 72)⟩,⟨Z1395,(R Z4651 u106 106),Z1395,Z1395⟩,⟨Z2229,Z5648,Z2229,Z2229⟩,⟨(R Z2892 u88 88),Z6584,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z3874,(R (R Z7826 u44 44) u64 64),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R (R Z5368 u96 96) u112 112),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z5733 u96 96) u106 106) u112 112),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3034,(R Z6847 u64 64),Z3034,Z3034⟩⟩,⟨⟨Z984,(R Z4392 u103 103),Z984,Z984⟩,⟨Z1837,(R (R Z5459 u96 96) u112 112),Z1837,Z1837⟩,⟨Z2633,(R (R Z5820 u103 103) u106 106),Z2633,Z2633⟩,⟨Z3206,(R Z7171 u64 64),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3542,(R Z7532 u44 44),(R u1 Z101 1)⟩,⟨(R u29 Z1255 29),(R Z4546 u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2035,Z5582,Z2035,Z2035⟩,⟨Z2793,Z6244,Z2793,Z2793⟩⟩,⟨⟨(R u72 Z332 72),Z3735,(R (R Z7698 u28 28) u44 44),(R u72 Z332 72)⟩,⟨Z1448,Z4679,Z1448,Z1448⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z5675 u112 112),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z2958,(R (R Z6652 u44 44) u64 64),Z2958,Z2958⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3963,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5388,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2517 113),(R Z5749 u96 96),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3054,Z6871,Z3054,Z3054⟩⟩,⟨⟨Z1025,(R Z4428 u96 96),Z1025,Z1025⟩,⟨Z1861,(R Z5488 u106 106),Z1861,Z1861⟩,⟨Z2665,(R Z5842 u106 106),Z2665,Z2665⟩,⟨Z3261,Z7257,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3613,(R (R Z7587 u28 28) u64 64),(R u12 Z161 12)⟩,⟨(R Z1329 u28 28),Z4588,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2083,(R (R Z5603 u96 96) u112 112),Z2083,Z2083⟩,⟨Z2831,Z6444,Z2831,Z2831⟩⟩,⟨⟨(R Z429 u13 13),Z3774,(R Z7740 u64 64),(R Z429 u13 13)⟩,⟨(R u93 Z1484 93),(R Z4708 u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),(R Z5693 u112 112),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z2993 u106 106),Z6740,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨Z921,(R Z4328 u96 96),Z921,Z921⟩,⟨Z1751,Z5417,Z1751,Z1751⟩,⟨(R u113 Z2551 113),(R Z5780 u112 112),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3091,(R (R Z6991 u28 28) u64 64),Z3091,Z3091⟩⟩,⟨⟨(R u29 Z1057 29),(R Z4470 u96 96),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 Z1906 109),(R Z5516 u112 112),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2682 49),Z5860,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3323,(R (R Z7335 u24 24) u88 88),Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3335,(R Z7343 u28 28),(R u1 Z18 1)⟩,⟨(R u93 Z1082 93),(R Z4484 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1931,(R Z5521 u96 96),Z1931,Z1931⟩,⟨(R u113 Z2714 113),(R Z5866 u112 112),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u72 Z179 72),Z3618,(R (R (R Z7635 u24 24) u28 28) u88 88),(R u72 Z179 72)⟩,⟨Z1341,Z4600,Z1341,Z1341⟩,⟨Z2107,(R Z5612 u112 112),Z2107,Z2107⟩,⟨(R Z2838 u103 103),(R (R Z6460 u24 24) u88 88),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u65 Z447 65),Z3800,(R Z7748 u44 44),(R u65 Z447 65)⟩,⟨(R u93 Z1490 93),Z4719,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2330 45),(R Z5701 u112 112),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z2998 u106 106),(R Z6795 u28 28),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z927,(R Z4340 u103 103),Z927,Z927⟩,⟨(R Z1762 u106 106),Z5425,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2556 113),(R Z5790 u103 103),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3096,(R Z7035 u64 64),Z3096,Z3096⟩⟩⟩,⟨⟨⟨Z35,Z3432,(R Z7380 u44 44),Z35⟩,⟨(R Z1143 u88 88),Z4505,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1962,(R Z5541 u96 96),Z1962,Z1962⟩,⟨Z2755,Z6020,Z2755,Z2755⟩⟩,⟨⟨Z266,Z3668,(R (R Z7654 u24 24) u88 88),Z266⟩,⟨Z1359,(R (R Z4630 u103 103) u112 112),Z1359,Z1359⟩,⟨Z2206,(R Z5634 u106 106),Z2206,Z2206⟩,⟨Z2871,Z6540,Z2871,Z2871⟩⟩,⟨⟨(R u15 Z531 15),Z3855,(R Z7797 u44 44),(R u15 Z531 15)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5343,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R Z5722 u96 96),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3022,(R Z6829 u28 28),Z3022,Z3022⟩⟩,⟨⟨Z962,Z4367,Z962,Z962⟩,⟨(R Z1817 u103 103),(R Z5447 u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2603 113),(R Z5807 u112 112),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7095 u24 24) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3500,(R (R Z7509 u24 24) u88 88),(R u65 Z69 65)⟩,⟨Z1187,(R Z4532 u96 96),Z1187,Z1187⟩,⟨Z1990,(R Z5569 u106 106),Z1990,Z1990⟩,⟨Z2780,Z6156,Z2780,Z2780⟩⟩,⟨⟨(R u78 Z291 78),Z3708,(R (R Z7680 u24 24) u88 88),(R u78 Z291 78)⟩,⟨Z1403,(R (R Z4656 u106 106) u112 112),Z1403,Z1403⟩,⟨Z2236,(R (R Z5656 u96 96) u106 106),Z2236,Z2236⟩,⟨(R u113 Z2921 113),(R Z6604 u44 44),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z3879,(R Z7845 u64 64),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u93 Z1594 93),Z5373,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2506 113),(R (R Z5738 u96 96) u112 112),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3042,(R Z6856 u44 44),Z3042,Z3042⟩⟩,⟨⟨Z992,(R Z4402 u112 112),Z992,Z992⟩,⟨Z1849,(R Z5473 u103 103),Z1849,Z1849⟩,⟨Z2647,(R Z5826 u103 103),Z2647,Z2647⟩,⟨Z3228,(R Z7208 u44 44),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3563,(R Z7549 u44 44),(R u65 Z116 65)⟩,⟨(R u93 Z1286 93),(R Z4552 u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2044,Z5589,Z2044,Z2044⟩,⟨Z2802,Z6272,Z2802,Z2802⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3758,(R (R Z7712 u28 28) u44 44),(R u80 (R u72 Z384 72) 80)⟩,⟨(R (R Z1464 u76 76) u96 96),(R Z4694 u112 112),(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨(R u45 Z2302 45),(R (R Z5680 u103 103) u106 106),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2963,(R Z6672 u64 64),Z2963,Z2963⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4276,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5398 u106 106) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2522,(R Z5754 u106 106),Z2522,Z2522⟩,⟨Z3080,(R Z6925 u44 44),Z3080,Z3080⟩⟩,⟨⟨(R Z1036 u88 88),(R Z4443 u106 106),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1866,(R Z5494 u112 112),Z1866,Z1866⟩,⟨Z2670,(R Z5847 u106 106),Z2670,Z2670⟩,⟨Z3301,(R Z7286 u64 64),Z3301,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3352,(R Z7347 u28 28),(R u65 Z22 65)⟩,⟨Z1095,Z4490,Z1095,Z1095⟩,⟨Z1943,(R Z5527 u112 112),Z1943,Z1943⟩,⟨Z2734,Z5964,Z2734,Z2734⟩⟩,⟨⟨(R Z191 u76 76),Z3633,(R (R (R Z7639 u24 24) u28 28) u88 88),(R Z191 u76 76)⟩,⟨Z1345,Z4606,Z1345,Z1345⟩,⟨Z2144,(R Z5620 u112 112),Z2144,Z2144⟩,⟨Z2843,(R (R Z6476 u24 24) u88 88),Z2843,Z2843⟩⟩,⟨⟨(R u12 Z473 12),Z3823,(R Z7762 u64 64),(R u12 Z473 12)⟩,⟨(R u93 Z1497 93),Z4726,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2335 45),Z5707,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3004,Z6809,Z3004,Z3004⟩⟩,⟨⟨Z931,Z4346,Z931,Z931⟩,⟨Z1771,(R Z5432 u96 96),Z1771,Z1771⟩,⟨Z2575,(R Z5795 u103 103),Z2575,Z2575⟩,⟨Z3100,(R (R Z7056 u24 24) u88 88),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3437,(R Z7397 u64 64),(R u1 Z40 1)⟩,⟨(R Z1147 u88 88),(R Z4516 u96 96),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1969,Z5553,Z1969,Z1969⟩,⟨Z2768,Z6040,Z2768,Z2768⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z3675,(R (R Z7662 u24 24) u88 88),(R (R Z271 u8 8) u14 14)⟩,⟨(R Z1383 u28 28),(R Z4636 u103 103),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2217,(R Z5638 u112 112),Z2217,Z2217⟩,⟨Z2878,Z6560,Z2878,Z2878⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z3860,(R Z7807 u64 64),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1554 29),(R Z5356 u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2420 109),(R (R Z5726 u96 96) u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3026,(R Z6836 u28 28),Z3026,Z3026⟩⟩,⟨⟨Z970,Z4374,Z970,Z970⟩,⟨Z1822,Z5451,Z1822,Z1822⟩,⟨(R u113 Z2613 113),Z5812,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨(R Z3181 u64 64),(R (R (R Z7117 u24 24) u64 64) u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3512,(R Z7513 u28 28),Z88⟩,⟨(R Z1195 u88 88),(R (R Z4536 u96 96) u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1999,Z5573,Z1999,Z1999⟩,⟨Z2784,Z6200,Z2784,Z2784⟩⟩,⟨⟨(R u15 Z314 15),Z3715,(R (R (R Z7687 u24 24) u64 64) u88 88),(R u15 Z314 15)⟩,⟨Z1408,(R Z4666 u106 106),Z1408,Z1408⟩,⟨Z2240,(R Z5660 u96 96),Z2240,Z2240⟩,⟨(R u113 Z2939 113),Z6620,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z3883,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5379,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2510 113),(R Z5742 u96 96),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3046,(R Z6863 u44 44),Z3046,Z3046⟩⟩,⟨⟨(R (R Z1010 u24 24) u28 28),Z4410,(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨Z1853,Z5477,Z1853,Z1853⟩,⟨Z2651,(R (R Z5831 u103 103) u112 112),Z2651,Z2651⟩,⟨Z3242,(R (R Z7230 u24 24) u88 88),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3570,(R (R (R Z7571 u24 24) u44 44) u88 88),(R u65 Z126 65)⟩,⟨(R u93 Z1299 93),(R Z4564 u106 106),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2055 u8 8),Z5594,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2810,Z6412,Z2810,Z2810⟩⟩,⟨⟨(R u72 Z392 72),Z3762,(R (R Z7722 u28 28) u64 64),(R u72 Z392 72)⟩,⟨(R u29 Z1470 29),(R Z4699 u112 112),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2313 109),(R Z5685 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2973,Z6692,Z2973,Z2973⟩⟩,⟨⟨Z894,(R Z4294 u112 112),Z894,Z894⟩,⟨Z1730,(R Z5402 u106 106),Z1730,Z1730⟩,⟨(R u49 Z2527 49),(R Z5764 u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3084,(R Z6952 u44 44),Z3084,Z3084⟩⟩,⟨⟨(R Z1040 u88 88),(R Z4451 u112 112),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1870,(R Z5501 u112 112),Z1870,Z1870⟩,⟨Z2674,(R Z5851 u106 106),Z2674,Z2674⟩,⟨(R (R Z3315 u96 96) u112 112),Z7311,(R (R Z3315 u96 96) u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3372,Z7353,(R u65 Z26 65)⟩,⟨(R Z1118 u24 24),(R Z4495 u112 112),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1948,(R Z5533 u96 96),Z1948,Z1948⟩,⟨Z2743,Z5992,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z226 65),Z3641,(R (R Z7643 u24 24) u88 88),(R u65 Z226 65)⟩,⟨Z1349,Z4618,Z1349,Z1349⟩,⟨Z2156,Z5624,Z2156,Z2156⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R (R Z6492 u24 24) u64 64) u88 88),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3829,(R Z7775 u64 64),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1502 29),Z5313,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z5713 u96 96),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3008,(R (R Z6820 u24 24) u88 88),Z3008,Z3008⟩⟩,⟨⟨Z936,(R Z4352 u112 112),Z936,Z936⟩,⟨Z1799,Z5437,Z1799,Z1799⟩,⟨(R u49 Z2579 49),(R Z5799 u106 106),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3104,(R (R Z7083 u24 24) u88 88),Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3463,(R (R (R Z7501 u24 24) u28 28) u88 88),(R u1 Z44 1)⟩,⟨Z1167,(R (R Z4522 u96 96) u103 103),Z1167,Z1167⟩,⟨Z1974,Z5558,Z1974,Z1974⟩,⟨Z2772,Z6080,Z2772,Z2772⟩⟩,⟨⟨(R u72 Z277 72),Z3682,(R (R (R Z7668 u24 24) u44 44) u88 88),(R u72 Z277 72)⟩,⟨Z1389,(R Z4643 u103 103),Z1389,Z1389⟩,⟨Z2223,(R Z5644 u112 112),Z2223,Z2223⟩,⟨(R Z2889 u88 88),Z6572,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u12 Z567 12),Z3866,(R Z7820 u44 44),(R u12 Z567 12)⟩,⟨(R u29 Z1564 29),(R (R Z5365 u96 96) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z5730 u96 96) u103 103),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3031,(R Z6841 u44 44),Z3031,Z3031⟩⟩,⟨⟨Z981,(R Z4380 u96 96),Z981,Z981⟩,⟨Z1830,(R (R Z5456 u96 96) u103 103),Z1830,Z1830⟩,⟨(R u113 Z2617 113),(R (R Z5817 u103 103) u106 106),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3198,(R Z7145 u44 44),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3533,(R (R Z7521 u28 28) u64 64),(R u1 Z92 1)⟩,⟨(R Z1199 u88 88),(R Z4542 u96 96),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2031,(R Z5578 u112 112),Z2031,Z2031⟩,⟨Z2789,Z6216,Z2789,Z2789⟩⟩,⟨⟨(R u15 Z320 15),Z3722,(R Z7691 u28 28),(R u15 Z320 15)⟩,⟨Z1412,(R Z4672 u106 106),Z1412,Z1412⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z5672 u103 103),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z2950,(R Z6640 u44 44),Z2950,Z2950⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),(R Z3930 u96 96),(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨Z1659,(R Z5385 u112 112),Z1659,Z1659⟩,⟨(R u113 Z2514 113),(R (R Z5746 u96 96) u112 112),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3050,(R Z6867 u44 44),Z3050,Z3050⟩⟩,⟨⟨Z1019,Z4420,Z1019,Z1019⟩,⟨Z1858,(R (R Z5483 u103 103) u112 112),Z1858,Z1858⟩,⟨Z2661,(R Z5839 u106 106),Z2661,Z2661⟩,⟨Z3258,(R (R (R Z7237 u24 24) u64 64) u88 88),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3578,(R (R Z7575 u24 24) u88 88),(R u65 Z130 65)⟩,⟨Z1316,(R Z4572 u112 112),Z1316,Z1316⟩,⟨(R u72 Z2072 72),(R (R Z5600 u96 96) u103 103),(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z2820,Z6432,Z2820,Z2820⟩⟩,⟨⟨Z406,Z3767,(R Z7734 u44 44),Z406⟩,⟨(R u29 Z1476 29),(R Z4704 u112 112),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2318 109),(R Z5690 u106 106),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2985,(R Z6712 u64 64),Z2985,Z2985⟩⟩,⟨⟨Z907,Z4321,Z907,Z907⟩,⟨Z1736,(R Z5410 u112 112),Z1736,Z1736⟩,⟨(R u49 Z2532 49),(R Z5772 u106 106),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3088,(R (R (R Z6975 u24 24) u44 44) u88 88),Z3088,Z3088⟩⟩,⟨⟨(R u29 Z1050 29),Z4462,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u45 Z1880 45),(R Z5510 u96 96),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2678,(R Z5855 u112 112),Z2678,Z2678⟩,⟨Z3319,Z7323,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3382,Z7362,(R u65 Z30 65)⟩,⟨Z1131,Z4499,Z1131,Z1131⟩,⟨Z1956,(R (R Z5537 u96 96) u112 112),Z1956,Z1956⟩,⟨Z2750,(R Z6004 u44 44),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z239 65),Z3647,(R (R Z7649 u24 24) u88 88),(R u65 Z239 65)⟩,⟨Z1355,(R (R Z4624 u103 103) u106 106),Z1355,Z1355⟩,⟨(R Z2160 u44 44),(R Z5628 u103 103),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6516 u28 28),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z3845,(R Z7779 u44 44),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u29 Z1509 29),(R Z5329 u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2385 45),(R (R Z5718 u96 96) u106 106),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3017,(R (R Z6824 u24 24) u88 88),Z3017,Z3017⟩⟩,⟨⟨Z954,Z4360,Z954,Z954⟩,⟨(R Z1812 u103 103),Z5442,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2589 49),Z5803,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7088 u44 44),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3489,(R (R (R Z7505 u24 24) u44 44) u88 88),(R u65 Z64 65)⟩,⟨(R Z1172 u24 24),(R (R Z4527 u96 96) u106 106),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1983,(R Z5564 u103 103),Z1983,Z1983⟩,⟨Z2776,(R Z6100 u64 64),Z2776,Z2776⟩⟩,⟨⟨(R u72 Z286 72),Z3690,(R (R Z7673 u24 24) u88 88),(R u72 Z286 72)⟩,⟨Z1396,(R Z4652 u106 106),Z1396,Z1396⟩,⟨Z2230,Z5652,Z2230,Z2230⟩,⟨(R u49 Z2895 49),Z6588,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z3875,(R (R Z7829 u44 44) u64 64),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1568 29),(R Z5369 u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2490 49),(R (R Z5734 u96 96) u106 106),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3035,Z6848,Z3035,Z3035⟩⟩,⟨⟨Z985,(R Z4395 u106 106),Z985,Z985⟩,⟨(R Z1844 u44 44),(R Z5460 u96 96),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2635,(R (R Z5821 u103 103) u106 106),Z2635,Z2635⟩,⟨Z3207,Z7180,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3543,Z7533,(R u1 Z102 1)⟩,⟨(R u29 Z1261 29),(R Z4547 u96 96),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2036,Z5584,Z2036,Z2036⟩,⟨Z2795,(R (R Z6248 u24 24) u88 88),Z2795,Z2795⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3737,(R Z7699 u28 28),(R (R Z352 u79 79) u103 103)⟩,⟨Z1454,Z4680,Z1454,Z1454⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z5676,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z2959,Z6656,Z2959,Z2959⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3970,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5389,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2518 113),(R Z5750 u96 96),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),(R Z6873 u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z1029,Z4432,Z1029,Z1029⟩,⟨Z1862,(R (R Z5489 u106 106) u112 112),Z1862,Z1862⟩,⟨Z2666,(R (R Z5843 u106 106) u112 112),Z2666,Z2666⟩,⟨Z3263,(R Z7271 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3614,(R Z7605 u44 44),(R Z164 u8 8)⟩,⟨(R Z1330 u28 28),(R Z4592 u103 103),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u45 Z2084 45),(R Z5604 u96 96),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2834 u103 103),(R Z6448 u64 64),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u65 Z434 65),Z3793,(R Z7741 u44 44),(R u65 Z434 65)⟩,⟨(R u93 Z1485 93),Z4711,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2323 109),Z5696,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2994,Z6766,Z2994,Z2994⟩⟩,⟨⟨Z922,Z4330,Z922,Z922⟩,⟨Z1754,Z5419,Z1754,Z1754⟩,⟨(R u113 Z2552 113),(R Z5781 u112 112),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3092,(R Z6994 u44 44),Z3092,Z3092⟩⟩,⟨⟨Z1065,(R Z4471 u96 96),Z1065,Z1065⟩,⟨(R Z1920 u103 103),Z5517,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2687 49),Z5862,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3325,(R (R (R Z7336 u24 24) u44 44) u88 88),Z3325,Z3325⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37818 ok37818)
