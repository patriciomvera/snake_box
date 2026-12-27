import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s14948 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 7674737322161552801800) (lf 548875) (lf 548875)) (lf 26941189365777) (lf 1876131) (lf 123155905888286)) (node (node (lf 86321394720907) (lf 96768029491236) (lf 86321394720907) (lf 86321394720907)) (lf 106115288719541) (lf 1675403390463279156) (lf 10402988040)) (node (node (lf 99516339626117) (lf 9002839861568947552294) (lf 99516339626117) (lf 99516339626117)) (lf 1153027620096901296) (lf 3457327) (lf 12349300792)) (node (lf 3557138469) (lf 7449747471) (lf 1671331) (lf 1130531063778312272))) (node (node (node (lf 4630585349) (lf 17181016076) (lf 4630585349) (lf 4630585349)) (lf 12282405043) (lf 15638241477) (lf 1008911881190506540)) (node (node (lf 25840603766799) (lf 101166881374256) (lf 25840603766799) (lf 25840603766799)) (lf 1564843) (lf 17249001717) (lf 1130538755527983112)) (node (node (lf 100615985504407) (lf 8560172056890246201400) (lf 100615985504407) (lf 100615985504407)) (lf 127008023044231) (lf 3293509) (lf 2097403)) (node (lf 2617548809) (lf 134704470204565) (lf 900799095143514128) (lf 5534689829625983565832))) (node (node (node (lf 9597689991) (lf 8707800029585975410702) (lf 9597689991) (lf 9597689991)) (lf 9002857885867424759956) (lf 15638257863) (lf 123159664312366)) (node (node (lf 44533509398537) (lf 114362497499206) (lf 44533509398537) (lf 44533509398537)) (lf 12953559197) (lf 2056427) (lf 1130504671069667342)) (node (node (lf 31337759285257) (lf 9076734941847163109446) (lf 31337759285257) (lf 31337759285257)) (lf 57729796874249) (lf 3482023) (lf 1130534359494672422)) (node (lf 7046897673) (lf 1761481) (lf 94568200896536) (lf 107761266884616))) (node (node (node (lf 84122371432583) (lf 91269531746326) (lf 84122371432583) (lf 84122371432583)) (lf 9076653869361651925158) (lf 1941613) (lf 13691846728)) (node (node (lf 12013707411) (lf 6789149506826970382372) (lf 12013707411) (lf 12013707411)) (lf 12953575583) (lf 3318163) (lf 1130537656821645332)) (node (lf 846763051944411276) (lf 8560226109437932765320) (lf 3441023) (lf 1130534360702631992)) (node (lf 6936768500368374268044) (lf 15101321375) (lf 15033630744) (lf 1153012773199069192)))) (node (node (node (node (lf 1204357) (lf 1153030365385375752) (lf 1204357) (lf 1204357)) (lf 4362477613) (lf 1892515) (lf 100066161770526)) (node (node (lf 95117487743109) (lf 114360215797796) (lf 95117487743109) (lf 95117487743109)) (lf 12416639129) (lf 2023543) (lf 1130494775062216712)) (node (node (lf 7822230220957885309074) (lf 1153049059096592422) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1630403) (lf 3424567) (lf 13288824902)) (node (lf 1026915284114751620) (lf 114912724066449) (lf 1835171) (lf 1130537662458789992))) (node (node (node (lf 10000343173) (lf 7305586271203111387150) (lf 10000343173) (lf 10000343173)) (lf 31339638464533) (lf 16443547845) (lf 900818886352863278)) (node (node (lf 87420906365067) (lf 17181311024) (lf 87420906365067) (lf 87420906365067)) (lf 1466523) (lf 2023609) (lf 1130484879725854732)) (node (node (lf 118208171532435) (lf 8560226100085774745656) (lf 118208171532435) (lf 118208171532435)) (lf 8486466154191170060422) (lf 3514795) (lf 1044925283906158628)) (node (lf 7046832167) (lf 16577650899) (lf 109960827043856) (lf 8559955857719852957704))) (node (node (node (lf 10134610055) (lf 7674521155976508391444) (lf 10134610055) (lf 10134610055)) (lf 65424767508503) (lf 16040911015) (lf 7084369478396991160372)) (node (node (lf 97316511015049) (lf 17181491270) (lf 97316511015049) (lf 97316511015049)) (lf 1564735) (lf 1720444884563640382) (lf 1130533258372415502)) (node (node (lf 101715094462601) (lf 1153049061915164752) (lf 101715094462601) (lf 101715094462601)) (lf 14027399367) (lf 3309941) (lf 1130504673351368752)) (node (lf 15772000427) (lf 1745049) (lf 7084360455804573614104) (lf 130851011411976))) (node (node (node (lf 900799099506311300) (lf 114359276273686) (lf 900799099506311300) (lf 900799099506311300)) (lf 9076653868811560468630) (lf 1067481769849749676) (lf 139651399532616)) (node (node (lf 1220629) (lf 8560081973902582349860) (lf 1220629) (lf 1220629)) (lf 17114325151) (lf 3244301) (lf 1130500273559961622)) (node (lf 1288063580368977934) (lf 114912724082885) (lf 1597475) (lf 1130531062973005892)) (node (lf 26941189349415) (lf 15101321425) (lf 15033663534) (lf 7674638242969750470664)))) (node (node (node (node (lf 1204359) (lf 1153049057083326472) (lf 1204359) (lf 1204359)) (lf 106114751766673) (lf 1876069) (lf 14228373534)) (node (node (lf 112711552868493) (lf 96768163708966) (lf 112711552868493) (lf 112711552868493)) (lf 12953526425) (lf 16577880247) (lf 1130511267736879112)) (node (node (lf 30238650343447) (lf 1153022671488221232) (lf 30238650343447) (lf 30238650343447)) (lf 8412670172896167502018) (lf 3375425) (lf 15570526312)) (node (lf 88859811120685952352403462) (lf 123159329702032) (lf 17047249022) (lf 140754334613612))) (node (node (node (lf 11074117765) (lf 101164599672846) (lf 11074117765) (lf 11074117765)) (lf 93089501971846011145191444) (lf 7449944167) (lf 1144014369366392878)) (node (node (lf 79174434898054) (lf 130854232637496) (lf 79174434898054) (lf 79174434898054)) (lf 9224227824150015983770) (lf 2007225) (lf 1130533258238197772)) (node (node (lf 7895918115861830975622) (lf 8560181070686570725444) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 57729259987013) (lf 3178857) (lf 828753601303609382)) (node (lf 3825606693) (lf 14430036119) (lf 15033565200) (lf 7231799291609604079624))) (node (node (node (lf 13355901063) (lf 127553281785876) (lf 13355901063) (lf 13355901063)) (lf 101717107957927) (lf 1908841) (lf 1008911881861595190)) (node (node (lf 114908697043081) (lf 17181573200) (lf 114908697043081) (lf 114908697043081)) (lf 8523358271) (lf 9445881521099197104318) (lf 10403086356)) (node (lf 828746454143238280) (lf 14027399365) (lf 3252619) (lf 1130533260654116912)) (node (lf 59926672416781) (lf 1646745) (lf 1008906382290108440) (lf 6493992579054663139336))) (node (node (node (lf 1006739467) (lf 7305739397988488773654) (lf 1006739467) (lf 1006739467)) (lf 31339772813337) (lf 139654017663206) (lf 1835220)) (node (node (lf 99516339626131) (lf 8560181053094384680996) (lf 99516339626131) (lf 99516339626131)) (lf 1441187619047702584) (lf 3359007) (lf 1130534358420930582)) (node (lf 999903581552459926) (lf 114912724033677) (lf 10940039198) (lf 140754334285892)) (node (lf 61026184060943) (lf 942183) (lf 123158725361736) (lf 7674674271766769500168)))) (node (node (node (node (lf 1597579) (lf 96766418878476) (lf 1597579) (lf 1597579)) (lf 105564995944592) (lf 7852630117) (lf 864785690750468140)) (node (node (lf 6346382602072256233604) (lf 127554489745446) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 1548459) (lf 16577781943) (lf 1130531058946473992)) (node (node (lf 87421443301523) (lf 8560181059691454447664) (lf 87421443301523) (lf 87421443301523)) (lf 8412670172895966150788) (lf 3522881) (lf 16846274670)) (node (lf 1035927981061849222) (lf 14295916741) (lf 774698303832293392) (lf 140754334679156))) (node (node (node (lf 13221798021) (lf 135249460641806) (lf 13221798021) (lf 13221798021)) (lf 134702591025317) (lf 7449927719) (lf 13422362670)) (node (node (lf 1187857) (lf 127556503011396) (lf 1187857) (lf 1187857)) (lf 4094074925) (lf 1908921) (lf 10403037198)) (node (node (lf 7896026205551422750854) (lf 9076734940747651481668) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 57729259986953) (lf 3244397) (lf 1130517866820010022)) (node (lf 7046733833) (lf 15101255893) (lf 6641539518842936737816) (lf 90169080578056))) (node (node (node (lf 1677860873) (lf 8560117993903508357140) (lf 1677860873) (lf 1677860873)) (lf 100617327796375) (lf 128108541542600) (lf 1144037462869262390)) (node (node (lf 936845489248256140) (lf 135255903092846) (lf 936845489248256140) (lf 936845489248256140)) (lf 4228243487) (lf 141304358772929) (lf 1130504671472320532)) (node (lf 1269899) (lf 128106595131529) (lf 3416479) (lf 1130512370469748792)) (node (lf 103915728511141) (lf 2056395) (lf 1008916277894905880) (lf 1153011673687425032))) (node (node (node (lf 13624270987) (lf 8560172038198548529174) (lf 13624270987) (lf 13624270987)) (lf 4362543157) (lf 7986913395) (lf 1130480481410842632)) (node (node (lf 99516339658901) (lf 6789194543922755797030) (lf 99516339658901) (lf 99516339658901)) (lf 141300197695665) (lf 3490079) (lf 11141341222)) (node (lf 1351843) (lf 1062962225558880396) (lf 12080930868) (lf 1130534361642156102)) (node (lf 91277957943850287122137102) (lf 1892581) (lf 139653010391166) (lf 7674728314962298044424))))) (node (node (node (node (node (lf 548883) (lf 8560181037701221892104) (lf 548883) (lf 548883)) (lf 4362477615) (lf 1925351) (lf 10603577374)) (node (node (lf 95117487743115) (lf 101166076067876) (lf 95117487743115) (lf 95117487743115)) (lf 101717107974297) (lf 16443547829) (lf 16845438984)) (node (node (lf 117108525670533) (lf 1153022670817132582) (lf 117108525670533) (lf 117108525670533)) (lf 565315) (lf 3424565) (lf 16845832248)) (node (lf 99517413499013) (lf 7449665551) (lf 1671363) (lf 1130534362313244752))) (node (node (node (lf 4630618117) (lf 7674593209172499939340) (lf 4630618117) (lf 4630618117)) (lf 12148170899) (lf 15638241445) (lf 123159530799148)) (node (node (lf 2080514063) (lf 114361021104176) (lf 2080514063) (lf 2080514063)) (lf 1564827) (lf 17249001705) (lf 140754333794312)) (node (node (lf 118208171548823) (lf 7674737348549831868472) (lf 118208171548823) (lf 118208171548823)) (lf 1035945575462789314) (lf 3162439) (lf 747687708499165220)) (node (lf 7046750245) (lf 1761367) (lf 123154966364176) (lf 81372987424776))) (node (node (node (lf 10134560903) (lf 1153051256509267982) (lf 10134560903) (lf 10134560903)) (lf 9002839869819446395028) (lf 15638257831) (lf 14362001454)) (node (node (lf 10035389090457605750792) (lf 127556637229126) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 12685058221) (lf 1720444884563640382) (lf 1130512367651176462)) (node (node (lf 1261038683667218440) (lf 1153035867104346182) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 114912455614661) (lf 3178869) (lf 1130537658029604902)) (node (lf 1400875) (lf 1761433) (lf 123155503235096) (lf 108860778528776))) (node (node (node (lf 84122371432581) (lf 101165136543766) (lf 84122371432581) (lf 84122371432581)) (lf 9076653869361651925142) (lf 1639370194860933164) (lf 14228717640)) (node (node (lf 14161191059) (lf 8560036937906308562980) (lf 14161191059) (lf 14161191059)) (lf 17114341567) (lf 3350935) (lf 140754333892628)) (node (lf 1288063580368977934) (lf 15772262603) (lf 3473791) (lf 1130537659237564472)) (node (lf 8707709976289488486564) (lf 17114587351) (lf 1144037460855996440) (lf 6789194527430081380360)))) (node (node (node (node (lf 1335429) (lf 8560226073697495678984) (lf 1335429) (lf 1335429)) (lf 3288702993) (lf 1990891) (lf 1008911880250982430)) (node (node (lf 112709673787525) (lf 127554355527716) (lf 112709673787525) (lf 112709673787525)) (lf 106115288703129) (lf 69826975260759) (lf 1130500272620437512)) (node (node (lf 7822230218758660702340) (lf 1153052357631524902) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1663171) (lf 3359035) (lf 16845946950)) (node (lf 1026919682161262724) (lf 123709085556881) (lf 1835203) (lf 1130538761970434152))) (node (node (node (lf 11074084997) (lf 90169483231246) (lf 11074084997) (lf 11074084997)) (lf 64325255864357) (lf 16443547813) (lf 123157382332462)) (node (node (lf 87420906365063) (lf 107764488110136) (lf 87420906365063) (lf 87420906365063)) (lf 2056371) (lf 17248985321) (lf 1130494775330652172)) (node (node (lf 100615985488007) (lf 9003056044246666379320) (lf 100615985488007) (lf 100615985488007)) (lf 1035945575395639430) (lf 3162467) (lf 1130534359360454692)) (node (lf 3825524745) (lf 14430134423) (lf 123159530569744) (lf 82472499068936))) (node (node (node (lf 11208351879) (lf 101165002326036) (lf 11208351879) (lf 11208351879)) (lf 65424633159703) (lf 16577781959) (lf 9371846808334429126708)) (node (node (lf 114908697059465) (lf 127557308317776) (lf 114908697059465) (lf 114908697059465)) (lf 4362592311) (lf 9445881521099734106334) (lf 1130534357884059662)) (node (node (lf 10268893321) (lf 8781713142954398154832) (lf 10268893321) (lf 10268893321)) (lf 114912455614601) (lf 3342709) (lf 1130512369932877872)) (node (lf 1053936882281627786) (lf 1843401) (lf 7379508360984463310872) (lf 135249057988616))) (node (node (node (lf 900803497552822404) (lf 127553416003606) (lf 900803497552822404) (lf 900803497552822404)) (lf 1515577) (lf 1957999) (lf 1736908)) (node (node (lf 10182836929063844724740) (lf 1153018272636338212) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 1581121) (lf 3490065) (lf 1130512368188047382)) (node (lf 105014031999119) (lf 114912724082829) (lf 10939924496) (lf 1130533261996294212)) (node (lf 26941189349391) (lf 17248821471) (lf 1277998) (lf 8560081958509419560968)))) (node (node (node (node (lf 1335431) (lf 1153052355618258952) (lf 1335431) (lf 1335431)) (lf 105564995944592) (lf 7315726437) (lf 117658348077086)) (node (node (lf 95118293049477) (lf 101166210285606) (lf 95118293049477) (lf 95118293049477)) (lf 1414164371881738282) (lf 17114783975) (lf 1130512367248523272)) (node (node (lf 47830836387863) (lf 7305793455477668479024) (lf 47830836387863) (lf 47830836387863)) (lf 7822338331541218279556) (lf 3440961) (lf 16846225512)) (node (lf 100066766635142) (lf 14295916691) (lf 5829855753602429288464) (lf 1130537662861443182))) (node (node (node (lf 13221601413) (lf 114358739402766) (lf 13221601413) (lf 13221601413)) (lf 101716973740197) (lf 7986815079) (lf 123158187737134)) (node (node (lf 86871083442314) (lf 135252279214136) (lf 86871083442314) (lf 86871083442314)) (lf 4362575925) (lf 2105577) (lf 1071941932861472780)) (node (node (lf 7896026205551489900690) (lf 9076689904751377694788) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 40136939708425) (lf 3211625) (lf 1130504672680280102)) (node (lf 7046832165) (lf 135804116164759) (lf 1144037460319125520) (lf 7305586267904576503816))) (node (node (node (lf 13356032135) (lf 6789140490831622602772) (lf 13356032135) (lf 13356032135)) (lf 105015777091751) (lf 7047258185) (lf 14228570166)) (node (node (lf 114910844559501) (lf 130857453863016) (lf 114910844559501) (lf 114910844559501)) (lf 4228309039) (lf 9408965512754617893054) (lf 16845537300)) (node (lf 1286299) (lf 114912455598217) (lf 3449251) (lf 1130534360165761072)) (node (lf 59926403915789) (lf 1827019) (lf 100065759117336) (lf 6789140484234552836104))) (node (node (node (lf 9597722763) (lf 7674674279463350894614) (lf 9597722763) (lf 9597722763)) (lf 4362543159) (lf 16040935654) (lf 15034138710)) (node (node (lf 117108525670547) (lf 9003056033251550101540) (lf 117108525670547) (lf 117108525670547)) (lf 1441187619047702576) (lf 3408159) (lf 1130537656955863062)) (node (lf 999903581552459918) (lf 1062963875027697860) (lf 11544059948) (lf 1130517868967493702)) (node (lf 25841409253391) (lf 876611) (lf 1736860) (lf 8560117987306438590472)))) (node (node (node (node (lf 1597587) (lf 114358605185036) (lf 1597587) (lf 1597587)) (lf 12886352016) (lf 7315693637) (lf 123156845412396)) (node (node (lf 7526974222789667537028) (lf 130853024677926) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 1548443) (lf 16577650871) (lf 1130533257969762312)) (node (node (lf 100615582834835) (lf 1153049059767681072) (lf 100615582834835) (lf 100615582834835)) (lf 1630279) (lf 3178821) (lf 16510050422)) (node (lf 1035927981061849222) (lf 14295916693) (lf 7084324422609508073488) (lf 76974940848136))) (node (node (node (lf 1105927) (lf 1153011674090078222) (lf 1105927) (lf 1105927)) (lf 134702322458773) (lf 7986798663) (lf 1671214)) (node (node (lf 26939175837705) (lf 130855037943876) (lf 26939175837705) (lf 26939175837705)) (lf 499765) (lf 1153056760913526968) (lf 16845488142)) (node (node (lf 13745439023113) (lf 1153035866970128452) (lf 13745439023113) (lf 13745439023113)) (lf 57729796874309) (lf 3260781) (lf 1044926383417786406)) (node (lf 3825606665) (lf 1761493) (lf 1008893188150378520) (lf 91268592222216))) (node (node (node (lf 40133852274697) (lf 7674737328758622568468) (lf 40133852274697) (lf 40133852274697)) (lf 105015642742935) (lf 7449976939) (lf 117660629778496)) (node (node (lf 936845489248256136) (lf 17181818990) (lf 936845489248256136) (lf 936845489248256136)) (lf 8523341871) (lf 17248821441) (lf 1130512368053829652)) (node (lf 86321998758028) (lf 15638077641) (lf 3359103) (lf 1044936279022436408)) (node (lf 97318390243469) (lf 1663131) (lf 13691453464) (lf 6494001586253917896712))) (node (node (node (lf 7453250302387237781643) (lf 7674737329858134196246) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 35737953542169) (lf 16443662547) (lf 1130481580922486792)) (node (node (lf 117108525703317) (lf 8560081975002093977638) (lf 117108525703317) (lf 117108525703317)) (lf 869299194305118384) (lf 3326247) (lf 16845684774)) (node (lf 1368227) (lf 1062963875027648652) (lf 12215148598) (lf 1130537660177088582)) (node (lf 1450033) (lf 1925349) (lf 17046929534) (lf 8560172030501967134728))))) (node (node (node (node (node (lf 1106053) (lf 8707754990291166740488) (lf 1106053) (lf 1106053)) (lf 3288719377) (lf 1990887) (lf 1144001175226794014)) (node (node (lf 112710479093899) (lf 107763145932836) (lf 112710479093899) (lf 112710479093899)) (lf 12416639157) (lf 16443416757) (lf 738675560167014408)) (node (node (lf 117110136348821) (lf 8707800042780114944038) (lf 117110136348821) (lf 117110136348821)) (lf 581699) (lf 3359031) (lf 13154607172)) (node (lf 125906229502117) (lf 1712209) (lf 14362894422) (lf 1130533264412213352))) (node (node (node (lf 4630683653) (lf 8781587004781436207116) (lf 4630683653) (lf 4630683653)) (lf 8929043885775664726162) (lf 15906676933) (lf 14228488236)) (node (node (lf 3154255887) (lf 127555160834096) (lf 3154255887) (lf 3154255887)) (lf 2056383) (lf 2105591) (lf 698136016963354636)) (node (node (lf 100615582834823) (lf 8560181064089500958776) (lf 100615582834823) (lf 100615582834823)) (lf 963880284776317062) (lf 3211591) (lf 828752501791981604)) (node (lf 3825606695) (lf 65426780905495) (lf 1008905282241593360) (lf 7305577260705321746440))) (node (node (node (lf 11208302727) (lf 82473304375316) (lf 11208302727) (lf 11208302727)) (lf 9002857885867424645268) (lf 16577847527) (lf 1835054)) (node (node (lf 79724190736521) (lf 130855172161606) (lf 79724190736521) (lf 79724190736521)) (lf 12685058205) (lf 210015244697662) (lf 1130517865209397262)) (node (node (lf 84122774184073) (lf 8707908146763358076998) (lf 84122774184073) (lf 84122774184073)) (lf 13490512069) (lf 3228021) (lf 1130538757541249062)) (node (lf 3154485291) (lf 1843413) (lf 10200924184) (lf 114358336749576))) (node (node (node (lf 684626317392527492) (lf 107762206408726) (lf 684626317392527492) (lf 684626317392527492)) (lf 9076626847213796245654) (lf 130307833233612) (lf 117661166649416)) (node (node (lf 14161207443) (lf 1153012775078117412) (lf 14161207443) (lf 14161207443)) (lf 12819292319) (lf 3514795) (lf 10403102742)) (node (lf 157234323775510) (lf 13758980235) (lf 3506559) (lf 1130512371275055172)) (node (lf 8707709976289488486540) (lf 14967038111) (lf 139648178307096) (lf 7231916385199915925512)))) (node (node (node (node (lf 1597573) (lf 9076734907762302648328) (lf 1597573) (lf 1597573)) (lf 35737416605713) (lf 1925283) (lf 918844285750149150)) (node (node (lf 95118293082253) (lf 135250937036836) (lf 95118293082253) (lf 95118293082253)) (lf 12953526453) (lf 69826975031351) (lf 828747552714588168)) (node (node (lf 7822230220957885309060) (lf 7305739412282139934768) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1728707) (lf 3391803) (lf 13959913552)) (node (lf 1368103) (lf 123709085524113) (lf 17046683683) (lf 140754334580840))) (node (node (node (lf 13221568645) (lf 91268994875406) (lf 13221568645) (lf 13221568645)) (lf 64325255864341) (lf 15369543845) (lf 963870381587218478)) (node (node (lf 711647915559436422) (lf 108863999754296) (lf 711647915559436422) (lf 711647915559436422)) (lf 2056363) (lf 2105589) (lf 1130512367516958732)) (node (node (lf 118208171532423) (lf 1153049060304551992) (lf 118208171532423) (lf 118208171532423)) (lf 1646665) (lf 3195235) (lf 1130537657895387172)) (node (lf 7046897703) (lf 14967038151) (lf 14228258832) (lf 6124994647185017716744))) (node (node (node (lf 13355835527) (lf 107762072190996) (lf 13355835527) (lf 13355835527)) (lf 93694038668630720082395158) (lf 16577781927) (lf 14228553780)) (node (node (lf 114910844559503) (lf 130855843250256) (lf 114910844559503) (lf 114910844559503)) (lf 4362592303) (lf 9445881521099734106302) (lf 1130537656418992142)) (node (node (lf 10268876937) (lf 1153052362060709992) (lf 10268876937) (lf 10268876937)) (lf 13490512009) (lf 3162487) (lf 1130517867491098672)) (node (lf 1417261) (lf 15101141145) (lf 7896017195049270280216) (lf 17180983304))) (node (node (node (lf 900803498022609030) (lf 130851950936086) (lf 900803498022609030) (lf 900803498022609030)) (lf 35737953558581) (lf 8523735147) (lf 14362968150)) (node (node (lf 86321931657363) (lf 8560118002699601379364) (lf 86321931657363) (lf 86321931657363)) (lf 11806208975238779568176) (lf 3326229) (lf 1130531059885998102)) (node (lf 855771350710796430) (lf 112713566560397) (lf 13087408144) (lf 1130534361507938372)) (node (lf 26941189316623) (lf 17248821457) (lf 864791194482769974) (lf 7231952413996934955016)))) (node (node (node (node (lf 1597575) (lf 7674485122781442850828) (lf 1597575) (lf 1597575)) (lf 12886352044) (lf 7852597349) (lf 15033679902)) (node (node (lf 112710479093893) (lf 107763280150566) (lf 112710479093893) (lf 112710479093893)) (lf 1564861) (lf 17114783959) (lf 1130517864806744072)) (node (node (lf 47832447000599) (lf 7674728336952530599984) (lf 47832447000599) (lf 47832447000599)) (lf 8412634141899923931268) (lf 3473729) (lf 16846258284)) (node (lf 126456052375714) (lf 14430134419) (lf 684626311284719632) (lf 1130538762373087342))) (node (node (node (lf 11074183301) (lf 127552879132686) (lf 11074183301) (lf 11074183301)) (lf 103916265447589) (lf 7047274567) (lf 12885426222)) (node (node (lf 86871083442310) (lf 108864805060676) (lf 86871083442310) (lf 86871083442310)) (lf 4362575917) (lf 17248886969) (lf 1130534357749841932)) (node (node (lf 7896026202252887867526) (lf 1153030369411907652) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 57729796874311) (lf 3228009) (lf 1130511269750145062)) (node (lf 3825508361) (lf 135804116066455) (lf 10470227992) (lf 7674521149379438624776))) (node (node (node (lf 7305658333200028598407) (lf 6789149498030877360148) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 101717107859607) (lf 1621353597059760200) (lf 117659958689846)) (node (node (lf 114910844559497) (lf 135255500439656) (lf 114910844559497) (lf 114910844559497)) (lf 4228309023) (lf 17249067233) (lf 1130493676355878932)) (node (lf 1302683) (lf 15638012101) (lf 3187075) (lf 140754334122032)) (node (lf 90671650296583557193433100) (lf 2056415) (lf 1008911879848329240) (lf 7305649318299359805448))) (node (node (node (lf 13624254603) (lf 7305793441184017317910) (lf 13624254603) (lf 13624254603)) (lf 35737953558553) (lf 17047609578) (lf 139652339056726)) (node (node (lf 117110136283283) (lf 1153049058962374692) (lf 117110136283283) (lf 117110136283283)) (lf 141300197744817) (lf 3440927) (lf 11007123492)) (node (lf 8191210140077751713934) (lf 936861435992506508) (lf 376867) (lf 1130531063107223622)) (node (lf 61026049777679) (lf 942147) (lf 14362574934) (lf 1153022668803866632)))) (node (node (node (node (lf 7158066364012550996100) (lf 130851279847436) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 105564995944592) (lf 7852564549) (lf 1008905284120641580)) (node (node (lf 7527046280383705464964) (lf 135251071254566) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 2056381) (lf 140204310192311) (lf 1130534357481406472)) (node (node (lf 118207768879251) (lf 7305793459875714990136) (lf 118207768879251) (lf 118207768879251)) (lf 5839069255) (lf 3195205) (lf 16846340214)) (node (lf 3288653861) (lf 16443416773) (lf 819734300642885648) (lf 78074452492296))) (node (node (node (lf 4764803079) (lf 6789194530728616263694) (lf 4764803079) (lf 4764803079)) (lf 6936804533563976614036) (lf 16040927463) (lf 15034122286)) (node (node (lf 44531361882121) (lf 135253084520516) (lf 44531361882121) (lf 44531361882121)) (lf 12953559221) (lf 2089211) (lf 1130494775464869902)) (node (node (lf 31337759301653) (lf 1153049061109858372) (lf 31337759301653) (lf 31337759301653)) (lf 44535120437257) (lf 3309933) (lf 1130531060959739942)) (node (lf 7046897713) (lf 1843415) (lf 86871619387416) (lf 96766150443016))) (node (node (node (lf 4899086345) (lf 8560181044298291658772) (lf 4899086345) (lf 4899086345)) (lf 135801968320663) (lf 16040960235) (lf 15033958464)) (node (node (lf 936845489248239752) (lf 17181884534) (lf 936845489248239752) (lf 936845489248239752)) (lf 8523341855) (lf 141304291655872) (lf 1130531059751780372)) (node (lf 103364630364308) (lf 14027399305) (lf 3383707) (lf 1130531062167699512)) (node (lf 130304007577765) (lf 1126021966727823514) (lf 1008923974476415000) (lf 6789149491433807593480))) (node (node (node (lf 1155085) (lf 8560226081394077073430) (lf 1155085) (lf 1155085)) (lf 3825639449) (lf 16577880275) (lf 1130484879457419272)) (node (node (lf 99516071190661) (lf 1153018272770555942) (lf 99516071190661) (lf 99516071190661)) (lf 1153027620231151800) (lf 3440941) (lf 11812429872)) (node (lf 1400995) (lf 7449747527) (lf 12886237248) (lf 1130538759688732742)) (node (lf 3288719405) (lf 1990885) (lf 819741997224280094) (lf 9076680864566774104072))))) (node (node (node (node (node (lf 1138821) (lf 9076689871766028861448) (lf 1138821) (lf 1138821)) (lf 35737416622097) (lf 1892547) (lf 1008906382692761630)) (node (node (lf 86321394720901) (lf 108862657576996) (lf 86321394720901) (lf 86321394720901)) (lf 12953526455) (lf 1103514964915290292) (lf 747682759421771784)) (node (node (lf 7822122132367603810436) (lf 9003056034351061729318) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1614019) (lf 3408183) (lf 16845930564)) (node (lf 810742502000967812) (lf 5436416017) (lf 1835043) (lf 1130534363923857512))) (node (node (node (lf 9463472261) (lf 1153052355886694412) (lf 9463472261) (lf 9463472261)) (lf 1482805) (lf 15906676901) (lf 15033794604)) (node (node (lf 3154370575) (lf 135251742343216) (lf 3154370575) (lf 3154370575)) (lf 1466539) (lf 2023657) (lf 1130481581190922252)) (node (node (lf 100615985488019) (lf 1153030368606601272) (lf 100615985488019) (lf 100615985488019)) (lf 1035937878814244998) (lf 3318163) (lf 1130504672546062372)) (node (lf 3288653833) (lf 14430134471) (lf 1008906381753237520) (lf 7674512142180183867400))) (node (node (node (lf 13355786375) (lf 7305586274501646270484) (lf 13355786375) (lf 13355786375)) (lf 1499191) (lf 16040911047) (lf 139653010145326)) (node (node (lf 97316511015053) (lf 135253218738246) (lf 97316511015053) (lf 97316511015053)) (lf 12684992669) (lf 210015244632126) (lf 1130531059349127182)) (node (node (lf 10268893333) (lf 1153049061244076102) (lf 10268893333) (lf 10268893333)) (lf 110514274869385) (lf 3277173) (lf 140754334040102)) (node (lf 11611234443) (lf 1745097) (lf 6715425574329711493144) (lf 127552476479496))) (node (node (node (lf 7379382255801213173892) (lf 108861718052886) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 9076653869361651826838) (lf 130307833233580) (lf 15034024008)) (node (node (lf 7748434236364146507923) (lf 6789194542823244169252) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 17114325175) (lf 3547567) (lf 16845553686)) (node (lf 157234323775502) (lf 1053954476615417994) (lf 3539327) (lf 1130517868833275972)) (node (lf 8707709974640019669132) (lf 17114587295) (lf 123155906789406) (lf 7305703361494888349704)))) (node (node (node (node (lf 1138823) (lf 1153035862943596552) (lf 1138823) (lf 1138823)) (lf 4362477585) (lf 8929278100447367282850) (lf 123158993813534)) (node (node (lf 112710479126669) (lf 17181212708) (lf 112710479126669) (lf 112710479126669)) (lf 12416622745) (lf 13798700558169410289718) (lf 1130504670667014152)) (node (node (lf 1237015) (lf 8560118009296671146032) (lf 1237015) (lf 1237015)) (lf 11953940559313576148996) (lf 3350935) (lf 16846028880)) (node (lf 3691372583) (lf 114912656949392) (lf 17046986878) (lf 1130537662727225452))) (node (node (node (lf 10000375941) (lf 96766553096206) (lf 10000375941) (lf 10000375941)) (lf 64324987297813) (lf 1892455) (lf 123157516566574)) (node (node (lf 711647915559436422) (lf 127555697705016) (lf 711647915559436422) (lf 711647915559436422)) (lf 2056347) (lf 2007273) (lf 1130531059214909452)) (node (node (lf 6715326495144419672198) (lf 7674737355146901635140) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 44535120453701) (lf 3342691) (lf 1130500274633703462)) (node (lf 7046750217) (lf 16577650887) (lf 117657408552976) (lf 6789077433839769534472))) (node (node (node (lf 11208417415) (lf 108861583835156) (lf 11208417415) (lf 11208417415)) (lf 93696104730989123407855638) (lf 15503777959) (lf 15033860148)) (node (node (lf 97316510998665) (lf 135253889826896) (lf 97316510998665) (lf 97316510998665)) (lf 4362592287) (lf 9445881521099733975230) (lf 1130538755930636302)) (node (node (lf 12416393353) (lf 1153052362329145452) (lf 12416393353) (lf 12416393353)) (lf 128106595147913) (lf 3211639) (lf 1130531061630828592)) (node (lf 59926672416805) (lf 1843353) (lf 7084369463003828371480) (lf 6125057697579801018376))) (node (node (node (lf 900803498022609028) (lf 17181098006) (lf 900803498022609028) (lf 900803498022609028)) (lf 3825655861) (lf 8523735087) (lf 1835212)) (node (node (lf 99516071190675) (lf 1153022670682914852) (lf 99516071190675) (lf 99516071190675)) (lf 11806208975238779568176) (lf 3424537) (lf 1130533258909286422)) (node (lf 999886538786652302) (lf 130306155323589) (lf 1335452) (lf 1130537660042870852)) (node (lf 61026184060967) (lf 140752589668560) (lf 123157517402166) (lf 7305739390291907379208)))) (node (node (node (node (lf 1204363) (lf 1152999579327774732) (lf 1204363) (lf 1204363)) (lf 11879678096) (lf 7047258181) (lf 139648580960286)) (node (node (lf 112711552966797) (lf 114360350015526) (lf 112711552966797) (lf 112711552966797)) (lf 1548467) (lf 17114783927) (lf 1044920334828765192)) (node (node (lf 47832447049751) (lf 7674737344151785357360) (lf 47832447049751) (lf 47832447049751)) (lf 8412670170696942895236) (lf 3506497) (lf 15973179502)) (node (lf 126455045701766) (lf 8929188018558074372242) (lf 1008889889078575120) (lf 140754334629998))) (node (node (node (lf 13221666949) (lf 130851414065166) (lf 13221666949) (lf 13221666949)) (lf 101716973625493) (lf 7047274535) (lf 112163608395822)) (node (node (lf 86871016292486) (lf 114362363281476) (lf 86871016292486) (lf 86871016292486)) (lf 532541) (lf 2105529) (lf 1130485979371716622)) (node (node (lf 7896026205551489900678) (lf 8560226106682844512324) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 44535120453641) (lf 3309929) (lf 1130512369261789222)) (node (lf 7046897701) (lf 9076798001593970114710) (lf 711652307095502872) (lf 8559964864919107715080))) (node (node (node (lf 1122313) (lf 7674674278363839266836) (lf 1122313) (lf 1122313)) (lf 135802102669479) (lf 15638257865) (lf 15033876534)) (node (node (lf 936828446616682632) (lf 17181769832) (lf 936828446616682632) (lf 936828446616682632)) (lf 8523341879) (lf 17249067201) (lf 1130494775867523092)) (node (lf 1269907) (lf 13490495625) (lf 3219847) (lf 1130511270958104632)) (node (lf 97318390292645) (lf 2056403) (lf 105563317338136) (lf 8560027915313891016712))) (node (node (node (lf 11476787339) (lf 7674728322658879438870) (lf 11476787339) (lf 11476787339)) (lf 3825655833) (lf 17047609574) (lf 17047486590)) (node (node (lf 86321931657349) (lf 1153052357497307172) (lf 86321931657349) (lf 86321931657349)) (lf 141300197728433) (lf 3473695) (lf 16845668388)) (node (lf 319523) (lf 1062963875027697804) (lf 1335342) (lf 1130533262130511942)) (node (lf 91277957943850287122169870) (lf 106994141370981130044981282) (lf 1835164) (lf 7305793433487435923464)))) (node (node (node (node (lf 872488965) (lf 135249326424076) (lf 872488965) (lf 872488965)) (lf 3691421747) (lf 15906709733) (lf 1008906383632285740)) (node (node (lf 1171471) (lf 17181229094) (lf 1171471) (lf 1171471)) (lf 1564851) (lf 9372058511608756486326) (lf 1130537656016338952)) (node (node (lf 87421443301511) (lf 7674728341350577111096) (lf 87421443301511) (lf 87421443301511)) (lf 98531217821732469624815622) (lf 3227973) (lf 2097307)) (node (lf 3825524773) (lf 14295802005) (lf 864770297587679248) (lf 6493893499862860808200))) (node (node (node (lf 4764917767) (lf 8560081961807954444302) (lf 4764917767) (lf 4764917767)) (lf 9002857885867424759972) (lf 16577798375) (lf 1736750)) (node (node (lf 44533509398541) (lf 17181474884) (lf 44533509398541) (lf 44533509398541)) (lf 12953559213) (lf 2056435) (lf 1130500273023090702)) (node (node (lf 31337759301641) (lf 8560226107782356140102) (lf 31337759301641) (lf 31337759301641)) (lf 57729259970569) (lf 3285391) (lf 1130533259983028262)) (node (lf 7046832137) (lf 15101255833) (lf 1008900884731887640) (lf 101164197019656))) (node (node (node (lf 4899151881) (lf 8560226080294565445652) (lf 4899151881) (lf 4899151881)) (lf 7010591510958326464662) (lf 16040943819) (lf 139650862661696)) (node (node (lf 10134659219) (lf 6494001601647080685604) (lf 10134659219) (lf 10134659219)) (lf 12953575607) (lf 3187075) (lf 1130533258775068692)) (node (lf 103364630364300) (lf 128107132035209) (lf 3408255) (lf 1130533261190987832)) (node (lf 130303739076749) (lf 17114603743) (lf 117657945423896) (lf 8560036922513145774088))) (node (node (node (lf 9887652990688889487364) (lf 91270471270436) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 4362543129) (lf 16577880243) (lf 1130485978969063432)) (node (node (lf 117110136316053) (lf 8560118003799113007142) (lf 117110136316053) (lf 117110136316053)) (lf 1153027620231119024) (lf 3359023) (lf 16845766704)) (node (lf 1466531) (lf 5436399631) (lf 13423370312) (lf 140754334302278)) (node (lf 35737416622125) (lf 1876163) (lf 900806791724908574) (lf 1153029265873731592))))))
set_option maxRecDepth 524288 in
private def p14948 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x76411a8186943b075c1584a1b808a01aa50cc42b0315285e216899a92f30fe44bc411d823a039a50ac4230311284e216818a942310b40c44a0f83b60622506c04302920192505c04500c90c9e023832694130b144a84a0788921542443c8871055281622689cc93e70b9c158488793e6221a14cc29902bd280e2098454940314cc22a49ff85d20f9c2b249f3869a27ca07ac0f501cd27f60118994883b107418749fb873e0c5a4fcc02d08420c524fbc3d307dd221e443888893eb0b044a849b585c205b2473c9b511da23840d488e693e720ac44489ed110d27c61f0816e93df14c422a43a1874211d24f6c04712f527ae221845893d30f9c0ba49e7883e1162443c37f110d2796212831493c7020400e49dd85ca276e1f0856493b3010c0a5806693ab0f7c26a83ee936b26d447481a511c526d60d681bd11bd26be22489cc92ef113c194425d92c609724aec153135d15760a9895c8ab305ec4bb4553860e2772297c04b13b5143601389d88a0b01044ea4503860a26d2275c26d09d506460bb8190863f0c1418f445f8aa6140a149c5590525102e2ae850487ef14bc1fb42938a1a0a4a1d5c40b08cd09161848244861b0c341d5430b8616117a4c6c30713190c96028832493170c1c4c549e188862622073c15701cd072e0be81ca899712f426544cf897a133a0cac17b03290d9e185836682b7054c0ad416182a605820c5c179031506260bc8188832705ec0c94313860e0c4a18cc30706310ca61848328844b05fc1124397861a0e5a0c3c179030d05be0aa816e82eb05540ba416d82aa05b218ac30706290c461838310876b112c1da49df80962612268c4bd09a125f6183897c93bb0dc418a42a7854e0a841304197803a101c0cb498f8192263a08cc1190039276e064806893b3033c03249d7808a27324eac0c900c9274e06489b893a3005c04c499d808e111c4bc4267869a0c241d782668a1f05ec4ce4199808a066227dc50f09f50d961b2837684a309441584527805a0d5c4d945218a4e148203cc0790161273e0328007016127360bd8196833305ec0cc425d93260f7407283968337013c0bd825d03350cae026832a833311340cc49cb89f60fdc287852e87370e6c1ee43b5861201441da8328939310f422c49c7883a12020e8c1d1083626f24e2c14d005201aa4ddc4211375270e1ef83ee93770e7c4dd450b8aba142c14949c1881611ca1a7c14d0052019a193c30908820d3c193413782f604da18bc307062d26fe1fd8472937b116c2314557880e102400e455586da0f72296c5570a5a0fda270c4e10a4115362aa854c8333095c0cc445d88ba11ca4ddc307006e0d5418b49b9829e01b24dbc2e907ce05c229bc39f020d149e22a85270a6d25d60298974885310a41ce899a88eb0c1c23a49b588760e9418f49b38296010c03542678896011c194426584ca0a7c133412f801200140974973800a04c2191c3090645091602683268487091414b8242826f014c4b94133826e004409945cf8b9e26cc44581b5115d26ce0dc81c11105173e3e387bf036e1ee213ec1790062061a137c27d04de09e42e749b1802e02144ae49af82b6037c4ae49ad838a07da0b9c29b052a0f840b949ab81be04c24d4c4bd016915062a081f6934f01cc058409d80e602724b2c15512ca0f720cdc44d0335269612785610a13154c284415f82a6057a04dc073013502be03980ae934705f40e3801c8a8f004c207453f8a7e151a4d0c037020d267e0bd8449081d0eae07283ab072d26762248045032d01de02080768dc31d8c11486e093370c1c1ab802d062d266620784bf08fa0f724cbc2cd05dd0c3e181830e8a47155429148a5914a265c44c819d1115265e0d981a910fd229644088a5034622424c9c4bf13252656181841706760c3a4c9c47b07b901de03b80ac9323037c08344d187ce0ba4268447785ca11da4c0c2d9014e059a180c2cd130105c60aa8170821b0f7c25e84d905c61342084c1090012043217fc179005610ac11c818a80df0c0414a82fe80db01bc002806c931f010c036498d806e0c4a22fc45f06cd13be2a984ee931710841884989884611624c3c17b04aa06624c2c17b0886065a4c1c22104c1260615b82f289a712f4269432586120c924bfc34912f11526183817900720072270c4e10a9125f62168039062913b62938520864b0ec41a4832489c7138c276407b82b201ea4bdc309064925e6184832692eb0c244ba4977897a066c224844d09a525d622783268aa305ec0cd4103858e0572079c10301e60072195c309065513a62a884e892e3054c4b845398aa214e228ec5570a3925ce227819892e30b040af44cd897a13324b7c15502b202ba4b6c3f907f611c24b5c0590f792566145895892d302540af496782fa05fc158452b83462232275c2cb0a55139627284ea92cb03940b8496386160c341ee4961858a257e07c895092bb057c0ad82c5021514ae10f824e88ef0554090817088eb10a418b40b588ea100c23b40b38166003c05a45198ace0bbc273c4e70a31137e26f852b07ed15062a084c68ac707dc2a0c5630a03150428044ff8aba13fa4adc0df003915960aa81728a531444278c55d09e113e62b2852909f1156e2ae855a92b30af417d495785e625562ad855d0a21254e0a98097058e057a0aec15301f605724a8c15302b9) (q (ReplayFast.packedGroup 6 0x9dc3ee45018d2e1ae20fcc50103f12a7e0218134940f013c4d749ef832629ac027816c8bf30bac2fc49e9892e27a20fcc46f03f1257e26f89ee90331f640d1881083f302940fc460f8172086a2fcc19b0bc202e454b8667072201b402d83870f891766014823c80bb016402e85d88be3088c11f45ef893a134a2f4c819147e20b22f3c2a103cd159e05c8abe83370a3c0cd4559831e2b02273c4e70acd145628884f1153d139627c8164838f05fc557419b8172066c26e8a07043a1914161895f0336281c26e80b9038e17bc10d8aac839313040e482b089070b0c0c28483047d071e1668207056e0bcc28884f10ab617e40e385150ab1071e11082e50242071c13140c385da1394061455982ce179a08cc11f0231130e0208068838f122423784c28337258405c819b04322a5c50385f101720e441c388a2833702e40cd81c7154a02e450381c70ab20b0c15b82f30a2213c42f480f90c1d17a656185e88a2b179c05085e88337066c54b80b901662a941c88833070e199a0cdc19b05d20f9c28a8ab883372a6417483e703362ae605c8a0704362ae2562c1850906090a0e3c2c30442071a561c96f0bcd183e0b08167012e183a07ec18301fa090a41ec83d14d623e24b7c0a105b2059a0e3c2e7097a05544e38121056225bc0e3804b01612b060508606957f02cc5528830957b15940398a1c95770f9c23b40f181e2040400e4ab38a520bca2acc2cd059e18020cdc19b0ab2012c4b74301860214442788980940f081c32249bf87f226fa28aca070ab2013c0ba40eb93d2125c0758a9d08d6189c32281c5014a07dc2808515151217dc4b08ab29573191432b818f04e623e255bc0ef00391386270841c956b08fc120803503112ace2f082750cad2ac62c58589081d2abe111801c955b09cc488451781e20072272c4e50a2d28560188a1481d70b340754aab82be2544017809c955318cc102882f0c661944535882b831e08144484819905620d40dc81a30f3a2a8441640eb859618ba05ec0bd1031000e00180ea954f02cc4178aa5814a028c3004a1d82e2159402480b084670b0c1198a1c9547005c09a4aa1808a064a10ec21d11512a7e0518166953b08343134a9b84660ac254cc3e705d2134a54bc3c70ce12a56103830089cf139c1784a93813e1592507c031141d04161628104952307dc27f851093d70d7c4f549b1800e26c2520c431140527ee16b8a408eb7011c3ad441d804a10722cac0430b29140e01b89fa807f00fc2814a8f85c2276a4b4c15312d10576160815c942300e450849f986b227e24bbc05312ed2a364a8815f00e603ca545c3df05ce133a544c2b5041a0bb253cc08d12a9299e089816493d30f9c17484ce938f0484172825e92df0ba44f4475b86962a1239dc44708e102de02480b68807100c2334547802a151a392c417061d0d0e1a1836f12f9077e01881de8e4700e4533453f8a7e120234bc04b12dd1a36346873b0eb51a363468a890d2d1a1e39286970d0e06b434646858e461a14343819f0d191cc605b80d68a6f00dc29b47298e522a3434b44e189c2271a388c70103821c42392ca8b151d1c8e39281b503561c8a392c73103421c923adc75b03721c9239dc1c114f11ca6548873b03421ca2548c1af03721c8a547c75b035e1cc2546c68703461a12545c1c103561cea544c1b703821a1253cc697036a1ca22abca7900d9077e21381df031105660ab81590aad1116222847294cf07745334a2d885628b2543c4b904812a16068802700d12a0e1e38318863f055c0ac831e9503013c12a819294ff001405b4a7d809602da53dc52905e114de0ab81530a6d29e61e783908aaf0ffc200801c86a7109401683530aad29de0a6835d00d50c7e0bc802b003900f601e831e94eb10941a8855786de0c5229ec15702b2155a276c53d09da0c3a0cbc17b032d288e16782f08a27113c511412d8596093417885090a2504a6094812d003915060e280a50a8124fe172812102d9048e1f2812302dd150610082db08de150249bc2e5025605b2405c93710160ccc49f4a73865e0cf43f743a987520f72534c49507c6133a07dc0fb02b525561628a68898b25542624a71811e056a2b1c46f0ac61322537c44d03290a4614884db05f929b61488a5c85170af414582fc94d7012c0c94a6981f20582533c427031129960718a6388fa0e5a4e1c4d91385298614682fc94bf013c0c945078526141c1264a5d85820bf227ec08f12e1117e22f84fc94b70224041801c94b30f4c1bb4a5786ea2956212831694a711240ca4a3d858e28f2528c39301cd293e0d088fa949b03fc1204a4b808202da0b4c0a702d1292616f828705f9291e2258322948b11bc2634105820a2542521c38b0cd70f143354a41891a131251fc443032928f6046815e935701444bd4595828a26aa2c9c595014e164a51dc423005606224adc04912b503860708224940f012c5034a39809626ba4e0c405138128de0188188875b10b41d64a3587ca15924c3c04f130d08ee01a842b0476062a519c033062527ee1a289fa863310b401c831894630f74517c0e3072d28b611c818a875b00e418b43a7875a0e9c1ee4a2b873e2632514c42d06a2154a1d0c0370741154e0198552944f08dc0c54a258442098a511c0531399288650f89cd07f2062c0c4823303ae0ac41298192943f) (ReplayFast.packedGroup 6 0xc5a05ec0bf0179088e16281c7048208fc0bc80f081eb088c07a411d84460472303c02f156d18062128310805300a455b806a8b3f011c2cdc02b00d108d611a8a9a8b3312f411089f285bb16642cf859b034606e416e459f8b3207040d682dc8b371f4c0d788e08b3316642cd819f036a0b722cdc8ff03421fca2ccc8ed11c606ac3eb40bf817e206c05d87c4817f02fc060879a817b228c05e87bc88bf067c440420b88be082a118c967155e0ac2105c2310c32082c2cf445f841e117a285c08f02bd117e10182090b3109360078aa2846308140fe859a83e70b64278840b0a16058c0f9824c81ef117c1184093812603dc0b045f985d227a453481348337001c0cd4149829205c22f7c02b00c9146642a88590346214a23fc47f0449145e07b85f885af14644fd418d831a08762f785f681d70b5c075418d8a2e063405c82eb0439145e28b85f70cba189c02e81810c0201f44b84601904209f444745f9812a056a2f7c9530cdd07a60f4824c8bd3112c4cc45d9838a0ae4149444586c611122eac42708c902c600b80110161134e24b84d2849f09c412744c785a2131a096c21f04da04b22ddc67708de1912226c1150899165617385ee8acf1104207444d85ae12344d289fa824324fc090844d138d1566211818a8a7b06e449645358072284a28bc05d0c9d13de0188a1889df0014083449193221242273c491005608f2264c1ad0fc1131e27384c6892308f4280818882cf109c23340eb891a132203bc12b024e007202ec0eb050a124403b80b9042601dc2488167031a0172272c7c70f76068c3dc449985d22af20cdc0050161017605c805d0f7a2a5c036405d952e01720b3c0770172066c109816689230a34075c499097a17dc162815301d60f9c174896705161394277866e81d702e403b80eb043219142488aa689df0414162815312c225a44d884ee81d7126426b80ea8933191424c85410ced13be28b8a0889cb054c4b1449b8a0228dc11e40eb893613bc03b84e509ee02e410c853501d6134229ac0b9154d140611e842b048113de277865c893701dc27784e50172126a272ca9d09ca18ca277c06f017201dc10b44e5840e080431044a385a20bca250c4d713d107e617181f88937086426e88a8893301dc31344918402189a241c1b711f51136250826285bb1f743e781b70fbd0b0e55687bf112606bc457418d840a082c30d41678c660294554412f825e23a452787ea825f04bc0d781b911bd050e29c8534825f1f440d187da8143028427a40778bf201dc09782e30cb904be2fc865d051a01dc16f8143025e0b84550806f05ba06320a1c07705be195c097882b0c8904be03b82df0cae01dc17081fb0cee19140c78166815b0cc440040778bf202b4097828d00ee04bc226828513dd0286277814280ef18cc102860b01420b0c05c86ff15521bf4417822105060ac42ea807712d511362fc844d0c6604bc056828510561942226c28d025d0a2e0b880490ac9072618f868f037a1a620c6c18d032a064c5358443009e072431785c30c02016413b81110f5d0726102828b0142181c0e485ba863f1a2c3a481c10e9d0b760c6819514d6110c18f84d707860b7218fc205154a0a2e3cf883d038220fa119c7490e5e06ac34541c980b209dc3f1412f8bf202b416182fb0cb9009e0138066815b04bc05685f9051a0a14319818d0172064c535804f02da182c05086bb0a0208cc2f4414590321f82056c12f050a04bc2fc828d0c6619440c780b9051e175402c87bb028a182c05680a1105905164e78a0d0086001c0048a0b026902b602080ad000e1412097c49b0c1e04bc14582c305fa08841618483028a098c226849109462734022854703921c443404145844205ec16180b9009e26144e680b3028a1ae42e781d7154a12620a2c40704420b0c08d81450b9e060c0ed81d7003a14f427241458586051411e818303b6075c18f801d09cb0ac41ec807a893704bc14580b90442126c131816d0943113402589cc8937055411082c3024204ac2ec89850b9e075c15886830e060704389428b825e29ac145819508862a842b38aa50f3a070441a44998a021aec158428b93de04be3078697025e0b0c17e822104c2126c12f82c30946128424c82410b2a1a1a09cc041134d04be34b81390cae02e414585c30c02016413b811110c61efc097804300c90a2e272889304ee17820fcc4d705f904e634b81390c1d059e1698aa50c2a059c0fc84f682730a2c26b83c3027113960c7865682730b7432b8139031e1be216ec62f0c82191c30082dd13f6045c27241398272195c0c7889310c20924252889c82730b0c4188ab901de165409c80490ab22ac40eb82b10d0606ac37d4ab98586090411e84ab03ae0ac437d8703035a1c4a418c2230272010c0248ab90ab3224c2ac8830957312cc5564ab1956206d40d5887e95631eec0cf87b8955b2ab40d681ab0f8d2ab644c81c10f751a5e0aa869709330b0c11081c904c2120c24c849115611a5e30786970cae19140c7828b09ae02d444d846f0ced1a5e05c86970b8618bc02c8277155a1efa34bc60f05862ae417e86970ba201643dd87bf035a12cc3e346978bc2016434b4ab981722ab64e785d90086088c0328135000e282e1f28a1c939f05b402089ce8bb30b0c02185d900c91ae61618a0b0bb3060c2ec4697831e))) (q (q (ReplayFast.packedGroup 6 0x1d3c0a7834283e3000400a853500561564030803b008a03540f883310e2507c619687690e6a26e40d687568323000c4be40618e5e064200ac0010076005402084bd016a01843b986c307021de2030c4bd016a0184362814d86fa1b2a030c4bd016a0e0c1bf8782802b000419682ad053a018403680d101aa1c2c00a83310e0e28441a981e4802b000401d8041008a010c030832d00da03543858015098212fc1ea83d702f2053437686e90846103c21f843d076e12e40f8414d8e16130425f8179029a1cf435e8423081e10f41c18740829b1c2c15284c1097e0f5415583d702f2053436386bf0846103c21f843d04d20edc36787670d95053638584c1097e05e43898423081e10f41c1871880c30a9401d804107aa010c0ba8045002a000426084bf055605e4030814d0d861cdc37582910eea108c124840f0e9610fc0f682690efa092c2ce80a30bf90a4601d8001030b011439b81ad029e1d620a6c03b008a0614198839104d606b414e82ab0e6a05341484391853a0aac0a7814d0eae0a462148240830b0614124c03b00c20cb414e82a507220a4410d4185807601041ea8043008a00041eb81850e2610fc21e83b7051e07c43a983830d7d07c615282ab04d207c437883830d6d07c60f886bd034a1b020f8c3af0e661d143a083a5049207c431643af870606943b043438e7a06943ae4185854a00ec0308015098212fc0bc840f084606143a78959041500ee015800100760ffc0c5832d00d60a7415583f7095e1c4c3a483070e0d0c963ba81918ed20cbc3c0403b865a00ac035829d05560644196802b00d200ec00b806b053a0aac0bc89c5029e0c9452d849b030d0c96015832d00d60f64156806900760c940a789c509820a74155807b06ea032402884e70a0211940f24325950a032c03d403b80560cb415583d702f200ec00e4051855a0a740c3818b084e079201dc9b3138a039a000c03b0e0e0cb400080510056011c035829d0556064629a842907ed000601d8567065a06443b4897d075a0c8439180030f0a000420c839d0f110c862b38179085a0ca400fc73d034e1d3a001c3d90e4619041bb40018322159c01d8769085a0cb42a986af003e1c44223878706861e1422d8a1102f20ca439e817707aa0c2426083d9055e17a43c583ad085e14d411381cd0a060e7436e878908f212042a1854b0002137c271805b000500062a1854509be13a4000807e832300ec196834108a607040d7819112ea1cd20c8c309063613041ec82af07aa05e401c8a11085a14d438881cd065217a411384470e761ccc3a28741145a26f43a1853b08f214fa028c03b0ace0cb434c86910a6a0eb40288415090a1a7a028c03b0d2205e421683290d120cb41d68535044e28440e685670d3206441f983f5073a1a7c24085450a72118c028419182f200ec348842d06521a2438884470d3a0f5418484c107b20abc2f486a10ace1a640bb832d075a1c442178535044e0e7434f84790902150c26f845b00a31a6c0d487230d1500ee18484c107b212fc15783d5054a12f4155817906061ef420b833f075e0ca42f4840f085e111c192803b00a2013402383210cfe09a433d86890d421a7412581f502ee18b4318819108da122c4e543258f7a0cfc0bc83af06520cb419d874d0d1205dc25f84c10612103c223869d07aa0f6415785e90d421a54217841706060c944bd867f0746092c3e881ad0d1e12c434f8479091e153c296845b02ce1a6a3e8c68903521a2a3a6c17906120ca415683d905560f5c015859f031226cc4e280e7003a296c03d80c9019613ee3a681a90e710fde4e2814f04810ebe3de833f065a0916215842707f2105c18182a5055609144bc803b00a2014c023867f0d121a6c34f867b086e112c34e845b03ea0fdc35084a904be0eba1fbc17708f2092c1fb84fb03211f3e18482ad07b20a740bc859f0eb601ac06a807b03ca007407781868f7b159c3894029855a0f6415583d70196034403d801d005226cc073456782f2108c2b343af897e12f41d746b98f121da43c586dd08f21ae23ddc02113290ca626084bf06120ca2251c3ad073e128a3dcc4a90e891ebe198841c8f3f00e4156829d145229d40f2479d89521e2a2b3c4c1097e0c242b3479b8062076c063809c8edf07bc31c471582ce1c5239dc7390e6a1cdc1a1873e82cf13040b3444b898212f439d416783ba059a1d7c44b075e127a3b3c24b074a07bc3164503885a140a3a4c3310e151cbe397833506761d92397c77306621d9a1d8c3b113551c4626084bf02f20c1c216840e8dfb105c20a876e8b3701142cd46f9849a287235cc22d09c109f611b827c8d2f13940dc81af10fd07ce16782b3043e0bb40f985108d0f0f84170817089ef08e427b4681833e23f2328c04100cd19060ed8a1089db076c50a41d1804613b40e844c59106224c0d087be872b0b442628394842f0afc10b44ef802213ba226c21f08991886110828314990bbe13682ee8c331104191460f82a626c208ec2db148903be077811c8c170e7c1b944a3873a09021c9c2cf14cd0266007800501310ca6227840e863f0fe41944235853e0a5411f41e381c6041a0e4c17903c504be09782350e9e1a2c0d7872e837706ec18f40f5872603d20ddc1c9037606fc3ae40f181e225420f1c17d03c50e5615b84a2823b0e5408e40bf8842) (ReplayFast.packedGroup 6 0x3400c87750ed21a6420d80cb0eb609240a440198846159c349835f1476272403080690ef1003601a803b01761dd400684b50efd003601d819908ae00ec3ac8179097e1304211840f001a006c00c8547007606ac0cb8736833326243ac844303561cda05dc7bd006b00d438780bb00761c2c0a4816788961a720a4c34b133a1c6205dc03b0176052425b877e829300ec0e08758817700d43878015000202ec258844b0f26104c0a481af0e81052609b824704ae1e54219847908aa14c42a68349091e0e8c4bb40bb806a112c0e08760806b1c3c228803502ce02ec0dd870f006a02ec0148167086205240e0870282930054209800114021a4400a8413000214740a386790292283a05dc02902ce10c400a841300020664299851d0dfe12c405d81df0d221a7c0a3841d0cf2074433e41df8962147400a8413000206bc39a8743028e107435586d703a3076c13e4199802a104c13041678076032c3a580d506ba01a6015800107aa0a942cd84c300d21cdc361804303ea16840ba80a30bfd032e08386fe806b1c3c00a8461005200d401580470696167c06580610f9e0c7c0c44035806a06fc34840bb889e014c4bf40358e1e00a42188015082600040e880bb037e19e427b869f0a42000420e867d006a05261a48244817707ec22881ba807f07bc2898688805300ec38540158076000401487650eee109c0b3874b002a1dd405d86930056062c11381bd0eb20bfc11b877b007e1b6a05dc0150eea059c04dc1bf0e9500560b3874b03be1ab421384c1097e05e400a809b0d2602ec0d387370886278420783890ad9026e3a5800106be27ac4e487370ede1de2014c1790612159c04d8785084e059c194874f0e7a069c34c802b008e0d2c2cf80290315026e38a809a820f0d2c06a859e813705e404d8329084e25d41a5810681371bfc0d486fa807f105c20e84e10a3a0fc4500403b868626a401d403d808200ac062809b12c217ba01dc37d007a07c400084c1097e05e401f87870846160c01d8660807f0df401e81f1050a0c6c00084510cc20dfc1b086cb0056010401f83f90312052406485ef079a19ba0a4c041055a0a741ea82a50ea607940de80c5015e1d840a485ee807f114401e831b000207c4330836107aa0f5c01f8753037a06a43b08741130e06641db86f10f2a0e94336403f86b6275c01f4391887a160c20741dd8982109c0ee846886b700ac0a78504868700f4387428589821752083c69b037e1d4201ec107007a1c0c0e081ad037a1a0c14286fa860b1c0c0e08682850b0d742cd80d50dfd00f601e84a90e39098600084548493074435742338e0606b437d403f8ec206b43a0403d820e00f44d4876d082e10ec00084550a6614c428e8523007e1bc4119869d00420c3a119c02b06ba26ca068c14f01bd00f6119803d07f2041c068843b0912000412486fd09761154299851d006a1e643b887af0dc500d601a8a268493041c068843b000208ec3b886e3082e009412540d1820e000425e83ed095a137425b80d10cce10ec37e84550a620c1425e835d0492116c14281c104c21d8a142c45b08761bf422a8531060a12f434f826188f20d0c26f42498ebe070434d410784661c4a068c29d054a034201ec233098212fc0bc803d081e041c12484ad0f19092621d8305000212f4130841304910986258823300020a140dd826107210a161ae857e820f05e425f84c1081e00340c58547087608cc1828001053a12f415581070dfa0924142835b048229dc1c8c69b02ce06ea1adc0010afe0d7425b86a2850b12f4000830508761bf4124835b035e12dc14285510e8d092612483c10afd0d6e1198057037609860b381c10ebd041e006818b044e062400087690f1211e427086dd046e29dc34c801b001a000414e80570afe0f441e381bb020e076c0af40df81aa01b201ec2330856109c1ff8411087600040bc803d0f0a1dac3c784550a6614c428e85230f5e00fc1c186df0dde1b2401a80df0092007403986b1028f008c187403d800200f41e083bb0cc500f622d842b082210ec2448233060a000401e878908f21e341f684b70eba1ae40a385250b0e14b20a3c489054a0aac01f83830dda1b1c024814701be04d44e68260807b116c21d8305097a11542988523007e0e0c1a184df08f21bcc3668049007a122c334835d0d3e27340d78742807b199401e835d0d3d0d0e2c6846f0ae909a6011824b8a420c3a124c45b0ad216442c2848b12bd08ce1ad824b04d2092400089e10c72015c2d48205046612d43a381a70ea90926124838e84d309a4066834304950d4e237866886871bfc4ef81a70df509a621189c90521092e211824b06be272413480cb05231c641c186ba84d3092c1af85568497092c0b3835b0d16108c00089c913c21a743b786888497092c1af8a3b0aae0186156829d00c1092e25986a28077115c207401589821192000c03b000214d419683ad13760612000c01500021c2c34183330e0d09261ec816709da0de20f8c3d9030f0dd40ef8372830b0a741558485150d00ee01d871280a3014438540d182ce0bea01dc0150076014619c868280770004385401580020cb4156829d005600ec00a8559030e14d40c5842700a21dd4397818500da018606880d503c9014600a85350056156401d804500020cb403081f100a2034403687070662)) (q (ReplayFast.packedGroup 6 0x11441208051054a0aac02281930296149c06f81f084831c84116897504820fb41224241853a077c15282fb0481091638583350e1d090639084bd09b908e60168312832728141318192845b1c4c25987208457000411587270e5a08b436a422b8dc208ac11786d8846f04f42e385b9022e1732068c00101a21caa0f8c72f064907be00086f703661c4a0f2c0450175077e25b872083bb190c237867483a30d4c31c41bb808a27120d3c27b00d1066600c808713c5065e43187bf0276212a0c8c00912e5061608e84f9130105de159827b05e1006600c858a82cf0f7c265414d86fa233a0a3c2df028d05261408982811b02340f04147850228920a1c145034206e4484403b8076223a09bc1c1036e1f62062c8e7018a06c40d9819d11fd0316062819f090504be17184cc81ff0df446d40e785221c2a068c1b90d39032e19a83410fed031647c81a3121d030647588f503522392057c7ff10120cc440840ad859a0bca04dc2c105f501a61c985291445015e171805680c30ce43fc405789ae29b201fc2e914d100f6110828105be097a01dc7cd0342227a014cab109890096051883680370b8451a4019879615fc184803b004a006c384832f00310096184870b066200a4389401b8036009400c403b860e1c1c45f8705003500a6196840707fe1162012c309060e22fc19788c8803f0cfc056401980321c3438788d100370fac4b1401987da1c7c1f683e90e42258a00ac9fd06761482006c25304a1000e1bf88388003003429a829d05560004001835109450006000800380061c3a000c00d002a130418384bf085a267c25b87970002003429a8239007229d425b8019142207343cc8791082a006a00cc00d0e2200542218712802b000c0068a11002a1e7c00c84b90f010066001800d142200543cf84fa802b003425c8713002a0d4425b801901a21a8a00cc4b70e8e12e40d78712802b0034001873903220d5c0d786948007003429a8a1100720a741558385000600541ab8429073e25f40c88241029e01ac03680410122036200ac003142e0032001c015001a000c00f8019004a159c19087230f09009600687110eee1dd439184430e96069c39b4019803e0034001801500321ddc391809a80330e14006801902f20034216832908a200f400fc00d0006005421681790d361a4c3918567015d000e1c2800d000600ec260800d060e12fc216801f133e1c442218025037e00a201dc4c1001a0c1c25f842d00c2007e0068711003e00ec3a7843d004900ee0068711003e00ec25e80b5034e00fa01dc699087a00ea01ec03d0a6900fe1be8740803f11440068535007a1f4200ac00d085a05e400a801f007e015c05780690d2502be3458699065202ba034c01f002a00fc02b86990d1601a4057c1a90d1101a600a8057001a10b418384c1097e01864cf803a80af26a40068a1108c20ab414e801f03ca018402b800d0a6a00e418382ab07ae05e40344061801a284423082ad053a007c0f280af00c21de2057c00d14220d1c2cf809112f9018600f8461001a2844156829d03ca003403083470a6a00e418382ab07ae05e41c086c300d301040628073015e01942a481190c0e039a030c00d142225f4048859f00d100fe0068a1108c20ab414e801f03ca005438885350ace10f401f835913f20eb4048806d01fe061202bc37f029900fe349803b86fa1a7200fc00d070a000e0018319078e064200cc345032100561c2800d002a00ec00687110032112400a83550a6a00f400687110032112400a8355003d00f602b82ad055e0a940dd81bf025d00660068015070a006401dc003150500660068015068a0d5400c81bf0eea00a61be87868033003400a83450051005602b8461070a003429a842d1422000415683d9055e0a7415282ab02f225f41d6819106ee182c1ce8091048200542b38329003204ba00ac00d07b211841c2897d14220ddc04881910002005400c80298e9600961be8752803303042d44015801a1c44224843d002a1c4a006c0290a26003200ac1af0df5003600c80290ace00540008179001a1da439e8021083605dc187851b03561d74258878900761e1c21c802480770c2426084bf097a111c4b6840e804b1da420d830308961e1c22d84df08f21e72006c015001a06bc39a400d801a006400a80010f76147429981af03821ccc50184330f71006601280290032144c39f4019804a00a42b38785035e0056006838503e200ec156829d02f2005421185670d2600ac51d8559007e00940f280610ef200f400c4061898212fc1c8403f802a00ec2b38693147607343b28423001a0e140f8800102f2077450787770d5a106c0a3851f0a72130425f89bd07221de200ac03b002a1c2a00cc3810d850056006838503e2006400a82850d350096006838503e20a1200cc019007e1c4c383802b054a0aac0128137008e0d34133806b1366053c1314025804a112c03040bb829e01aa030c74103521d4a012c4130df610dc0068001004a14844ca4025804a008c023834d138a167c06786a8807f00640b3403580a626ba00cc00d0002005434c8691086200d4345803f0cf200644fe403f801a0e140f8879b070219ea01ac00d002a0e140f8803f0c75006628e8018803729040a189bc803314cc5014015801a0e140f88001069a1982006c03b00021c3c00a8461006a) (ReplayFast.packedGroup 6 0x6600580188183002c11940bb80160662046c00b01e101de005807680cb002c08c40538016052a023c00b0251011600580f2806b002c068401d803a002e01a84b7001605ec0d240358016011406081cd011a00d2022c0350afa082404640358016019425c82668063125454c4015858a142a005c00b0062011400a40318016011c2bb840d081211cc018803508de04bc2c7400b8016011c1088401081a119c2b98577081211cc0bc80d50192033c02980bb020e037c1c0894f03a623da083c00b019e0354023821108021034233801507b60ddc2c040df9086074c41d4015808e15dc206840908e605ec17c82f705ea05fc4b3858f08de005205dc00b019e032402380bb102e1a9c35282f705ea259a05dc40d0812002c02384730aee08442b9840108ce035406480cf00a6029c1c08571104e1ad435982e105ee259a029c17b02f2222402981d3102a20940fa882280a7252c48281f51081011e005856f147a085201dc23f007501160bd81790d0a12d4394403582f205ec253802a806305ec0bc890b11ee0684409402b8286051447281af11e9002e2b5800b0b11008618683dc802b06c43b0819f0e81003e5298a6f099500360c181ba8007037c45e829111aa000c196833106760cfc46388cf0f9600344538975020e09f2006c29111aa037c45e8003067e1f2c19888c7008e0cb414240038522235400188a7037e06a43e5889d0042143c46c800d069a231a006c02106fa0d74467400380420a4446a800d113a06bc0d181ad0f962234459802b029e0d341ae85050005003601080df117a0a4446a8417001e003401a888d03721f2c022814f0a1a0d7440f8015119d0036010800f01be22f414888d5082e1c6c00689af11b210c40be803104d2207a007c29111aa22cc0a68280801b0a4446a871b0e3a003c002804b008a014c41c87cb118e07044598a1f001a075c152400d943e06241fc83fb032a072c006402181be22f414888d5082e02ec3e58021049600d614880348177062c463829111aa02ec44681b3036e08ac45340bb8316231c05d889d008a0a4446a802b03ca06f445341e58b3600ac29781e4850b06cc0de802b1119062e14e80bb852223540c5888d005606b44598285118e011c05d4285852223540d488a7035a08ae45989b913a6079606a82ac83170a440d188d48007233c00188c681bf0a4446a8285114e037c45981e5038206dc0d687cb111a22740168429045610b41d68189031607643108aa083cb037c459829111aa0d5c140403591aa10d401a88c681bf0a14453871b0e3a037c44e81e5111a00e42168a1f0a2605f40c488c70096075c41c82a583be0aaa0f2c0df113a07943e58291037223520f2c02d06ae079206fc29111aa14ac01c8285114e0a4446a81af0f960d5c4e9814f00d6037c41c8047054900d621b8431113a00d446c42ad8006233a14ec97511390a1614888d5050a223401c82af055a20e40208357037b06f414e42af855e1f2a142c29105090ab615787cb0592011428982ad13990b2614888d503522272157c291037e2352156c8c708920aae1c188d8854b231c1bf88ce853b02ec459429189662372142c1b311a90a060e087ca829b143c46c834d06ba05344634257800a25ea03ac07506d60c2a129c315062e0da41cc83dc826b00240028134845700ac50d41f187ce07c20d3c2b3034d007e19d801e83c309c422641c78012071a0a4c2df0291072626a822a8363000439540f1858a03c2096c2b30259067616d856282fb0004510408d8ae60234206840103f60afc0e4817d02f207840ce856e82ff05f40bf84bd05c60ac2046c5730afa02342bb82070ad502360fd817902fa02342b7419d812e1192046c2c7011901960bd8065033a23f40d1891a833b06740d98908834b05e412b82530362069443f427d8a562272130c399061908fe12f84b500510306130828d00de030414a826102fe05e4146823f02f612ac062426782f605e44758681122109862b9857901820b8c2c780c105be15ec0608577043e0b242ec855f02390306060817b02f212e445240c185f60b042b7406582f605e4060401387960c5a005c4090802002c1e58458801702e41e7800b002601940bd817904bf1a5c27288990342222a01fc4d5007d094e129825782f605e44418893033a2282129c17b02f2117c448424f843e093a128c4410655092612487b510e60504424424984921e9c09f8856849304f409d87f082cb29ec0b2424787c207ba122c2cf040e2acc4b742418cae0f14329423783fe265a119c2c102be08cc4a841c7802e00440e342338d0e00bc547423187be136417184ce80330f844ed801902e108a61148236805f01cc0178018845b159414a815e8457125c5454223809a25ea0f8c4bd05d225920f7c38b07dd077e224800d0329006600c895a81e3006407841c78032088a0ddc019038d064e00c823080ef006403b4119803204620a5c019151904a600c812881e7006407940e78032268a068c019081d007600c801c80a3077c116823300a208b422881ef0dfd01460ef8975054a0aac02880450a1e064c073814b131d01460ef81bb00a21c8411684ad00020aac14e823d045618a425e864b03e2013c4d7846f01a107c600082ab053a08f40a886e70b961a0c09d86d2837706ec0ef8305045901460ef822d12ea)))) (q (q (ReplayFast.packedGroup 6 0x21207bc11f035103ae278851101f503061e285ac813f01644f340978c4e0f143124029805226142e7405987f2100a02bc1970f560504422404b82260454304401d857207140fe818101ee0752005c00b05c203040ae802500ae007404b804b049a28741f380590b86165c2f18169013e16fa02cc01d02ba0094060805901f2169c2d1848d08de03ac2b085ab0a1204140ba85a481f301640ae8025003a030407c812b0c5d03e602c8097003a057401280c10a82187c0f0861d020a062202cc0c105c205740128057003a012c1268a1d07ce19da025c097003a05740128057018226d44db8971134e04e402580f9033a052c32c811500b1052e060815d004a015c04b89b701f2067400e814b031506762e185e30a8216fa0c5c62f0a82187a0a5c14b02ba009407c8097018207840c481050a8218720c4c5410c45052e0ae8025136e0304323812b83c218ac082863c80b3052c02c87ac81f326dc07c40978582057c060809681f300740ae802500ae030407c81050b5503e62cb85a70b4a07842d9401d803a26dc0ae80c101f2254c33b86450c4e15042d840f9803a057406082c1136a2aac04b8970803b049c095801d01f1057627e80f9818219ba04bc0970cdd0386110895501f229e416280e0828b2604322412586fe231208dc64f078a1932081c90711e6067c49540fb856e080c13f8188813b0dc4519409380ae046a032c3230882062a02bc3cf00ae193c02e85b080af0f3c02b85a302ba18cc0a2862f00ca191c092820d0c36040c31e406580ae089c0e589ff07ce0ba4049863d01f6019404e41458396057402b85a3157605120aec05702ba18f204fc201038a067202bc1cb00ae0bac04f8151828a16c204fc2cd157626dc4ff810f013e16c4103824102a2144427f840b09d6122454c846b135a19c4081862680af015c2d8814502ba19c202bc0570cb9072e0e583cf0c29072e1e786450396074c15d824483a70f3c2d841cb879e19c40ae865c815b0acc056410b81c6042a013c099004d06d6021813083170c8c5238405031504a62ec84f3025106c61f38100833306c4301413788de18d2032c065026d021e519808683130b3c176415185660542061c0010185002e160800a82c30d44129415185960bba09bcabd01f50496159826d0249046e1e1802481e7046c07987f48237046c29e88ee823706d409b88f4822f04f40cc40ed87fa0fe424f40a38146164a073c1170ba5036606c8a4b01b9038608d815081270f9c17484bd02aa024c16380ed08ee0a2c24c80e7031205841588a99138203820dfc19b0ca104e609c89b4801727d4005815e82430b941108283024102760cd809c82c70e94464411f8222047c0b181ed03d6141a0b4c5d10bc612342ee412985b205a208ec11d024719bc27e85f6823b197432782790cde048c0fd85f7056619144cb85110ce2156c094811d0ced06f604a8676824719c41dd8123079217820ddc0cd13fd06de06489fe835304440d441b3800e001439841a7800e29fa091c615034e19ca043c601010d03be09180ef02cd054627381508297191c0c78658824b0b4416b410185ce134a051c0a5014616da01fc3e1136e0ba40e4803f0df102ee13982790b8d021e18c81e680ef030403b807584620f7c08684bd02a625c409289c300ea0ea203dc48d04060e5203bc5bd0bca06142e24053936e05344ff8127017604040b34045829a01ec05480530296011414b8087017601dc5284175822a05d20a3c147021106c62378616835b17ac23785fa81bf0b9406f412f857a04ba0d4c26d03e505961678164834b0b3416882cf0c09068615a823682030b1408081608317062c25d418988fe0622079c1371021011e1f18594802f005c00480b1008d03c607980f10fea06bc481419d814a06720ccc13f0f4505ee0bd88d6815b081c056417b86622322078c17b01e50186405801f00c224ba057c0f1015d062e1fc84868083019c4ec804102dd039e150828b01cd062607382b0830711ac018417f8022001408540e588fa03941cb40ed81da25420bec3fd0755009633983cf0049024e1638092803b00744b8417b83821322061c1d703b20ac2012c5df004a19cc32180c30b5e2a54288855b023a19d2061c5af040e0b3415b83cb0392199432a80a500b60e1c13a80c2804b00942fa417793a204c2012c1770cb619cc09285af0c2602cc05a81dd004905e6519898d02b505de33980c10cb505d6169824e82db081c16681c515222a220a1c51502ed04be17184d714c104964fa897102a612f41ef810d0462270c03a812f14ca0f72039c2e501be01cc4ed411f89e613d4149850903d1025616882b5023a07fc4ab408589b6292200dc1670ac9002e17083e50016006a023c3e5008e05d200ec085012a0072032ca71011e145c07680648017002c0b8411b8236049405d406582be0a540b3816d045a047c0a1806482cf02ac054801c829f01944db407b829a0b940b68565024e0f4c05d807b029505360558936825304a44ff414b808a056a0a2c4dd0319050e1e9807a825302ac094412f87d227d44b88153097a043403a839a825302a40228a7082331354268410787c20fba079c92d102206ac48440f181e224f4199894681e30cfc19c893480f702ec14c807a81bf0f8403b817081a30dbc300402f89aa059a005c00b005d) (q (ReplayFast.packedGroup 6 0x2261998030810f0cc40184083865e00c203fc341006101ee01d80f880e30ecc072406b842a000410d40698796003a031c3c507d228c2005c00b077a0214099405b80b600c202fc3870061017610782050c69010e0218a9f13ba04c2006c00d0061015e0cc811303b9014e018817b117d013e212899a80930c74018400d801a29cc3f683371239007e1b0801f0061011e26d800e808b0f14007403b877a003a018c00f078a198a017c3cf001d00a60cb811700ad008e13b8648802f0efc0074015936e01244ff400f843a189c00786570052178400b861502220b5400a821f0252191200bc0630c8a005432e82b3001e195c01485e104e2008c30a80170cee16ec2634023802a0acc0078657059600a42f08271043e03da00bc02f0cba005c1038022802f00bc00b80238046030200bc65d005e00ec1748155097a005405c80a5002e02b428884ff0062003c32b82cb002a089c23589c103ee08940e182b1058e17da01dc015001e195c01485e10ce604540c7812c805f19740078657002a00a42f0862703fe06a430a802f05d20f9c16582710342144427f840b008a19cc0ba8489153211ac01d40458a2213fc32e800f0cae005401485e10c4e07fc0d48615005e0ba41f382cb030600ee54989ac805f06f432e4015823617dc02e80c1002a03ea011ca3d0bed003e017800f012617da007c02f0182003c30a80230cba0b3c023811b02861782017c0470236008c32e82b3001e185401485e1005e09ec0224029879219c2011c02300760b7c023811d009d008e00786150182063426b8022801f003c25080290cba003c0d8846b0bee030432280470236014c2f0827b014a05b407d89530c4d014e55d800f8bee003c0058150801f003c02f804780ba0304091803b0bee03842f080470c2a014c00740478bee017406081230cba0adc023867304fe01a2023c03b008e008e0118676808f0b140a9822105ce166424e8047054e281c1314063801617da017c03b023a00bc16f804e805f018c30a811b0cba09ec017406380be26dc007405f85ca047401d804f813617da01dc03b050e197201dc03b018212dc0c64045821e059201dc03b0512178201dc0290c2a09ac017c2b700d219cc1dd8670805319c402285f680470614322401390ce04ec427400d923e248c19987f080030844000800d001f16ec009400d801e0554000811d13fe0ba405480ab001a27fc05589b7036e00a4540803a802702d426e88da801f000403182110cba185432285e101d60512000c00108d6003c08c8001147a06b2007c0010242084400780130332069413f83cb077a07440ee805f02260284533400f800211ac1ef84d5020200bc00789d501aa129c25482c28003013c000838513a9000602784bd0002008c45d88b7137e03541c689c90f8222e438281b9038206bc44288ab00f62252011c06b14860f2c4df80231392232a011c023067e0cc43e2899d1181008e0e680b90106206c0818023112e1c9428f84e900fe01c441980c9035e1f12041c0cf03b61f140dc888880f7075c0ec81de80d7013c1ef88cd01aa03341c5838d03761f2441b806b067e234c25383ed099501ae31b80a70c19013e05a800111761c5c041806b116201ec46680d5009d01ee4588717039a01ec027c7c90356226c52f804f04b2096c4c280c30b9d01ee05c80cf019201ea041c001016a22ec09081cd10da020c03588b0810702e409f87c901aa033c06488cd00f7207441b802300e201fc274851f13fa234c193812480d702d425b88da80730d344f64013826e197a000c3cb078a004c00080cf005a0c4c077842913361084031806b147a13bc1d68a1b0192020c0908211077a12dc2528887158a0994079807b01e21462000c01300020f141d68039012202bc06b84b3034e29541b284b7023d020e00980010a4e0f2c1e280390122035c0d380b714aa0d9201cc313146606ca009c38d071625f406a83c506220c4c4c580828003018c1f0800101a603341c5838d13b605bc0b9897d05420184172808713ca0ee409a400180720f841e2801300020f2c08284b906220c4c041c3f9000a273412f4039802600041e28089084a00e404180a900c2276a044c3cb062100e600083f9084200e40a680df139a00b416e4039884a00041f08063007202240308171077a04d201cc3c500260f2c189401381220f8408280d70156091c00084b7005100061f081550002076c0eb81d9085a00e429a810501ae02a40558167032605ac07a80128243018c51e85b4823f035c53e82dc820b0324293816e817702ec13785c8820728e428780d681970f141e5899b03660c5a03dc9010346040a030c2950bcd007e03d8061003e032a07ec86b02762142079c27f04ee17b2078c22f0235003600680c280c70f3c03140af8716024412380d7034e03ba03dc06100f60cf4197880280f71fec19b893080c70f0c1e8811d0792018c10881fb051e03c405784af01fa0a3c32e8667020a19cc08f831d124e094403d40f1823a0a3c10881fb09ba12b407e810513fe02a40a740af851e199c07980f1075a144c057411f820a09cc090865681df07bc52c83d314ad018e1e7811d0192018c10881fb020a01ee09080ef13fe195c32e86450ce601ec33b41058c2a1974180864481f719ac33740f98646291c223802e818303042d840858582) (ReplayFast.packedGroup 6 0xec0aa813305360aa411e86e50da21bd41148700803b055c0aa8069008a0eb401d802f003a06440da80bf0d19007615182a904c6129438f400d8076011402c400b80d200ec022800d00aa00f402380d7004e002c00e8069006a01e201ec00d007601a430c4035808e035c0058103005e00ec01f8025009601a401d800d008e011401e8064801b011c06b80270016040c00e802f007600fc034804500ae007c253808d004a003401a804b010a051a01ac03510ee030c3da4035817a026c0538874801b0034124803500b6050405e4035827e00d202bc04500ae26ec4fa85f280b7211c04d87a080af01a402283ad008e035c013800b003a00bc01d803f012e00dc1d083170976015c042807501d9015e08489a1057a17c201ac3a5027a1e92013c02f00d201b2005c047005e01a4005806f000201b2005c02f00160074023803b021a01bc00080fb01d203ac0998a49057e026401a808906ed007602380f900de085c00e8047007600bc17e8a4905c204ca00ec0f900d20e3c017803f008a015c00e8075025e03cc24981f9021211744df8445057e00a44cd802706f1007601d8069020603e4017801d007d015e08180f9005e00ec01f8069020a007603680b5003a015c05580c08093012402d87c2812f02dc04b407f8166039c491807f1249039e050809b125102de05b82490276050404d8870816f025c0598249027a1edc04987b2812f025c05b885d0136217a057c03306da0c5c0ac83fd0041022604480ae80e30f7412e8071097502de04b80b700fe216a03dc3b1012901e603c807b006201fc43b40bd817a1ec2063c08b00fe031a066c0e70222033404d881081cf25244a180a1101d0336049811081671fc43f780930fe5022608381908107020c044409f81f2036418b4083813e020c05387e6813f1f9404d8912802f03940778a2b006e0e7c1b8836902c2023c1fe809f01c6005c1cb400781de0c4c188800707fa0fec1308367011d027e01b80e30aba078a02ac97b06460fe402a4097819a1e9a046c08d013e029c04d89328057025c07c8001007600ac059409781f2042c000803b0056011406c80af062e025c4b680f91192043c468409781f20434210809186e603ea03bc0f90122108403b409181f2011404b896d012102de05080930f4d024607c80e7016e02441be88d0812303e404888c0812f0eb4211801e812303e400f8001008a28cc0488097022a01fc4a28919039e23c208ac7e7100a073c3ea4111928e01fc404410f81260df44a640a5861a023a043c851109e021c426408f81ca0f7200dc2e5024e006a03cc7b50f6202943db404d82aa03dc026822300f20e9a02fc05f0181003e047800e816f02dc0074035806a003a057c0af001d002e005800e8087010c007406380c6003a042c085001d04364fb800e80eb01d4007407380e6003a085c9d5001d041e083800e81bf037c00741058462003a00cc019001d040e343800e8203276c00740f99486003a07bc9f1001d03d60b9800e81e7043400740f187d6003a077c3e9001d03ae1f0800e81d30fbc00740e781b2007a072c00f0796014205dc3dd0736042a011c0230175037605f80d9800200b406e40bd81061eca047c0010716023c30780d880ef02f403b40dd80660372070c4ef069d036e433886b010e219206bc00100dd00f64bb803c804709fc01140d5921a1f8c050890e81a70fb400740898112245203bc077127502263f48089122d033e3e080a50f8d03363d480930f49032e06680cb014e02943f940cd923e1fc4018892881971fb403f8920818f029c45c407b90fa029c43c4035879600d202cc00f00b20fe41e58257062d01661e58322806b0dec1ba805902fa0d8c191807b0069030e044887a817302e400740bd817a020c04d87fe817b2024053893481730f3c01f4001800201aa05bc7c9118a028404488d311760f1405f408b81161f12059c8bf11a2020c464403d807a0ed40a44095812a02cc45c8083118502ce0528093116902b645688ab010e22ba054c9930975028e03680bc812b230445b8087119501de4078089128500fe01f80770bae176c2e280950b82254c2da4077801e01dc2da407b883e007a01fc5e5007e003c1ef84d50bb607bc01d8025039201ec07385bc80f70f2c03d80a3016600ec01281c9026602da01fc5e5001e176c26a8247007d008e05d826f0045027e3fe8083100d023649c894101122032045c8cb006222da03ec07d0f821f1c04387c281031eac1d287c280fb01f445c8089118501f60508031116901560028316805727b411180da803b22c43e4813f10d90006007800109b60f2c52183bd13ee0f1400e8247015a032c067808b013e0dcc18b83f9084200ac14385ce8057136c0ca802a803b00040078a43077a025c1e283cf0796030c2ed80c90582057c4fa8085048202040bc800b00fa031c06780e90152015408d821f04e2007202ac08500ea27d416084db051a023452e8055053e186405c823b05b9032600783c50be5027e02c809f14aa0322065c38b06ea0ddc21280ca81930c8c00f40b9817212ea061c00f078a18fa05cc0ed156902de0248828815f0f141e58a548133064404c8176815b28440c340ab80b61eaa054c513147e2a8400f4031867e00c2053c33d0061029619d803081430ce4018409b866e00c2049c3350061))) (q (q (ReplayFast.packedGroup 5 0x7400a807d001a276400481bf00850036022802f00d2004400580f9003a000400a807d01c2003200ac03b00d20044017804500720ec44bd84ef0029003600e800100d200bc0568087001a00fa008c02101f6002c0698153003a03e40008069007600bc022801106d6057c1628065003601f2010c00b01a60074000806900760114504806500a5004600580ef011e007407280d300760114008401d8016007401d80690c3203e4012802f003200fa00ec00b01f2009a00cc0490181002e00c84b3000e01a401d80190c3201a40008027001601ac060805d0105006e0bf834e803301a4000801b005e01ec01f801900f1006e0008069007600e404a4019819604fc06787c48023018c0718a630151003e0898610801b04f406d400780d200aa000c01d001a01a401d802f008a000407c80d3002e0094003800f00320044253800302c621ba00cc5db047200a2008c00101ca03bc069801d007601141b483dd002200241cb8a6308f612ea008c00101ca0074077836907ba0114017803b00d2001c007801701f20c5c1fe83970022019c00ac029007d003e07280ef03220c5c18983fd06d20082003c00101ca03bc069801d00d200ec022800f05ca05c40808015000e0da4038401581f201a4022819b017d003e00080ef01f201a401d802f008a003c01a80be801f00bc034800101f203bc007801d002e011404e815b01a200341d6800b007600640cd800101a601a401d802f008a0c5c23a831309760da407681f1136e00542fc40198aca03dc07a829f00c204d4248820b0426008c06a400f805a0102000c02f0076003c00d80eb0002006401ac135033605ba00cc045005e00ec034801d001e006400d80eb006a0004028800d075a002c18b847514aa0c4c1218037007a0a2c03082190146030201ec067004601fa01bc3fd01d615541868397016205ba00cc0eb00a20eb401b83a1131a0c5c52a83fd003228bc2aa401986ca006414a823502be042200dc00f000201a4022801a806b12cc074401b80360b940cd81008037295418980df00e60d92000c00f01d6036400082e5003605c2000c00100d201141d680dd013e0fe40ca80c4801f01a40178045019205e4007804500d2032401e831707fa02fc0bc8051003a003401d802f004a011c25280f100960044033805712ba00d202bc00d00d2011401e80bf08ea00bc01d801d00a205e418b83fd0096071c008836d015e02ec04b803e809700f42ae83970aa9011e0228069019200f418b83fb07f2042c0068471119203fc468403d806600dc0ad4035800600d41d2805f118100d6433886b012621a200ec01d005e14dc0348045075a) (ReplayFast.packedGroup 3 0x12dc003400581f6000c00084b7021a01a400284b9003e02e401d804506ee042c019831700ee006401240058006000425b80690076011402a810d0121000e017803f00d2000425c80030762011401d803912f6001419183f9062e002407280f9004a0134007400990d6219401887aa800703e400084b900d200bc001802700fa14dc00b400381f201a4017806d00120004254800301f212e4034803b005e0094040803f0026028407e400981f2000425c8069007600bc022802700fa0024077813502660c5c189815507fa0da4052400981f2011403480010972009c03e83ad04aa097a000c069007600bc000800b01f2)) (q (ReplayFast.packedGroup 1 0x1c0048a550072022c06380ce801301a401d8256800f001c0018069000212e425b80cc800f00140018001097201a4022804f0129001600280270002) (ReplayFast.packedGroup 0 0x18001097201a401d8045000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14948 : (runProg 6 (evenMask 217) (s14948,get4 s14948 0) p14948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h46 h56 h62 h64 h80 h87 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u48 := (R u62 (R u46 (R u45 Z2332 45) 46) 62)
  have u42 := (R u62 (R u46 (R u45 Z2335 45) 46) 62)
  have u38 := (R u62 (R u46 (R u45 Z2337 45) 46) 62)
  have u14 := (R u62 (R u46 (R u45 Z2339 45) 46) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s14948 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z6848,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1204,(R u113 Z2510 113),(R (R Z5230 u48 48) u87 87)⟩,⟨⟨Z275,(R (R Z7399 u16 16) u80 80),Z275,Z275⟩,Z1440,(R (R Z2970 u42 42) u60 60),(R (R Z5970 u16 16) u80 80)⟩,⟨⟨Z502,Z7585,Z502,Z502⟩,(R Z1658 u80 80),Z3540,(R (R Z6306 u16 16) u80 80)⟩,⟨(R u20 Z894 20),(R u39 Z1987 39),(R (R (R Z4606 u38 38) u56 56) u120 120),Z6608⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u93 Z1281 93),(R u113 Z2551 113),(R Z5459 u48 48)⟩,⟨⟨Z308,(R (R Z7423 u16 16) u80 80),Z308,Z308⟩,(R u93 Z1490 93),(R u124 Z3079 124),Z6024⟩,⟨⟨Z544,Z7691,Z544,Z544⟩,Z1811,Z3639,(R (R (R Z6348 u16 16) u64 64) u80 80)⟩,⟨(R u20 Z992 20),Z2182,(R Z4816 u87 87),Z6748⟩⟩,⟨⟨⟨(R u65 Z115 65),Z7147,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1356,(R u113 Z2604 113),(R (R Z5572 u48 48) u87 87)⟩,⟨⟨Z372,(R (R Z7453 u16 16) u80 80),Z372,Z372⟩,(R u93 Z1529 93),(R u109 (R u93 Z3151 93) 109),Z6128⟩,⟨⟨Z579,Z7774,Z579,Z579⟩,Z1837,Z3830,Z6436⟩,⟨(R u20 Z1009 20),(R u124 (R u108 Z2276 108) 124),(R (R Z4962 u56 56) u120 120),(R (R Z6783 u16 16) u80 80)⟩⟩,⟨⟨⟨Z172,(R (R Z7294 u16 16) u80 80),Z172,Z172⟩,Z1408,Z2734,(R (R (R Z5757 u38 38) u56 56) u120 120)⟩,⟨⟨(R u65 Z440 65),Z7490,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u93 Z1582 93),Z3326,Z6224⟩,⟨(R Z722 u110 110),Z1867,Z3883,Z6520⟩,⟨Z1142,(R u109 Z2412 109),(R (R (R Z5047 u48 48) u56 56) u120 120),(R Z6817 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6855 u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u20 Z1212 20),(R u113 Z2514 113),(R (R Z5254 u56 56) u120 120)⟩,⟨⟨Z285,(R (R Z7403 u16 16) u80 80),Z285,Z285⟩,(R u124 Z1449 124),Z2999,Z5980⟩,⟨⟨Z508,(R Z7622 u64 64),Z508,Z508⟩,(R u113 (R u65 Z1701 65) 113),Z3575,(R (R Z6314 u16 16) u80 80)⟩,⟨(R Z932 u84 84),Z2069,(R (R (R Z4694 u48 48) u56 56) u120 120),Z6664⟩⟩,⟨⟨⟨(R u65 Z63 65),Z7059,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1321,(R u113 Z2556 113),(R Z5511 u87 87)⟩,⟨⟨Z328,(R (R (R Z7433 u16 16) u64 64) u80 80),Z328,Z328⟩,(R u93 Z1494 93),(R u124 (R u108 Z3088 108) 124),Z6036⟩,⟨⟨Z551,Z7706,Z551,Z551⟩,Z1815,Z3763,Z6378⟩,⟨(R u20 Z996 20),(R u108 Z2218 108),(R (R Z4864 u56 56) u120 120),Z6758⟩⟩,⟨⟨⟨(R u65 Z125 65),Z7180,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1370,(R u113 Z2614 113),Z5587⟩,⟨⟨Z385,(R (R (R Z7460 u16 16) u64 64) u80 80),Z385,Z385⟩,Z1553,(R (R Z3237 u47 47) u61 61),Z6152⟩,⟨⟨Z599,(R Z7807 u64 64),Z599,Z599⟩,(R u108 Z1849 108),Z3848,Z6452⟩,⟨(R u93 Z1077 93),(R u124 (R u108 Z2284 108) 124),Z4980,(R (R Z6789 u16 16) u80 80)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z7299 u16 16) u80 80),(R Z190 u84 84),(R Z190 u84 84)⟩,Z1412,(R Z2785 u126 126),(R (R Z5785 u56 56) u120 120)⟩,⟨⟨Z459,Z7506,Z459,Z459⟩,(R u93 Z1595 93),Z3375,Z6248⟩,⟨(R (R Z750 u13 13) u47 47),Z1951,(R (R Z3958 u56 56) u120 120),Z6548⟩,⟨Z1149,(R u108 Z2466 108),(R (R (R Z5110 u14 14) u48 48) u87 87),Z6821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6873 u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1241,Z2522,(R (R (R Z5294 u42 42) u56 56) u120 120)⟩,⟨⟨Z289,(R (R Z7411 u16 16) u80 80),Z289,Z289⟩,(R u124 Z1458 124),(R u124 Z3029 124),Z5992⟩,⟨⟨Z518,(R Z7642 u64 64),Z518,Z518⟩,Z1759,Z3614,(R (R Z6326 u16 16) u80 80)⟩,⟨Z962,(R (R Z2081 u103 103) u120 120),(R (R Z4720 u56 56) u120 120),(R Z6688 u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z7071 u16 16) u80 80),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1328,(R u49 Z2576 49),(R Z5531 u87 87)⟩,⟨⟨(R (R Z349 u87 87) u103 103),(R (R Z7440 u16 16) u80 80),(R (R Z349 u87 87) u103 103),(R (R Z349 u87 87) u103 103)⟩,(R u93 Z1499 93),(R u124 (R u108 Z3094 108) 124),Z6084⟩,⟨⟨Z560,Z7735,Z560,Z560⟩,Z1821,Z3793,Z6406⟩,⟨(R u20 Z1000 20),(R u108 Z2224 108),(R (R (R Z4894 u48 48) u56 56) u120 120),Z6769⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z7196 u16 16) u80 80),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1388,Z2628,(R Z5658 u48 48)⟩,⟨⟨Z392,(R (R (R Z7467 u16 16) u64 64) u80 80),Z392,Z392⟩,(R u29 Z1557 29),Z3261,(R (R Z6174 u16 16) u80 80)⟩,⟨(R Z612 u80 80),(R u108 Z1855 108),Z3854,Z6476⟩,⟨Z1111,(R u124 (R u108 Z2288 108) 124),(R Z4997 u48 48),Z6794⟩⟩,⟨⟨⟨(R u1 Z195 1),Z7344,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1416,(R (R Z2834 u103 103) u120 120),(R (R (R (R Z5843 u42 42) u48 48) u56 56) u120 120)⟩,⟨⟨Z491,Z7533,Z491,Z491⟩,(R (R Z1629 u16 16) u64 64),Z3460,Z6280⟩,⟨(R Z773 u80 80),Z1963,(R (R Z4238 u56 56) u120 120),(R Z6568 u64 64)⟩,⟨Z1158,(R u49 Z2496 49),(R (R Z5152 u14 14) u48 48),Z6831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z6934 u16 16) u80 80),(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z1251 u87 87) u120 120),(R u49 Z2527 49),(R Z5420 u87 87)⟩,⟨⟨Z294,(R (R Z7417 u16 16) u80 80),Z294,Z294⟩,(R u93 Z1486 93),(R u124 Z3034 124),Z6008⟩,⟨⟨Z539,Z7654,Z539,Z539⟩,Z1763,Z3619,(R (R Z6336 u16 16) u80 80)⟩,⟨(R Z986 u84 84),(R u108 Z2164 108),(R Z4799 u87 87),(R Z6708 u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z7080 u16 16) u80 80),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1348,(R u49 Z2588 49),(R (R (R Z5547 u56 56) u87 87) u120 120)⟩,⟨⟨Z353,(R (R Z7447 u16 16) u80 80),Z353,Z353⟩,(R u29 Z1505 29),(R u124 (R u108 Z3098 108) 124),(R (R Z6110 u16 16) u80 80)⟩,⟨⟨Z564,Z7746,Z564,Z564⟩,Z1828,Z3813,Z6420⟩,⟨(R u20 Z1005 20),(R u108 Z2269 108),Z4924,(R (R Z6779 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u20 Z158 20),Z7242,(R u20 Z158 20),(R u20 Z158 20)⟩,Z1400,(R (R Z2677 u84 84) u120 120),(R Z5701 u48 48)⟩,⟨⟨(R Z403 u80 80),(R (R Z7484 u16 16) u80 80),(R Z403 u80 80),(R Z403 u80 80)⟩,(R u29 Z1567 29),Z3300,Z6192⟩,⟨(R u109 (R u93 Z664 93) 109),Z1860,Z3875,Z6500⟩,⟨Z1132,(R u109 Z2325 109),(R Z5016 u48 48),(R Z6805 u64 64)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z7356,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u20 Z1424 20),(R u49 Z2895 49),Z5956⟩,⟨⟨Z497,Z7567,Z497,Z497⟩,Z1650,Z3465,(R (R Z6298 u16 16) u80 80)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z1975 u110 110),(R (R Z4454 u56 56) u120 120),Z6588⟩,⟨Z1173,(R u113 Z2506 113),(R (R Z5186 u14 14) u48 48),Z6840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z6850,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u20 Z1206 20),(R u113 Z2511 113),(R (R (R Z5231 u56 56) u87 87) u120 120)⟩,⟨⟨Z276,(R (R Z7400 u16 16) u80 80),Z276,Z276⟩,Z1442,(R u124 Z2987 124),(R (R Z5972 u16 16) u80 80)⟩,⟨⟨Z503,(R Z7587 u64 64),Z503,Z503⟩,(R u49 (R u1 Z1669 1) 49),Z3566,(R (R Z6308 u16 16) u80 80)⟩,⟨Z926,(R u39 Z1996 39),(R (R (R Z4608 u38 38) u56 56) u120 120),Z6616⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6963,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u93 Z1286 93),(R u113 Z2552 113),(R (R Z5489 u42 42) u48 48)⟩,⟨⟨(R u39 Z309 39),(R (R Z7426 u16 16) u80 80),(R u39 Z309 39),(R u39 Z309 39)⟩,(R u93 Z1491 93),(R u124 Z3083 124),(R Z6028 u64 64)⟩,⟨⟨Z545,Z7697,Z545,Z545⟩,(R Z1812 u103 103),Z3642,Z6350⟩,⟨(R u20 Z993 20),Z2189,(R (R Z4821 u48 48) u87 87),(R (R Z6749 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z7166 u64 64),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1357,(R u113 Z2605 113),(R (R (R Z5573 u56 56) u87 87) u120 120)⟩,⟨⟨(R Z378 u16 16),(R (R Z7455 u16 16) u80 80),(R Z378 u16 16),(R Z378 u16 16)⟩,(R u93 Z1531 93),(R (R Z3233 u61 61) u64 64),Z6136⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z7775 u64 64),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,Z1845,Z3842,Z6440⟩,⟨Z1042,(R u124 (R u108 Z2278 108) 124),(R (R Z4974 u48 48) u87 87),(R (R Z6784 u16 16) u80 80)⟩⟩,⟨⟨⟨Z178,(R (R Z7296 u16 16) u80 80),Z178,Z178⟩,Z1409,(R (R Z2757 u38 38) u56 56),(R (R (R Z5770 u42 42) u56 56) u120 120)⟩,⟨⟨(R u65 Z441 65),Z7495,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u93 Z1583 93),Z3328,(R Z6232 u64 64)⟩,⟨(R (R Z745 u13 13) u16 16),(R u109 Z1905 109),Z3884,Z6524⟩,⟨Z1143,(R u109 Z2420 109),(R Z5050 u48 48),Z6818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6857,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u20 Z1213 20),(R u113 Z2515 113),(R Z5263 u48 48)⟩,⟨⟨Z286,(R (R Z7405 u16 16) u80 80),Z286,Z286⟩,Z1451,Z3011,Z5984⟩,⟨⟨Z509,(R Z7629 u64 64),Z509,Z509⟩,(R u113 (R u65 Z1704 65) 113),Z3589,(R (R Z6316 u16 16) u80 80)⟩,⟨(R Z933 u84 84),Z2071,(R (R (R Z4696 u48 48) u56 56) u120 120),Z6668⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z7068 u16 16) u80 80),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1322,(R u113 Z2557 113),(R (R Z5516 u48 48) u87 87)⟩,⟨⟨Z331,(R (R Z7434 u16 16) u80 80),Z331,Z331⟩,(R u93 Z1495 93),(R u124 Z3089 124),Z6052⟩,⟨⟨Z555,Z7720,Z555,Z555⟩,(R Z1817 u103 103),Z3765,Z6388⟩,⟨(R u20 Z997 20),(R u108 Z2219 108),(R (R Z4884 u42 42) u48 48),(R (R Z6764 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z7191 u16 16) u80 80),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1380,(R u113 Z2615 113),Z5616⟩,⟨⟨Z386,(R (R Z7462 u16 16) u80 80),Z386,Z386⟩,(R u29 Z1554 29),Z3258,Z6156⟩,⟨⟨(R u108 Z600 108),Z7808,(R u108 Z600 108),(R u108 Z600 108)⟩,Z1851,Z3849,Z6460⟩,⟨(R Z1091 u87 87),(R u124 (R u108 Z2285 108) 124),Z4981,(R (R Z6791 u16 16) u80 80)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z7301 u16 16) u80 80),(R Z191 u84 84),(R Z191 u84 84)⟩,Z1413,Z2787,(R (R (R (R Z5798 u38 38) u42 42) u56 56) u120 120)⟩,⟨⟨(R Z483 u42 42),(R Z7511 u64 64),(R Z483 u42 42),(R Z483 u42 42)⟩,Z1606,Z3397,Z6260⟩,⟨Z767,Z1954,(R (R Z4034 u56 56) u120 120),Z6552⟩,⟨Z1151,(R u108 Z2467 108),(R (R (R (R Z5111 u14 14) u56 56) u87 87) u120 120),Z6823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6880 u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1248 u84 84) u87 87),(R u49 Z2523 49),(R (R Z5299 u56 56) u120 120)⟩,⟨⟨Z290,(R (R Z7412 u16 16) u80 80),Z290,Z290⟩,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R u124 Z3030 124),Z5996⟩,⟨⟨Z519,Z7643,Z519,Z519⟩,Z1760,Z3616,(R (R Z6328 u16 16) u80 80)⟩,⟨(R (R Z983 u84 84) u87 87),(R u109 Z2116 109),Z4734,Z6692⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z7074 u16 16) u80 80),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1335,(R u49 Z2577 49),(R (R Z5537 u48 48) u87 87)⟩,⟨⟨(R (R Z350 u87 87) u103 103),(R (R Z7442 u16 16) u80 80),(R (R Z350 u87 87) u103 103),(R (R Z350 u87 87) u103 103)⟩,(R u29 Z1501 29),(R u124 (R u108 Z3095 108) 124),Z6086⟩,⟨⟨Z561,Z7739,Z561,Z561⟩,Z1822,Z3794,Z6408⟩,⟨(R u20 Z1002 20),Z2231,(R Z4897 u48 48),Z6770⟩⟩,⟨⟨⟨(R u65 Z130 65),Z7204,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1391,(R u20 Z2644 20),(R (R (R Z5689 u42 42) u56 56) u120 120)⟩,⟨⟨Z395,(R (R Z7475 u16 16) u80 80),Z395,Z395⟩,(R u29 Z1564 29),Z3263,(R (R Z6176 u16 16) u80 80)⟩,⟨(R u109 (R u93 Z654 93) 109),Z1857,Z3861,Z6480⟩,⟨Z1114,(R u109 Z2319 109),(R (R Z4998 u56 56) u120 120),Z6795⟩⟩,⟨⟨⟨(R u65 Z221 65),Z7345,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u20 Z1418 20),(R (R (R Z2836 u87 87) u103 103) u120 120),(R (R (R Z5853 u48 48) u56 56) u120 120)⟩,⟨⟨Z492,Z7554,Z492,Z492⟩,(R (R Z1630 u16 16) u64 64),Z3462,Z6284⟩,⟨(R Z774 u80 80),(R Z1971 u110 110),(R (R Z4354 u56 56) u120 120),Z6572⟩,⟨Z1160,(R u49 Z2500 49),(R (R (R (R Z5174 u14 14) u42 42) u56 56) u120 120),Z6833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z6938 u16 16) u80 80),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R Z1252 u84 84) u87 87) u120 120),(R u49 Z2528 49),(R (R Z5426 u48 48) u87 87)⟩,⟨⟨Z295,(R (R Z7419 u16 16) u80 80),Z295,Z295⟩,(R u93 Z1487 93),(R u124 Z3035 124),Z6012⟩,⟨⟨Z541,(R Z7677 u64 64),Z541,Z541⟩,Z1765,Z3632,(R (R Z6342 u16 16) u80 80)⟩,⟨(R Z988 u87 87),(R u108 Z2166 108),Z4802,(R (R Z6716 u16 16) u80 80)⟩⟩,⟨⟨⟨Z88,(R Z7094 u64 64),Z88,Z88⟩,Z1353,(R u49 Z2589 49),(R (R (R (R Z5555 u38 38) u56 56) u87 87) u120 120)⟩,⟨⟨Z365,(R (R Z7449 u16 16) u80 80),Z365,Z365⟩,(R u62 (R u29 Z1507 29) 62),(R u124 Z3100 124),(R (R Z6112 u16 16) u80 80)⟩,⟨⟨Z567,(R Z7747 u64 64),Z567,Z567⟩,Z1830,Z3814,Z6426⟩,⟨(R u20 Z1006 20),(R u124 (R u108 Z2271 108) 124),(R Z4932 u48 48),(R (R Z6780 u16 16) u80 80)⟩⟩,⟨⟨⟨Z159,Z7257,Z159,Z159⟩,Z1403,(R u49 Z2682 49),(R (R Z5739 u56 56) u120 120)⟩,⟨⟨(R Z404 u80 80),(R (R (R Z7485 u16 16) u64 64) u80 80),(R Z404 u80 80),(R Z404 u80 80)⟩,(R u29 Z1568 29),(R u124 Z3309 124),Z6200⟩,⟨(R (R Z719 u80 80) u110 110),(R u108 Z1861 108),Z3880,Z6510⟩,⟨Z1133,(R u109 Z2326 109),(R (R (R Z5025 u38 38) u56 56) u120 120),Z6806⟩⟩,⟨⟨⟨Z244,Z7362,Z244,Z244⟩,Z1425,(R u113 Z2927 113),Z5960⟩,⟨⟨Z498,Z7572,Z498,Z498⟩,(R Z1653 u80 80),Z3506,(R (R Z6300 u16 16) u80 80)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z1976 u110 110),(R (R Z4498 u56 56) u120 120),Z6592⟩,⟨Z1201,(R u113 Z2507 113),(R (R (R Z5189 u14 14) u56 56) u120 120),Z6842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z6851,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u20 Z1207 20),(R u113 Z2512 113),(R Z5234 u87 87)⟩,⟨⟨Z282,(R (R Z7401 u16 16) u80 80),Z282,Z282⟩,(R u124 Z1443 124),(R u124 Z2988 124),Z5974⟩,⟨⟨Z504,Z7607,Z504,Z504⟩,(R u49 (R u1 Z1675 1) 49),Z3572,(R (R Z6310 u16 16) u80 80)⟩,⟨Z927,Z2030,(R (R Z4680 u56 56) u120 120),Z6656⟩⟩,⟨⟨⟨(R u1 Z44 1),Z7012,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1304,(R u113 Z2554 113),(R (R (R Z5490 u42 42) u56 56) u120 120)⟩,⟨⟨(R u39 Z310 39),(R (R Z7428 u16 16) u80 80),(R u39 Z310 39),(R u39 Z310 39)⟩,(R u93 Z1492 93),(R u124 (R u108 Z3084 108) 124),Z6030⟩,⟨⟨Z546,Z7699,Z546,Z546⟩,(R Z1813 u103 103),Z3644,Z6358⟩,⟨(R u20 Z994 20),Z2209,(R Z4833 u48 48),Z6755⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7173 u16 16) u80 80),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1359,(R u113 Z2612 113),(R (R (R (R Z5577 u48 48) u56 56) u87 87) u120 120)⟩,⟨⟨Z380,(R (R Z7457 u16 16) u80 80),Z380,Z380⟩,(R u93 Z1532 93),(R (R (R Z3234 u47 47) u61 61) u64 64),Z6140⟩,⟨⟨Z593,Z7782,Z593,Z593⟩,(R u108 Z1846 108),Z3845,Z6444⟩,⟨(R u29 Z1044 29),(R u124 (R u108 Z2280 108) 124),(R (R (R Z4975 u56 56) u87 87) u120 120),(R (R Z6785 u16 16) u80 80)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z7297 u16 16) u80 80),(R Z188 u84 84),(R Z188 u84 84)⟩,Z1410,(R (R Z2781 u120 120) u126 126),(R (R Z5775 u56 56) u120 120)⟩,⟨⟨(R u65 Z447 65),(R Z7500 u64 64),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u93 Z1591 93),Z3337,(R (R Z6234 u16 16) u80 80)⟩,⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R u109 Z1906 109),Z3885,Z6536⟩,⟨Z1145,(R u109 Z2421 109),(R (R Z5053 u56 56) u120 120),Z6819⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6861,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1215,(R u113 Z2517 113),(R Z5268 u38 38)⟩,⟨⟨Z287,(R (R Z7409 u16 16) u80 80),Z287,Z287⟩,(R u124 Z1452 124),Z3018,Z5986⟩,⟨⟨Z511,Z7634,Z511,Z511⟩,(R u113 (R u65 Z1705 65) 113),Z3591,(R (R Z6318 u16 16) u80 80)⟩,⟨Z936,Z2074,(R (R Z4717 u56 56) u120 120),(R Z6672 u64 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z7069 u16 16) u80 80),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1323,(R u113 Z2558 113),(R Z5526 u87 87)⟩,⟨⟨(R Z347 u87 87),(R (R Z7435 u16 16) u80 80),(R Z347 u87 87),(R Z347 u87 87)⟩,(R u93 Z1497 93),(R u124 (R u108 Z3090 108) 124),Z6068⟩,⟨⟨Z556,(R Z7722 u64 64),Z556,Z556⟩,Z1818,Z3767,Z6392⟩,⟨(R u20 Z998 20),(R u108 Z2220 108),(R (R (R Z4885 u42 42) u56 56) u120 120),Z6766⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z7192 u16 16) u80 80),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1381,(R u113 Z2616 113),(R (R (R Z5634 u42 42) u56 56) u120 120)⟩,⟨⟨Z389,(R (R Z7464 u16 16) u80 80),Z389,Z389⟩,(R u29 Z1555 29),Z3259,Z6160⟩,⟨⟨(R u108 Z606 108),(R Z7839 u64 64),(R u108 Z606 108),(R u108 Z606 108)⟩,(R u108 Z1853 108),Z3850,Z6464⟩,⟨Z1095,(R u108 Z2286 108),Z4985,(R (R (R Z6792 u16 16) u64 64) u80 80)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R Z7303 u16 16) u80 80),(R Z192 u84 84),(R Z192 u84 84)⟩,Z1414,(R u39 Z2801 39),(R (R (R Z5803 u38 38) u56 56) u120 120)⟩,⟨⟨Z486,Z7516,Z486,Z486⟩,(R Z1627 u16 16),Z3420,Z6272⟩,⟨(R Z771 u80 80),Z1957,(R (R Z4036 u56 56) u120 120),Z6556⟩,⟨Z1154,(R u108 Z2478 108),(R Z5127 u14 14),Z6829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6893,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R (R Z1249 u84 84) u87 87) u120 120),(R u49 Z2524 49),(R (R (R Z5303 u48 48) u56 56) u120 120)⟩,⟨⟨Z291,(R (R Z7413 u16 16) u80 80),Z291,Z291⟩,(R u93 Z1484 93),(R u124 Z3031 124),Z6000⟩,⟨⟨Z522,Z7644,Z522,Z522⟩,Z1761,Z3617,(R (R Z6332 u16 16) u80 80)⟩,⟨(R (R Z984 u84 84) u87 87),(R u109 Z2122 109),(R Z4737 u87 87),Z6696⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z7076 u16 16) u80 80),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1344,(R u49 Z2578 49),(R (R (R Z5538 u56 56) u87 87) u120 120)⟩,⟨⟨(R (R Z351 u87 87) u103 103),(R (R Z7444 u16 16) u80 80),(R (R Z351 u87 87) u103 103),(R (R Z351 u87 87) u103 103)⟩,(R u29 Z1502 29),(R u124 Z3096 124),Z6088⟩,⟨⟨Z562,(R Z7740 u64 64),Z562,Z562⟩,Z1824,Z3795,Z6412⟩,⟨(R u20 Z1003 20),Z2235,(R (R (R Z4917 u14 14) u56 56) u120 120),Z6771⟩⟩,⟨⟨⟨Z139,Z7216,Z139,Z139⟩,Z1394,(R (R Z2649 u56 56) u60 60),(R (R Z5694 u56 56) u120 120)⟩,⟨⟨Z398,(R (R Z7477 u16 16) u80 80),Z398,Z398⟩,(R u29 Z1565 29),(R u124 Z3296 124),Z6180⟩,⟨(R u109 (R u93 Z660 93) 109),(R u108 Z1858 108),Z3866,(R Z6492 u64 64)⟩,⟨Z1116,(R u109 Z2320 109),(R Z5007 u48 48),Z6797⟩⟩,⟨⟨⟨(R u65 Z227 65),Z7353,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1419,(R (R (R Z2837 u87 87) u103 103) u120 120),(R (R Z5859 u56 56) u120 120)⟩,⟨⟨Z495,(R Z7556 u64 64),Z495,Z495⟩,Z1641,Z3463,(R (R Z6294 u16 16) u80 80)⟩,⟨Z776,(R Z1972 u110 110),(R (R (R Z4405 u56 56) u87 87) u120 120),Z6580⟩,⟨Z1167,(R u49 Z2502 49),(R (R (R Z5179 u14 14) u56 56) u120 120),(R Z6838 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z6942 u16 16) u80 80),(R u65 Z34 65),(R u65 Z34 65)⟩,(R (R Z1253 u84 84) u120 120),(R u49 Z2530 49),(R Z5438 u48 48)⟩,⟨⟨Z296,(R (R Z7421 u16 16) u80 80),Z296,Z296⟩,(R u93 Z1488 93),Z3044,Z6016⟩,⟨⟨Z542,Z7688,Z542,Z542⟩,(R u39 Z1770 39),Z3633,(R (R Z6344 u16 16) u80 80)⟩,⟨(R u20 Z990 20),(R u108 Z2176 108),(R Z4814 u87 87),(R (R Z6733 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z7107,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1354,(R u113 Z2602 113),(R (R (R Z5567 u42 42) u48 48) u87 87)⟩,⟨⟨Z366,(R (R Z7451 u16 16) u80 80),Z366,Z366⟩,(R u93 Z1527 93),(R u109 (R u93 Z3147 93) 109),Z6120⟩,⟨⟨Z568,(R Z7758 u64 64),Z568,Z568⟩,Z1831,Z3816,Z6428⟩,⟨(R u20 Z1007 20),(R u124 (R u108 Z2274 108) 124),(R (R Z4933 u56 56) u120 120),(R (R Z6781 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z7259,(R u20 Z160 20),(R u20 Z160 20)⟩,Z1406,(R u113 Z2708 113),(R (R (R Z5743 u48 48) u56 56) u120 120)⟩,⟨⟨(R Z405 u80 80),(R (R (R Z7488 u16 16) u64 64) u80 80),(R Z405 u80 80),(R Z405 u80 80)⟩,(R u29 Z1569 29),(R (R Z3314 u120 120) u126 126),Z6212⟩,⟨(R (R Z720 u80 80) u110 110),(R u108 Z1862 108),Z3881,Z6512⟩,⟨Z1134,(R (R u109 Z2328 109) u110 110),(R Z5042 u48 48),Z6807⟩⟩,⟨⟨⟨Z247,Z7371,Z247,Z247⟩,(R u20 Z1427 20),(R u113 Z2933 113),Z5964⟩,⟨⟨Z499,(R Z7577 u64 64),Z499,Z499⟩,(R Z1655 u80 80),Z3530,(R (R Z6302 u16 16) u80 80)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u39 Z1983 39),(R (R Z4538 u56 56) u120 120),Z6596⟩,⟨(R u20 Z1202 20),(R u113 Z2508 113),(R Z5223 u87 87),Z6846⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6854,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1209,(R u113 Z2513 113),(R Z5253 u48 48)⟩,⟨⟨Z284,(R (R Z7402 u16 16) u80 80),Z284,Z284⟩,(R u124 Z1446 124),(R Z2997 u126 126),Z5978⟩,⟨⟨Z507,Z7620,Z507,Z507⟩,(R u113 (R u65 Z1695 65) 113),Z3574,(R (R Z6312 u16 16) u80 80)⟩,⟨(R Z930 u84 84),(R u39 Z2037 39),(R (R (R Z4693 u48 48) u56 56) u120 120),Z6660⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z7033 u64 64),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1307,(R u113 Z2555 113),(R (R (R Z5499 u48 48) u56 56) u120 120)⟩,⟨⟨(R u39 Z320 39),(R (R Z7432 u16 16) u80 80),(R u39 Z320 39),(R u39 Z320 39)⟩,(R u93 Z1493 93),(R u124 (R u108 Z3086 108) 124),Z6032⟩,⟨⟨Z550,(R Z7704 u64 64),Z550,Z550⟩,(R Z1814 u103 103),Z3756,Z6360⟩,⟨(R u20 Z995 20),(R u108 Z2217 108),(R Z4844 u48 48),Z6756⟩⟩,⟨⟨⟨(R u65 Z118 65),Z7179,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1360,(R u113 Z2613 113),(R (R Z5580 u48 48) u87 87)⟩,⟨⟨Z382,(R (R Z7459 u16 16) u80 80),Z382,Z382⟩,(R u93 Z1534 93),(R (R (R Z3235 u47 47) u61 61) u64 64),Z6148⟩,⟨⟨(R u108 Z595 108),(R Z7786 u64 64),(R u108 Z595 108),(R u108 Z595 108)⟩,Z1848,Z3847,(R Z6448 u64 64)⟩,⟨(R u93 Z1076 93),(R u124 (R u108 Z2282 108) 124),Z4979,(R (R Z6787 u16 16) u80 80)⟩⟩,⟨⟨⟨Z189,(R (R Z7298 u16 16) u80 80),Z189,Z189⟩,Z1411,(R (R Z2782 u120 120) u126 126),(R (R (R Z5779 u48 48) u56 56) u120 120)⟩,⟨⟨Z455,Z7501,Z455,Z455⟩,(R u93 Z1592 93),Z3339,(R (R Z6236 u16 16) u80 80)⟩,⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R Z1920 u103 103),Z3886,Z6540⟩,⟨Z1146,(R u109 Z2424 109),(R (R Z5068 u14 14) u48 48),Z6820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6862 u64 64),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u20 Z1218 20),(R u113 Z2521 113),(R (R Z5280 u38 38) u48 48)⟩,⟨⟨Z288,(R (R (R Z7410 u16 16) u64 64) u80 80),Z288,Z288⟩,(R u124 Z1455 124),(R Z3023 u60 60),Z5988⟩,⟨⟨Z512,Z7637,Z512,Z512⟩,(R Z1735 u38 38),Z3613,(R (R Z6320 u16 16) u80 80)⟩,⟨(R u20 Z941 20),(R (R Z2079 u103 103) u120 120),(R (R Z4718 u56 56) u120 120),Z6680⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z7070 u16 16) u80 80),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1327,Z2575,(R (R Z5527 u48 48) u87 87)⟩,⟨⟨(R Z348 u103 103),(R (R Z7438 u16 16) u80 80),(R Z348 u103 103),(R Z348 u103 103)⟩,(R u93 Z1498 93),(R u124 (R u108 Z3092 108) 124),Z6080⟩,⟨⟨Z559,Z7733,Z559,Z559⟩,Z1819,Z3774,Z6404⟩,⟨(R u20 Z999 20),(R u108 Z2223 108),(R (R Z4890 u56 56) u120 120),Z6768⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z7193 u16 16) u80 80),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1383,(R u113 Z2617 113),(R (R (R Z5643 u48 48) u56 56) u120 120)⟩,⟨⟨Z391,(R (R Z7466 u16 16) u80 80),Z391,Z391⟩,(R u29 Z1556 29),Z3260,Z6164⟩,⟨⟨(R u108 Z611 108),(R Z7845 u64 64),(R u108 Z611 108),(R u108 Z611 108)⟩,Z1854,Z3852,Z6472⟩,⟨Z1108,(R u124 (R u108 Z2287 108) 124),Z4991,Z6793⟩⟩,⟨⟨⟨(R Z193 u84 84),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z193 u84 84),(R Z193 u84 84)⟩,(R u20 Z1415 20),(R u39 Z2807 39),(R (R (R (R Z5807 u38 38) u48 48) u56 56) u120 120)⟩,⟨⟨Z488,(R Z7521 u64 64),Z488,Z488⟩,(R Z1628 u64 64),Z3434,Z6276⟩,⟨(R Z772 u80 80),Z1962,(R (R (R Z4174 u14 14) u56 56) u120 120),Z6560⟩,⟨Z1155,(R (R Z2485 u80 80) u110 110),(R (R Z5133 u14 14) u48 48),Z6830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6900 u64 64),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R (R Z1250 u84 84) u87 87) u120 120),(R u49 Z2525 49),(R (R Z5309 u56 56) u120 120)⟩,⟨⟨Z293,(R (R Z7415 u16 16) u80 80),Z293,Z293⟩,(R u93 Z1485 93),(R u124 Z3032 124),Z6006⟩,⟨⟨Z531,Z7652,Z531,Z531⟩,Z1762,Z3618,(R (R Z6334 u16 16) u80 80)⟩,⟨(R (R Z985 u84 84) u87 87),Z2133,(R Z4746 u48 48),(R Z6700 u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z7078 u16 16) u80 80),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1347,(R u49 Z2579 49),(R (R Z5542 u38 38) u87 87)⟩,⟨⟨(R (R Z352 u87 87) u103 103),(R (R Z7445 u16 16) u80 80),(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,(R u62 (R u29 Z1504 29) 62),(R u124 (R u108 Z3097 108) 124),Z6108⟩,⟨⟨Z563,Z7742,Z563,Z563⟩,Z1825,Z3799,Z6416⟩,⟨(R u20 Z1004 20),Z2241,(R Z4923 u87 87),Z6773⟩⟩,⟨⟨⟨Z141,Z7240,Z141,Z141⟩,Z1395,(R u124 Z2662 124),(R (R (R Z5698 u48 48) u56 56) u120 120)⟩,⟨⟨(R Z401 u80 80),(R (R (R Z7478 u16 16) u64 64) u80 80),(R Z401 u80 80),(R Z401 u80 80)⟩,(R u29 Z1566 29),(R u124 Z3297 124),Z6184⟩,⟨(R u109 (R u93 Z663 93) 109),(R u108 Z1859 108),Z3868,Z6496⟩,⟨Z1122,(R u109 Z2323 109),(R (R Z5008 u56 56) u120 120),Z6800⟩⟩,⟨⟨⟨(R u65 Z232 65),Z7354,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u20 Z1421 20),(R (R (R Z2838 u87 87) u103 103) u120 120),(R (R (R Z5865 u48 48) u56 56) u120 120)⟩,⟨⟨Z496,(R Z7563 u64 64),Z496,Z496⟩,Z1647,Z3464,(R (R Z6296 u16 16) u80 80)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z1974 u110 110),(R (R (R Z4406 u56 56) u87 87) u120 120),Z6584⟩,⟨Z1172,(R u49 Z2505 49),(R (R (R (R Z5183 u14 14) u48 48) u56 56) u120 120),Z6839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z6944 u16 16) u80 80),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u29 Z1255 29),(R u113 Z2549 113),(R Z5449 u48 48)⟩,⟨⟨Z300,(R (R (R Z7422 u16 16) u64 64) u80 80),Z300,Z300⟩,(R u93 Z1489 93),Z3051,Z6020⟩,⟨⟨Z543,Z7689,Z543,Z543⟩,Z1789,Z3635,(R (R (R Z6346 u16 16) u64 64) u80 80)⟩,⟨(R u20 Z991 20),(R u108 Z2177 108),(R Z4815 u87 87),Z6736⟩⟩,⟨⟨⟨(R u1 Z103 1),Z7112,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1355,(R u113 Z2603 113),(R (R (R (R Z5568 u42 42) u56 56) u87 87) u120 120)⟩,⟨⟨Z369,(R (R (R Z7452 u16 16) u64 64) u80 80),Z369,Z369⟩,(R u93 Z1528 93),(R u109 (R u93 Z3150 93) 109),Z6124⟩,⟨⟨Z573,Z7770,Z573,Z573⟩,Z1834,Z3823,Z6432⟩,⟨(R u20 Z1008 20),(R u108 Z2275 108),(R Z4961 u48 48),(R (R Z6782 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u20 Z161 20),Z7266,(R u20 Z161 20),(R u20 Z161 20)⟩,Z1407,(R u113 Z2719 113),(R (R Z5749 u56 56) u120 120)⟩,⟨⟨(R u65 Z434 65),Z7489,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u93 Z1580 93),Z3318,Z6216⟩,⟨(R (R Z721 u80 80) u110 110),Z1863,Z3882,Z6516⟩,⟨Z1140,(R u109 Z2411 109),(R (R Z5043 u56 56) u120 120),Z6812⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R Z7398 u16 16) u80 80),(R Z270 u38 38),(R Z270 u38 38)⟩,(R u20 Z1430 20),(R u113 Z2934 113),Z5968⟩,⟨⟨Z501,Z7582,Z501,Z501⟩,(R Z1657 u80 80),Z3536,(R (R Z6304 u16 16) u80 80)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u39 Z1984 39),(R (R Z4576 u56 56) u120 120),(R Z6600 u64 64)⟩,⟨Z1203,(R u113 Z2509 113),(R Z5225 u87 87),(R Z6847 u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14948 ok14948)
